//! Finds the programmer's own main function.
//!
//! Windows does not start a program at `main`. It starts at a compiler-made
//! "startup" function which prepares things and then calls main. We follow the
//! startup code and look for the one call that looks like `exit(main(argc, argv, envp))`.

use crate::analysis::{data_ref, decode_at, Analysis, Func};
use iced_x86::{FlowControl, Instruction, Mnemonic, OpKind, Register};
use std::collections::{HashSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Confidence {
    Low,
    Medium,
    High,
}

#[derive(Clone, Debug)]
pub struct MainInfo {
    pub rva: u32,
    pub kind: String,
    pub confidence: Confidence,
    pub how: String,
}

impl MainInfo {
    fn new(rva: u32, kind: &str, confidence: Confidence, how: impl Into<String>) -> Self {
        MainInfo { rva, kind: kind.into(), confidence, how: how.into() }
    }
}

pub fn find(a: &Analysis) -> Option<MainInfo> {
    if a.img.is_dotnet() || a.img.is_dll {
        return None;
    }
    let found = by_name(a).or_else(|| by_startup_code(a));
    if let Some(m) = found {
        // Rust wraps the real main in a small C-style main.
        if a.report.language == "Rust" && !m.kind.contains("::") {
            if let Some(r) = rust_inner_main(a, m.rva) {
                return Some(MainInfo::new(r, "main", m.confidence, "Followed Rust's startup code to the main function it was given."));
            }
        }
        return Some(m);
    }
    a.img.is_code(a.img.entry).then(|| {
        MainInfo::new(
            a.img.entry,
            "program_start",
            Confidence::Low,
            "No separate main function was recognised, so this is the very first instruction of the program. Small, packed or unusual programs often look like this.",
        )
    })
}

fn by_name(a: &Analysis) -> Option<MainInfo> {
    let how = "The program comes with function names (debug symbols), so this is certain.";
    let stem = a.img.path.file_stem().map(|s| s.to_string_lossy().replace('-', "_")).unwrap_or_default();
    let find = |n: &str| a.names.iter().find(|(r, x)| x.as_str() == n && a.img.is_code(**r)).map(|(r, _)| *r);
    if let Some(r) = find(&format!("{stem}::main")) {
        return Some(MainInfo::new(r, &format!("{stem}::main"), Confidence::High, how));
    }
    // GUI programs may carry both; the subsystem says which one Windows uses.
    let order: &[&str] = if a.img.gui {
        &["main.main", "wWinMain", "WinMain", "WinMain@16", "wmain", "main"]
    } else {
        &["main.main", "wmain", "main", "wWinMain", "WinMain"]
    };
    order.iter().find_map(|n| find(n).map(|r| MainInfo::new(r, n, Confidence::High, how)))
}

fn resolve_jumps(a: &Analysis, mut rva: u32) -> u32 {
    for _ in 0..4 {
        match decode_at(&a.img, rva) {
            Some(i) if i.is_jmp_short_or_near() => match a.img.va_to_rva(i.near_branch_target()) {
                Some(t) if a.img.is_code(t) => rva = t,
                _ => break,
            },
            _ => break,
        }
    }
    rva
}

struct Candidate {
    target: u32,
    score: i32,
    gui: bool,
    argc_seen: bool,
}

fn by_startup_code(a: &Analysis) -> Option<MainInfo> {
    let img = &a.img;
    let mut queue = VecDeque::from([(resolve_jumps(a, img.entry), 0)]);
    let mut seen = HashSet::new();
    let mut found: Vec<Candidate> = vec![];
    while let Some((rva, depth)) = queue.pop_front() {
        if seen.len() > 80 || !seen.insert(rva) {
            continue;
        }
        let Some(f) = a.func_at(rva) else { continue };
        if f.end - f.start > 6000 {
            continue;
        }
        let body = a.body(f);
        for (i, ins) in body.iter().enumerate() {
            let near = |x: &Instruction| img.va_to_rva(x.near_branch_target()).filter(|&t| img.is_code(t));
            if ins.is_call_near() {
                let Some(t) = near(ins).map(|t| resolve_jumps(a, t)) else { continue };
                // main is the outermost match. It often passes argc and argv on to a helper
                // that looks just like it, so never search inside a good candidate.
                let mut good = false;
                if let Some(mut c) = score_call(a, &body, i, t) {
                    good = c.score >= 43;
                    c.score -= depth * 4;
                    found.push(c);
                }
                if depth < 3 && !good {
                    queue.push_back((t, depth + 1));
                }
            } else if ins.is_jmp_short_or_near() {
                if let Some(t) = near(ins).filter(|&t| t < f.start || t >= f.end) {
                    queue.push_front((resolve_jumps(a, t), depth));
                }
            }
        }
    }
    // Earlier discoveries (closer to the entry point) win ties.
    let rivals: Vec<(u32, i32)> = found.iter().map(|c| (c.target, c.score)).collect();
    let mut best: Option<Candidate> = None;
    for c in found {
        if best.as_ref().is_none_or(|b| c.score > b.score) {
            best = Some(c);
        }
    }
    let c = best.filter(|c| c.score >= 30)?;
    // A close second means we can't be sure.
    let rival = rivals.iter().any(|(t, s)| *t != c.target && *s + 6 >= c.score);
    let kind = if c.gui { "WinMain" } else { "main" };
    let (confidence, how) = if c.gui && c.score >= 60 {
        (Confidence::High, "Followed the startup code to the call that passes the program's own handle, command line and window mode, which is how WinMain is started.")
    } else if c.argc_seen {
        (Confidence::High, "Followed the startup code to the call made right after it fetched the command-line arguments (argc, argv).")
    } else if c.score >= 55 && !rival {
        (Confidence::High, "Followed the startup code to the one call that passes three arguments (argc, argv, environment) and hands the result to exit.")
    } else {
        (Confidence::Medium, "This is the call in the startup code that looks most like main. It is probably right, but not certain.")
    };
    Some(MainInfo::new(c.target, kind, confidence, how))
}

fn score_call(a: &Analysis, body: &[Instruction], i: usize, target: u32) -> Option<Candidate> {
    let img = &a.img;
    let tf: &Func = a.func_at(target).filter(|f| f.start == target && !f.thunk)?;
    // Instructions between the previous call and this one prepare the arguments.
    let from = body[..i]
        .iter()
        .rposition(|x| matches!(x.flow_control(), FlowControl::Call | FlowControl::IndirectCall))
        .map(|p| p + 1)
        .unwrap_or(0)
        .max(i.saturating_sub(16));
    let setup = &body[from..i];
    let mut score = 0;
    let mut gui = false;

    if img.is64 {
        // 1 = set, 2 = set to something argument-like, 3 = loaded from memory
        let (mut rcx, mut rdx, mut r8, mut r9) = (0, 0, 0, 0);
        let mut globals = 0;
        for x in setup.iter().filter(|x| x.op_count() >= 2 && x.op0_kind() == OpKind::Register) {
            let r = x.op0_register();
            let zero = x.mnemonic() == Mnemonic::Xor;
            if x.is_ip_rel_memory_operand() && matches!(r.full_register(), Register::RCX | Register::RDX | Register::R8) {
                globals += 1;
            }
            let val = if zero { 1 } else if x.op1_kind() == OpKind::Memory { 3 } else { 2 };
            match r.full_register() {
                Register::RCX => {
                    rcx = val;
                    if x.mnemonic() == Mnemonic::Lea && data_ref(img, x) == Some(0) {
                        gui = true;
                    } else if r.size() != 4 {
                        rcx = 1;
                    }
                }
                Register::RDX => rdx = if r.size() == 8 { val } else { 1 },
                Register::R8 => r8 = if r.size() == 8 { val } else { 1 },
                Register::R9 => r9 = val,
                _ => {}
            }
        }
        if gui {
            score += if r8 > 1 && r9 > 0 { 75 } else { 45 };
        } else if rcx > 1 && rdx > 1 && r8 > 1 && r9 == 0 {
            score += 35 + if rcx == 3 { 8 } else { 0 };
            // argc, argv and envp all kept in fixed places: MinGW and older Visual C++.
            if globals >= 3 && rdx == 3 && r8 == 3 {
                score += 15;
            }
        }
    } else {
        let base = img.base as u32;
        let mut args = 0;
        let mut from_mem = false;
        let globals = setup.iter().filter(|x| x.memory_base() == Register::None && x.memory_index() == Register::None && x.op_count() > 0
            && (x.op0_kind() == OpKind::Memory && x.mnemonic() == Mnemonic::Push || x.op_count() == 2 && x.op1_kind() == OpKind::Memory)).count();
        for x in setup {
            let imm = (0..x.op_count()).any(|o| x.op_kind(o) == OpKind::Immediate32 && x.immediate32() == base);
            let store = x.mnemonic() == Mnemonic::Mov && x.op0_kind() == OpKind::Memory && x.memory_base() == Register::ESP && x.memory_displacement32() <= 12;
            if x.mnemonic() == Mnemonic::Push || store {
                args += 1;
                gui |= imm;
                from_mem |= x.mnemonic() == Mnemonic::Push && x.op0_kind() == OpKind::Memory;
            }
        }
        if gui {
            score += if args == 4 { 75 } else { 40 };
        } else if args == 3 {
            score += 30 + if from_mem { 8 } else { 0 } + if globals >= 3 { 20 } else { 0 };
        }
        let cleans = body[i + 1..].iter().take(3).any(|x| {
            x.mnemonic() == Mnemonic::Add && x.op0_kind() == OpKind::Register && x.op0_register() == Register::ESP && x.immediate(1) == 12
        });
        if cleans && args == 3 {
            score += 8;
        }
    }

    // Did the code just ask for argc/argv?
    let argc_seen = body[..i]
        .iter()
        .rev()
        .take(24)
        .filter(|x| matches!(x.flow_control(), FlowControl::Call | FlowControl::IndirectCall))
        .take(4)
        .any(|x| {
            let name = if x.is_call_near() {
                img.va_to_rva(x.near_branch_target()).and_then(|t| a.func_at(resolve_jumps(a, t))).filter(|f| f.named).map(|f| f.name.as_str())
            } else {
                data_ref(img, x).and_then(|r| a.import_name(r))
            };
            name.is_some_and(|n| n.contains("___argc") || n.contains("___argv") || n.contains("getmainargs"))
        });
    if argc_seen && score > 0 {
        score += 35;
    }

    // The result is kept, and soon handed to exit().
    let mut calls = 0;
    let mut saved = false;
    for (k, x) in body[i + 1..].iter().take(9).enumerate() {
        if matches!(x.flow_control(), FlowControl::Call | FlowControl::IndirectCall) {
            calls += 1;
            if calls == 2 {
                break;
            }
        }
        if k < 3 && calls == 0 && x.mnemonic() == Mnemonic::Mov && x.op1_kind() == OpKind::Register && x.op1_register() == Register::EAX {
            saved = true;
            score += 15;
        }
        if calls == 1 && saved && x.mnemonic() == Mnemonic::Test && x.op0_register() == Register::AL {
            score += 12;
            break;
        }
    }
    score += if tf.callers <= 1 { 10 } else { -8 };
    (score >= 25).then_some(Candidate { target, score, gui, argc_seen })
}

/// `main` in a Rust program only passes the address of the real main to the runtime.
fn rust_inner_main(a: &Analysis, shim: u32) -> Option<u32> {
    let f = a.func_at(shim)?;
    if f.end - f.start > 200 {
        return None;
    }
    a.body(f)
        .iter()
        .filter(|i| !i.is_call_near())
        .filter_map(|i| data_ref(&a.img, i))
        .find(|&r| a.img.is_code(r) && r != shim)
        .map(|r| resolve_jumps(a, r))
}
