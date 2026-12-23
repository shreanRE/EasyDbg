//! Drives real 64-bit and 32-bit programs. Build them first: `bash tests/build_fixtures.sh`

use easydbg::analysis::{data_ref, Analysis};
use easydbg::apis::group_index;
use easydbg::engine::*;
use iced_x86::{FlowControl, Mnemonic, OpKind};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, Instant};

struct T {
    h: Handle,
    a: Analysis,
    path: PathBuf,
}

fn open(name: &str) -> T {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/bin").join(name);
    T { h: spawn(), a: Analysis::of_file(&path).unwrap(), path }
}

impl T {
    fn launch_with(&self, args: &str, main: bool, patches: Vec<(u32, Vec<u8>)>) {
        self.h.send(Cmd::Launch(Launch {
            path: self.path.clone(),
            args: args.into(),
            dir: None,
            stop_main: main.then(|| self.a.main.as_ref().unwrap().rva),
            entry: self.a.img.entry,
            stop_entry: false,
            patches,
            no_window: true,
        }));
    }
    /// Sends a command and waits for the next pause or the end of the program.
    fn go(&self, c: Cmd) -> Arc<Snapshot> {
        let before = self.h.snap();
        self.h.send(c);
        self.next(before.stops)
    }
    fn next(&self, stops: u64) -> Arc<Snapshot> {
        let t = Instant::now();
        loop {
            let s = self.h.snap();
            if (s.state == State::Paused && s.stops > stops) || matches!(s.state, State::Exited(_)) {
                return s;
            }
            assert!(t.elapsed() < Duration::from_secs(15), "timed out in state {:?}, error {:?}", s.state, s.error);
            std::thread::sleep(Duration::from_millis(1));
        }
    }
    fn at_main(&self, args: &str) -> Arc<Snapshot> {
        self.launch_with(args, true, vec![]);
        let s = self.next(0);
        assert_eq!(s.reason, Reason::Main);
        s
    }
    fn rva(&self, s: &Snapshot) -> u32 {
        (s.regs.ip - s.main_module().unwrap().base) as u32
    }
    fn func(&self, name: &str) -> u32 {
        *self.a.names.iter().find(|(_, n)| n.as_str() == name).unwrap_or_else(|| panic!("no {name}")).0
    }
    fn log(&self) -> Vec<LogEntry> {
        self.h.shared.log.lock().unwrap().clone()
    }
}

macro_rules! both {
    ($name:ident, $body:expr) => {
        mod $name {
            use super::*;
            #[test]
            fn x64() { ($body as fn(&str))("x64") }
            #[test]
            fn x86() { ($body as fn(&str))("x86") }
        }
    };
}

both!(stops_at_main_and_runs_to_end, |arch| {
    for (args, code) in [("open", 7), ("wrong", 3)] {
        let t = open(&format!("crackme_{arch}_MD_O2.exe"));
        let s = t.at_main(args);
        assert_eq!(t.rva(&s), t.a.main.as_ref().unwrap().rva);
        assert!(s.frames.len() >= 2, "{:x?}", s.frames);
        assert!(s.in_user_code(s.frames[1]), "main is called by startup code in the program");
        assert_eq!(t.go(Cmd::Run).state, State::Exited(code));
    }
});

both!(breakpoint_shows_argument_and_survives_restart, |arch| {
    let t = open(&format!("sym_{arch}.exe"));
    assert!(t.a.has_pdb);
    let f = t.func("check_password") as u64;
    t.h.send(Cmd::ToggleBreakpointIn { module: format!("sym_{arch}.exe"), rva: f });
    for round in 0..2 {
        let stops = t.h.snap().stops;
        t.launch_with("secret", false, vec![]);
        let s = t.next(stops);
        assert_eq!(s.reason, Reason::Breakpoint, "round {round}");
        assert_eq!(t.rva(&s) as u64, f);
        let p = s.proc.as_ref().unwrap();
        let arg = if p.is32 { p.read_ptr(s.regs.sp() + 4).unwrap() } else { s.regs.g[1] };
        assert_eq!(p.text(arg, false, 64).unwrap(), "secret");
        assert_eq!(s.bps[0].hits, 1);
        // Our breakpoint byte must stay hidden, and the direct caller must be main.
        assert_ne!(p.read(s.regs.ip, 1)[0], 0xcc);
        let base = s.main_module().unwrap().base;
        assert_eq!(t.a.func_at((s.frames[1] - base) as u32).unwrap().name, "main", "{:x?} base {base:x}", s.frames);
    }
    assert_eq!(t.go(Cmd::Run).state, State::Exited(3));
});

both!(stepping, |arch| {
    let t = open(&format!("sym_{arch}.exe"));
    let mut s = t.at_main("open");
    let (main, add) = (t.func("main"), t.func("add_up"));
    let mf = t.a.func_at(main).unwrap().clone();
    // Step over everything until the call to add_up: we must never leave main.
    loop {
        let i = easydbg::analysis::decode_at(&t.a.img, t.rva(&s)).unwrap();
        let mut target = i.is_call_near().then(|| t.a.img.va_to_rva(i.near_branch_target()).unwrap());
        if let Some(j) = target.and_then(|r| easydbg::analysis::decode_at(&t.a.img, r)).filter(|j| j.is_jmp_short_or_near()) {
            target = t.a.img.va_to_rva(j.near_branch_target()); // debug builds call through jump stubs
        }
        if target == Some(add) {
            break;
        }
        s = t.go(Cmd::StepOver);
        assert_eq!(s.reason, Reason::Step);
        let r = t.rva(&s);
        assert!(r >= mf.start && r < mf.end, "left main at {r:x}");
    }
    let after = t.rva(&s) + 5;
    let mut s = t.go(Cmd::StepInto);
    if t.rva(&s) != add {
        s = t.go(Cmd::StepInto);
    }
    assert_eq!(t.rva(&s), add);
    for _ in 0..12 {
        s = t.go(Cmd::StepOver);
    }
    assert!(t.rva(&s) > add);
    let s = t.go(Cmd::StepOut);
    assert_eq!(t.rva(&s), after, "step out returns just after the call");
    assert_eq!(s.regs.g[0] as u32, 55, "add_up(10)");
    // Step into from here on: Windows code must be skipped, whole program walks to its end of main.
    let mut s = s;
    let mut n = 0;
    while n < 60 && !matches!(s.state, State::Exited(_)) && t.a.func_at(t.rva(&s)).is_some_and(|f| f.start != 0) {
        s = t.go(Cmd::StepInto);
        if n > 0 && s.regs.ip == 0 { break; }
        assert!(s.in_user_code(s.regs.ip), "stepped into Windows code at {:x}", s.regs.ip);
        n += 1;
    }
    assert_eq!(t.go(Cmd::Run).state, State::Exited(7));
});

both!(watch_a_value, |arch| {
    let t = open(&format!("sym_{arch}.exe"));
    let s = t.at_main("open");
    let add = t.a.func_at(t.func("add_up")).unwrap().clone();
    let counter = t.a.body(&add).iter()
        .filter(|i| i.mnemonic() == Mnemonic::Mov && i.op0_kind() == OpKind::Memory)
        .find_map(|i| data_ref(&t.a.img, i)).unwrap();
    let addr = s.main_module().unwrap().base + counter as u64;
    t.h.send(Cmd::AddWatch(addr, 4));
    let mut old = 0;
    for new in [1u64, 3, 6] {
        let s = t.go(Cmd::Run);
        assert_eq!(s.reason, Reason::Watch { addr, old, new });
        assert_eq!(t.a.func_at(t.rva(&s)).unwrap().name, "add_up");
        old = new;
    }
    t.h.send(Cmd::RemoveWatch(0));
    assert_eq!(t.go(Cmd::Run).state, State::Exited(7));
});

both!(message_box_is_caught, |arch| {
    let t = open(&format!("gui_{arch}_MT_O2.exe"));
    let g = group_index("message").unwrap();
    t.h.send(Cmd::SetApi(g, ApiMode::Stop));
    t.launch_with("", false, vec![]);
    let s = t.next(0);
    let Reason::Api { group, name, args, caller } = &s.reason else { panic!("{:?}", s.reason) };
    assert_eq!((*group, *name), (g, "MessageBoxW"));
    assert_eq!(args, "text: \"Hello from the test program\", title: \"EasyDbg test\"");
    assert!(s.in_user_code(*caller));
    assert_eq!(s.frames[1], *caller);
    t.h.quit();
    assert_eq!(t.h.snap().state, State::Idle);
});

both!(activity_log_does_not_stop, |arch| {
    for rt in ["MD", "MT"] {
        let t = open(&format!("crackme_{arch}_{rt}_O2.exe"));
        for id in ["print", "file"] {
            t.h.send(Cmd::SetApi(group_index(id).unwrap(), ApiMode::Log));
        }
        t.at_main("wrong file");
        assert_eq!(t.go(Cmd::Run).state, State::Exited(3));
        let log: Vec<String> = t.log().into_iter().filter(|e| matches!(e.kind, LogKind::Api(_))).map(|e| e.text).collect();
        assert!(log.iter().any(|l| l.contains("easydbg_no_such_file.txt")), "{rt} {log:?}");
        assert!(log.iter().any(|l| l.contains("Wrong password, sorry.")), "{rt} {log:?}");
    }
});

both!(no_hit_is_lost_with_four_threads, |arch| {
    let t = open(&format!("threads_{arch}_MD_O2.exe"));
    let g = group_index("compare").unwrap();
    t.h.send(Cmd::SetApi(g, ApiMode::Log));
    t.launch_with("", false, vec![]);
    assert_eq!(t.next(0).state, State::Exited(1200));
    assert_eq!(t.log().iter().filter(|e| e.text.starts_with("lstrcmpA")).count(), 1200);
});

both!(crash_is_explained, |arch| {
    let t = open(&format!("crackme_{arch}_MD_O2.exe"));
    t.at_main("a crash");
    let s = t.go(Cmd::Run);
    let Reason::Crash { code, final_chance, access, .. } = s.reason else { panic!("{:?}", s.reason) };
    assert_eq!((code, final_chance, access), (0xC0000005, true, Some((1, 0))));
    assert_eq!(t.a.func_at(t.rva(&s)).unwrap().start, t.a.main.as_ref().unwrap().rva);
    assert_eq!(t.go(Cmd::Run).state, State::Exited(0xC0000005));
});

both!(handled_errors_do_not_stop, |arch| {
    let t = open(&format!("crackme_{arch}_MD_O2.exe"));
    t.at_main("open raise");
    assert_eq!(t.go(Cmd::Run).state, State::Exited(7));
});

both!(pause_and_return_to_program, |arch| {
    let t = open(&format!("crackme_{arch}_MD_O2.exe"));
    t.at_main("a sleep");
    t.h.send(Cmd::Run);
    std::thread::sleep(Duration::from_millis(150));
    for _ in 0..3 {
        let s = t.go(Cmd::Pause);
        assert_eq!(s.reason, Reason::Paused);
        assert!(!s.in_user_code(s.regs.ip));
        assert!(s.frames.iter().any(|&f| s.in_user_code(f)), "{:x?}", s.frames);
        let s = t.go(Cmd::ReturnToProgram);
        assert_eq!(s.reason, Reason::Returned);
        assert!(s.in_user_code(s.regs.ip));
        // Stepping still works after this.
        let s = t.go(Cmd::StepOver);
        assert_eq!(s.reason, Reason::Step);
        t.h.send(Cmd::Run);
        std::thread::sleep(Duration::from_millis(20));
    }
    t.h.quit();
});

both!(attach_and_detach, |arch| {
    let t = open(&format!("crackme_{arch}_MD_O2.exe"));
    let mut child = std::process::Command::new(&t.path).args(["a", "sleep"]).stdout(std::process::Stdio::null()).spawn().unwrap();
    std::thread::sleep(Duration::from_millis(200));
    let s = t.go(Cmd::Attach(child.id()));
    assert_eq!(s.reason, Reason::Attached);
    assert!(s.main_module().is_some());
    let s = t.go(Cmd::ReturnToProgram);
    assert!(s.in_user_code(s.regs.ip));
    // Leave a breakpoint active in the loop while it runs, then let go.
    let here = s.regs.ip;
    t.h.send(Cmd::ToggleBreakpoint(here));
    assert_eq!(t.go(Cmd::Run).reason, Reason::Breakpoint);
    t.h.send(Cmd::Run);
    t.h.send(Cmd::Detach);
    let w = Instant::now();
    while t.h.snap().state != State::Idle {
        assert!(w.elapsed() < Duration::from_secs(5));
        std::thread::sleep(Duration::from_millis(5));
    }
    std::thread::sleep(Duration::from_millis(300));
    assert!(child.try_wait().unwrap().is_none(), "program must survive detaching");
    child.kill().unwrap();
    child.wait().unwrap();
});

both!(patch_turns_wrong_into_correct, |arch| {
    let t = open(&format!("crackme_{arch}_MD_O2.exe"));
    let text = t.a.strings.iter().find(|s| s.text.starts_with("Correct password!")).unwrap();
    let user = t.a.refs(text.rva)[0].from;
    let j = t.a.deciding_jump(user).expect("a check guards the text");
    let i = easydbg::analysis::decode_at(&t.a.img, j).unwrap();
    assert_eq!(i.flow_control(), FlowControl::ConditionalBranch);
    let skips = t.a.img.va_to_rva(i.near_branch_target()).unwrap() > user;
    assert!(skips);
    t.launch_with("wrong", false, vec![(j, vec![0x90; i.len()])]);
    assert_eq!(t.next(0).state, State::Exited(7));
});

both!(stay_unnoticed, |arch| {
    for (hide, code) in [(false, 1), (true, 0)] {
        let t = open(&format!("threads_{arch}_MD_O2.exe"));
        t.h.send(Cmd::Options(Options { stay_unnoticed: hide, ..Default::default() }));
        t.launch_with("dbg", false, vec![]);
        assert_eq!(t.next(0).state, State::Exited(code));
    }
});

both!(editing_registers_and_memory, |arch| {
    let t = open(&format!("sym_{arch}.exe"));
    let f = t.func("check_password") as u64;
    t.h.send(Cmd::ToggleBreakpointIn { module: format!("sym_{arch}.exe"), rva: f });
    t.launch_with("wrong", false, vec![]);
    let s = t.next(0);
    let p = s.proc.as_ref().unwrap();
    let arg = if p.is32 { p.read_ptr(s.regs.sp() + 4).unwrap() } else { s.regs.g[1] };
    t.h.send(Cmd::Write(arg, b"open\0".to_vec()));
    // Finish the function: the answer is now yes. Then overrule it with a no.
    let s = t.go(Cmd::StepOut);
    assert_eq!(s.regs.g[0], 1);
    t.h.send(Cmd::SetReg(0, 0));
    assert_eq!(t.go(Cmd::Run).state, State::Exited(3));
});
