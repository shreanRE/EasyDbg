//! Static analysis of the program file: functions, who-uses-what, and text.

use crate::checkup::{self, Report};
use crate::mainfinder::{self, MainInfo};
use crate::pe::{self, Image};
use crate::symbols;
use crate::util::text_at;
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum RefKind {
    Call,
    Jump,
    Data,
}

#[derive(Clone, Copy, Debug)]
pub struct Xref {
    pub to: u32,
    pub from: u32,
    pub kind: RefKind,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub start: u32,
    pub end: u32,
    pub name: String,
    /// The name is real (from symbols, exports, or an import), not made up.
    pub named: bool,
    /// Just a jump to a Windows/DLL function.
    pub thunk: bool,
    pub from_main: bool,
    /// We have the source file on this computer.
    pub has_source: bool,
    pub callers: u32,
}

#[derive(Clone, Debug)]
pub struct Text {
    pub rva: u32,
    pub text: String,
    pub wide: bool,
    pub uses: u32,
}

pub struct SourceFile {
    pub path: String,
    pub lines: Vec<String>,
}

pub struct Analysis {
    pub img: Arc<Image>,
    pub funcs: Vec<Func>,
    pub xrefs: Vec<Xref>,
    pub strings: Vec<Text>,
    pub main: Option<MainInfo>,
    pub report: Report,
    pub names: HashMap<u32, String>,
    pub lines: Vec<(u32, u32, u32)>,
    pub files: Vec<SourceFile>,
    pub has_pdb: bool,
}

pub fn decode_at(img: &Image, rva: u32) -> Option<Instruction> {
    let bytes = img.slice(rva, 16);
    let mut d = Decoder::with_ip(if img.is64 { 64 } else { 32 }, bytes, img.base + rva as u64, DecoderOptions::NONE);
    d.can_decode().then(|| d.decode()).filter(|i| !i.is_invalid())
}

/// The fixed address an instruction refers to (data or code), if any, as an RVA.
pub fn data_ref(img: &Image, i: &Instruction) -> Option<u32> {
    for op in 0..i.op_count() {
        match i.op_kind(op) {
            OpKind::Memory => {
                let fixed = i.is_ip_rel_memory_operand()
                    || (!img.is64 && i.memory_displacement64() >= img.base + 0x400)
                    || (i.memory_base() == Register::None && i.memory_index() == Register::None);
                if fixed && !matches!(i.memory_segment(), Register::FS | Register::GS) {
                    if let Some(r) = img.va_to_rva(i.memory_displacement64()) {
                        return Some(r);
                    }
                }
            }
            OpKind::Immediate32 if !img.is64 => {
                if let Some(r) = img.va_to_rva(i.immediate32() as u64).filter(|&r| r >= 0x400) {
                    return Some(r);
                }
            }
            OpKind::Immediate64 => {
                if let Some(r) = img.va_to_rva(i.immediate64()).filter(|&r| r >= 0x400) {
                    return Some(r);
                }
            }
            _ => {}
        }
    }
    None
}

impl Analysis {
    pub fn of_file(path: &Path) -> Result<Analysis, String> {
        let img = Arc::new(Image::load(path)?);
        Ok(Self::run(img))
    }

    pub fn run(img: Arc<Image>) -> Analysis {
        let pdb = symbols::load_pdb(&img.path, img.base, img.mem.len() as u32);
        let mut names: HashMap<u32, String> = HashMap::new();
        for e in img.exports.iter().filter(|e| e.forward.is_none() && img.is_code(e.rva)) {
            names.entry(e.rva).or_insert_with(|| e.name.clone());
        }
        for (rva, n) in &img.coff_symbols {
            let n = if img.is64 { n.as_str() } else { n.strip_prefix('_').unwrap_or(n) };
            names.insert(*rva, n.to_string());
        }
        let mut pdb_sizes: HashMap<u32, u32> = HashMap::new();
        let has_pdb = pdb.is_some();
        let (mut lines, mut files) = (vec![], vec![]);
        if let Some(p) = pdb {
            // Sized entries carry full debug info and win over bare public names.
            for (rva, size, n) in &p.funcs {
                let sized = *size > 0;
                if sized || !pdb_sizes.contains_key(rva) {
                    names.insert(*rva, n.clone());
                    if sized {
                        pdb_sizes.insert(*rva, *size);
                    }
                }
            }
            lines = p.lines;
            files = p
                .files
                .into_iter()
                .map(|path| {
                    let text = std::fs::read(&path).map(|b| String::from_utf8_lossy(&b).into_owned()).unwrap_or_default();
                    SourceFile { lines: text.lines().map(|l| l.to_string()).collect(), path }
                })
                .collect();
        }

        // Function table: exact bounds on 64-bit programs.
        let mut bounds: BTreeMap<u32, u32> = BTreeMap::new();
        let mut fragments = vec![];
        if img.is64 {
            let (rva, size) = img.dirs[pe::DIR_EXCEPTION];
            for i in 0..size as usize / 12 {
                let o = rva as usize + i * 12;
                let (Some(a), Some(b), Some(u)) = (pe::r32(&img.mem, o), pe::r32(&img.mem, o + 4), pe::r32(&img.mem, o + 8)) else { break };
                if a == 0 || b <= a || !img.is_code(a) {
                    continue;
                }
                let chained = img.mem.get(u as usize).is_some_and(|f| (f >> 3) & 4 != 0) || u & 1 == 1;
                if chained {
                    fragments.push((a, b));
                } else {
                    bounds.insert(a, b);
                }
            }
            for (a, b) in fragments {
                if let Some((_, e)) = bounds.range_mut(..a).next_back() {
                    if *e == a {
                        *e = b;
                    }
                }
            }
        }

        let mut xrefs = sweep(&img, &bounds);
        xrefs.sort_unstable_by_key(|x| (x.to, x.from));

        // Collect every address we believe starts a function.
        let exact: Vec<(u32, u32)> = bounds.iter().map(|(a, b)| (*a, *b)).collect();
        let inside_exact = |r: u32| {
            let i = exact.partition_point(|x| x.0 <= r);
            i > 0 && r > exact[i - 1].0 && r < exact[i - 1].1
        };
        let mut starts: BTreeSet<u32> = bounds.keys().copied().collect();
        starts.extend(names.keys().copied().filter(|&r| img.is_code(r)));
        if img.is_code(img.entry) {
            starts.insert(img.entry);
        }
        starts.extend(tls_callbacks(&img));
        for x in &xrefs {
            let ok = match x.kind {
                RefKind::Call => true,
                // Pointers to code (callbacks): only when it looks like a function start.
                RefKind::Data => {
                    x.to % 16 == 0 && x.to > 0 && img.is_code(x.to)
                        && matches!(img.mem[x.to as usize - 1], 0xcc | 0xc3 | 0x90 | 0)
                        && !matches!(img.mem[x.to as usize], 0xcc | 0)
                }
                RefKind::Jump => false,
            };
            if ok && img.is_code(x.to) && !inside_exact(x.to) {
                starts.insert(x.to);
            }
        }
        if !img.is64 {
            for s in img.sections.iter().filter(|s| s.exec) {
                let b = img.slice(s.rva, s.vsize as usize);
                for (i, w) in b.windows(4).enumerate() {
                    if matches!(w[0], 0xcc | 0xc3 | 0x90) && w[1..] == [0x55, 0x8b, 0xec] {
                        starts.insert(s.rva + i as u32 + 1);
                    }
                }
            }
        }

        split_neighbours(&img, &mut starts, &bounds);
        let list: Vec<u32> = starts.into_iter().collect();
        let mut funcs: Vec<Func> = Vec::with_capacity(list.len());
        for (i, &a) in list.iter().enumerate() {
            let sec_end = img.section_of(a).map(|s| s.rva + s.vsize).unwrap_or(a);
            let next = list.get(i + 1).copied().unwrap_or(u32::MAX).min(sec_end);
            let mut end = bounds.get(&a).copied().or(pdb_sizes.get(&a).map(|s| a + s)).unwrap_or(next).min(next);
            if !bounds.contains_key(&a) {
                end = without_filler(&img, a, end);
            }
            // A function that is only `jmp [import]` or `jmp other`.
            let mut thunk_name = None;
            if let Some(ins) = decode_at(&img, a) {
                match ins.flow_control() {
                    FlowControl::IndirectBranch => {
                        thunk_name = data_ref(&img, &ins).and_then(|r| img.import_at.get(&r)).map(|&k| img.imports[k].name.clone())
                    }
                    FlowControl::UnconditionalBranch if has_pdb => {
                        thunk_name = img.va_to_rva(ins.near_branch_target()).and_then(|r| names.get(&r)).map(|n| format!("jump_to_{n}"))
                    }
                    _ => {}
                }
            }
            let known = names.get(&a).cloned();
            let named = known.is_some() || thunk_name.is_some();
            let thunk = thunk_name.is_some();
            let name = known
                .or(thunk_name)
                .unwrap_or_else(|| if a == img.entry { "program_start".into() } else { format!("func_{a:X}") });
            let li = lines.partition_point(|l: &(u32, u32, u32)| l.0 < a);
            let has_source = lines.get(li).is_some_and(|l| l.0 < end && !files[l.2 as usize].lines.is_empty());
            let callers = refs_to(&xrefs, a).iter().filter(|x| x.kind == RefKind::Call).count() as u32;
            funcs.push(Func { start: a, end, name, named, thunk, from_main: false, has_source, callers });
        }

        // Debug builds call through `jmp function` stubs; credit those calls to the function.
        for i in 0..funcs.len() {
            if funcs[i].thunk {
                let real = decode_at(&img, funcs[i].start).filter(|x| x.is_jmp_short_or_near()).and_then(|x| img.va_to_rva(x.near_branch_target()));
                if let Some(j) = real.and_then(|r| funcs.binary_search_by_key(&r, |f| f.start).ok()) {
                    funcs[j].callers += funcs[i].callers;
                }
            }
        }

        let strings = find_strings(&img, &xrefs);
        let report = checkup::examine(&img, &strings, has_pdb);
        let mut a = Analysis { img, funcs, xrefs, strings, main: None, report, names, lines, files, has_pdb };
        a.main = mainfinder::find(&a);
        // A C++ program can contain some Rust code; only trust the guess if main agrees.
        if a.report.language == "Rust" && !a.main.as_ref().is_some_and(|m| m.kind.contains("::") || m.how.contains("Rust")) {
            a.report.language = "C / C++ with some Rust code inside".into();
            if let Some(f) = a.report.facts.iter_mut().find(|f| f.title == "Made with") {
                f.value = a.report.language.clone();
            }
        }
        if let Some(m) = a.main.clone() {
            if let Some(f) = a.funcs.iter_mut().find(|f| f.start == m.rva) {
                if !f.named {
                    f.name = m.kind.clone();
                    f.named = true;
                }
            }
            a.mark_reachable(m.rva);
        }
        for f in &a.funcs {
            if f.named {
                a.names.entry(f.start).or_insert_with(|| f.name.clone());
            }
        }
        a
    }

    fn mark_reachable(&mut self, main: u32) {
        let mut by_from: Vec<(u32, u32)> = self.xrefs.iter().map(|x| (x.from, x.to)).collect();
        by_from.sort_unstable();
        let mut seen = HashSet::from([main]);
        let mut queue = VecDeque::from([main]);
        while let Some(s) = queue.pop_front() {
            let Some(i) = self.func_index(s) else { continue };
            self.funcs[i].from_main = true;
            let (a, b) = (self.funcs[i].start, self.funcs[i].end);
            let lo = by_from.partition_point(|x| x.0 < a);
            for &(_, to) in by_from[lo..].iter().take_while(|x| x.0 < b) {
                if self.funcs.binary_search_by_key(&to, |f| f.start).is_ok() && seen.insert(to) {
                    queue.push_back(to);
                }
            }
        }
    }

    pub fn func_index(&self, rva: u32) -> Option<usize> {
        let i = self.funcs.partition_point(|f| f.start <= rva);
        (i > 0 && rva < self.funcs[i - 1].end).then(|| i - 1)
    }
    pub fn func_at(&self, rva: u32) -> Option<&Func> {
        self.func_index(rva).map(|i| &self.funcs[i])
    }
    pub fn refs(&self, rva: u32) -> &[Xref] {
        refs_to(&self.xrefs, rva)
    }
    pub fn string_at(&self, rva: u32) -> Option<&Text> {
        self.strings.binary_search_by_key(&rva, |s| s.rva).ok().map(|i| &self.strings[i])
    }
    pub fn import_name(&self, iat: u32) -> Option<&str> {
        self.img.import_at.get(&iat).map(|&i| self.img.imports[i].name.as_str())
    }
    /// (file index, line number) when a source line begins exactly here.
    pub fn line_at(&self, rva: u32) -> Option<(usize, u32)> {
        let i = self.lines.binary_search_by_key(&rva, |l| l.0).ok()?;
        Some((self.lines[i].2 as usize, self.lines[i].1))
    }
    pub fn source_text(&self, file: usize, line: u32) -> Option<&str> {
        self.files.get(file)?.lines.get(line.checked_sub(1)? as usize).map(|s| s.as_str())
    }

    /// All instructions of a function, in order.
    pub fn body(&self, f: &Func) -> Vec<Instruction> {
        let bytes = self.img.slice(f.start, (f.end - f.start).min(0x40000) as usize);
        let bits = if self.img.is64 { 64 } else { 32 };
        Decoder::with_ip(bits, bytes, self.img.base + f.start as u64, DecoderOptions::NONE).into_iter().collect()
    }

    /// The conditional jump that most likely decides whether `rva` is reached.
    pub fn deciding_jump(&self, rva: u32) -> Option<u32> {
        let f = self.func_at(rva)?;
        let here = self.img.base + rva as u64;
        let body = self.body(f);
        let idx = body.partition_point(|i| i.ip() < here);
        // Start of the straight-line block: just after the last instruction that never falls through.
        let block = body[..idx]
            .iter()
            .rev()
            .find(|i| matches!(i.flow_control(), FlowControl::UnconditionalBranch | FlowControl::Return | FlowControl::IndirectBranch))
            .map(|i| i.next_ip())
            .unwrap_or(self.img.base + f.start as u64);
        let mut best: Option<u64> = None;
        for i in body.iter().filter(|i| i.flow_control() == FlowControl::ConditionalBranch) {
            let t = i.near_branch_target();
            let skips_over = i.ip() < here && t > here;
            let lands_here = t >= block && t <= here && !(i.ip() >= block && i.ip() < here);
            if skips_over || lands_here {
                let dist = |a: u64| a.abs_diff(here);
                if best.is_none_or(|b| dist(i.ip()) < dist(b)) {
                    best = Some(i.ip());
                }
            }
        }
        best.map(|b| (b - self.img.base) as u32)
    }
}

/// Cuts the unused bytes after a function. Goes instruction by instruction, because the
/// last real instruction may itself end in zero bytes.
fn without_filler(img: &Image, start: u32, end: u32) -> u32 {
    let bytes = img.slice(start, (end - start) as usize);
    let d = Decoder::with_ip(if img.is64 { 64 } else { 32 }, bytes, start as u64, DecoderOptions::NONE);
    let mut last = start as u64;
    for i in d {
        let o = (i.ip() - start as u64) as usize;
        let zeros = i.len() == 2 && bytes.get(o..o + 2) == Some(&[0, 0]);
        if !(zeros || i.is_invalid() || matches!(i.mnemonic(), Mnemonic::Int3 | Mnemonic::Nop)) {
            last = i.next_ip();
        }
    }
    (last as u32).clamp(start + 1, end.max(start + 1))
}

/// Some functions follow each other without a gap and are only reached through tables.
/// When the code has ended for good (a return that no earlier jump goes past), whatever
/// comes next must be another function.
fn split_neighbours(img: &Image, starts: &mut BTreeSet<u32>, bounds: &BTreeMap<u32, u32>) {
    let mut queue: Vec<u32> = starts.iter().copied().filter(|s| !bounds.contains_key(s)).collect();
    while let Some(a) = queue.pop() {
        let Some(sec) = img.section_of(a).filter(|s| s.exec) else { continue };
        let end = starts.range(a + 1..).next().copied().unwrap_or(u32::MAX).min(sec.rva + sec.vsize);
        let bytes = img.slice(a, (end - a).min(0x40000) as usize);
        let d = Decoder::with_ip(if img.is64 { 64 } else { 32 }, bytes, img.base + a as u64, DecoderOptions::NONE);
        let mut furthest = 0u64;
        for (n, i) in d.into_iter().enumerate() {
            // Tables of jumps and exception blocks reach code we can't see; leave those alone.
            let table = i.flow_control() == FlowControl::IndirectBranch && i.memory_index() != Register::None;
            let handler = n < 24 && i.memory_segment() == Register::FS && i.memory_displacement64() == 0 && i.op_count() > 0;
            if i.is_invalid() || table || handler {
                break;
            }
            match i.flow_control() {
                FlowControl::ConditionalBranch => furthest = furthest.max(i.near_branch_target()),
                FlowControl::UnconditionalBranch if i.near_branch_target() < img.base + end as u64 => furthest = furthest.max(i.near_branch_target()),
                _ => {}
            }
            if matches!(i.flow_control(), FlowControl::Return | FlowControl::UnconditionalBranch | FlowControl::IndirectBranch) && furthest < i.next_ip() {
                let mut next = (i.next_ip() - img.base) as u32;
                while next < end && matches!(img.mem[next as usize], 0xcc | 0x90) {
                    next += 1;
                }
                if next < end && img.mem[next as usize] != 0 {
                    starts.insert(next);
                    queue.push(next);
                }
                break;
            }
        }
    }
}

fn refs_to(x: &[Xref], to: u32) -> &[Xref] {
    let a = x.partition_point(|r| r.to < to);
    let b = a + x[a..].partition_point(|r| r.to == to);
    &x[a..b]
}

fn tls_callbacks(img: &Image) -> Vec<u32> {
    let (rva, _) = img.dirs[pe::DIR_TLS];
    let mut out = vec![];
    if rva == 0 {
        return out;
    }
    let w = if img.is64 { 8 } else { 4 };
    let ptr = |o: usize| if img.is64 { pe::r64(&img.mem, o) } else { pe::r32(&img.mem, o).map(u64::from) };
    let Some(mut o) = ptr(rva as usize + 3 * w).and_then(|v| img.va_to_rva(v)) else { return out };
    while let Some(r) = ptr(o as usize).and_then(|v| img.va_to_rva(v)) {
        if !img.is_code(r) || out.len() > 64 {
            break;
        }
        out.push(r);
        o += w as u32;
    }
    out
}

/// Reads all code once, front to back, and notes every reference.
fn sweep(img: &Image, bounds: &BTreeMap<u32, u32>) -> Vec<Xref> {
    let mut out = Vec::new();
    let bits = if img.is64 { 64 } else { 32 };
    let mut ins = Instruction::default();
    for s in img.sections.iter().filter(|s| s.exec) {
        let bytes = img.slice(s.rva, s.vsize as usize);
        let end = s.rva + bytes.len() as u32;
        let mut d = Decoder::with_ip(bits, bytes, img.base + s.rva as u64, DecoderOptions::NONE);
        // Known function starts put the reader back in step after embedded data.
        let mut sync = bounds.range(s.rva + 1..end).map(|(a, _)| *a).peekable();
        let mut rva = s.rva;
        while rva < end {
            d.decode_out(&mut ins);
            let mut next = if ins.is_invalid() { rva + 1 } else { rva + ins.len() as u32 };
            while sync.peek().is_some_and(|&p| p <= rva) {
                sync.next();
            }
            let mut overrun = false;
            if let Some(&p) = sync.peek() {
                if next > p {
                    next = p;
                    overrun = true;
                }
            }
            if ins.is_invalid() || overrun {
                let _ = d.set_position((next - s.rva) as usize);
                d.set_ip(img.base + next as u64);
            } else {
                let kind = match ins.flow_control() {
                    FlowControl::Call => Some(RefKind::Call),
                    FlowControl::UnconditionalBranch => Some(RefKind::Jump),
                    _ => None,
                };
                if let Some(kind) = kind.filter(|_| ins.is_call_near() || ins.is_jmp_short_or_near()) {
                    if let Some(to) = img.va_to_rva(ins.near_branch_target()) {
                        out.push(Xref { to, from: rva, kind });
                    }
                } else if let Some(to) = data_ref(img, &ins) {
                    out.push(Xref { to, from: rva, kind: RefKind::Data });
                }
            }
            rva = next;
        }
    }
    out
}

fn find_strings(img: &Image, xrefs: &[Xref]) -> Vec<Text> {
    const MAX: usize = 400_000;
    let printable = |b: u8| (0x20..0x7f).contains(&b) || matches!(b, b'\n' | b'\r' | b'\t');
    let mut found: BTreeMap<u32, (String, bool)> = BTreeMap::new();
    for s in &img.sections {
        if s.exec || matches!(s.name.as_str(), ".reloc" | ".pdata" | ".rsrc") || s.name.starts_with(".debug") {
            continue;
        }
        let b = img.slice(s.rva, s.vsize as usize);
        let mut i = 0;
        while i < b.len() && found.len() < MAX {
            // UTF-16 run
            if i % 2 == 0 && printable(b[i]) && b.get(i + 1) == Some(&0) {
                let n = b[i..].chunks_exact(2).take_while(|c| printable(c[0]) && c[1] == 0).count();
                if n >= 4 {
                    let t: String = b[i..i + n * 2].iter().step_by(2).map(|&c| c as char).collect();
                    found.insert(s.rva + i as u32, (t, true));
                    i += n * 2;
                    continue;
                }
            }
            let n = b[i..].iter().take_while(|&&c| printable(c)).count();
            if n >= 5 {
                let a = s.rva + i as u32;
                let e = a + n as u32;
                // Rust and Go store text back to back without a terminator, so cut
                // unterminated runs wherever the code points into them.
                let mut cuts = vec![a];
                if b.get(i + n) != Some(&0) || n > 200 {
                    let lo = xrefs.partition_point(|x| x.to <= a);
                    cuts.extend(xrefs[lo..].iter().take_while(|x| x.to < e).map(|x| x.to));
                    cuts.dedup();
                }
                cuts.push(e);
                for w in cuts.windows(2) {
                    let t = &b[(w[0] - s.rva) as usize..(w[1] - s.rva) as usize];
                    if t.len() >= 4 {
                        found.insert(w[0], (String::from_utf8_lossy(t).into_owned(), false));
                    }
                }
            }
            i += n.max(1);
        }
    }
    // Text the code points at directly may be shorter ("%d", "OK").
    let mut last = u32::MAX;
    for x in xrefs.iter().filter(|x| x.kind == RefKind::Data) {
        if x.to == last || found.contains_key(&x.to) || found.len() >= MAX {
            continue;
        }
        last = x.to;
        let Some(s) = img.section_of(x.to) else { continue };
        let min = if s.exec { 5 } else if s.write { 3 } else { 2 };
        if let Some(t) = text_at(img.slice(x.to, 2048), min) {
            found.insert(x.to, t);
        }
    }
    found
        .into_iter()
        .map(|(rva, (text, wide))| Text { rva, text, wide, uses: refs_to(xrefs, rva).len() as u32 })
        .collect()
}
