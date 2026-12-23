//! Splits a function into blocks, follows jump tables, and tracks where the stack pointer is.

use super::expr::sext;
use super::known;
use super::Ctx;
use crate::analysis::data_ref;
use crate::pe::{self, Image};
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::{Arc, Mutex};

pub const MAX_INS: usize = 12_000;

#[derive(Clone, Debug)]
pub enum Exit {
    Fall(u32),
    Jmp(u32),
    /// Taken, not taken.
    Jcc(u32, u32),
    /// Which register holds the case number (at instruction `at`), and where each number goes
    /// (the first of them is number `first`).
    Switch { at: u32, reg: Register, first: i64, to: Vec<u32> },
    Ret,
    Tail(u32),
    TailInd,
    End,
}

pub struct Blk {
    pub start: u32,
    pub ins: Vec<Instruction>,
    pub exit: Exit,
    /// The whole block (and those behind it) is a well-known piece of code.
    pub idiom: Option<Idiom>,
}

/// `strcmp` written out in place: compares the texts at two registers.
/// With `b` empty it is `strlen`: `a` walks to just behind the end of the text, or
/// (`counter`) `out` counts up along the text at `a`.
#[derive(Clone, Debug)]
pub struct Idiom { pub counter: bool, pub a: Register, pub b: Register, pub out: Register, pub wide: bool, pub at: Vec<u32> }

pub struct Graph {
    pub blocks: Vec<Blk>,
    pub index: HashMap<u32, usize>,
}

/// What we know a register holds.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Val { No, Stk(i64), Imp(usize), C(u64) }

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct State {
    pub r: [Val; 16],
    /// How many values are on the old floating point stack.
    pub fp: i8,
}

pub const SP: usize = 4;
pub const BP: usize = 5;

pub fn gpr(r: Register) -> Option<usize> {
    r.is_gpr().then(|| r.full_register().number())
}

impl Exit {
    pub fn next(&self) -> Vec<u32> {
        match self {
            Exit::Fall(a) | Exit::Jmp(a) => vec![*a],
            Exit::Jcc(a, b) => vec![*a, *b],
            Exit::Switch { to, .. } => { let mut v = to.clone(); v.sort_unstable(); v.dedup(); v }
            _ => vec![],
        }
    }
}

impl Ctx<'_> {
    pub fn bytes(&self, rva: u32, len: usize) -> Vec<u8> {
        let mut b = self.a.img.slice(rva, len).to_vec();
        for p in self.patches.iter().filter(|p| p.enabled && p.rva < rva + len as u32 && rva < p.rva + p.new.len() as u32) {
            for (i, x) in p.new.iter().enumerate() {
                if let Some(s) = (p.rva as usize + i).checked_sub(rva as usize).and_then(|o| b.get_mut(o)) { *s = *x; }
            }
        }
        b
    }
    pub fn decode(&self, rva: u32) -> Option<Instruction> {
        if !self.a.img.is_code(rva) { return None; }
        let b = self.bytes(rva, 15);
        let mut d = Decoder::with_ip(if self.p == 8 { 64 } else { 32 }, &b, self.a.img.base + rva as u64, DecoderOptions::NONE);
        d.can_decode().then(|| d.decode()).filter(|i| !i.is_invalid())
    }
    pub fn rva(&self, i: &Instruction) -> u32 { (i.ip() - self.a.img.base) as u32 }
    pub fn target(&self, i: &Instruction) -> Option<u32> { self.a.img.va_to_rva(i.near_branch_target()) }

    /// The import a memory operand points at (`call [MessageBoxW]`).
    pub fn import_ref(&self, i: &Instruction) -> Option<usize> {
        if i.memory_index() != Register::None || !(i.is_ip_rel_memory_operand() || i.memory_base() == Register::None) { return None; }
        let r = self.a.img.va_to_rva(i.memory_displacement64())?;
        self.a.img.import_at.get(&r).copied()
    }

    fn never_returns(&self, i: &Instruction) -> bool {
        let name = if i.is_call_near() {
            let Some(t) = self.target(i) else { return false };
            self.a.names.get(&t).cloned().or_else(|| match self.info_kind(t) { Kind::Import(k) => Some(self.a.img.imports[k].name.clone()), _ => None })
        } else {
            self.import_ref(i).map(|k| self.a.img.imports[k].name.clone())
        };
        name.and_then(|n| known::sig(n.strip_prefix("jump_to_").unwrap_or(&n), self.p)).is_some_and(|s| s.noreturn)
    }

    pub fn graph(&self, start: u32) -> Result<Graph, String> {
        let own = self.a.func_index(start);
        let mut ins: BTreeMap<u32, (Instruction, Exit)> = BTreeMap::new();
        let mut leaders = BTreeSet::from([start]);
        let mut tails: BTreeMap<u32, u32> = BTreeMap::new();
        let mut todo = vec![start];
        // A jump to the start of some other function hands the work over to it.
        // (32-bit programs have no list of functions, so some starts are guesses nobody calls.)
        let real = |f: &crate::analysis::Func| self.p == 8 || f.callers > 0 || f.named || self.a.refs(f.start).iter().any(|x| x.kind == crate::analysis::RefKind::Data);
        let other = |t: u32| t != start && self.a.funcs.binary_search_by_key(&t, |f| f.start).is_ok_and(|i| real(&self.a.funcs[i])) && self.a.func_index(t) != own;
        while let Some(mut at) = todo.pop() {
            loop {
                if ins.contains_key(&at) { break; }
                if ins.len() > MAX_INS { return Err("This function is too big to turn into C code.".into()); }
                let Some(i) = self.decode(at) else {
                    ins.insert(at, (Instruction::default(), Exit::End));
                    break;
                };
                let next = at + i.len() as u32;
                let mut go = |t: u32, leaders: &mut BTreeSet<u32>| {
                    if other(t) { tails.insert(t, t); } else if leaders.insert(t) { todo.push(t); }
                };
                let exit = match i.flow_control() {
                    FlowControl::ConditionalBranch => {
                        let t = self.target(&i).unwrap_or(next);
                        go(t, &mut leaders);
                        go(next, &mut leaders);
                        Exit::Jcc(t, next)
                    }
                    FlowControl::UnconditionalBranch if i.is_jmp_short_or_near() => {
                        match self.target(&i) {
                            Some(t) if other(t) => Exit::Tail(t),
                            Some(t) if self.a.img.is_code(t) => { go(t, &mut leaders); Exit::Jmp(t) }
                            _ => Exit::End,
                        }
                    }
                    FlowControl::IndirectBranch => {
                        ins.insert(at, (i, Exit::TailInd));
                        let found = self.table(&ins, at, start, own);
                        ins.remove(&at);
                        match found {
                            Some((a, reg, first, to)) => { for t in &to { go(*t, &mut leaders); } Exit::Switch { at: a, reg, first, to } }
                            None => Exit::TailInd,
                        }
                    }
                    FlowControl::Return => Exit::Ret,
                    FlowControl::Interrupt if matches!(i.mnemonic(), Mnemonic::Int3) || i.mnemonic() == Mnemonic::Int && i.immediate8() == 0x29 => Exit::End,
                    FlowControl::Exception => Exit::End,
                    FlowControl::Call | FlowControl::IndirectCall if self.never_returns(&i) || self.a.img.mem.get(next as usize) == Some(&0xcc) => Exit::End,
                    _ => Exit::Fall(next),
                };
                let stop = !matches!(exit, Exit::Fall(_));
                ins.insert(at, (i, exit));
                if stop { break; }
                if other(next) { break; }
                at = next;
            }
        }
        // The entry block must not be the target of a jump.
        let mut g = Graph { blocks: vec![], index: HashMap::new() };
        g.blocks.push(Blk { start, ins: vec![], exit: Exit::Fall(start), idiom: None });
        for &l in &leaders {
            let mut b = Blk { start: l, ins: vec![], exit: Exit::End, idiom: None };
            let mut at = l;
            while let Some((i, e)) = ins.get(&at) {
                if at != l && leaders.contains(&at) { b.exit = Exit::Fall(at); break; }
                b.exit = e.clone();
                if i.len() > 0 { b.ins.push(*i); }
                match e { Exit::Fall(n) if ins.contains_key(n) => at = *n, Exit::Fall(_) => { b.exit = Exit::End; break } _ => break }
            }
            g.index.insert(l, g.blocks.len());
            g.blocks.push(b);
        }
        for &t in tails.keys() {
            if g.index.contains_key(&t) { continue; }
            g.index.insert(t, g.blocks.len());
            g.blocks.push(Blk { start: t, ins: vec![], exit: Exit::Tail(t), idiom: None });
        }
        for i in 0..g.blocks.len() {
            if let Some((x, out)) = self.written_out_strcmp(&g, i).or_else(|| self.written_out_strlen(&g.blocks[i])) {
                // When only the "different" side is worked out here, its first two steps are done.
                if let Exit::Jcc(ne, _) = out { if x.b != Register::None { let n = g.index[&ne]; let b = &mut g.blocks[n].ins; b.remove(0); let k = b.iter().position(|i| i.mnemonic() == Mnemonic::Or).unwrap(); b.remove(k); } }
                let b = &mut g.blocks[i];
                b.ins.clear();
                b.idiom = Some(x);
                b.exit = out;
            }
        }
        Ok(g)
    }

    /// Compilers often paste the loop of `strcmp` right into the program.
    fn written_out_strcmp(&self, g: &Graph, i: usize) -> Option<(Idiom, Exit)> {
        use Mnemonic::*;
        let get = |r: u32| g.index.get(&r).map(|&i| &g.blocks[i]);
        // Skip over blocks that hold only the filler or a jump.
        let b0 = &g.blocks[i];
        let mem = |x: &Instruction, op: u32| (x.op_kind(op) == OpKind::Memory && x.memory_index() == Register::None).then(|| (x.memory_base(), self.disp(x)));
        let ops = |b: &Blk| b.ins.iter().map(|i| i.mnemonic()).collect::<Vec<_>>();
        let first = |b: &Blk, off: i64| -> Option<(Register, Register, Register, i64)> {
            let n = b.ins.len();
            if n != 3 || ops(b)[1..] != [Cmp, Jne] || !matches!(ops(b)[0], Mov | Movzx) { return None; }
            let c = b.ins[1].op0_register();
            let (ra, oa) = mem(&b.ins[0], 1)?;
            let (rb, ob) = mem(&b.ins[1], 1)?;
            let w = c.size() as i64;
            (b.ins[0].op0_register().full_register() == c.full_register() && oa == off * w && ob == off * w && w <= 2).then_some((ra, rb, c, w))
        };
        let (a, b, c, w) = first(b0, 0)?;
        let Exit::Jcc(ne, n1) = b0.exit else { return None };
        let b1 = get(n1)?;
        let Exit::Jcc(eq, n2) = b1.exit else { return None };
        if ops(b1) != [Test, Je] || b1.ins[0].op0_register().full_register() != c.full_register() { return None; }
        let b2 = get(n2)?;
        if first(b2, 1)? != (a, b, c, w) { return None; }
        let Exit::Jcc(ne2, n3) = b2.exit else { return None };
        let b3 = get(n3)?;
        let mut o3 = ops(b3);
        o3.sort_by_key(|m| *m as u32);
        let mut want = vec![Add, Add, Test, Jne];
        want.sort_by_key(|m| *m as u32);
        let Exit::Jcc(back, eq2) = b3.exit else { return None };
        if o3 != want || back != b0.start || eq2 != eq || ne2 != ne { return None; }
        let (bn, be) = (get(ne)?, get(eq)?);
        let r = bn.ins.first()?.op0_register();
        // `sbb r, r; or r, 1`, perhaps with something unrelated in between.
        let k = bn.ins.iter().take(4).position(|i| i.mnemonic() == Or && i.op0_register() == r && i.op1_kind() != OpKind::Register && i.immediate(1) == 1)?;
        let apart = bn.ins[1..k].iter().all(|i| matches!(i.mnemonic(), Mov | Xor | Pop) && i.op0_kind() == OpKind::Register && gpr(i.op0_register()) != gpr(r) && (i.op_count() < 2 || i.op1_kind() != OpKind::Register || gpr(i.op1_register()) != gpr(r)));
        if k == 0 || !apart || bn.ins[0].mnemonic() != Sbb || bn.ins[0].op1_kind() != OpKind::Register || bn.ins[0].op1_register() != r || g.blocks.iter().filter(|b| b.exit.next().contains(&ne)).count() != 2 { return None; }
        let split = || { let at = [b0, b1, b2, b3].iter().flat_map(|b| b.ins.iter()).chain([&bn.ins[0], &bn.ins[k]]).map(|i| self.rva(i)).collect(); Some((Idiom { counter: false, a, b, out: r, wide: w == 2, at }, Exit::Jcc(ne, eq))) };
        if k != 1 || be.ins.first()?.mnemonic() != Xor || be.ins[0].op0_register() != r { return split(); }
        if g.blocks.iter().filter(|b| b.exit.next().contains(&eq)).count() != 2 { return split(); }
        let out = |b: &Blk, n: usize| -> Option<u32> { match b.exit { Exit::Jmp(t) if b.ins.len() == n + 1 => Some(t), Exit::Fall(t) if b.ins.len() == n => Some(t), _ => None } };
        let (Some(to), Some(other)) = (out(bn, 2), out(be, 1)) else { return split() };
        if other != to { return split(); }
        let at = [b0, b1, b2, b3, bn, be].iter().flat_map(|b| b.ins.iter().map(|i| self.rva(i))).collect();
        Some((Idiom { counter: false, a, b, out: r, wide: w == 2, at }, Exit::Jmp(to)))
    }

    /// The loop that looks for the end of a text.
    fn written_out_strlen(&self, b: &Blk) -> Option<(Idiom, Exit)> {
        use Mnemonic::*;
        let Exit::Jcc(back, on) = b.exit else { return None };
        if back != b.start || b.ins.last()?.mnemonic() != Jne { return None; }
        let one = |i: &Instruction, by: u64| i.op0_kind() == OpKind::Register && i.op0_register().size() == self.p as usize && match i.mnemonic() {
            Inc => by == 1,
            Add => i.op1_kind() != OpKind::Register && i.op1_kind() != OpKind::Memory && i.immediate(1) == by,
            Lea => i.memory_base() == i.op0_register() && i.memory_index() == Register::None && i.memory_displacement64() == by,
            _ => false,
        };
        let at = || b.ins.iter().map(|i| self.rva(i)).collect();
        match &b.ins[..] {
            // mov al, [ecx]; inc ecx; test al, al; jne
            [m, s, t, _] if m.mnemonic() == Mov && t.mnemonic() == Test && m.op1_kind() == OpKind::Memory => {
                let (c, p) = (m.op0_register(), m.memory_base());
                let w = c.size() as u64;
                if w > 2 || m.memory_index() != Register::None || self.disp(m) != 0 || matches!(m.memory_segment(), Register::FS | Register::GS) || t.op0_register() != c || t.op1_kind() != OpKind::Register || t.op1_register() != c || !one(s, w) || s.op0_register() != p || gpr(p) == Some(SP) || gpr(c) == gpr(p) { return None; }
                Some((Idiom { counter: false, a: p, b: Register::None, out: c, wide: w == 2, at: at() }, Exit::Jmp(on)))
            }
            // inc rax; cmp byte ptr [rcx+rax], 0; jne
            [s, c, _] if c.mnemonic() == Cmp && c.op0_kind() == OpKind::Memory && one(s, 1) => {
                let w = c.memory_size().size() as u32;
                let n = s.op0_register();
                let (p, x) = if c.memory_index() == n { (c.memory_base(), n) } else if c.memory_base() == n && w == 1 { (c.memory_index(), n) } else { return None };
                let zero = if c.op1_kind() == OpKind::Register { return None } else { c.immediate(1) == 0 };
                let scale = if c.memory_index() == n { c.memory_index_scale() } else { 1 };
                if w > 2 || scale != w || !zero || self.disp(c) != 0 || p == Register::None || p == x || !p.is_gpr() || gpr(p) == Some(SP) || p.size() != self.p as usize { return None; }
                Some((Idiom { counter: true, a: p, b: Register::None, out: x, wide: w == 2, at: at() }, Exit::Jmp(on)))
            }
            _ => None,
        }
    }

    // ── Jump tables ──

    /// Works out a `switch` jump by replaying the instructions right before it.
    fn table(&self, ins: &BTreeMap<u32, (Instruction, Exit)>, at: u32, start: u32, own: Option<usize>) -> Option<(u32, Register, i64, Vec<u32>)> {
        let mut run: Vec<Instruction> = vec![];
        let mut from = at;
        for (&r, (i, _)) in ins.range(..=at).rev().take(40) {
            if r != at && r + i.len() as u32 != from { break; }
            run.push(*i);
            from = r;
        }
        run.reverse();
        let mut m = Sym { ctx: self, regs: Default::default(), cmp: None, limit: vec![], all: ins };
        let last = run.pop()?;
        for i in &run { m.step(i); }
        let want = if last.op0_kind() == OpKind::Register { m.reg(last.op0_register()) } else { m.load(&last, self.p) };
        // Either a table of addresses, or a table of distances added to a base.
        let img = &self.a.img;
        let (base, ld) = match want {
            S::Add(a, b) => match (*a, *b) {
                (S::C(c), l @ S::Ld { .. }) | (l @ S::Ld { .. }, S::C(c)) => (c, l),
                _ => return None,
            },
            l @ S::Ld { .. } => (0, l),
            _ => return None,
        };
        let S::Ld { addr, w, signed, at: mut use_at, reg: mut use_reg, add: mut reg_add } = ld else { return None };
        let (tbl, idx, scale) = split(&addr)?;
        if scale != w as u64 || !(w == 4 || w == 8) { return None; }
        let mut idx = idx;
        // Some switches go through a table of bytes first.
        let mut inner = None;
        if let S::Ld { addr, w: bw, at: a2, reg: r2, add: d2, .. } = &idx {
            if let Some((t2, i2, sc2)) = split(addr) {
                if sc2 == *bw as u64 && *bw <= 2 {
                    inner = Some((t2, *bw));
                    use_at = *a2;
                    use_reg = *r2;
                    reg_add = *d2;
                    idx = i2;
                }
            }
        }
        // The check before the jump gives the number of entries. It may be about x - 97 where the
        // table's address already includes the -97.
        let (limit, skip) = m.limit.iter().rev().find_map(|(s, n)| {
            if like(s, &idx) { return Some((*n, 0)); }
            if let S::Add(x, c) = strip(s) { if let S::C(c) = **c { if like(x, &idx) { return Some((*n, sext(c, self.p))); } } }
            None
        }).unwrap_or((u64::MAX, 0));
        let wrap = |v: u64| if self.p == 4 { v & 0xffff_ffff } else { v };
        let read = |va: u64, w: u8| -> Option<u64> {
            let o = img.va_to_rva(va)? as usize;
            match w { 1 => img.mem.get(o).map(|b| *b as u64), 2 => pe::r16(&img.mem, o).map(u64::from), 4 => pe::r32(&img.mem, o).map(u64::from), _ => pe::r64(&img.mem, o) }
        };
        let mut out = vec![];
        for n in 0..limit.min(1024) {
            let i = (n as i64).wrapping_sub(skip) as u64;
            let k = match inner { Some((t2, bw)) => match read(wrap(t2.wrapping_add(i.wrapping_mul(bw as u64))), bw) { Some(v) => v, None => break }, None => i };
            let Some(v) = read(wrap(tbl.wrapping_add(k.wrapping_mul(w as u64))), w) else { break };
            let v = if w == 4 && self.p == 8 { if signed { v as u32 as i32 as i64 as u64 } else { v } } else { v };
            let to = base.wrapping_add(v);
            let to = if self.p == 4 { to & 0xffff_ffff } else { to };
            let ok = img.va_to_rva(to).filter(|&t| img.is_code(t) && (self.a.func_index(t) == own || (t > start && self.a.func_at(t).is_none())));
            match ok { Some(t) => out.push(t), None => break }
        }
        if out.len() < 2 || (limit < 1024 && out.len() < limit as usize) { return None; }
        let own_add = match strip(&idx) { S::Add(_, c) => if let S::C(c) = **c { sext(c, self.p) } else { 0 }, _ => 0 };
        Some((use_at, use_reg, reg_add.wrapping_sub(own_add).wrapping_sub(skip), out))
    }

    // ── Stack and register facts ──

    /// How far a call moves the stack pointer up, for every call in a 32-bit function.
    pub fn purges(&self, g: &Graph, f: &mut dyn FnMut(&Instruction, usize) -> Option<usize>) -> HashMap<u32, (i64, bool)> {
        let mut out = HashMap::new();
        if self.p == 8 { return out; }
        for (bi, b) in g.blocks.iter().enumerate() {
            let mut pushed = 0i64;
            for (n, i) in b.ins.iter().enumerate() {
                match i.mnemonic() {
                    Mnemonic::Push => pushed += 4,
                    Mnemonic::Call => {
                        let known = if i.is_call_near() { self.target(i).map(|t| self.purge(t) as i64) } else {
                            self.import_ref(i).or_else(|| f(i, bi)).and_then(|k| self.import_purge(k)).map(|p| p as i64)
                        };
                        // An unknown function either cleans up after itself or the caller does so right away.
                        let p = known.unwrap_or_else(|| match b.ins.get(n + 1) {
                            Some(x) if x.mnemonic() == Mnemonic::Add && x.op0_register() == Register::ESP => 0,
                            Some(x) if x.mnemonic() == Mnemonic::Pop && x.op0_register() == Register::ECX => 0,
                            _ => pushed,
                        });
                        // The result of a floating point function is picked up from the old FPU stack.
                        let named = if i.is_call_near() { self.target(i).and_then(|t| self.call_float(t, 3)) } else { self.import_ref(i).and_then(|k| self.name_float(&self.a.img.imports[k].name)) };
                        let float = named.is_some() || takes_from_call(&b.ins[n + 1..]);
                        out.insert(self.rva(i), (p, float));
                        pushed = 0;
                    }
                    _ => {}
                }
            }
        }
        out
    }

    pub fn step(&self, i: &Instruction, s: &mut State, purge: &HashMap<u32, (i64, bool)>, info: &mut InstructionInfoFactory) {
        let p = self.p as i64;
        let sp = s.r[SP];
        let add = |v: Val, d: i64| match v { Val::Stk(o) => Val::Stk(o.wrapping_add(d)), Val::C(c) => Val::C(c.wrapping_add(d as u64)), _ => Val::No };
        let full = |r: Register| gpr(r).filter(|_| r.size() == self.p as usize);
        let fpu = i.fpu_stack_increment_info();
        if fpu.writes_top() { s.fp = s.fp.saturating_sub(fpu.increment() as i8).clamp(0, 8); }
        let r0 = if i.op_count() > 0 && i.op0_kind() == OpKind::Register { full(i.op0_register()) } else { None };
        match i.mnemonic() {
            Mnemonic::Push | Mnemonic::Pushfd | Mnemonic::Pushfq => s.r[SP] = add(sp, -p),
            Mnemonic::Pop | Mnemonic::Popfd | Mnemonic::Popfq => {
                s.r[SP] = add(sp, p);
                if let Some(r) = r0 { s.r[r] = Val::No; }
            }
            Mnemonic::Leave => { s.r[SP] = add(s.r[BP], p); s.r[BP] = Val::No; }
            Mnemonic::Mov if r0.is_some() => {
                s.r[r0.unwrap()] = match i.op1_kind() {
                    OpKind::Register => full(i.op1_register()).map(|r| s.r[r]).unwrap_or(Val::No),
                    OpKind::Memory => self.import_ref(i).map(Val::Imp).unwrap_or(Val::No),
                    _ => Val::C(i.immediate(1)),
                }
            }
            Mnemonic::Mov if i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Immediate32 => { if let Some(r) = gpr(i.op0_register()) { s.r[r] = Val::C(i.immediate32() as u64); } }
            Mnemonic::Lea if r0.is_some() => {
                let base = gpr(i.memory_base()).map(|r| s.r[r]);
                s.r[r0.unwrap()] = match base {
                    Some(Val::Stk(o)) if i.memory_index() == Register::None => Val::Stk(o.wrapping_add(self.disp(i))),
                    _ => Val::No,
                };
            }
            Mnemonic::Add | Mnemonic::Sub if r0.is_some() && matches!(s.r[r0.unwrap()], Val::Stk(_)) => {
                let r = r0.unwrap();
                let d = match i.op1_kind() {
                    OpKind::Register => match gpr(i.op1_register()).map(|x| s.r[x]) { Some(Val::C(c)) => Some(c as i64), _ => None },
                    OpKind::Memory => None,
                    _ => Some(if self.p == 4 { i.immediate(1) as u32 as i32 as i64 } else { i.immediate(1) as i64 }),
                };
                s.r[r] = match d {
                    Some(d) => add(s.r[r], if i.mnemonic() == Mnemonic::Sub { -d } else { d }),
                    // A size only known while running: everything below is a separate area.
                    None if r == SP => add(s.r[r], -0x100_0000),
                    None => Val::No,
                };
            }
            Mnemonic::Inc | Mnemonic::Dec if r0.is_some() => { let r = r0.unwrap(); s.r[r] = add(s.r[r], if i.mnemonic() == Mnemonic::Inc { 1 } else { -1 }); }
            Mnemonic::And if r0 == Some(SP) => s.r[SP] = match sp { Val::Stk(o) => Val::Stk((o & !63) - 0x10_0000), v => v },
            Mnemonic::Call => {
                if self.p == 4 {
                    let (mut d, float) = purge.get(&self.rva(i)).copied().unwrap_or((0, false));
                    if float { s.fp = (s.fp + 1).min(8); }
                    // The helper that makes room for big frames moves the stack itself.
                    if i.is_call_near() && self.target(i).is_some_and(|t| self.info_kind(t) == Kind::ChkStk) {
                        d = match s.r[0] { Val::C(c) => -(c as i64), _ => -0x100_0000 };
                    }
                    s.r[SP] = add(sp, d);
                }
                let keep_ax = self.p == 8 && i.is_call_near() && self.target(i).is_some_and(|t| self.info_kind(t) == Kind::ChkStk);
                for r in self.volatile() { if !(keep_ax && *r == 0) { s.r[*r] = Val::No; } }
            }
            _ => {
                for u in info.info(i).used_registers() {
                    if matches!(u.access(), OpAccess::Write | OpAccess::ReadWrite | OpAccess::CondWrite | OpAccess::ReadCondWrite) {
                        if let Some(r) = gpr(u.register()) { if r != SP { s.r[r] = Val::No; } }
                    }
                }
            }
        }
    }

    pub fn volatile(&self) -> &'static [usize] { if self.p == 8 { &[0, 1, 2, 8, 9, 10, 11] } else { &[0, 1, 2] } }

    pub fn disp(&self, i: &Instruction) -> i64 {
        if self.p == 4 { i.memory_displacement64() as u32 as i32 as i64 } else { i.memory_displacement64() as i64 }
    }

    /// Register facts at the start of every block.
    pub fn states(&self, g: &Graph) -> (Vec<Option<State>>, HashMap<u32, (i64, bool)>) {
        let mut info = InstructionInfoFactory::new();
        let purge = self.purges(g, &mut |i, bi| {
            // `mov esi, [Sleep]` ... `call esi`
            if i.op0_kind() != OpKind::Register { return None; }
            let r = i.op0_register();
            let mut hits = g.blocks.iter().take(bi + 1).flat_map(|b| b.ins.iter()).filter(|x| x.ip() < i.ip() && x.mnemonic() == Mnemonic::Mov && x.op0_kind() == OpKind::Register && x.op0_register() == r);
            hits.next_back().filter(|x| x.op1_kind() == OpKind::Memory).and_then(|x| self.import_ref(x)).map(|k| k)
        });
        let mut st: Vec<Option<State>> = vec![None; g.blocks.len()];
        let mut first = State { r: [Val::No; 16], fp: 0 };
        first.r[SP] = Val::Stk(0);
        st[0] = Some(first);
        let mut queue = VecDeque::from([0usize]);
        let mut rounds = 0;
        while let Some(b) = queue.pop_front() {
            rounds += 1;
            if rounds > g.blocks.len() * 20 { break; }
            let mut s = st[b].unwrap();
            if let Some(x) = &g.blocks[b].idiom { for r in [x.a, x.b, x.out] { if let Some(r) = gpr(r) { s.r[r] = Val::No; } } }
            for i in &g.blocks[b].ins { self.step(i, &mut s, &purge, &mut info); }
            for n in g.blocks[b].exit.next() {
                let Some(&n) = g.index.get(&n) else { continue };
                let new = match st[n] {
                    None => s,
                    Some(old) => {
                        let mut m = old;
                        for r in 0..16 { if m.r[r] != s.r[r] && r != SP { m.r[r] = Val::No; } }
                        m
                    }
                };
                if st[n] != Some(new) { st[n] = Some(new); if !queue.contains(&n) { queue.push_back(n); } }
            }
        }
        (st, purge)
    }

    // ── What a called function takes ──

    pub fn info_kind(&self, rva: u32) -> Kind {
        if let Some(k) = self.cache.kinds.lock().unwrap().get(&rva) { return k.clone(); }
        let k = self.find_kind(rva);
        self.cache.kinds.lock().unwrap().insert(rva, k.clone());
        k
    }

    fn find_kind(&self, rva: u32) -> Kind {
        let name = self.a.names.get(&rva).map(|s| s.as_str()).unwrap_or("");
        if name.contains("chkstk") || name.contains("alloca_probe") { return Kind::ChkStk; }
        if name.contains("security_check_cookie") { return Kind::Cookie; }
        if self.p == 4 {
            use super::expr::Op::*;
            let b = self.bytes(rva, 64);
            let starts = |h: &[u8]| b.starts_with(h);
            // Compilers always add these from the same source, so the bytes are always the same.
            if starts(&[0x8b, 0x44, 0x24, 0x08, 0x8b, 0x4c, 0x24, 0x10, 0x0b, 0xc8, 0x8b, 0x4c, 0x24, 0x0c, 0x75, 0x09]) { return Kind::Wide(Mul); }
            if starts(&[0x80, 0xf9, 0x40]) { if let Some(k) = b.windows(3).take(16).position(|w| w[0] == 0x0f && matches!(w[1], 0xa5 | 0xad)) { return Kind::Wide(if b[k + 1] == 0xa5 { Shl } else if b[k + 4] == 0xfa { Sar } else { Shr }); } }
            // These start with a check of what the processor can do.
            if b.starts_with(&[0xf6, 0x05]) && b[6..8] == [0x20, 0x75] {
                if b[9..13] == [0xc5, 0xf9, 0x6e, 0xc1] { return Kind::Conv(true, b.get(19..25).is_none_or(|x| x[5] != 0x7a)); }
                if b[9..13] == [0xc5, 0xfa, 0x7e, 0xc0] { return Kind::Conv(false, b[13..19] == [0x62, 0xf1, 0xfd, 0x08, 0x7a, 0xc0]); }
            }
            match name.trim_start_matches('_') { "dtol3" => return Kind::Conv(false, true), "dtoul3" => return Kind::Conv(false, false), "ltod3" => return Kind::Conv(true, true), "ultod3" => return Kind::Conv(true, false), _ => {} }
            let named = |n: &str| name.trim_start_matches('_') == n;
            if named("alldiv") || starts(&[0x57, 0x56, 0x53, 0x33, 0xff, 0x8b, 0x44, 0x24, 0x14, 0x0b, 0xc0, 0x7d]) { return Kind::Wide(DivS); }
            if named("allrem") || starts(&[0x53, 0x57, 0x33, 0xff, 0x8b, 0x44, 0x24, 0x10, 0x0b, 0xc0, 0x7d]) { return Kind::Wide(ModS); }
            if named("aulldiv") || starts(&[0x53, 0x56, 0x8b, 0x44, 0x24, 0x18, 0x0b, 0xc0, 0x75, 0x18]) { return Kind::Wide(DivU); }
            if named("aullrem") || starts(&[0x53, 0x8b, 0x44, 0x24, 0x14, 0x0b, 0xc0, 0x75, 0x18]) { return Kind::Wide(ModU); }
        }
        let mut at = rva;
        for n in 0..14 {
            let Some(i) = self.decode(at) else { break };
            match i.flow_control() {
                FlowControl::IndirectBranch if n == 0 => {
                    if let Some(k) = self.import_ref(&i) { return Kind::Import(k); }
                    if i.op0_kind() == OpKind::Register && i.op0_register() == Register::RAX { return Kind::JmpRax; }
                    break;
                }
                FlowControl::UnconditionalBranch if n == 0 => match self.target(&i) { Some(t) if t != rva => return match self.info_kind(t) { Kind::Plain => Kind::Alias(t), k => k }, _ => break },
                FlowControl::Return if n == 0 => return Kind::Nothing,
                FlowControl::Return | FlowControl::Call => break,
                _ => {}
            }
            let r = (i.op_count() > 0 && i.op0_kind() == OpKind::Register).then(|| i.op0_register());
            if n == 0 && i.mnemonic() == Mnemonic::Cmp && matches!(r, Some(Register::RCX | Register::ECX)) && i.op1_kind() == OpKind::Memory && (i.is_ip_rel_memory_operand() || i.memory_base() == Register::None) && i.memory_segment() == Register::DS {
                // `cmp rcx, [cookie]; jne fail; ret` or the version that rotates first
                let next = self.decode(at + i.len() as u32);
                if next.is_some_and(|x| x.mnemonic() == Mnemonic::Jne) { return Kind::Cookie; }
            }
            if i.mnemonic() == Mnemonic::Xchg && i.op_count() == 2 && i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Register && (i.op0_register() == Register::ESP || i.op1_register() == Register::ESP) { return Kind::ChkStk; }
            // 64-bit: reads the stack limit from the thread block
            if i.memory_segment() == Register::GS && i.memory_displacement64() == 0x10 { return Kind::ChkStk; }
            at += i.len() as u32;
        }
        Kind::Plain
    }

    /// Bytes a 32-bit function removes from the stack when it returns.
    pub fn purge(&self, rva: u32) -> u32 {
        if let Some(p) = self.cache.purge.lock().unwrap().get(&rva) { return *p; }
        self.cache.purge.lock().unwrap().insert(rva, 0);
        let p = match self.info_kind(rva) {
            Kind::Import(k) => self.import_purge(k).unwrap_or(0),
            _ => scan_ret(&mut |r| self.decode(r), &self.a.img, rva).map(|r| match r { Found::Ret(n) => n, Found::Jump(t) => self.purge(t), Found::Import(k) => self.import_purge(k).unwrap_or(0) }).unwrap_or(0),
        };
        self.cache.purge.lock().unwrap().insert(rva, p);
        p
    }

    /// The same for a Windows function, read from the 32-bit DLL on this computer.
    pub fn import_purge(&self, k: usize) -> Option<u32> {
        let imp = &self.a.img.imports[k];
        system_purge(&imp.dll, &imp.name)
    }

    pub fn info(&self, rva: u32, depth: u32) -> Arc<Info> {
        if let Some(i) = self.cache.info.lock().unwrap().get(&rva) { return i.clone(); }
        if depth > 6 { return Arc::new(Info::default()); }
        // Functions that call themselves see an empty answer meanwhile.
        self.cache.info.lock().unwrap().insert(rva, Arc::new(Info::default()));
        let i = Arc::new(self.find_info(rva, depth).unwrap_or_default());
        self.cache.info.lock().unwrap().insert(rva, i.clone());
        i
    }

    fn find_info(&self, rva: u32, depth: u32) -> Option<Info> {
        if let Kind::Alias(t) = self.info_kind(rva) { return Some((*self.info(t, depth)).clone()); }
        let g = self.graph(rva).ok()?;
        let (st, purge) = self.states(&g);
        let live = self.live_in(&g, depth);
        let mut out = Info { purge: if self.p == 4 { self.purge(rva) } else { 0 }, ..Default::default() };
        let l = &live[0];
        let mut fac = InstructionInfoFactory::new();
        // Stack arguments: reads above the return address.
        let first = if self.p == 8 { 0x28i64 } else { 4 };
        let mut stack: BTreeMap<i64, (u8, bool)> = BTreeMap::new();
        let mut homes = 0;
        let mut direct: BTreeSet<i64> = BTreeSet::new();
        let mut home_taken = None;
        let mut leas: Vec<i64> = vec![];
        for (bi, b) in g.blocks.iter().enumerate() {
            let Some(mut s) = st[bi] else { continue };
            for i in &b.ins {
                if (0..i.op_count()).any(|o| i.op_kind(o) == OpKind::Memory) {
                    let off = match gpr(i.memory_base()).map(|r| s.r[r]) { Some(Val::Stk(o)) => Some(o + self.disp(i)), _ => None };
                    if let Some(off) = off {
                        if i.mnemonic() != Mnemonic::Lea { direct.insert(off); }
                        if off >= first && off < first + 40 * self.p as i64 {
                            let w = if i.mnemonic() == Mnemonic::Lea { self.p } else { (i.memory_size().size() as u8).clamp(1, 16) };
                            let fl = i.memory_size().element_type().is_float_like();
                            let slot = first + (off - first) / self.p as i64 * self.p as i64;
                            let e = stack.entry(slot).or_insert((w, fl));
                            if w > e.0 { *e = (w, fl); }
                        }
                        if self.p == 8 && bi <= 1 && (8..0x28).contains(&off) {
                            if i.mnemonic() == Mnemonic::Mov && i.op0_kind() == OpKind::Memory && i.op1_register().size() == 8 && gpr(i.op1_register()) == [Some(1), Some(2), Some(8), Some(9)][(off as usize - 8) / 8] { homes += 1; }
                        }
                        if i.mnemonic() == Mnemonic::Lea && (0x10..0x30).contains(&off) { home_taken = Some(off); }
                        if i.mnemonic() == Mnemonic::Lea { leas.push(off); }
                    }
                }
                self.step(i, &mut s, &purge, &mut fac);
            }
            if matches!(b.exit, Exit::Ret) { if s.fp == 1 { out.ret_float = Some(8); } }
        }
        if self.p == 8 {
            let order = [1usize, 2, 8, 9];
            let mut n = 0;
            let mut ps = vec![];
            for k in 0..4 {
                let (gw, xw) = (l[order[k]], l[16 + k]);
                if gw > 0 || xw > 0 { n = k + 1; }
                ps.push(if gw == 0 && xw > 0 { (xw, true) } else { (if gw == 0 { 8 } else { gw }, false) });
            }
            if let Some((&last, _)) = stack.iter().next_back() {
                n = 4 + ((last - first) / 8) as usize + 1;
                for k in 4..n { ps.push(stack.get(&(first + (k as i64 - 4) * 8)).copied().unwrap_or((8, false))); }
            }
            ps.truncate(n);
            out.params = ps;
            out.variadic = homes >= 3 && home_taken.is_some();
            if let (true, Some(o)) = (out.variadic, home_taken) { out.extra = Some(o); out.params.truncate((o as usize - 8) / 8); }
            out.ret_float = self.float_result(&g, depth);
        } else {
            out.ecx = l[1] > 0;
            out.edx = l[2] > 0;
            let mut end = stack.keys().next_back().map(|o| o + stack[o].0.max(4) as i64).unwrap_or(4);
            if out.purge > 0 { end = 4 + out.purge as i64; }
            // Only the address of the last argument is used: the start of a list of any length.
            else if let Some(&o) = leas.iter().filter(|o| **o >= 8 && **o % 4 == 0).min() {
                if stack.keys().next_back() == Some(&o) && !direct.contains(&o) { out.variadic = true; out.extra = Some(o); end = o; }
            }
            let mut o = 4;
            while o < end {
                let (w, f) = stack.get(&o).copied().unwrap_or((4, false));
                out.params.push((w, f));
                o += w.max(4) as i64;
            }
        }
        Some(out)
    }

    /// Does a 64-bit function answer through the floating point register?
    fn float_result(&self, g: &Graph, depth: u32) -> Option<u8> {
        let mut fac = InstructionInfoFactory::new();
        let mut ans = None;
        for (bi, b) in g.blocks.iter().enumerate() {
            if !matches!(b.exit, Exit::Ret | Exit::Tail(_)) { continue; }
            if let Exit::Tail(t) = b.exit { let r = self.call_float(t, depth); if r.is_some() { ans = r; } continue; }
            // Walk back to the last instruction that sets either register.
            let mut at = bi;
            let mut found = None;
            for _ in 0..6 {
                for i in g.blocks[at].ins.iter().rev() {
                    if i.mnemonic() == Mnemonic::Call {
                        if i.is_call_near() && self.target(i).is_some_and(|t| self.info_kind(t) == Kind::Cookie) { continue; }
                        found = Some(match i.is_call_near() { true => self.target(i).and_then(|t| self.call_float(t, depth)), false => self.import_ref(i).and_then(|k| self.name_float(&self.a.img.imports[k].name)) });
                        break;
                    }
                    for u in fac.info(i).used_registers() {
                        if matches!(u.access(), OpAccess::Write | OpAccess::ReadWrite | OpAccess::CondWrite | OpAccess::ReadCondWrite) {
                            if gpr(u.register()) == Some(0) { found = Some(None); }
                            if u.register() == Register::XMM0 { found = Some(Some(match scalar_size(i) { 16 => self.usual_float(g), w => w })); }
                        }
                    }
                    if found.is_some() { break; }
                }
                if found.is_some() { break; }
                let start = g.blocks[at].start;
                match g.blocks.iter().position(|x| x.exit.next().contains(&start)) { Some(p) if p != at => at = p, _ => break }
            }
            match found { Some(Some(w)) => ans = Some(w), Some(None) => return None, None => {} }
        }
        ans
    }
    /// float or double? Whichever the function works with most.
    fn usual_float(&self, g: &Graph) -> u8 {
        let (mut f, mut d) = (0, 0);
        for i in g.blocks.iter().flat_map(|b| &b.ins) { match scalar_size(i) { 4 => f += 1, 8 => d += 1, _ => {} } }
        if f > d { 4 } else { 8 }
    }
    pub fn name_float(&self, n: &str) -> Option<u8> {
        match known::sig(n, self.p)?.ret { known::Ty::Flt(w) => Some(w), _ => None }
    }
    fn call_float(&self, t: u32, depth: u32) -> Option<u8> {
        if let Some(n) = self.a.names.get(&t) { if known::sig(n, self.p).is_some() { return self.name_float(n); } }
        if let Kind::Import(k) = self.info_kind(t) { return self.name_float(&self.a.img.imports[k].name); }
        self.info(t, depth + 1).ret_float
    }

    /// Which registers matter at the start of each block, and in what size (0 = not at all).
    /// 0-15: general registers, 16-19: xmm0-3.
    pub fn live_in(&self, g: &Graph, depth: u32) -> Vec<[u8; 20]> {
        let n = g.blocks.len();
        let mut fac = InstructionInfoFactory::new();
        let (mut uses, mut kills) = (vec![[0u8; 20]; n], vec![[false; 20]; n]);
        for (bi, b) in g.blocks.iter().enumerate() {
            let (u, k) = (&mut uses[bi], &mut kills[bi]);
            if let Some(x) = &b.idiom { for r in [x.a, x.b, if x.counter { x.out } else { Register::None }] { if let Some(r) = gpr(r) { u[r] = self.p; } } if let Some(r) = gpr(x.out) { k[r] = true; } }
            let take = |r: usize, w: u8, u: &mut [u8; 20], k: &[bool; 20]| if !k[r] { u[r] = u[r].max(w); };
            for (n, i) in b.ins.iter().enumerate() {
                if matches!(i.flow_control(), FlowControl::Call | FlowControl::IndirectCall) {
                    if i.op0_kind() == OpKind::Register { if let Some(r) = gpr(i.op0_register()) { take(r, self.p, u, k); } }
                    if i.op0_kind() == OpKind::Memory { for r in [i.memory_base(), i.memory_index()] { if let Some(r) = gpr(r) { take(r, self.p, u, k); } } }
                    let t = if i.is_call_near() { self.target(i) } else { None };
                    self.args_used(t, self.import_ref(i), depth, &mut |r, w| take(r, w, u, k));
                    for r in self.volatile() { k[*r] = true; }
                    for x in 16..20 { k[x] = true; }
                    continue;
                }
                // `push ecx` at the start only makes room for a local variable.
                if self.p == 4 && i.mnemonic() == Mnemonic::Push && bi <= 1 && n < 12 && matches!(i.op0_kind(), OpKind::Register) && matches!(gpr(i.op0_register()), Some(1 | 2)) { continue; }
                let or_all = i.mnemonic() == Mnemonic::Or && i.op_count() == 2 && i.op0_kind() == OpKind::Register && matches!(i.op1_kind(), OpKind::Immediate8to32 | OpKind::Immediate8to64) && i.immediate(1) as i32 == -1;
                let same = matches!(i.mnemonic(), Mnemonic::Xor | Mnemonic::Sub | Mnemonic::Sbb | Mnemonic::Xorps | Mnemonic::Xorpd | Mnemonic::Pxor) && i.op1_kind() == OpKind::Register && i.op0_kind() == OpKind::Register && i.op0_register() == i.op1_register();
                let mut writes = vec![];
                for x in fac.info(i).used_registers() {
                    let r = x.register();
                    let id = match gpr(r) { Some(r) => r, None if r.is_xmm() && r.number() < 4 => 16 + r.number(), None => continue };
                    let reads = matches!(x.access(), OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite);
                    if reads && !or_all && !same { take(id, if id >= 16 { scalar_size(i) } else { r.size() as u8 }, u, k); }
                    // Even a partial write means the old value was of no interest.
                    if matches!(x.access(), OpAccess::Write | OpAccess::ReadWrite) { writes.push(id); }
                }
                for id in writes { k[id] = true; }
            }
            if let Exit::Tail(t) = b.exit { self.args_used(Some(t), None, depth, &mut |r, w| take(r, w, u, k)); }
        }
        let mut live = uses.clone();
        let next: Vec<Vec<usize>> = g.blocks.iter().map(|b| b.exit.next().iter().filter_map(|t| g.index.get(t).copied()).collect()).collect();
        loop {
            let mut changed = false;
            for b in (0..n).rev() {
                for &s in &next[b] {
                    for r in 0..20 {
                        let w = live[s][r];
                        if !kills[b][r] && w > live[b][r] { live[b][r] = w; changed = true; }
                    }
                }
            }
            if !changed { return live; }
        }
    }

    fn args_used(&self, t: Option<u32>, imp: Option<usize>, depth: u32, take: &mut dyn FnMut(usize, u8)) {
        if self.p == 4 {
            if let Some(t) = t {
                if self.info_kind(t) == Kind::ChkStk { return take(0, 4); }
                if let Kind::Conv(to, _) = self.info_kind(t) { if to { take(1, 4); take(2, 4); } else { take(16, 8); } return; }
                if let Kind::Wide(o) = self.info_kind(t) { if matches!(o, super::expr::Op::Shl | super::expr::Op::Shr | super::expr::Op::Sar) { for r in 0..3 { take(r, 4); } } return; }
                let i = self.info(t, depth + 1);
                if i.ecx { take(1, 4) }
                if i.edx { take(2, 4) }
            }
            return;
        }
        let order = [1usize, 2, 8, 9];
        let name = imp.or_else(|| t.and_then(|t| match self.info_kind(t) { Kind::Import(k) => Some(k), _ => None })).map(|k| self.a.img.imports[k].name.clone()).or_else(|| t.and_then(|t| self.a.names.get(&t).cloned()));
        if let Some(s) = name.and_then(|n| known::sig(&n, 8)) {
            for (k, a) in s.args.iter().enumerate().take(4) { let w = a.size(8); if matches!(a, known::Ty::Flt(_)) { take(16 + k, w) } else { take(order[k], w) } }
            return;
        }
        if let Some(t) = t {
            for (k, (w, f)) in self.info(t, depth + 1).params.iter().enumerate().take(4) { if *f { take(16 + k, *w) } else { take(order[k], *w) } }
        }
    }
}

/// Is something taken from the old FPU stack that was not put there since the call?
fn takes_from_call(rest: &[Instruction]) -> bool {
    use Mnemonic::*;
    let mut have = 0;
    for i in rest {
        if i.mnemonic() == Call { return false; }
        let need = match i.mnemonic() {
            Fst | Fstp | Fistp | Fist | Fisttp | Fchs | Fabs | Fsqrt | Fcom | Fcomp | Fiadd | Fisub | Fimul | Fidiv => 1,
            Fadd | Fsub | Fsubr | Fmul | Fdiv | Fdivr if i.op0_kind() == OpKind::Memory => 1,
            Fadd | Faddp | Fsub | Fsubp | Fsubr | Fsubrp | Fmul | Fmulp | Fdiv | Fdivp | Fdivr | Fdivrp | Fcomi | Fcomip | Fucomi | Fucomip | Fcompp | Fucompp | Fxch => 2,
            _ => 0,
        };
        if need > have { return true; }
        let f = i.fpu_stack_increment_info();
        if f.writes_top() { have -= f.increment(); }
    }
    false
}

/// Size of the number a scalar floating point instruction works on (16 for whole registers).
pub fn scalar_size(i: &Instruction) -> u8 {
    use Mnemonic::*;
    match i.mnemonic() {
        Movss | Addss | Subss | Mulss | Divss | Sqrtss | Minss | Maxss | Cvtss2sd | Cvttss2si | Cvtss2si | Comiss | Ucomiss | Cvtsi2ss | Cvtsd2ss | Movd | Cvtps2pd => if matches!(i.mnemonic(), Cvtsd2ss) { 4 } else { 4 },
        Movsd | Addsd | Subsd | Mulsd | Divsd | Sqrtsd | Minsd | Maxsd | Cvtsd2si | Cvttsd2si | Comisd | Ucomisd | Cvtsi2sd | Movq | Cvtpd2ps => 8,
        _ => 16,
    }
}

trait FloatLike { fn is_float_like(&self) -> bool; }
impl FloatLike for iced_x86::MemorySize {
    fn is_float_like(&self) -> bool { use iced_x86::MemorySize::*; matches!(self, Float32 | Float64 | Float80) }
}

#[derive(Clone, PartialEq, Debug)]
pub enum Kind {
    Plain,
    /// Only passes on to a Windows/DLL function, or to another function.
    Import(usize),
    Alias(u32),
    /// Compiler helpers that would only be noise.
    Cookie,
    ChkStk,
    JmpRax,
    /// Returns at once.
    Nothing,
    /// 32-bit programs: arithmetic on 64-bit numbers. The shifts take edx:eax and cl.
    Wide(super::expr::Op),
    /// 32-bit programs: between double (xmm0) and a 64-bit number. To double? Signed?
    Conv(bool, bool),
}

#[derive(Clone, Default, Debug)]
pub struct Info {
    /// Size of each argument, and whether it is floating point.
    pub params: Vec<(u8, bool)>,
    pub ecx: bool,
    pub edx: bool,
    pub purge: u32,
    pub variadic: bool,
    /// Where the list of extra arguments starts on the stack.
    pub extra: Option<i64>,
    pub ret_float: Option<u8>,
}

#[derive(Default)]
pub struct Cache {
    pub info: Mutex<HashMap<u32, Arc<Info>>>,
    pub kinds: Mutex<HashMap<u32, Kind>>,
    pub purge: Mutex<HashMap<u32, u32>>,
}

// ── Reading 32-bit Windows DLLs for argument sizes ──

enum Found { Ret(u32), Jump(u32), Import(usize) }

fn scan_ret(decode: &mut dyn FnMut(u32) -> Option<Instruction>, img: &Image, rva: u32) -> Option<Found> {
    let mut seen = BTreeSet::new();
    let mut todo = VecDeque::from([rva]);
    let mut jump = None;
    while let Some(mut at) = todo.pop_front() {
        while seen.len() < 4000 && seen.insert(at) {
            let Some(i) = decode(at) else { break };
            let next = at + i.len() as u32;
            match i.flow_control() {
                FlowControl::Return => return Some(Found::Ret(if i.op_count() > 0 { i.immediate16() as u32 } else { 0 })),
                FlowControl::ConditionalBranch => { if let Some(t) = img.va_to_rva(i.near_branch_target()) { todo.push_back(t); } }
                FlowControl::UnconditionalBranch if i.is_jmp_short_or_near() => {
                    if let Some(t) = img.va_to_rva(i.near_branch_target()) { if seen.len() == 1 && t.abs_diff(rva) > 0x80 { jump = Some(Found::Jump(t)); } todo.push_back(t); }
                    break;
                }
                FlowControl::IndirectBranch => {
                    if let Some(k) = data_ref(img, &i).and_then(|r| img.import_at.get(&r)) { return Some(Found::Import(*k)); }
                    break;
                }
                FlowControl::Exception | FlowControl::Interrupt if i.mnemonic() == Mnemonic::Int3 => break,
                _ => {}
            }
            at = next;
        }
    }
    jump
}

fn system_dll(name: &str) -> Option<Arc<Image>> {
    static DLLS: Mutex<Option<HashMap<String, Option<Arc<Image>>>>> = Mutex::new(None);
    let mut d = DLLS.lock().unwrap();
    let map = d.get_or_insert_with(HashMap::new);
    if let Some(i) = map.get(name) { return i.clone(); }
    let root = std::path::PathBuf::from(std::env::var_os("SystemRoot").unwrap_or_else(|| r"C:\Windows".into()));
    let img = ["SysWOW64", "System32"].iter().map(|d| root.join(d).join(name)).find(|p| p.exists()).and_then(|p| Image::load(&p).ok()).filter(|i| !i.is64).map(Arc::new);
    map.insert(name.to_string(), img.clone());
    img
}

pub fn system_purge(dll: &str, name: &str) -> Option<u32> {
    static DONE: Mutex<Option<HashMap<(String, String), Option<u32>>>> = Mutex::new(None);
    let key = (dll.to_lowercase(), name.to_string());
    if let Some(p) = DONE.lock().unwrap().get_or_insert_with(HashMap::new).get(&key) { return *p; }
    let p = find_system_purge(&key.0, name, 0);
    DONE.lock().unwrap().get_or_insert_with(HashMap::new).insert(key, p);
    p
}

fn find_system_purge(dll: &str, name: &str, depth: u32) -> Option<u32> {
    if depth > 6 { return None; }
    let dll = if dll.contains('.') { dll.to_string() } else { format!("{dll}.dll") };
    // Never hunt for the C library's own files: those functions leave the stack alone.
    if dll.starts_with("api-ms-win-crt") || dll.starts_with("ucrtbase") || dll.starts_with("msvc") || dll.starts_with("vcruntime") { return Some(0); }
    let list: Vec<&str> = if dll.starts_with("api-ms-") || dll.starts_with("ext-ms-") { vec!["kernelbase.dll", "kernel32.dll", "ntdll.dll", "advapi32.dll", "user32.dll", "combase.dll", "sechost.dll"] } else { vec![&dll] };
    for d in list {
        // Only names Windows itself ships; a program's own DLL is not in there.
        if d.contains(['\\', '/', ':']) { return None; }
        let Some(img) = system_dll(d) else { continue };
        let Some(e) = img.exports.iter().find(|e| e.name == name) else { continue };
        if let Some(f) = &e.forward {
            let (d2, n2) = f.rsplit_once('.')?;
            return find_system_purge(&d2.to_lowercase(), n2, depth + 1);
        }
        let mut dec = |r: u32| crate::analysis::decode_at(&img, r).filter(|_| img.is_code(r));
        return match scan_ret(&mut dec, &img, e.rva)? {
            Found::Ret(n) => Some(n),
            Found::Jump(t) => match scan_ret(&mut dec, &img, t)? { Found::Ret(n) => Some(n), _ => None },
            Found::Import(k) => { let i = &img.imports[k]; find_system_purge(&i.dll.to_lowercase(), &i.name, depth + 1) }
        };
    }
    None
}

// ── A tiny calculator that follows registers through a few instructions ──

#[derive(Clone, Debug, PartialEq)]
enum S {
    C(u64),
    /// What the register held before, and how many times it had been set.
    Init(usize, u32),
    Add(Box<S>, Box<S>),
    Mul(Box<S>, u64),
    Ext(u8, Box<S>),
    Ld { addr: Box<S>, w: u8, signed: bool, at: u32, reg: Register, add: i64 },
}

struct Sym<'a, 'b> {
    ctx: &'a Ctx<'b>,
    regs: [Option<S>; 16],
    cmp: Option<(S, u64)>,
    limit: Vec<(S, u64)>,
    all: &'a BTreeMap<u32, (Instruction, Exit)>,
}

/// The same value, even if read twice from the same place.
fn like(a: &S, b: &S) -> bool {
    match (strip(a), strip(b)) {
        (S::Ld { addr: x, .. }, S::Ld { addr: y, .. }) => like(x, y),
        (S::Add(a, b), S::Add(c, d)) => like(a, c) && like(b, d),
        (S::Mul(a, n), S::Mul(b, m)) => n == m && like(a, b),
        (a, b) => a == b,
    }
}
fn strip(s: &S) -> &S { if let S::Ext(_, x) = s { strip(x) } else { s } }
fn sum(a: S, b: S) -> S {
    match (a, b) {
        (S::C(x), S::C(y)) => S::C(x.wrapping_add(y)),
        (S::Add(x, y), S::C(c)) | (S::C(c), S::Add(x, y)) if matches!(*y, S::C(_)) => { let S::C(d) = *y else { unreachable!() }; sum(*x, S::C(c.wrapping_add(d))) }
        (S::C(x), b) => if x == 0 { b } else { S::Add(Box::new(b), Box::new(S::C(x))) },
        (a, S::C(0)) => a,
        (S::Add(x, y), b) if matches!(*y, S::C(_)) => sum(sum(*x, b), *y),
        (a, S::Add(x, y)) if matches!(*y, S::C(_)) => sum(sum(a, *x), *y),
        (a, b) => S::Add(Box::new(a), Box::new(b)),
    }
}
/// table address, index, scale
fn split(a: &S) -> Option<(u64, S, u64)> {
    if let S::Add(x, c) = a {
        if let S::C(c) = **c {
            return match &**x { S::Mul(i, n) => Some((c, strip(i).clone(), *n)), S::Add(..) => None, i => Some((c, strip(i).clone(), 1)) };
        }
    }
    None
}

impl Sym<'_, '_> {
    fn reg(&self, r: Register) -> S {
        let Some(n) = gpr(r) else { return S::Init(99, 0) };
        let v = self.regs[n].clone().unwrap_or_else(|| {
            // Often the image address is loaded once, far above.
            let mut sets = self.all.values().filter(|(i, _)| i.op_count() > 1 && i.op0_kind() == OpKind::Register && gpr(i.op0_register()) == Some(n) && !matches!(i.mnemonic(), Mnemonic::Cmp | Mnemonic::Test | Mnemonic::Push));
            match (sets.next(), sets.next()) {
                (Some((i, _)), None) if i.mnemonic() == Mnemonic::Lea && i.is_ip_rel_memory_operand() => S::C(i.memory_displacement64()),
                _ => S::Init(n, 0),
            }
        });
        if r.size() < self.ctx.p as usize { match v { S::C(c) => S::C(c & if r.size() == 4 { 0xffff_ffff } else { (1 << (r.size() * 8)) - 1 }), v => S::Ext(r.size() as u8, Box::new(v)) } } else { v }
    }
    fn addr(&self, i: &Instruction) -> S {
        if i.is_ip_rel_memory_operand() { return S::C(i.memory_displacement64()); }
        let mut a = S::C(self.ctx.disp(i) as u64 & if self.ctx.p == 4 { 0xffff_ffff } else { u64::MAX });
        if i.memory_index() != Register::None {
            let x = self.reg(i.memory_index());
            a = sum(if i.memory_index_scale() == 1 { x } else { S::Mul(Box::new(x), i.memory_index_scale() as u64) }, a);
        }
        if i.memory_base() != Register::None { a = sum(self.reg(i.memory_base()), a); }
        a
    }
    fn load(&self, i: &Instruction, w: u8) -> S {
        let (b, x) = (i.memory_base(), i.memory_index());
        // The register that carries the case number, not the one with the table's address.
        let reg = if x != Register::None && (i.memory_index_scale() > 1 || !matches!(self.reg(x), S::C(_))) { x } else { b };
        S::Ld { addr: Box::new(self.addr(i)), w, signed: matches!(i.mnemonic(), Mnemonic::Movsxd | Mnemonic::Movsx), at: self.ctx.rva(i), reg, add: match strip(&self.reg(reg)) { S::Add(_, c) => if let S::C(c) = **c { sext(c, self.ctx.p) } else { 0 }, _ => 0 } }
    }
    fn step(&mut self, i: &Instruction) {
        use Mnemonic::*;
        if i.flow_control() == FlowControl::ConditionalBranch {
            if let Some((s, n)) = &self.cmp {
                match i.mnemonic() { Ja => self.limit.push((s.clone(), n.wrapping_add(1))), Jae => self.limit.push((s.clone(), *n)), _ => {} }
            }
            return;
        }
        let imm = |o: u32| if i.op_kind(o) == OpKind::Register || i.op_kind(o) == OpKind::Memory { None } else { Some(i.immediate(o)) };
        if i.mnemonic() == Cmp {
            let l = match i.op0_kind() { OpKind::Register => self.reg(i.op0_register()), OpKind::Memory => self.load(i, i.memory_size().size() as u8), _ => return };
            self.cmp = imm(1).map(|n| (l, n));
            // The value may be read again from its stack slot; remember it by address.
            return;
        }
        if i.op_count() == 0 || i.op0_kind() != OpKind::Register {
            if i.mnemonic() == Cdqe { let v = self.reg(Register::EAX); self.regs[0] = Some(v); }
            if i.mnemonic() == Call { for r in self.ctx.volatile() { self.regs[*r] = None; } }
            return;
        }
        let Some(d) = gpr(i.op0_register()) else { return };
        let v = match i.mnemonic() {
            Mov | Movzx | Movsx | Movsxd => Some(match i.op1_kind() {
                OpKind::Register => self.reg(i.op1_register()),
                OpKind::Memory => self.load(i, i.memory_size().size() as u8),
                // Only addresses are of use here; a plain number may be the start value of a loop.
                _ => { let v = i.immediate(1); if self.ctx.a.img.va_to_rva(v).is_some_and(|r| r >= 0x1000) { S::C(v) } else { S::Init(d, self.ctx.rva(i)) } }
            }),
            Lea => Some(self.addr(i)),
            Add => match i.op1_kind() { OpKind::Register => Some(sum(self.reg(i.op0_register()), self.reg(i.op1_register()))), OpKind::Memory => Some(sum(self.reg(i.op0_register()), self.load(i, i.memory_size().size() as u8))), _ => Some(sum(self.reg(i.op0_register()), S::C(i.immediate(1)))) },
            Sub => imm(1).map(|n| sum(self.reg(i.op0_register()), S::C(n.wrapping_neg()))),
            Inc => Some(sum(self.reg(i.op0_register()), S::C(1))),
            Dec => Some(sum(self.reg(i.op0_register()), S::C(u64::MAX))),
            Shl => imm(1).filter(|n| *n < 4).map(|n| S::Mul(Box::new(self.reg(i.op0_register())), 1 << n)),
            Test | Push => return,
            _ => None,
        };
        self.regs[d] = Some(v.unwrap_or(S::Init(d, self.ctx.rva(i))));
    }
}
