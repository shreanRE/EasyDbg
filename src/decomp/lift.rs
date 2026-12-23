//! Turns machine instructions into simple statements over registers, stack slots and memory.

use super::expr::*;
use super::graph::*;
use super::known::{self, Ty};
use super::Ctx;
use iced_x86::{ConditionCode, Formatter, Instruction, InstructionInfoFactory, IntelFormatter, Mnemonic, OpAccess, OpKind, Register};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub const XMM: u32 = 16;
pub const FPU: u32 = 32;
pub const FLAGS: u32 = 48;
/// Result of the last comparison on the old floating point unit.
pub const FPSW: u32 = 47;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Loc { Gpr(u8), Xmm(u8), Fpu, Flags, Tmp, Slot(i64) }

#[derive(Clone, PartialEq, Debug)]
pub enum S {
    Set(u32, E),
    Store(E, E),
    Eff(E),
}

#[derive(Clone, PartialEq, Debug)]
pub struct St {
    pub s: S,
    /// Instructions this came from; the first is its own, the rest were folded in.
    pub at: Vec<u32>,
}

#[derive(Clone, PartialEq, Debug)]
pub enum T {
    Jmp(usize),
    /// Condition, where to when true, where to when false.
    Br(E, usize, usize),
    /// Value, cases, default.
    Switch(E, Vec<(i64, usize)>, Option<usize>),
    /// Possible results: general register(s), floating point.
    Ret(Option<E>, Option<E>),
    End,
}

pub struct Block {
    pub rva: u32,
    pub st: Vec<St>,
    pub term: T,
    pub tat: Vec<u32>,
}

/// A piece of the stack frame that stays in memory (its address is used).
#[derive(Clone, Debug)]
pub struct Obj { pub off: i64, pub size: i64 }

#[derive(Clone, Copy, PartialEq, Debug)]
enum How { Read, Write, Push, Arg, Save, Restore }

#[derive(Clone, Copy, Debug)]
struct Acc { off: i64, w: u8, how: How }

pub struct Lifted {
    pub blocks: Vec<Block>,
    pub locs: Vec<(Loc, u8)>,
    pub objs: Vec<Obj>,
}

pub struct Lifter<'a, 'b> {
    ctx: &'a Ctx<'b>,
    g: &'a Graph,
    p: u8,
    st: Vec<Option<State>>,
    purge: HashMap<u32, (i64, bool)>,
    live: Vec<[u8; 20]>,
    pub locs: Vec<(Loc, u8)>,
    /// Slots that behave like plain variables: start -> (size, variable).
    slots: BTreeMap<i64, Vec<(u8, u32)>>,
    acc: Vec<Acc>,
    esc: BTreeSet<i64>,
    /// Addresses the program calculates with (walks through a list, say).
    walked: BTreeSet<i64>,
    /// Start of each indexed access, with the size of one step.
    steps: BTreeMap<i64, i64>,
    /// `list[i - 1]` starts one step before the list, where another variable lives.
    before: BTreeMap<i64, i64>,
    /// The lowest the stack pointer gets.
    bottom: i64,
    planned: bool,
    hopeful: bool,
    extra: Option<i64>,
    s: State,
    cur: Vec<St>,
    at: u32,
    /// Stores that may be arguments for the next call.
    out: Vec<(i64, u8)>,
    fresh: [bool; 16],
    /// Registers this function is really given something in.
    gives: [bool; 16],
    /// Arguments that live in memory, and their sizes.
    given: Vec<(i64, u8)>,
    info: InstructionInfoFactory,
    scalar: [bool; 16],
    /// The lower half of an addition or comparison whose upper half may follow.
    low: Option<(E, E, Op, Option<Register>)>,
}

fn cc(c: ConditionCode) -> Cc {
    use ConditionCode as C;
    match c {
        C::o => Cc::O, C::no => Cc::No, C::b => Cc::B, C::ae => Cc::Ae, C::e => Cc::E, C::ne => Cc::Ne, C::be => Cc::Be, C::a => Cc::A,
        C::s => Cc::S, C::ns => Cc::Ns, C::p => Cc::P, C::np => Cc::Np, C::l => Cc::L, C::ge => Cc::Ge, C::le => Cc::Le, _ => Cc::G,
    }
}

impl<'a, 'b> Lifter<'a, 'b> {
    pub fn new(ctx: &'a Ctx<'b>, g: &'a Graph) -> Self {
        let (st, purge) = ctx.states(g);
        let live = ctx.live_in(g, 0);
        let mut locs = vec![(Loc::Tmp, 0); 49];
        for r in 0..16 { locs[r] = (Loc::Gpr(r as u8), ctx.p); locs[16 + r] = (Loc::Xmm(r as u8), 16); locs[32 + r] = (Loc::Fpu, 8); }
        locs[48] = (Loc::Flags, 0);
        locs[47] = (Loc::Flags, 0);
        let i = ctx.info(g.blocks[0].start, 0);
        let mut gives = [false; 16];
        if ctx.p == 8 { for k in 0..i.params.len().min(4) { gives[[1, 2, 8, 9][k]] = true; } } else { gives[1] = i.ecx; gives[2] = i.edx; }
        Lifter { ctx, g, p: ctx.p, st, purge, live, locs, slots: BTreeMap::new(), acc: vec![], esc: BTreeSet::new(), walked: BTreeSet::new(), steps: BTreeMap::new(), before: BTreeMap::new(), bottom: 0, planned: false, hopeful: true, extra: ctx.info(g.blocks[0].start, 0).extra,
            s: State { r: [Val::No; 16], fp: 0 }, cur: vec![], at: 0, out: vec![], fresh: [true; 16], gives, given: vec![], info: InstructionInfoFactory::new(), scalar: [false; 16], low: None }
    }

    /// `hopeful`: assume stack slots that are used in several sizes hold unrelated things.
    /// If that turns out wrong, a value named "lost" shows up and we start over without it.
    pub fn run(mut self, hopeful: bool) -> Lifted {
        self.hopeful = hopeful;
        // Once to see how the stack is used, then again for real.
        self.pass();
        let objs = self.plan();
        self.planned = true;
        let blocks = self.pass();
        Lifted { blocks, locs: self.locs, objs }
    }

    fn pass(&mut self) -> Vec<Block> {
        self.locs.truncate(49 + self.slots.values().map(|v| v.len()).sum::<usize>());
        self.fresh = [true; 16];
        let g = self.g;
        let switches: HashMap<u32, Register> = g.blocks.iter().filter_map(|b| if let Exit::Switch { at, reg, .. } = b.exit { Some((at, reg)) } else { None }).collect();
        let mut out = vec![];
        for (n, b) in g.blocks.iter().enumerate() {
            self.cur = vec![];
            self.out.clear();
            self.scalar = [false; 16];
            self.low = None;
            self.at = b.start;
            let mut term = T::End;
            let mut tat = vec![];
            if n == 0 && self.planned {
                let first = if self.p == 8 { 0x28 } else { 4 };
                for (o, w) in self.given.clone() {
                    if o < first { continue; }
                    let l = self.locs.len() as u32;
                    self.locs.push((Loc::Slot(o), w));
                    let v = self.r(l);
                    self.emit(S::Store(E::new(K::Stk(o), self.p), v));
                }
            }
            if let Some(s) = self.st[n] {
                self.s = s;
                // Saved registers are put away before anything else happens.
                if n > 1 { self.fresh = [false; 16]; }
                if let Some(x) = b.idiom.as_ref().filter(|x| x.b == Register::None) {
                    let (w, name) = if x.wide { (2u64, "wcslen") } else { (1, "strlen") };
                    let size = self.p;
                    let by = |e: E| E::bin(Op::Mul, e, E::c(w, size));
                    if x.counter {
                        let (p, n) = (self.reg(x.a), self.reg(x.out));
                        let next = E::add(n, E::c(1, self.p));
                        let len = self.name(E::fun(name, vec![E::add(p, by(next.clone()))], self.p));
                        self.set_reg(x.out, E::add(next, len));
                    } else {
                        let p = self.reg(x.a);
                        let p = self.fixed(p);
                        let len = self.name(E::fun(name, vec![p.clone()], self.p));
                        self.set_reg(x.a, E::add(p, by(E::add(len, E::c(1, self.p)))));
                        self.set_reg(x.out, E::c(0, x.out.size() as u8));
                    }
                    for s in &mut self.cur { s.at = x.at.clone(); }
                    self.flags(Fk::Logic, E::c(0, 4), E::c(0, 4), Some(E::c(0, 4)));
                    for r in [x.a, x.out] { if let Some(r) = gpr(r) { self.s.r[r] = Val::No; } }
                } else if let Some(x) = &b.idiom {
                    let args = vec![self.reg(x.a), self.reg(x.b)];
                    let c = E::new(K::Call(Box::new(Call { target: Tgt::Named(if x.wide { "wcscmp" } else { "strcmp" }.into()), args, weak: usize::MAX })), 4);
                    let r = self.name(c);
                    if let Some(s) = self.cur.last_mut() { s.at = x.at.clone(); }
                    for r in [x.a, x.b] { self.set(gpr(r).unwrap() as u32, E::junk(self.p)); }
                    self.flags(Fk::Other, E::junk(4), E::junk(4), None);
                    if let Exit::Jcc(ne, eq) = b.exit { term = T::Br(E::bin(Op::Ne, r.clone(), E::c(0, 4)), g.index[&ne], g.index[&eq]); }
                    self.set_reg(x.out, E::tr(r, x.out.size().min(4) as u8));
                    for r in [x.a, x.b, x.out] { if let Some(r) = gpr(r) { self.s.r[r] = Val::No; } }
                }
                for (k, i) in b.ins.iter().enumerate() {
                    self.at = self.ctx.rva(i);
                    if let Some(&reg) = switches.get(&self.at) {
                        let v = self.reg(reg);
                        let l = self.switch_loc(self.at);
                        self.set(l, E::zx(v, self.p));
                    }
                    let last = k + 1 == b.ins.len();
                    if last && !matches!(b.exit, Exit::Fall(_) | Exit::End) {
                        self.keep_stack_values(n);
                        term = self.exit(i, &b.exit);
                        tat = vec![self.at];
                    } else {
                        self.ins(i, &b.ins[k + 1..]);
                    }
                    self.ctx.step(i, &mut self.s, &self.purge, &mut self.info);
                    if let Val::Stk(o) = self.s.r[SP] { if o > -0x100_0000 { self.bottom = self.bottom.min(o); } }
                }
                if b.ins.is_empty() {
                    if let Exit::Tail(t) = b.exit { term = self.tail(Some(t), None); }
                    if let Exit::Jmp(t) = b.exit { self.keep_stack_values(n); term = T::Jmp(g.index[&t]); }
                }
                match &b.exit {
                    Exit::Fall(t) => { self.keep_stack_values(n); term = T::Jmp(g.index[t]); }
                    Exit::End => {}
                    _ => {}
                }
            }
            out.push(Block { rva: b.start, st: std::mem::take(&mut self.cur), term, tat });
        }
        out
    }

    fn switch_loc(&mut self, at: u32) -> u32 {
        // One fixed variable per jump table.
        let key = Loc::Slot(i64::MIN + at as i64);
        match self.locs.iter().position(|l| l.0 == key) { Some(p) => p as u32, None => { self.locs.push((key, self.p)); self.locs.len() as u32 - 1 } }
    }

    /// Stack addresses are followed separately; give them a real variable where tracking ends.
    fn keep_stack_values(&mut self, n: usize) {
        let extra = self.extra;
        for t in self.g.blocks[n].exit.next() {
            let Some(&t) = self.g.index.get(&t) else { continue };
            for r in 0..16 {
                if r == SP { continue; }
                if let Val::Stk(o) = self.s.r[r] {
                    if self.live[t][r] > 0 && self.st[t].is_some_and(|s| s.r[r] != self.s.r[r]) {
                        if extra == Some(o) { self.set(r as u32, E::fun("extra_args", vec![], self.p)); continue; }
                        self.esc.insert(o);
                        self.walked.insert(o);
                        self.set(r as u32, E::new(K::Stk(o), self.p));
                    }
                }
            }
        }
    }

    // ── Small helpers ──

    fn tmp(&mut self, w: u8) -> u32 { self.locs.push((Loc::Tmp, w)); self.locs.len() as u32 - 1 }
    fn emit(&mut self, s: S) { self.cur.push(St { s, at: vec![self.at] }); }
    fn set(&mut self, l: u32, e: E) { self.emit(S::Set(l, e)); }
    fn r(&self, l: u32) -> E { let mut e = E::new(K::R(l), self.locs[l as usize].1); e.f = (32..48).contains(&l); e }
    /// Stores a value under a new name and gives that name back.
    fn name(&mut self, e: E) -> E {
        if matches!(e.k, K::C(_) | K::Stk(_) | K::Imp(_)) || matches!(e.k, K::R(l) if self.locs[l as usize].0 == Loc::Tmp) { return e; }
        let (w, f) = (e.w, e.f);
        let t = self.tmp(w);
        self.set(t, e);
        let mut r = self.r(t);
        r.f = f;
        r
    }

    /// A copy that later changes to registers cannot touch.
    fn fixed(&mut self, e: E) -> E {
        if e.as_c().is_some() { return e; }
        let t = self.tmp(e.w);
        self.set(t, e);
        self.r(t)
    }

    /// A stack address as a value the program passes on.
    fn stack_value(&mut self, o: i64) -> E {
        if self.extra == Some(o) { return E::fun("extra_args", vec![], self.p); }
        self.esc.insert(o);
        E::new(K::Stk(o), self.p)
    }

    fn reg(&mut self, r: Register) -> E {
        if r.is_xmm() { return self.r(XMM + r.number() as u32); }
        let Some(n) = gpr(r) else { return E::fun(&format!("__read_{r:?}").to_lowercase(), vec![], r.size() as u8) };
        let full = match self.s.r[n] {
            Val::Stk(o) => self.stack_value(o),
            _ => self.r(n as u32),
        };
        if matches!(r, Register::AH | Register::BH | Register::CH | Register::DH) { return E::tr(E::bin(Op::Shr, full, E::c(8, 1)), 1); }
        E::tr(full, r.size() as u8)
    }
    fn set_reg(&mut self, r: Register, e: E) {
        if r.is_xmm() { let e = E::zx(e, 16); return self.set(XMM + r.number() as u32, e); }
        let Some(n) = gpr(r) else { return };
        let l = n as u32;
        let old = |s: &mut Self| match s.s.r[n] { Val::Stk(o) => { s.esc.insert(o); E::new(K::Stk(o), s.p) } _ => s.r(l) };
        let v = match r.size() as u8 {
            w if w == self.p => e,
            4 => E::zx(e, self.p),
            _ if matches!(r, Register::AH | Register::BH | Register::CH | Register::DH) => { let o = old(self); E::new(K::Ins(8, Box::new(o), Box::new(e)), self.p) }
            _ => { let o = old(self); E::new(K::Ins(0, Box::new(o), Box::new(e)), self.p) }
        };
        self.set(l, v);
        if n != SP { self.fresh[n] = false; }
    }

    fn addr(&mut self, i: &Instruction) -> E {
        let (p, img) = (self.p, &self.ctx.a.img);
        if i.is_ip_rel_memory_operand() { return E::c(i.memory_displacement64(), p); }
        let _ = img;
        let mut parts = vec![];
        for (r, s) in [(i.memory_base(), 1), (i.memory_index(), i.memory_index_scale())] {
            if r == Register::None { continue; }
            let e = match gpr(r).map(|n| self.s.r[n]) { Some(Val::Stk(o)) => E::new(K::Stk(o), p), _ => { let e = self.reg(r); E::zx(e, p) } };
            parts.push(if s > 1 { E::bin(Op::Mul, e, E::c(s as u64, p)) } else { e });
        }
        let d = E::c(self.ctx.disp(i) as u64, p);
        match parts.len() {
            0 => d,
            1 => E::add(parts.remove(0), d),
            _ => {
                let b = parts.remove(1);
                let a = parts.remove(0);
                // Keep the stack address and its distance together.
                if let (K::Stk(o), 2..=8) = (&a.k, i.memory_index_scale()) {
                    let (o, s) = (o + self.ctx.disp(i), i.memory_index_scale() as i64);
                    if !self.planned { self.steps.insert(o, s); }
                    if let Some(&t) = self.before.get(&o) { return E::add(E::add(E::new(K::Stk(t), p), b), E::c((o - t) as u64, p)); }
                }
                if matches!(a.k, K::Stk(_)) { E::add(E::add(a, d), b) } else if matches!(b.k, K::Stk(_)) { E::add(E::add(b, d), a) } else { E::add(E::add(a, b), d) }
            }
        }
    }
    fn note_escape(&mut self, a: &E) {
        let mut found = vec![];
        a.walk(&mut |e| if let K::Stk(o) = e.k { found.push(o) });
        if !matches!(a.k, K::Stk(_)) { self.walked.extend(&found); }
        self.esc.extend(found);
    }

    fn load(&mut self, a: E, w: u8, f: bool) -> E {
        if let K::Stk(o) = a.k { return self.read_slot(o, w, f, How::Read); }
        self.note_escape(&a);
        if let Some(va) = a.as_c() {
            let img = &self.ctx.a.img;
            if let Some(r) = img.va_to_rva(va) {
                if let Some(&k) = img.import_at.get(&r) { if w == self.p { return E::new(K::Imp(k), w); } }
                let fixed = img.section_of(r).is_some_and(|s| !s.write && r + w as u32 <= s.rva + s.vsize);
                if fixed && w <= 8 {
                    let b = img.slice(r, w as usize);
                    if b.len() == w as usize {
                        let v = b.iter().rev().fold(0u64, |v, &x| v << 8 | x as u64);
                        let mut e = E::c(v, w);
                        e.f = f;
                        return e;
                    }
                }
            }
        }
        if let (16, Some(r)) = (w, a.as_c().and_then(|v| self.ctx.a.img.va_to_rva(v))) {
            let img = &self.ctx.a.img;
            if img.section_of(r).is_some_and(|s| !s.write && r + 16 <= s.rva + s.vsize) {
                let q = |o| crate::pe::r64(&img.mem, r as usize + o).unwrap_or(0);
                return E::fun("vec_const", vec![E::c(q(0), 8), E::c(q(8), 8), a], 16);
            }
        }
        let mut e = E::ld(a, w);
        e.f = f;
        self.name(e)
    }
    fn store(&mut self, a: E, v: E) {
        if let K::Stk(o) = a.k { return self.write_slot(o, v, How::Write); }
        self.note_escape(&a);
        self.emit(S::Store(a, v));
    }

    fn read_slot(&mut self, off: i64, w: u8, f: bool, how: How) -> E {
        self.acc.push(Acc { off, w, how });
        if self.planned {
            // A piece of a variable that is always written whole.
            for (s, v) in self.slots.range(off - 15..=off) {
                for (sw, l) in v {
                    if *s == off && *sw == w { let mut e = self.r(*l); e.f = f; return e; }
                }
                for (sw, l) in v {
                    if *s + *sw as i64 >= off + w as i64 && *sw <= 8 && how != How::Arg {
                        let e = self.r(*l);
                        let d = (off - s) as u64 * 8;
                        let mut e = E::tr(if d > 0 { E::bin(Op::Shr, e, E::c(d, 1)) } else { e }, w);
                        e.f = f;
                        return e;
                    }
                }
            }
        }
        let mut e = E::ld(E::new(K::Stk(off), self.p), w);
        e.f = f;
        self.name(e)
    }
    fn write_slot(&mut self, off: i64, v: E, how: How) {
        // Registers put with the rest of the extra arguments.
        if self.p == 8 && self.extra.is_some_and(|x| off >= x && off < 0x28) { return; }
        self.acc.push(Acc { off, w: v.w, how });
        self.out.retain(|o| o.0 + o.1 as i64 <= off || off + v.w as i64 <= o.0);
        self.out.push((off, v.w));
        if self.planned {
            let w = v.w;
            let hit = self.slots.get(&off).and_then(|s| s.iter().find(|x| x.0 == w)).map(|x| x.1);
            if let Some(l) = hit {
                self.set(l, v);
                // Anything else that shares these bytes is gone now.
                let lost: Vec<(u32, u8)> = self.slots.range(off - 15..off + w as i64).flat_map(|(s, v)| v.iter().map(move |x| (*s, x.0, x.1))).filter(|x| x.2 != l && x.0 + x.1 as i64 > off).map(|x| (x.2, x.1)).collect();
                for (l, w) in lost { self.set(l, if self.hopeful { E::fun("lost", vec![], w) } else { E::junk(w) }); }
                return;
            }
        }
        self.emit(S::Store(E::new(K::Stk(off), self.p), v));
    }

    fn opw(&self, i: &Instruction, n: u32) -> u8 {
        match i.op_kind(n) { OpKind::Register => i.op_register(n).size() as u8, OpKind::Memory => i.memory_size().size() as u8, _ => if n > 0 { self.opw(i, 0) } else { self.p } }
    }
    fn seg(&self, i: &Instruction) -> bool { matches!(i.memory_segment(), Register::FS | Register::GS) }
    fn mem(&mut self, i: &Instruction, w: u8, f: bool) -> E {
        if self.seg(i) {
            let a = self.addr(i);
            // The list of exception handlers, kept by the compiler itself.
            if self.p == 4 && a.as_c() == Some(0) { return E::junk(w); }
            let n = format!("__read{}{}", if i.memory_segment() == Register::FS { "fs" } else { "gs" }, match w { 1 => "byte", 2 => "word", 4 => "dword", _ => "qword" });
            return E::fun(&n, vec![E::tr(a, 4)], w);
        }
        let a = self.addr(i);
        self.load(a, w, f)
    }
    fn rd(&mut self, i: &Instruction, n: u32) -> E {
        match i.op_kind(n) {
            OpKind::Register => self.reg(i.op_register(n)),
            OpKind::Memory => { let w = self.opw(i, n); self.mem(i, w, false) }
            _ => { let w = self.opw(i, n); E::c(i.immediate(n), w) }
        }
    }
    fn wr(&mut self, i: &Instruction, n: u32, e: E) {
        match i.op_kind(n) {
            OpKind::Register => self.set_reg(i.op_register(n), e),
            OpKind::Memory => {
                if self.seg(i) { return; }
                let a = self.addr(i);
                self.store(a, e);
            }
            _ => {}
        }
    }
    /// Low part of a floating point operand (register or memory).
    fn frd(&mut self, i: &Instruction, n: u32, w: u8) -> E {
        match i.op_kind(n) {
            OpKind::Memory => self.mem(i, w, true),
            _ => { let mut e = E::tr(self.reg(i.op_register(n)), w); e.f = true; e }
        }
    }
    fn flags(&mut self, k: Fk, a: E, b: E, r: Option<E>) { self.set(FLAGS, E::new(K::Fl(k, Box::new(a), Box::new(b), r.map(Box::new)), 0)); }
    fn cond(&self, c: ConditionCode) -> E { E::new(K::Cc(cc(c), Box::new(self.r(FLAGS))), 1) }
    fn carry(&self) -> E { E::new(K::Cc(Cc::B, Box::new(self.r(FLAGS))), 1) }

    fn arith(&mut self, i: &Instruction, op: Op, k: Fk) {
        let a = self.rd(i, 0);
        let b = self.rd(i, 1);
        if i.has_lock_prefix() { return self.locked(i, op, b); }
        for e in [&a, &b] { if let K::Stk(o) = e.k { self.walked.insert(o); } }
        let v = E::bin(op, a.clone(), b.clone());
        let r = self.name(v);
        if self.p == 4 && a.w == 4 && matches!(op, Op::Add | Op::Sub) { let (x, y) = (self.fixed(a.clone()), self.fixed(b.clone())); let d = if i.op0_kind() == OpKind::Register { Some(i.op0_register()) } else { None }; self.low = Some((x, y, op, d)); }
        if k == Fk::Logic { self.flags(k, r.clone(), E::c(0, r.w), Some(r.clone())); } else { self.flags(k, a, b, Some(r.clone())); }
        self.wr(i, 0, r);
    }

    fn locked(&mut self, i: &Instruction, op: Op, b: E) {
        let w = b.w;
        let a = self.addr(i);
        // `lock or [rsp], 0` is only there to keep the processor from reordering.
        if matches!(a.k, K::Stk(_)) && b.as_c() == Some(0) { return self.emit(S::Eff(E::fun("_mm_mfence", vec![], 0))); }
        self.note_escape(&a);
        let sfx = match w { 1 => "8", 2 => "16", 8 => "64", _ => "" };
        let (n, args) = match op {
            Op::And => ("_InterlockedAnd", vec![a, b.clone()]),
            Op::Or => ("_InterlockedOr", vec![a, b.clone()]),
            Op::Xor => ("_InterlockedXor", vec![a, b.clone()]),
            _ => match b.as_c().map(|c| if op == Op::Sub { c.wrapping_neg() & mask(w) } else { c }) {
                Some(1) => ("_InterlockedIncrement", vec![a]),
                Some(c) if c == mask(w) => ("_InterlockedDecrement", vec![a]),
                Some(c) => ("_InterlockedExchangeAdd", vec![a, E::c(c, w)]),
                None => ("_InterlockedExchangeAdd", vec![a, if op == Op::Sub { E::un(Un::Neg, b.clone()) } else { b.clone() }]),
            },
        };
        let add = args.get(1).cloned();
        let sfx = if w == 1 && n.contains("crement") { "8" } else { sfx };
        let r = self.name(E::fun(&format!("{n}{sfx}"), args, w));
        let new = match n { "_InterlockedIncrement" | "_InterlockedDecrement" => r, "_InterlockedExchangeAdd" => E::add(r, add.unwrap()), _ => E::bin(op, r, b) };
        self.flags(Fk::Logic, new.clone(), E::c(0, w), Some(new));
    }

    /// Something with no C equivalent: show the instruction itself.
    fn asm(&mut self, i: &Instruction) {
        let mut s = String::new();
        let mut f = IntelFormatter::new();
        f.options_mut().set_hex_prefix("0x");
        f.options_mut().set_hex_suffix("");
        f.options_mut().set_uppercase_hex(false);
        f.format(i, &mut s);
        self.emit(S::Eff(E::fun(&format!("__asm {{ {s} }}"), vec![], 0)));
        let regs: Vec<_> = self.info.info(i).used_registers().iter().filter(|u| matches!(u.access(), OpAccess::Write | OpAccess::ReadWrite | OpAccess::CondWrite | OpAccess::ReadCondWrite)).map(|u| u.register()).collect();
        for r in regs {
            let l = if r.is_xmm() || r.is_ymm() || r.is_zmm() { if r.number() < 16 { Some(XMM + r.number() as u32) } else { None } } else { gpr(r).filter(|&n| n != SP).map(|n| n as u32) };
            if let Some(l) = l {
                let w = self.locs[l as usize].1;
                self.set(l, E::fun(&format!("asm_{}", format!("{:?}", if r.is_gpr() { r.full_register32() } else { r }).to_lowercase()), vec![], w));
            }
        }
        if i.rflags_modified() != 0 { self.flags(Fk::Other, E::fun("asm_flags", vec![], 4), E::c(0, 4), None); }
    }

    // ── Calls ──

    fn callee(&mut self, i: &Instruction) -> Tgt {
        let by_rva = |s: &mut Self, t: u32| match s.ctx.info_kind(t) {
            Kind::Import(k) => Tgt::Import(k),
            Kind::Alias(t) => Tgt::Func(t),
            Kind::Cookie => Tgt::Named("cookie".into()),
            Kind::ChkStk => Tgt::Named("chkstk".into()),
            Kind::Wide(o) => Tgt::Named(format!("wide {o:?}")),
            Kind::Conv(to, s) => Tgt::Named(format!("conv {to} {s}")),
            Kind::JmpRax => { let e = s.r(0); Tgt::Ptr(e) }
            _ => Tgt::Func(t),
        };
        if i.is_call_near() || i.is_jmp_short_or_near() {
            return match self.ctx.target(i) { Some(t) => by_rva(self, t), None => Tgt::Ptr(E::c(i.near_branch_target(), self.p)) };
        }
        let e = match i.op0_kind() {
            OpKind::Register => match gpr(i.op0_register()).map(|r| self.s.r[r]) { Some(Val::Imp(k)) => E::new(K::Imp(k), self.p), _ => self.reg(i.op0_register()) },
            _ => { let p = self.p; self.mem(i, p, false) }
        };
        match e.k {
            K::Imp(k) => Tgt::Import(k),
            K::C(v) => match self.ctx.a.img.va_to_rva(v).filter(|&t| self.ctx.a.img.is_code(t)) { Some(t) => by_rva(self, t), None => Tgt::Ptr(e) },
            _ => Tgt::Ptr(e),
        }
    }

    pub fn target_name(ctx: &Ctx, t: &Tgt) -> Option<String> {
        match t {
            Tgt::Import(k) => Some(ctx.a.img.imports[*k].name.clone()),
            Tgt::Func(r) => ctx.names.get(r).or_else(|| ctx.a.names.get(r)).cloned(),
            Tgt::Named(n) => Some(n.clone()),
            Tgt::Ptr(_) => None,
        }
    }

    /// The text a register or slot was last given in this block, if it was a fixed one.
    fn text_in(&self, l: u32) -> Option<String> {
        let mut l = l;
        for s in self.cur.iter().rev() {
            if let S::Set(x, e) = &s.s {
                if *x == l {
                    match &e.k {
                        K::C(v) => return self.ctx.a.img.va_to_rva(*v).and_then(|r| crate::util::text_at(self.ctx.a.img.slice(r, 1024), 1)).map(|t| t.0),
                        K::R(y) => l = *y,
                        _ => return None,
                    }
                }
            }
        }
        None
    }

    /// Emits a call and gives back its result, if it has one.
    fn call(&mut self, target: Tgt, sp: i64, rest: &[Instruction], tail: bool) -> Option<E> {
        let p = self.p;
        let name = Self::target_name(self.ctx, &target);
        let sig = name.as_deref().and_then(|n| known::sig(n, p));
        let info = match &target { Tgt::Func(t) => Some(self.ctx.info(*t, 0)), _ => None };
        let mut args = vec![];
        let mut weak = usize::MAX;
        // Sizes and kinds we are sure about.
        let mut kinds: Option<Vec<(u8, bool)>> = sig.as_ref().map(|s| s.args.iter().map(|a| (a.size(p), matches!(a, Ty::Flt(_)))).collect());
        let mut variadic = sig.as_ref().is_some_and(|s| s.variadic);
        if kinds.is_none() {
            if let Some(i) = &info { if p == 8 || i.purge > 0 || !i.params.is_empty() { kinds = Some(i.params.clone()); variadic = i.variadic; } }
        }
        let fixed = kinds.as_ref().map(|k| k.len()).unwrap_or(0);
        let order = [1usize, 2, 8, 9];
        let first = sp + if tail { p as i64 } else { 0 };
        let slot_at = |k: usize, kinds: &[(u8, bool)]| if p == 8 { first + 8 * k as i64 } else { first + kinds[..k].iter().map(|a| a.0.max(4) as i64).sum::<i64>() };
        if variadic {
            // printf and friends say in their first text what follows.
            let mut ks = kinds.clone().unwrap_or_default();
            if sig.is_none() { ks.truncate(4); }
            let mut fmt = None;
            for k in (0..ks.len()).rev() {
                let t = if p == 8 && k < 4 { self.text_in(order[k] as u32) } else {
                    let o = slot_at(k, &ks);
                    let l = self.slots.get(&o).and_then(|v| v.iter().find(|x| x.0 == p)).map(|x| x.1);
                    l.and_then(|l| self.text_in(l))
                };
                if let Some(t) = t { fmt = Some((k, t)); break; }
            }
            if let Some((k, t)) = fmt {
                if sig.is_none() { ks.truncate(k + 1); }
                let scan = name.as_deref().is_some_and(|n| n.contains("scanf"));
                let mut more = known::format_args(&t, scan);
                if name.as_deref().is_some_and(|n| n.contains("scanf_s")) {
                    // The _s versions also take a size after every text.
                    more = more.into_iter().flat_map(|m| if m == Ty::Char.ptr() { vec![m, Ty::Int(4, false)] } else { vec![m] }).collect();
                }
                ks.extend(more.iter().map(|a| (a.size(p), matches!(a, Ty::Flt(_)))));
            } else {
                weak = if sig.is_some() { fixed } else { 1 };
                if p == 8 { while ks.len() < 4 { ks.push((8, false)); } }
            }
            kinds = Some(ks);
        }
        // How many bytes the caller cleans up tells how much it pushed.
        let cleaned = if p == 4 {
            rest.iter().take(4).take_while(|i| !matches!(i.mnemonic(), Mnemonic::Call | Mnemonic::Push)).find_map(|i| match i.mnemonic() {
                Mnemonic::Add if i.op0_register() == Register::ESP && i.op1_kind() != OpKind::Register => Some(i.immediate(1) as i64),
                Mnemonic::Pop if i.op0_register() == Register::ECX => Some(4 * rest.iter().skip_while(|i| i.mnemonic() != Mnemonic::Pop).take_while(|i| i.mnemonic() == Mnemonic::Pop && matches!(i.op0_register(), Register::ECX | Register::EDX)).count() as i64),
                _ => None,
            })
        } else { None };
        if p == 8 {
            let ks = kinds.unwrap_or_else(|| { weak = 0; vec![(8, false); 4] });
            for (k, (w, f)) in ks.iter().enumerate() {
                let e = if k < 4 {
                    if *f { let mut e = E::tr(self.r(XMM + k as u32), *w); e.f = true; e } else { let e = self.reg([Register::RCX, Register::RDX, Register::R8, Register::R9][k]); E::tr(e, *w) }
                } else {
                    let o = first + 8 * k as i64;
                    let w = self.out.iter().find(|x| x.0 == o).map(|x| x.1).unwrap_or(*w).min(8);
                    let e = self.read_slot(o, w, *f, How::Arg);
                    e
                };
                args.push(e);
            }
            if weak == 0 && matches!(target, Tgt::Ptr(_)) || (sig.is_none() && matches!(target, Tgt::Import(_))) {
                let mut o = first + 0x20;
                while let Some(&(_, w)) = self.out.iter().find(|x| x.0 == o) { if w > 8 { break; } let e = self.read_slot(o, w, false, How::Arg); args.push(e); o += 8; }
            }
        } else {
            let known_purge = match &target {
                Tgt::Import(k) => self.ctx.import_purge(*k).filter(|&n| n > 0).map(|n| n as i64),
                Tgt::Func(_) => info.as_ref().map(|i| i.purge as i64).filter(|&n| n > 0),
                _ => None,
            };
            if let Some(i) = &info {
                if sig.is_none() {
                    if i.ecx { args.push(self.reg(Register::ECX)); }
                    if i.edx { args.push(self.reg(Register::EDX)); }
                }
            }
            let need: i64 = kinds.as_ref().map(|k| k.iter().map(|a| a.0.max(4) as i64).sum()).unwrap_or(0);
            let pushed_run = { let mut o = first; while let Some(x) = self.out.iter().find(|x| x.0 == o) { o += (x.1 as i64).max(4); } o - first };
            let total = if sig.is_some() && weak == usize::MAX { need } else if let Some(n) = known_purge { n } else if let Some(c) = cleaned { if info.is_some() && !variadic && need > 0 { need } else { c.min(pushed_run.max(need)) } } else if info.is_some() && !variadic { need } else { pushed_run };
            weak = usize::MAX;
            // An object's own functions get it in ecx.
            // (Such functions clean up the stack themselves.)
            let this = matches!(target, Tgt::Ptr(_)) && cleaned.is_none() && !self.cur.iter().rev().any(|s| matches!(&s.s, S::Set(l, E { k: K::R(1), .. }) if matches!(self.locs[*l as usize].0, Loc::Slot(_))));
            let mut o = first;
            let mut k = 0;
            while o < first + total {
                let f = kinds.as_ref().and_then(|v| v.get(k)).is_some_and(|a| a.1);
                let want = kinds.as_ref().and_then(|v| v.get(k)).map(|a| a.0).unwrap_or(4);
                let have = self.out.iter().find(|x| x.0 == o).map(|x| x.1);
                let e = match have {
                    Some(8) => self.read_slot(o, 8, f, How::Arg),
                    _ if want == 8 && o + 8 <= first + total => {
                        if have == Some(4) || self.out.iter().any(|x| x.0 == o + 4 && x.1 == 4) {
                            let (lo, hi) = (self.read_slot(o, 4, false, How::Arg), self.read_slot(o + 4, 4, false, How::Arg));
                            let e = E::bin(Op::Or, E::bin(Op::Shl, E::zx(hi, 8), E::c(32, 1)), E::zx(lo, 8));
                            if f { E::conv(Un::Bits, e, 8) } else { e }
                        } else { self.read_slot(o, 8, f, How::Arg) }
                    }
                    _ => { let mut e = self.read_slot(o, 4, f, How::Arg); if want < 4 && want > 0 { e = E::tr(e, want); } e }
                };
                o += e.w.max(4) as i64;
                args.push(e);
                k += 1;
            }
            if this { weak = args.len(); let e = self.r(1); args.push(e); }
            self.out.retain(|x| x.0 < first || x.0 >= first + total);
        }
        if p == 8 { self.out.clear(); }

        // Where the answer comes back.
        let at = self.at;
        let float = match &sig {
            Some(s) => match s.ret { Ty::Flt(w) => Some(w), _ => None },
            None if p == 8 => info.as_ref().and_then(|i| i.ret_float).or_else(|| if info.is_none() && uses_xmm0(rest) { Some(8) } else { None }),
            None => None,
        }.or_else(|| if p == 4 && self.purge.get(&at).is_some_and(|x| x.1) { Some(8) } else { None });
        let w = float.unwrap_or_else(|| match &sig { Some(s) => match s.ret.size(p) { 0 => p, w => w }, None => p });
        let mut c = E::new(K::Call(Box::new(Call { target, args, weak })), w);
        c.f = float.is_some();
        let void = sig.as_ref().is_some_and(|s| s.ret == Ty::Void);
        let pair = p == 4 && float.is_none() && (w == 8 || sig.is_none() && reads_edx(rest));
        if pair { c.w = 8; }
        let res = if void { self.emit(S::Eff(c)); None } else { Some(self.name(c)) };
        for r in self.ctx.volatile() {
            let v = match (&res, r) {
                (Some(e), 0) if float.is_none() => if pair { E::tr(e.clone(), 4) } else { E::zx(e.clone(), p) },
                (Some(e), 2) if pair => E::tr(E::bin(Op::Shr, e.clone(), E::c(32, 1)), 4),
                _ => E::junk(p),
            };
            self.set(*r as u32, v);
        }
        for x in 0..if p == 8 { 6 } else { 8 } {
            let v = match &res { Some(e) if x == 0 && float.is_some() && p == 8 => E::zx(e.clone(), 16), _ => E::junk(16) };
            self.set(XMM + x, v);
        }
        self.scalar[0] = float.is_some();
        if p == 4 && float.is_some() { let v = E::conv(Un::F2F, res.clone().unwrap(), 8); self.set(FPU + self.s.fp.clamp(0, 15) as u32, v); }
        self.flags(Fk::Other, E::junk(4), E::junk(4), None);
        res
    }

    fn sp(&self) -> i64 { match self.s.r[SP] { Val::Stk(o) => o, _ => -0x4000_0000 } }

    fn do_call(&mut self, i: &Instruction, rest: &[Instruction]) {
        let t = self.callee(i);
        for r in self.ctx.volatile() { self.fresh[*r] = false; }
        if let Tgt::Named(n) = &t {
            if n == "chkstk" { return; }
            if n == "cookie" { for r in self.ctx.volatile() { if *r != 0 { self.set(*r as u32, E::junk(self.p)); } } return; }
        }
        let sp = self.sp();
        if let Tgt::Named(n) = &t { if let Some(o) = n.strip_prefix("conv ") {
            let signed = o.ends_with("true");
            if o.starts_with("true") {
                let v = two(self.r(2), self.r(1));
                self.set(XMM, E::zx(if signed { E::conv(Un::I2F, v, 8) } else { E::fun("unsigned_to_double", vec![v], 8).fl() }, 16));
                self.scalar[0] = true;
                for r in [0, 1, 2] { self.set(r, E::junk(4)); }
            } else {
                let mut a = E::tr(self.r(XMM), 8);
                a.f = true;
                let v = self.name(E::conv(Un::F2I, a, 8));
                self.set(0, E::tr(v.clone(), 4));
                self.set(2, E::tr(E::bin(Op::Shr, v, E::c(32, 1)), 4));
                self.set(1, E::junk(4));
            }
            self.flags(Fk::Other, E::junk(4), E::junk(4), None);
            return;
        } }
        if let Tgt::Named(n) = &t { if let Some(o) = n.strip_prefix("wide ") {
            let o = match o { "Mul" => Op::Mul, "DivS" => Op::DivS, "DivU" => Op::DivU, "ModS" => Op::ModS, "ModU" => Op::ModU, "Shl" => Op::Shl, "Shr" => Op::Shr, _ => Op::Sar };
            let v = if matches!(o, Op::Shl | Op::Shr | Op::Sar) {
                let (a, d, c) = (self.r(0), self.r(2), self.reg(Register::CL));
                E::bin(o, two(d, a), c)
            } else {
                let s: Vec<E> = (0..4).map(|k| self.read_slot(sp + 4 * k, 4, false, How::Arg)).collect();
                E::bin(o, two(s[1].clone(), s[0].clone()), two(s[3].clone(), s[2].clone()))
            };
            let v = self.name(v);
            self.set(0, E::tr(v.clone(), 4));
            self.set(2, E::tr(E::bin(Op::Shr, v, E::c(32, 1)), 4));
            self.set(1, E::junk(4));
            self.flags(Fk::Other, E::junk(4), E::junk(4), None);
            self.out.retain(|x| x.0 >= sp + 16);
            return;
        } }
        self.call(t, sp, rest, false);
    }

    fn tail(&mut self, t: Option<u32>, i: Option<&Instruction>) -> T {
        let target = match (t, i) {
            (Some(t), _) => match self.ctx.info_kind(t) { Kind::Import(k) => Tgt::Import(k), Kind::Alias(t) => Tgt::Func(t), Kind::Cookie => return self.ret(), _ => Tgt::Func(t) },
            (None, Some(i)) => self.callee(i),
            _ => return T::End,
        };
        let sp = self.sp();
        let res = self.call(target, sp, &[], true);
        match res { Some(e) if e.f => T::Ret(None, Some(e)), Some(e) => T::Ret(Some(E::zx(e, self.p)), None), None => T::Ret(None, None) }
    }

    fn ret(&mut self) -> T {
        let f = if self.p == 8 { Some(self.r(XMM)) } else if self.s.fp >= 1 { Some(self.r(FPU + self.s.fp as u32 - 1)) } else { None };
        let a = self.r(0);
        if self.p == 4 { let d = self.r(2); return T::Ret(Some(E::fun("pair", vec![a, d], 8)), f); }
        T::Ret(Some(a), f)
    }

    fn exit(&mut self, i: &Instruction, e: &Exit) -> T {
        let ix = |t: &u32| self.g.index[t];
        match e {
            Exit::Jmp(t) => T::Jmp(ix(t)),
            Exit::Jcc(t, n) => {
                let (t, n) = (ix(t), ix(n));
                let c = match i.mnemonic() {
                    Mnemonic::Jecxz | Mnemonic::Jrcxz => E::bin(Op::Eq, self.r(1), E::c(0, self.p)),
                    Mnemonic::Loop | Mnemonic::Loope | Mnemonic::Loopne => {
                        let v = E::add(self.r(1), E::c(u64::MAX, self.p));
                        self.set(1, v);
                        E::bin(Op::Ne, self.r(1), E::c(0, self.p))
                    }
                    _ => self.cond(i.condition_code()),
                };
                if t == n { T::Jmp(t) } else { T::Br(c, t, n) }
            }
            Exit::Switch { at, to, first, .. } => {
                let l = self.switch_loc(*at);
                T::Switch(self.r(l), to.iter().enumerate().map(|(n, t)| (n as i64 + first, self.g.index[t])).collect(), None)
            }
            Exit::Ret => self.ret(),
            Exit::Tail(t) => self.tail(Some(*t), None),
            Exit::TailInd => self.tail(None, Some(i)),
            Exit::Fall(t) => T::Jmp(ix(t)),
            Exit::End => T::End,
        }
    }

    // ── Which parts of the stack are variables ──

    fn plan(&mut self) -> Vec<Obj> {
        let acc = std::mem::take(&mut self.acc);
        let esc = std::mem::take(&mut self.esc);
        let walked = std::mem::take(&mut self.walked);
        self.slots.clear();
        self.locs.truncate(49);
        // Pieces that overlap belong together.
        let mut spans: Vec<Acc> = acc.clone();
        spans.sort_by_key(|a| (a.off, std::cmp::Reverse(a.w)));
        struct Group { lo: i64, hi: i64, acc: Vec<Acc> }
        let mut groups: Vec<Group> = vec![];
        for a in spans {
            match groups.last_mut() { Some(g) if a.off < g.hi => { g.hi = g.hi.max(a.off + a.w as i64); g.acc.push(a) } _ => groups.push(Group { lo: a.off, hi: a.off + a.w as i64, acc: vec![a] }) }
        }
        let p = self.p as i64;
        #[derive(Clone, Copy, PartialEq)]
        enum C { Var, Mem }
        let mut class = vec![C::Var; groups.len()];
        let mut split = vec![false; groups.len()];
        let mut objs: Vec<Obj> = vec![];
        let is = |g: &Group, hs: &[How]| g.acc.iter().any(|a| hs.contains(&a.how));
        let saved = |g: &Group| is(g, &[How::Save]) && !is(g, &[How::Read, How::Write]);
        for (n, g) in groups.iter().enumerate() {
            if saved(g) { continue; }
            let real: Vec<&Acc> = g.acc.iter().filter(|a| matches!(a.how, How::Read | How::Write)).collect();
            // Written whole every time, or never written: a plain variable.
            let whole = |a: &&Acc| a.off == g.lo && a.off + a.w as i64 == g.hi;
            let writes_ok = g.acc.iter().filter(|a| a.how == How::Write || a.how == How::Push).all(|a| whole(&a));
            let mixed = g.acc.iter().any(|a| (a.off, a.w) != (g.acc[0].off, g.acc[0].w));
            if mixed && !real.iter().any(|a| a.how == How::Read) { continue; }
            if mixed && !(writes_ok && g.hi - g.lo <= 8 && g.acc.iter().any(|a| whole(&a))) { if self.hopeful { split[n] = true; } else { class[n] = C::Mem; } }
        }
        let steps = std::mem::take(&mut self.steps);
        self.before = steps.iter().filter(|(o, s)| steps.get(&(*o + *s)) == Some(s) && groups.iter().any(|g| g.lo == **o && g.hi - g.lo == **s && is(g, &[How::Read]) && is(g, &[How::Write]))).map(|x| (*x.0, *x.0 + *x.1)).collect();
        // `count[c - 'a']`: the compiler folds the 'a' into the address, which then lies outside the frame.
        let bottom = self.bottom;
        for (o, s) in steps.iter().filter(|x| *x.0 < bottom) { if let Some(t) = steps.iter().find(|t| *t.0 >= bottom && t.1 == s && (t.0 - o) % s == 0) { self.before.insert(*o, *t.0); } }
        let (mut esc, mut walked) = (esc, walked);
        for (o, t) in &self.before { esc.remove(o); walked.remove(o); esc.insert(*t); walked.insert(*t); }
        let escv: Vec<i64> = esc.iter().copied().collect();
        for (k, &e) in escv.iter().enumerate() {
            // Two places the program walks to from one side and the other are likely in one list.
            let strong = walked.contains(&e);
            let limit = escv[k + 1..].iter().copied().find(|x| !(strong && walked.contains(x) && x - e < 0x400 && !groups.iter().any(|g| g.lo >= e && g.lo < *x && saved(g)))).unwrap_or(i64::MAX);
            if let Some(o) = objs.last() { if e < o.off + o.size { continue; } }
            let mut end = e;
            let mut n = groups.partition_point(|g| g.hi <= e);
            // The variable at this very address.
            if let Some(g) = groups.get(n) { if g.lo <= e { class[n] = C::Mem; end = g.hi; n += 1; } }
            let direct = end > e;
            let unit = groups.get(n.wrapping_sub(1)).filter(|_| direct).map(|g| g.hi - g.lo).unwrap_or(0);
            while let Some(g) = groups.get(n) {
                if g.lo >= limit || saved(g) || (g.lo >= 0) != (e >= 0) { break; }
                let (r, w) = (is(g, &[How::Read, How::Arg]), is(g, &[How::Write]));
                let pushes = is(g, &[How::Push]);
                // More of the same size right behind: the rest of a list.
                if (strong || unit == 16) && !pushes && g.lo == end && (g.hi - g.lo == unit || unit == 16 && g.hi - g.lo <= 16) { class[n] = C::Mem; end = g.hi; n += 1; continue; }
                // Only read (someone else fills it) or only written (someone else reads it).
                if !pushes && (r != w) && g.lo < e + 0x400 { class[n] = C::Mem; end = g.hi; n += 1; continue; }
                break;
            }
            if strong { if let Some(x) = escv.iter().rev().find(|x| **x > e && **x < limit) { if end <= *x { end = groups.iter().find(|g| g.lo <= *x && *x < g.hi).map(|g| g.hi).unwrap_or(x + 8.max(unit)); while groups.get(n).is_some_and(|g| g.lo < end) { class[n] = C::Mem; n += 1; } } } }
            let stop = groups.get(n).map(|g| g.lo).unwrap_or(if e < 0 { 0 } else { e + p }).min(limit);
            if !direct || strong || end < e { end = stop.min(e + 0x10000).max(end); }
            let lo = if direct { groups.iter().find(|g| g.lo <= e && e < g.hi).map(|g| g.lo).unwrap_or(e).min(e) } else { e };
            objs.push(Obj { off: lo, size: (end - lo).max(1) });
            // Neighbours could belong to the same array: leave them in memory too.
            let mut edge = end;
            while let Some(g) = groups.get(n) {
                if saved(g) || g.lo >= limit || g.lo - edge > 7 || g.lo >= -p || is(g, &[How::Push]) { break; }
                class[n] = C::Mem;
                edge = g.hi;
                n += 1;
            }
        }
        for (n, g) in groups.iter().enumerate() {
            if class[n] == C::Mem {
                if !objs.iter().any(|o| g.lo >= o.off && g.lo < o.off + o.size) { objs.push(Obj { off: g.lo, size: g.hi - g.lo }); }
                continue;
            }
            let mut have: Vec<(i64, u8)> = vec![];
            let real_mix = g.acc.iter().any(|a| a.how == How::Read);
            for a in &g.acc {
                if real_mix && !split[n] && !(a.off == g.lo && a.off + a.w as i64 == g.hi) { continue; }
                if !have.contains(&(a.off, a.w)) { have.push((a.off, a.w)); }
            }
            for (o, w) in have {
                let l = self.locs.len() as u32;
                self.locs.push((Loc::Slot(o), w));
                self.slots.entry(o).or_default().push((w, l));
            }
        }
        objs.sort_by_key(|o| o.off);
        self.given = groups.iter().enumerate().filter(|(n, g)| class[*n] == C::Mem && g.lo > 0 && g.acc.iter().any(|a| a.how == How::Read)).map(|(_, g)| (g.lo, g.acc.iter().filter(|a| a.off == g.lo).map(|a| a.w).max().unwrap_or(4).min(8))).collect();
        // Only their address is used.
        for o in &objs { if o.off >= if p == 8 { 0x28 } else { 4 } && !self.given.iter().any(|g| g.0 == o.off) { self.given.push((o.off, p as u8)); } }
        objs
    }

    // ── Instructions ──

    fn ins(&mut self, i: &Instruction, rest: &[Instruction]) {
        use Mnemonic::*;
        let p = self.p;
        let m = i.mnemonic();
        if !matches!(m, Adc | Sbb) && self.low.is_some() {
            let d = self.low.as_ref().and_then(|l| l.3);
            let touches = d.is_some() && i.op_count() > 0 && i.op0_kind() == OpKind::Register && gpr(i.op0_register()) == d.and_then(gpr);
            if i.rflags_modified() != 0 || touches || m == Call { self.low = None; }
        }
        // Moves of the stack pointer and copies of it are followed separately.
        if matches!(m, Mov | Lea | Add | Sub | And | Inc | Dec) && i.op0_kind() == OpKind::Register && gpr(i.op0_register()).is_some() && i.op0_register().size() == p as usize {
            let mut after = self.s;
            self.ctx.step(i, &mut after, &self.purge, &mut self.info);
            let d = gpr(i.op0_register()).unwrap();
            if d == SP { return; }
            if let Val::Stk(_) = after.r[d] { self.fresh[d] = false; return; }
        }
        // Control and debug registers.
        if m == Mov && (0..2).any(|o| i.op_kind(o) == OpKind::Register && (i.op_register(o).is_cr() || i.op_register(o).is_dr())) { return self.asm(i); }
        match m {
            Nop | Endbr32 | Endbr64 | Fnop | Wait | Cld | Prefetcht0 | Prefetcht1 | Prefetchnta | Prefetchw | Emms | Fnclex | Leave => {}
            Mov => {
                // Registers that belong to the caller are put away and brought back.
                if i.op0_kind() == OpKind::Memory && i.op1_kind() == OpKind::Register && i.op1_register().size() == p as usize {
                    let r = gpr(i.op1_register());
                    if let Some(r) = r.filter(|&r| self.fresh[r] && self.kept(r)) {
                        if let Some(Val::Stk(o)) = gpr(i.memory_base()).map(|b| self.s.r[b]) {
                            if i.memory_index() == Register::None {
                                let v = if matches!(self.s.r[r], Val::Stk(_)) { E::junk(p) } else { self.r(r as u32) };
                                return self.write_slot(o + self.ctx.disp(i), v, How::Save);
                            }
                        }
                    }
                }
                if i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Memory && i.op0_register().size() == p as usize && gpr(i.op0_register()).is_some_and(|r| self.kept(r)) {
                    if let Some(Val::Stk(o)) = gpr(i.memory_base()).map(|b| self.s.r[b]) {
                        let o = o + self.ctx.disp(i);
                        if i.memory_index() == Register::None && self.acc.iter().any(|a| a.off == o && a.how == How::Save) {
                            let v = self.read_slot(o, p, false, How::Restore);
                            return self.set_reg(i.op0_register(), v);
                        }
                    }
                }
                let v = self.rd(i, 1);
                self.wr(i, 0, v);
            }
            Movzx | Movsx | Movsxd | Movbe => {
                let v = self.rd(i, 1);
                let w = self.opw(i, 0);
                let v = if m == Movzx { E::zx(v, w) } else { E::sx(v, w) };
                self.wr(i, 0, v);
            }
            Lea => {
                let a = self.addr(i);
                self.note_escape(&a);
                let w = self.opw(i, 0);
                self.wr(i, 0, E::tr(a, w));
            }
            Push => {
                let sp = self.sp() - p as i64;
                if i.op0_kind() == OpKind::Register {
                    if let Some(r) = gpr(i.op0_register()) {
                        if self.fresh[r] && self.kept(r) {
                            let v = if matches!(self.s.r[r], Val::Stk(_)) { E::junk(p) } else { self.r(r as u32) };
                            return self.write_slot(sp, v, How::Save);
                        }
                        // `push ecx` at the start only makes room for a variable.
                        if self.fresh[r] && !self.gives[r] && matches!(r, 1 | 2) { return; }
                    }
                }
                let v = match i.op0_kind() { OpKind::Register | OpKind::Memory => self.rd(i, 0), _ => E::c(i.immediate(0), p) };
                self.write_slot(sp, E::zx(v, p), How::Push);
            }
            Pop => {
                let sp = self.sp();
                let r = i.op0_register();
                // `pop ecx` is a short way to drop an argument.
                let how = if self.acc.iter().any(|a| a.off == sp && a.how == How::Save) { How::Restore } else { How::Arg };
                let v = self.read_slot(sp, p, false, how);
                if i.op0_kind() == OpKind::Memory { self.wr(i, 0, v) } else { self.set_reg(r, v) }
            }
            Call => self.do_call(i, rest),
            Add => self.arith(i, Op::Add, Fk::Add),
            Sub => self.arith(i, Op::Sub, Fk::Sub),
            And => self.arith(i, Op::And, Fk::Logic),
            Or => {
                if i.op0_kind() == OpKind::Register && i.op1_kind() != OpKind::Register && i.op1_kind() != OpKind::Memory {
                    let w = self.opw(i, 0);
                    if i.immediate(1) & mask(w) == mask(w) { return self.wr(i, 0, E::c(u64::MAX, w)); }
                }
                self.arith(i, Op::Or, Fk::Logic)
            }
            Xor => {
                if i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Register {
                    let (a, b) = (i.op0_register(), i.op1_register());
                    let w = self.opw(i, 0);
                    if a == b {
                        self.flags(Fk::Logic, E::c(0, w), E::c(0, w), Some(E::c(0, w)));
                        return self.wr(i, 0, E::c(0, w));
                    }
                    // The stack guard value is mixed with the stack pointer; nothing the program itself wants.
                    let st = |s: &Self, r| gpr(r).is_some_and(|r| matches!(s.s.r[r], Val::Stk(_)));
                    if st(self, a) || st(self, b) { return self.wr(i, 0, E::junk(w)); }
                }
                self.arith(i, Op::Xor, Fk::Logic)
            }
            Cmp => {
                let a = self.rd(i, 0);
                let b = self.rd(i, 1);
                if p == 4 && a.w == 4 && rest.iter().take(3).any(|x| x.mnemonic() == Sbb) { let (x, y) = (self.fixed(a.clone()), self.fixed(b.clone())); self.low = Some((x, y, Op::Sub, None)); }
                self.flags(Fk::Sub, a, b, None);
            }
            Test => {
                let a = self.rd(i, 0);
                let b = self.rd(i, 1);
                let r = E::bin(Op::And, a, b);
                self.flags(Fk::Logic, r.clone(), E::c(0, r.w), Some(r));
            }
            Inc | Dec => {
                let a = self.rd(i, 0);
                let one = E::c(1, a.w);
                let op = if m == Inc { Op::Add } else { Op::Sub };
                if i.has_lock_prefix() { return self.locked(i, op, one); }
                let r = self.name(E::bin(op, a.clone(), one.clone()));
                self.flags(if m == Inc { Fk::Add } else { Fk::Sub }, a, one, Some(r.clone()));
                self.wr(i, 0, r);
            }
            Neg => {
                let a = self.rd(i, 0);
                let r = self.name(E::un(Un::Neg, a.clone()));
                self.flags(Fk::Sub, E::c(0, a.w), a, Some(r.clone()));
                self.wr(i, 0, r);
            }
            Not => { let a = self.rd(i, 0); self.wr(i, 0, E::un(Un::Not, a)); }
            Adc | Sbb => {
                let a = self.rd(i, 0);
                let b = self.rd(i, 1);
                let c = self.carry();
                let c = { let t = self.tmp(1); self.set(t, c); self.r(t) };
                let w = a.w;
                if let (Some((x, y, op, d)), 4, 4) = (self.low.take(), p, w) {
                    if (op == Op::Add) == (m == Adc) && !(m == Sbb && a == b) {
                        let (big, small) = (two(a, x), two(b, y));
                        let (big, small) = (self.name(big), self.name(small));
                        let v = self.name(E::bin(op, big.clone(), small.clone()));
                        // The lower half went to a register just before: it is part of the same number.
                        if let Some(d) = d { if d != i.op0_register() { self.set_reg(d, E::tr(v.clone(), 4)); } }
                        let hi = E::tr(E::bin(Op::Shr, v, E::c(32, 1)), 4);
                        let hi = self.name(hi);
                        self.flags(if m == Adc { Fk::Add } else { Fk::Wide }, big, small, Some(hi.clone()));
                        return self.wr(i, 0, hi);
                    }
                }
                if m == Sbb && a == b { let r = E::un(Un::Neg, E::zx(c.clone(), w)); self.flags(Fk::Logic, r.clone(), E::c(0, w), Some(r.clone())); return self.wr(i, 0, r); }
                let v = if m == Adc { E::add(E::add(a.clone(), b.clone()), E::zx(c.clone(), w)) } else { E::bin(Op::Sub, E::bin(Op::Sub, a.clone(), b.clone()), E::zx(c.clone(), w)) };
                let r = self.name(v);
                self.flags(if m == Adc { Fk::Adc } else { Fk::Sbb }, a, b, Some(E::fun("with", vec![r.clone(), c], w)));
                self.wr(i, 0, r);
            }
            Shl | Sal | Shr | Sar => {
                let a = self.rd(i, 0);
                let n = match i.op1_kind() { OpKind::Register => self.reg(Register::CL), _ => E::c(i.immediate(1) & if a.w == 8 { 63 } else { 31 }, 1) };
                let (op, k) = match m { Shr => (Op::Shr, Fk::Shr), Sar => (Op::Sar, Fk::Shr), _ => (Op::Shl, Fk::Shl) };
                let r = self.name(E::bin(op, a.clone(), n.clone()));
                self.flags(k, a, n, Some(r.clone()));
                self.wr(i, 0, r);
            }
            Rol | Ror => {
                let a = self.rd(i, 0);
                let n = match i.op1_kind() { OpKind::Register => self.reg(Register::CL), _ => E::c(i.immediate(1), 1) };
                let w = a.w;
                let f = match (m, w) { (Rol, 8) => "_rotl64", (Rol, 4) => "_rotl", (Rol, 2) => "_rotl16", (Rol, _) => "_rotl8", (_, 8) => "_rotr64", (_, 4) => "_rotr", (_, 2) => "_rotr16", _ => "_rotr8" };
                self.wr(i, 0, E::fun(f, vec![a, n], w));
            }
            Shld | Shrd => {
                let a = self.rd(i, 0);
                let b = self.rd(i, 1);
                let w = a.w;
                let n = match i.op2_kind() { OpKind::Register => self.reg(Register::CL), _ => E::c(i.immediate(2), 1) };
                let v = match n.as_c() {
                    Some(c) if c > 0 && c < w as u64 * 8 => {
                        let inv = E::c(w as u64 * 8 - c, 1);
                        if m == Shld { E::bin(Op::Or, E::bin(Op::Shl, a, n), E::bin(Op::Shr, b, inv)) } else { E::bin(Op::Or, E::bin(Op::Shr, a, n), E::bin(Op::Shl, b, inv)) }
                    }
                    _ => return self.asm(i),
                };
                self.flags(Fk::Other, E::junk(w), E::junk(w), None);
                self.wr(i, 0, v);
            }
            Imul if i.op_count() >= 2 => {
                let (a, b) = if i.op_count() == 3 { (self.rd(i, 1), self.rd(i, 2)) } else { (self.rd(i, 0), self.rd(i, 1)) };
                let r = self.name(E::bin(Op::Mul, a, b));
                self.flags(Fk::Other, r.clone(), E::c(0, r.w), Some(r.clone()));
                self.wr(i, 0, r);
            }
            Imul | Mul => {
                let b = self.rd(i, 0);
                let w = b.w;
                let a = E::tr(self.r(0), w);
                self.flags(Fk::Other, E::junk(w), E::junk(w), None);
                if w == 1 {
                    let (x, y) = if m == Mul { (E::zx(a, 2), E::zx(b, 2)) } else { (E::sx(a, 2), E::sx(b, 2)) };
                    return self.set_reg(Register::AX, E::bin(Op::Mul, x, y));
                }
                let hi = self.name(E::bin(if m == Mul { Op::MulHu } else { Op::MulHs }, a.clone(), b.clone()));
                let lo = self.name(E::bin(Op::Mul, a, b));
                let (ra, rd) = self.ax_dx(w);
                self.set_reg(ra, lo);
                self.set_reg(rd, hi);
            }
            Div | Idiv => {
                let b = self.rd(i, 0);
                let w = b.w;
                self.flags(Fk::Other, E::junk(w), E::junk(w), None);
                if w == 1 {
                    let ax = self.reg(Register::AX);
                    let (q, r) = if m == Div { (Op::DivU, Op::ModU) } else { (Op::DivS, Op::ModS) };
                    let b = if m == Div { E::zx(b, 2) } else { E::sx(b, 2) };
                    let (q, r) = (self.name(E::tr(E::bin(q, ax.clone(), b.clone()), 1)), self.name(E::tr(E::bin(r, ax, b), 1)));
                    self.set_reg(Register::AL, q);
                    return self.set_reg(Register::AH, r);
                }
                let (ra, rd) = self.ax_dx(w);
                let (lo, hi) = (self.reg(ra), self.reg(rd));
                let (qn, rn) = if m == Div { ("udiv", "umod") } else { ("sdiv", "smod") };
                let q = self.name(E::fun(qn, vec![hi.clone(), lo.clone(), b.clone()], w));
                let r = self.name(E::fun(rn, vec![hi, lo, b], w));
                self.set_reg(ra, q);
                self.set_reg(rd, r);
            }
            Cbw => { let v = self.reg(Register::AL); self.set_reg(Register::AX, E::sx(v, 2)); }
            Cwde => { let v = self.reg(Register::AX); self.set_reg(Register::EAX, E::sx(v, 4)); }
            Cdqe => { let v = self.reg(Register::EAX); self.set_reg(Register::RAX, E::sx(v, 8)); }
            Cwd => { let v = self.reg(Register::AX); self.set_reg(Register::DX, E::bin(Op::Sar, v, E::c(15, 1))); }
            Cdq => { let v = self.reg(Register::EAX); self.set_reg(Register::EDX, E::bin(Op::Sar, v, E::c(31, 1))); }
            Cqo => { let v = self.reg(Register::RAX); self.set_reg(Register::RDX, E::bin(Op::Sar, v, E::c(63, 1))); }
            Xchg => {
                if i.op0_kind() == OpKind::Memory || i.op1_kind() == OpKind::Memory {
                    let (mo, ro) = if i.op0_kind() == OpKind::Memory { (0, 1) } else { (1, 0) };
                    let _ = mo;
                    let v = self.rd(i, ro);
                    let w = v.w;
                    let a = self.addr(i);
                    self.note_escape(&a);
                    let n = match w { 1 => "_InterlockedExchange8", 2 => "_InterlockedExchange16", 8 => "_InterlockedExchange64", _ => "_InterlockedExchange" };
                    let r = self.name(E::fun(n, vec![a, v], w));
                    return self.wr(i, ro, r);
                }
                if i.op0_register() == i.op1_register() { return; }
                let (a, b) = (self.rd(i, 0), self.rd(i, 1));
                let t = { let t = self.tmp(a.w); self.set(t, a); self.r(t) };
                self.wr(i, 0, b);
                self.wr(i, 1, t);
            }
            Xadd => {
                let v = self.rd(i, 1);
                let w = v.w;
                if i.op0_kind() != OpKind::Memory { return self.asm(i); }
                let a = self.addr(i);
                self.note_escape(&a);
                let n = match w { 1 => "_InterlockedExchangeAdd8", 2 => "_InterlockedExchangeAdd16", 8 => "_InterlockedExchangeAdd64", _ => "_InterlockedExchangeAdd" };
                let r = self.name(E::fun(n, vec![a, v.clone()], w));
                let v = self.name(v);
                self.flags(Fk::Add, r.clone(), v, None);
                self.wr(i, 1, r);
            }
            Cmpxchg if i.op0_kind() == OpKind::Memory => {
                let v = self.rd(i, 1);
                let w = v.w;
                let a = self.addr(i);
                self.note_escape(&a);
                let (ra, _) = self.ax_dx(w);
                let old = self.reg(ra);
                let old = { let t = self.tmp(w); self.set(t, old); self.r(t) };
                let n = match w { 1 => "_InterlockedCompareExchange8", 2 => "_InterlockedCompareExchange16", 8 => "_InterlockedCompareExchange64", _ => "_InterlockedCompareExchange" };
                let r = self.name(E::fun(n, vec![a, v, old.clone()], w));
                self.flags(Fk::Sub, r.clone(), old, None);
                self.set_reg(ra, r);
            }
            Bt | Bts | Btr | Btc => {
                if i.op0_kind() == OpKind::Memory && i.op1_kind() == OpKind::Register || i.has_lock_prefix() { return self.asm(i); }
                let a = self.rd(i, 0);
                let w = a.w;
                let n = self.rd(i, 1);
                let n = E::tr(E::bin(Op::And, n, E::c(w as u64 * 8 - 1, w)), 1);
                let a = self.name(a);
                let n = self.name(n);
                self.flags(Fk::Bit, a.clone(), n.clone(), None);
                if m != Bt {
                    let bit = E::bin(Op::Shl, E::c(1, w), n);
                    let v = match m { Bts => E::bin(Op::Or, a, bit), Btr => E::bin(Op::And, a, E::un(Un::Not, bit)), _ => E::bin(Op::Xor, a, bit) };
                    self.wr(i, 0, v);
                }
            }
            Bsf | Bsr | Tzcnt | Lzcnt | Popcnt => {
                let a = self.rd(i, 1);
                let w = a.w;
                let n = match m { Bsf => "bit_scan_forward", Bsr => "bit_scan_reverse", Tzcnt => "_tzcnt_u32", Lzcnt => "__lzcnt", _ => "__popcnt" };
                let n = if w == 8 { match m { Tzcnt => "_tzcnt_u64", Lzcnt => "__lzcnt64", Popcnt => "__popcnt64", _ => n } } else { n };
                self.flags(Fk::Logic, a.clone(), E::c(0, w), Some(a.clone()));
                self.wr(i, 0, E::fun(n, vec![a], w));
            }
            Bswap => { let a = self.rd(i, 0); let w = a.w; self.wr(i, 0, E::fun(if w == 8 { "_byteswap_uint64" } else { "_byteswap_ulong" }, vec![a], w)); }
            // Hands over to the Windows kernel; eax says which service is wanted.
            Syscall => {
                let n = self.reg(Register::EAX);
                let r = self.name(E::fun("__syscall", vec![n], 4));
                self.set_reg(Register::EAX, r);
                for r in [1u32, 11] { self.set(r, E::junk(p)); }
                self.flags(Fk::Other, E::junk(4), E::junk(4), None);
            }
            Cpuid | Rdtscp | Xgetbv => self.asm(i),
            Rdtsc => {
                let r = self.name(E::fun("__rdtsc", vec![], 8));
                self.set_reg(Register::EAX, E::tr(r.clone(), 4));
                self.set_reg(Register::EDX, E::tr(E::bin(Op::Shr, r, E::c(32, 1)), 4));
            }
            Pause => self.emit(S::Eff(E::fun("_mm_pause", vec![], 0))),
            Mfence | Lfence | Sfence => self.emit(S::Eff(E::fun(match m { Mfence => "_mm_mfence", Lfence => "_mm_lfence", _ => "_mm_sfence" }, vec![], 0))),
            Int3 => self.emit(S::Eff(E::fun("__debugbreak", vec![], 0))),
            Int => {
                if i.immediate8() == 0x29 { let v = self.reg(Register::ECX); self.emit(S::Eff(E::fun("__fastfail", vec![v], 0))) } else if i.immediate8() == 0x2e {
                    let n = self.reg(Register::EAX);
                    let r = self.name(E::fun("__syscall", vec![n], 4));
                    self.set_reg(Register::EAX, r);
                } else { self.asm(i) }
            }
            Lahf => { let f = E::fun("ah_flags", vec![self.r(FLAGS)], 1); self.set_reg(Register::AH, f); }
            Fnstsw if i.op0_kind() == OpKind::Register => { let f = E::fun("ah_flags", vec![self.r(FPSW)], 1); self.set_reg(Register::AH, f); }
            Sahf | Pushfd | Pushfq | Popfd | Popfq => self.asm(i),
            Movsb | Movsw | Movsd | Movsq | Stosb | Stosw | Stosd | Stosq | Scasb if i.is_string_instruction() => self.string(i),
            _ if (Cmova as u32..=Cmovs as u32).contains(&(m as u32)) && i.condition_code() != ConditionCode::None => {
                let b = self.rd(i, 1);
                let a = self.rd(i, 0);
                let (w, c) = (a.w, self.cond(i.condition_code()));
                self.wr(i, 0, E::new(K::Sel(Box::new(c), Box::new(b), Box::new(a)), w));
            }
            _ if i.condition_code() != ConditionCode::None && i.op_count() == 1 => { let c = self.cond(i.condition_code()); self.wr(i, 0, c); }
            _ => { if !self.sse(i) && !self.fpu(i) { self.asm(i) } }
        }
    }

    /// Registers a function must give back unchanged.
    fn kept(&self, r: usize) -> bool { if self.p == 8 { matches!(r, 3 | 5 | 6 | 7 | 12..=15) } else { matches!(r, 3 | 5 | 6 | 7) } }

    fn ax_dx(&self, w: u8) -> (Register, Register) {
        match w { 1 => (Register::AL, Register::AH), 2 => (Register::AX, Register::DX), 4 => (Register::EAX, Register::EDX), _ => (Register::RAX, Register::RDX) }
    }

    fn string(&mut self, i: &Instruction) {
        use Mnemonic::*;
        let p = self.p;
        let w: u8 = match i.mnemonic() { Movsb | Stosb | Scasb => 1, Movsw | Stosw => 2, Movsd | Stosd => 4, _ => 8 };
        let (di, si, cx, ax) = if p == 8 { (Register::RDI, Register::RSI, Register::RCX, Register::RAX) } else { (Register::EDI, Register::ESI, Register::ECX, Register::EAX) };
        let rep = i.has_rep_prefix() || i.has_repne_prefix();
        let mov = matches!(i.mnemonic(), Movsb | Movsw | Movsd | Movsq);
        let d = self.reg(di);
        let d = self.name(d);
        if i.mnemonic() == Scasb {
            if !i.has_repne_prefix() { return self.asm(i); }
            // The old way to measure a text.
            let n = self.name(E::fun("strlen", vec![d.clone()], p));
            let n1 = E::add(n, E::c(1, p));
            let c = self.reg(cx);
            self.set_reg(cx, E::bin(Op::Sub, c, n1.clone()));
            return self.set_reg(di, E::add(d, n1));
        }
        if !rep {
            let v = if mov { let s = self.reg(si); let s = self.name(s); let v = self.load(s.clone(), w, false); self.set_reg(si, E::add(s, E::c(w as u64, p))); v } else { let a = self.reg(ax); E::tr(a, w) };
            self.store(d.clone(), v);
            return self.set_reg(di, E::add(d, E::c(w as u64, p)));
        }
        let c = self.reg(cx);
        let c = self.name(c);
        let bytes = E::bin(Op::Mul, c.clone(), E::c(w as u64, p));
        if mov {
            let s = self.reg(si);
            let s = self.name(s);
            self.emit(S::Eff(E::fun("memcpy", vec![d.clone(), s.clone(), bytes.clone()], 0)));
            self.set_reg(si, E::add(s, bytes.clone()));
        } else {
            let v = self.reg(ax);
            self.emit(S::Eff(E::fun(match w { 1 => "__stosb", 2 => "__stosw", 4 => "__stosd", _ => "__stosq" }, vec![d.clone(), E::tr(v, w), c], 0)));
        }
        self.set_reg(di, E::add(d, bytes));
        self.set_reg(cx, E::c(0, p));
    }

    // ── Floating point ──

    fn fset(&mut self, r: Register, v: E) { self.scalar[r.number() & 15] = true; self.set_reg(r, v); }

    fn sse(&mut self, i: &Instruction) -> bool {
        use Mnemonic::*;
        let m = i.mnemonic();
        let r0 = i.op0_register();
        let n0 = i.op_count() > 0 && i.op0_kind() == OpKind::Register;
        let sw = scalar_size(i);
        let was_scalar = n0 && r0.is_xmm() && (i.op1_kind() == OpKind::Memory || i.op1_kind() == OpKind::Register && i.op1_register().is_xmm() && self.scalar[i.op1_register().number() & 15]);
        if n0 && r0.is_xmm() { self.scalar[r0.number() & 15] = false; }
        match m {
            Movss | Movsd => {
                if i.op0_kind() == OpKind::Memory { let v = self.frd(i, 1, sw); self.wr(i, 0, v); }
                else if i.op1_kind() == OpKind::Memory { let v = self.frd(i, 1, sw); self.fset(r0, v); }
                else { let v = self.frd(i, 1, sw); let o = self.reg(r0); self.set_reg(r0, E::new(K::Ins(0, Box::new(o), Box::new(v)), 16)); }
            }
            Movaps | Movups | Movapd | Movupd | Movdqa | Movdqu | Lddqu | Movntdq | Movntps => {
                let s = i.op1_kind() == OpKind::Register && self.scalar[i.op1_register().number() & 15];
                let v = self.rd(i, 1);
                self.wr(i, 0, v);
                if n0 { self.scalar[r0.number() & 15] = s; }
            }
            Movd | Movq => {
                let w = if m == Movq { 8 } else { 4 };
                if n0 && r0.is_xmm() {
                    let v = if i.op1_kind() == OpKind::Memory { self.mem(i, w, false) } else { let v = self.reg(i.op1_register()); E::tr(v, w) };
                    self.fset(r0, v);
                } else {
                    let v = self.reg(i.op1_register());
                    self.wr(i, 0, E::tr(v, w));
                }
            }
            Movlps | Movlpd | Movhps | Movhpd if i.op0_kind() == OpKind::Memory => {
                let v = self.reg(i.op1_register());
                let v = if matches!(m, Movhps | Movhpd) { E::fun("_mm_srli_si128", vec![v, E::c(8, 4)], 16) } else { v };
                self.wr(i, 0, E::tr(v, 8));
            }
            Movlps | Movlpd if i.op1_kind() == OpKind::Memory => { let v = self.mem(i, 8, false); let o = self.reg(r0); self.set_reg(r0, E::new(K::Ins(0, Box::new(o), Box::new(v)), 16)); }
            Movhps | Movhpd if i.op1_kind() == OpKind::Memory => { let v = self.mem(i, 8, false); let o = self.reg(r0); self.set_reg(r0, E::fun("_mm_unpacklo_epi64", vec![o, E::zx(v, 16)], 16)); }
            Addss | Addsd | Subss | Subsd | Mulss | Mulsd | Divss | Divsd => {
                let (a, b) = (self.frd(i, 0, sw), self.frd(i, 1, sw));
                let op = match m { Addss | Addsd => Op::FAdd, Subss | Subsd => Op::FSub, Mulss | Mulsd => Op::FMul, _ => Op::FDiv };
                self.fset(r0, E::bin(op, a, b));
            }
            Minss | Minsd | Maxss | Maxsd => {
                let (a, b) = (self.frd(i, 0, sw), self.frd(i, 1, sw));
                let c = E::bin(if matches!(m, Minss | Minsd) { Op::FLt } else { Op::FGt }, a.clone(), b.clone());
                self.fset(r0, E::new(K::Sel(Box::new(c), Box::new(a), Box::new(b)), sw).fl());
            }
            Sqrtss | Sqrtsd => { let a = self.frd(i, 1, sw); self.fset(r0, E::fun(if sw == 4 { "sqrtf" } else { "sqrt" }, vec![a], sw).fl()); }
            Comiss | Comisd | Ucomiss | Ucomisd => { let (a, b) = (self.frd(i, 0, sw), self.frd(i, 1, sw)); self.flags(Fk::Float, a, b, None); }
            Cvtsi2ss | Cvtsi2sd => { let v = self.rd(i, 1); self.fset(r0, E::conv(Un::I2F, v, if m == Cvtsi2ss { 4 } else { 8 })); }
            Cvttss2si | Cvttsd2si => { let v = self.frd(i, 1, sw); let w = self.opw(i, 0); self.set_reg(r0, E::conv(Un::F2I, v, w)); }
            Cvtss2si | Cvtsd2si => { let v = self.frd(i, 1, sw); let w = self.opw(i, 0); self.set_reg(r0, E::fun(if w == 8 { "llrint" } else { "lrint" }, vec![E::conv(Un::F2F, v, 8)], w)); }
            Cvtss2sd => { let v = self.frd(i, 1, 4); self.fset(r0, E::conv(Un::F2F, v, 8)); }
            Cvtsd2ss => { let v = self.frd(i, 1, 8); self.fset(r0, E::conv(Un::F2F, v, 4)); }
            // Also used for single numbers, right after one was put in the register.
            Cvtps2pd if was_scalar => { let v = self.frd(i, 1, 4); self.fset(r0, E::conv(Un::F2F, v, 8)); }
            Cvtpd2ps if was_scalar && i.op1_kind() == OpKind::Register => { let v = self.frd(i, 1, 8); self.fset(r0, E::conv(Un::F2F, v, 4)); }
            Cvtdq2pd if was_scalar && i.op1_kind() == OpKind::Register => { let v = self.reg(i.op1_register()); self.fset(r0, E::conv(Un::I2F, E::tr(v, 4), 8)); }
            Cvtdq2ps if was_scalar && i.op1_kind() == OpKind::Register => { let v = self.reg(i.op1_register()); self.fset(r0, E::conv(Un::I2F, E::tr(v, 4), 4)); }
            Xorps | Xorpd | Pxor if i.op1_kind() == OpKind::Register && i.op1_register() == r0 => { self.fset(r0, E::c(0, 16)); }
            Xorps | Xorpd | Andps | Andpd if i.op1_kind() == OpKind::Memory && self.sign_mask(i).is_some() => {
                let (w, neg) = self.sign_mask(i).unwrap();
                let a = self.frd(i, 0, w);
                self.fset(r0, if neg { E::un(Un::FNeg, a) } else { E::fun(if w == 4 { "fabsf" } else { "fabs" }, vec![a], w).fl() });
            }
            Movmskps | Movmskpd | Pmovmskb => { let v = self.reg(i.op1_register()); self.set_reg(r0, E::fun(match m { Movmskps => "_mm_movemask_ps", Movmskpd => "_mm_movemask_pd", _ => "_mm_movemask_epi8" }, vec![v], self.opw(i, 0))); }
            _ => {
                let Some(n) = packed(m) else { return false };
                if !n0 || !r0.is_xmm() || i.op1_kind() == OpKind::Register && !i.op1_register().is_xmm() { return false; }
                let w = if i.op1_kind() == OpKind::Memory { i.memory_size().size() as u8 } else { 16 };
                if w != 16 && w != 0 && i.op1_kind() == OpKind::Memory { return false; }
                let two = matches!(m, Pshufd | Pshuflw | Pshufhw | Cvtdq2ps | Cvtps2dq | Cvttps2dq | Cvtdq2pd | Cvtps2pd | Cvtpd2ps | Sqrtps | Sqrtpd);
                let mut a = vec![];
                if !two { a.push(self.reg(r0)); }
                if matches!(i.op1_kind(), OpKind::Register | OpKind::Memory) { a.push(self.rd(i, 1)); } else { a.push(E::c(i.immediate(1), 4)); }
                if i.op_count() == 3 { a.push(E::c(i.immediate(2), 4)); }
                self.set_reg(r0, E::fun(n, a, 16));
            }
        }
        true
    }

    /// `xorps x, [80000000...]` changes the sign, `andps x, [7fffffff...]` drops it.
    fn sign_mask(&self, i: &Instruction) -> Option<(u8, bool)> {
        let img = &self.ctx.a.img;
        let r = img.va_to_rva(i.memory_displacement64())?;
        if i.memory_index() != Register::None || !(i.is_ip_rel_memory_operand() || i.memory_base() == Register::None) || img.section_of(r)?.write { return None; }
        let v = u64::from_le_bytes(img.slice(r, 8).try_into().ok()?);
        let x = matches!(i.mnemonic(), Mnemonic::Xorps | Mnemonic::Xorpd);
        match (v, x) { (0x8000_0000_0000_0000, true) => Some((8, true)), (0x8000_0000_8000_0000, true) => Some((4, true)), (0x7fff_ffff_ffff_ffff, false) => Some((8, false)), (0x7fff_ffff_7fff_ffff, false) => Some((4, false)), _ => None }
    }

    /// The old floating point unit, still used by 32-bit programs to return numbers.
    fn fpu(&mut self, i: &Instruction) -> bool {
        use Mnemonic::*;
        let m = i.mnemonic();
        let top = self.s.fp as i32;
        let st = |k: i32| FPU + (top - 1 - k).clamp(0, 15) as u32;
        let new = FPU + top.clamp(0, 15) as u32;
        let mem = i.op_count() > 0 && i.op0_kind() == OpKind::Memory;
        let mw = if mem { i.memory_size().size() as u8 } else { 0 };
        if mw == 10 { return false; }
        let sti = |r: Register| r.number() as i32;
        match m {
            Fld if mem => { let v = self.mem(i, mw, true); self.set(new, E::conv(Un::F2F, v, 8)); }
            Fld => { let v = self.r(st(sti(i.op0_register()))); self.set(new, v); }
            Fld1 => self.set(new, E::c(1f64.to_bits(), 8).fl()),
            Fldz => self.set(new, E::c(0, 8).fl()),
            Fldpi => self.set(new, E::c(std::f64::consts::PI.to_bits(), 8).fl()),
            Fild => { let v = self.mem(i, mw, false); self.set(new, E::conv(Un::I2F, v, 8)); }
            Fst | Fstp if mem => { let v = self.r(st(0)); self.wr(i, 0, E::conv(Un::F2F, v, mw)); }
            Fst | Fstp => { let k = sti(i.op0_register()); if k != 0 { let v = self.r(st(0)); self.set(st(k), v); } }
            Fistp | Fist | Fisttp if mem => {
                let v = self.r(st(0));
                self.wr(i, 0, if m == Fisttp { E::conv(Un::F2I, v, mw) } else { E::fun(if mw == 8 { "llrint" } else { "lrint" }, vec![v], mw) });
            }
            Fchs => { let v = self.r(st(0)); self.set(st(0), E::un(Un::FNeg, v)); }
            Fabs => { let v = self.r(st(0)); self.set(st(0), E::fun("fabs", vec![v], 8).fl()); }
            Fsqrt => { let v = self.r(st(0)); self.set(st(0), E::fun("sqrt", vec![v], 8).fl()); }
            Fsin | Fcos => { let v = self.r(st(0)); self.set(st(0), E::fun(if m == Fsin { "sin" } else { "cos" }, vec![v], 8).fl()); }
            Fxch => { let k = if i.op_count() > 1 { sti(i.op1_register()) } else { 1 }; let (a, b) = (self.r(st(0)), self.r(st(k))); let t = self.tmp(8); self.set(t, a); self.set(st(0), b); let t = self.r(t).fl(); self.set(st(k), t); }
            Fadd | Fsub | Fsubr | Fmul | Fdiv | Fdivr | Faddp | Fsubp | Fsubrp | Fmulp | Fdivp | Fdivrp | Fiadd | Fisub | Fisubr | Fimul | Fidiv | Fidivr => {
                let (d, a, b) = if mem {
                    let int = matches!(m, Fiadd | Fisub | Fisubr | Fimul | Fidiv | Fidivr);
                    let v = self.mem(i, mw, !int);
                    (st(0), self.r(st(0)), E::conv(if int { Un::I2F } else { Un::F2F }, v, 8))
                } else { let (x, y) = (sti(i.op0_register()), sti(i.op1_register())); (st(x), self.r(st(x)), self.r(st(y))) };
                let (op, rev) = match m { Fadd | Faddp | Fiadd => (Op::FAdd, false), Fmul | Fmulp | Fimul => (Op::FMul, false), Fsub | Fsubp | Fisub => (Op::FSub, false), Fsubr | Fsubrp | Fisubr => (Op::FSub, true), Fdiv | Fdivp | Fidiv => (Op::FDiv, false), _ => (Op::FDiv, true) };
                self.set(d, if rev { E::bin(op, b, a) } else { E::bin(op, a, b) });
            }
            Fcomi | Fcomip | Fucomi | Fucomip => { let k = sti(i.op1_register()); let (a, b) = (self.r(st(0)), self.r(st(k))); self.flags(Fk::Float, a, b, None); }
            Fcom | Fcomp | Fucom | Fucomp if i.op_count() == 1 || mem => { let a = self.r(st(0)); let b = if mem { let v = self.mem(i, mw, true); E::conv(Un::F2F, v, 8) } else { self.r(st(sti(i.op0_register()))) }; self.set(FPSW, E::new(K::Fl(Fk::Float, Box::new(a), Box::new(b), None), 0)); }
            Fcom | Fcomp | Fucom | Fucomp | Fcompp | Fucompp => { let k = if i.op_count() > 1 { sti(i.op1_register()) } else { 1 }; let (a, b) = (self.r(st(0)), self.r(st(k))); self.set(FPSW, E::new(K::Fl(Fk::Float, Box::new(a), Box::new(b), None), 0)); }
            Ftst => { let a = self.r(st(0)); self.set(FPSW, E::new(K::Fl(Fk::Float, Box::new(a), Box::new(E::c(0, 8).fl()), None), 0)); }
            Fldcw | Fnstcw | Fninit => {}
            _ => return false,
        }
        true
    }
}

/// Two 32-bit halves as one number.
pub fn two(hi: E, lo: E) -> E { E::bin(Op::Or, E::bin(Op::Shl, E::zx(hi, 8), E::c(32, 1)), E::zx(lo, 8)) }

/// After a call to something unknown: is its result picked up as floating point?
fn uses_xmm0(rest: &[Instruction]) -> bool {
    let mut f = InstructionInfoFactory::new();
    for i in rest.iter().take(8) {
        if matches!(i.mnemonic(), Mnemonic::Call) { return false; }
        for u in f.info(i).used_registers() {
            let read = matches!(u.access(), OpAccess::Read | OpAccess::ReadWrite | OpAccess::CondRead | OpAccess::ReadCondWrite);
            if gpr(u.register()) == Some(0) && read { return false; }
            if u.register() == Register::XMM0 { return read && !matches!(i.mnemonic(), Mnemonic::Xorps | Mnemonic::Pxor | Mnemonic::Xorpd); }
        }
    }
    false
}
/// 32-bit: is edx read before anything else is put there? Then the answer had 64 bits.
fn reads_edx(rest: &[Instruction]) -> bool {
    let mut f = InstructionInfoFactory::new();
    for i in rest.iter().take(8) {
        if matches!(i.mnemonic(), Mnemonic::Call) { return false; }
        let same = i.mnemonic() == Mnemonic::Xor && i.op0_register() == i.op1_register();
        let (mut r, mut w) = (false, false);
        for u in f.info(i).used_registers() {
            if gpr(u.register()) != Some(2) { continue; }
            match u.access() { OpAccess::Read | OpAccess::CondRead => r = true, OpAccess::ReadWrite | OpAccess::ReadCondWrite => { r = true; w = true } OpAccess::Write | OpAccess::CondWrite => w = true, _ => {} }
        }
        if r && !same { return true; }
        if w { return false; }
    }
    false
}

/// Instructions that work on several numbers at once, by their C names.
fn packed(m: Mnemonic) -> Option<&'static str> {
    use Mnemonic::*;
    Some(match m {
        Paddb => "_mm_add_epi8", Paddw => "_mm_add_epi16", Paddd => "_mm_add_epi32", Paddq => "_mm_add_epi64",
        Psubb => "_mm_sub_epi8", Psubw => "_mm_sub_epi16", Psubd => "_mm_sub_epi32", Psubq => "_mm_sub_epi64",
        Pmulld => "_mm_mullo_epi32", Pmullw => "_mm_mullo_epi16", Pmuludq => "_mm_mul_epu32", Pmulhw => "_mm_mulhi_epi16", Pmulhuw => "_mm_mulhi_epu16", Pmaddwd => "_mm_madd_epi16", Psadbw => "_mm_sad_epu8",
        Pand => "_mm_and_si128", Pandn => "_mm_andnot_si128", Por => "_mm_or_si128", Pxor => "_mm_xor_si128",
        Pcmpeqb => "_mm_cmpeq_epi8", Pcmpeqw => "_mm_cmpeq_epi16", Pcmpeqd => "_mm_cmpeq_epi32", Pcmpgtb => "_mm_cmpgt_epi8", Pcmpgtw => "_mm_cmpgt_epi16", Pcmpgtd => "_mm_cmpgt_epi32",
        Pminub => "_mm_min_epu8", Pmaxub => "_mm_max_epu8", Pminsw => "_mm_min_epi16", Pmaxsw => "_mm_max_epi16", Pminsd => "_mm_min_epi32", Pmaxsd => "_mm_max_epi32", Pminud => "_mm_min_epu32", Pmaxud => "_mm_max_epu32",
        Punpcklbw => "_mm_unpacklo_epi8", Punpcklwd => "_mm_unpacklo_epi16", Punpckldq => "_mm_unpacklo_epi32", Punpcklqdq => "_mm_unpacklo_epi64",
        Punpckhbw => "_mm_unpackhi_epi8", Punpckhwd => "_mm_unpackhi_epi16", Punpckhdq => "_mm_unpackhi_epi32", Punpckhqdq => "_mm_unpackhi_epi64",
        Packsswb => "_mm_packs_epi16", Packssdw => "_mm_packs_epi32", Packuswb => "_mm_packus_epi16",
        Pshufd => "_mm_shuffle_epi32", Pshuflw => "_mm_shufflelo_epi16", Pshufhw => "_mm_shufflehi_epi16", Pshufb => "_mm_shuffle_epi8", Palignr => "_mm_alignr_epi8",
        Psllw => "_mm_slli_epi16", Pslld => "_mm_slli_epi32", Psllq => "_mm_slli_epi64", Pslldq => "_mm_slli_si128", Psrlw => "_mm_srli_epi16", Psrld => "_mm_srli_epi32", Psrlq => "_mm_srli_epi64", Psrldq => "_mm_srli_si128", Psraw => "_mm_srai_epi16", Psrad => "_mm_srai_epi32",
        Addps => "_mm_add_ps", Addpd => "_mm_add_pd", Subps => "_mm_sub_ps", Subpd => "_mm_sub_pd", Mulps => "_mm_mul_ps", Mulpd => "_mm_mul_pd", Divps => "_mm_div_ps", Divpd => "_mm_div_pd",
        Minps => "_mm_min_ps", Minpd => "_mm_min_pd", Maxps => "_mm_max_ps", Maxpd => "_mm_max_pd", Sqrtps => "_mm_sqrt_ps", Sqrtpd => "_mm_sqrt_pd",
        Andps => "_mm_and_ps", Andpd => "_mm_and_pd", Andnps => "_mm_andnot_ps", Andnpd => "_mm_andnot_pd", Orps => "_mm_or_ps", Orpd => "_mm_or_pd", Xorps => "_mm_xor_ps", Xorpd => "_mm_xor_pd",
        Unpcklps => "_mm_unpacklo_ps", Unpcklpd => "_mm_unpacklo_pd", Unpckhps => "_mm_unpackhi_ps", Unpckhpd => "_mm_unpackhi_pd", Shufps => "_mm_shuffle_ps", Shufpd => "_mm_shuffle_pd", Movlhps => "_mm_movelh_ps", Movhlps => "_mm_movehl_ps",
        Haddps => "_mm_hadd_ps", Haddpd => "_mm_hadd_pd",
        Cvtdq2ps => "_mm_cvtepi32_ps", Cvtps2dq => "_mm_cvtps_epi32", Cvttps2dq => "_mm_cvttps_epi32", Cvtdq2pd => "_mm_cvtepi32_pd", Cvtps2pd => "_mm_cvtps_pd", Cvtpd2ps => "_mm_cvtpd_ps",
        _ => return None,
    })
}
