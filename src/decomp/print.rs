//! Works out types and names, and writes the C code with a note of where each line came from.

use super::expr::*;
use super::known::{self, Ty};
use super::lift::{Lifter, Loc, St, S};
use super::shape::{self, Case, Kind, N};
use super::ssa::F;
use super::{Ctx, Line, Tk, Tok};
use std::collections::{BTreeMap, HashSet};

/// One use of a piece of memory.
#[derive(Clone, Debug)]
struct Acc { off: i64, w: u8, f: bool, idx: Option<u64>, sign: i32, ty: Option<Ty> }

#[derive(Clone, Default)]
struct Vi { sign: i32, acc: Vec<Acc>, api: Option<Ty>, step: Vec<i64>, text: bool, boolean: bool, sets: u32, alone: bool }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Base { Var(VarId), Obj(usize), Glob(u32) }

#[derive(Clone, Debug)]
enum Shape { One(Ty), Array(Ty, i64), Struct(usize) }

pub struct Struct { pub fields: BTreeMap<i64, Ty>, pub size: i64 }

pub struct Printed { pub lines: Vec<Line>, pub structs: Vec<Line>, pub prototype: String, pub data: Vec<(u32, String, bool)> }

struct P { t: Vec<Tok>, prec: u8, ty: Ty, lit: bool }

pub struct Printer<'a, 'b> {
    ctx: &'a Ctx<'b>,
    f: &'a F,
    p: u8,
    vi: Vec<Vi>,
    ty: Vec<Ty>,
    name: Vec<String>,
    pub structs: Vec<Struct>,
    obj: Vec<Shape>,
    oname: Vec<String>,
    oacc: Vec<Vec<Acc>>,
    gl: BTreeMap<u32, (Ty, bool)>,
    gacc: BTreeMap<u32, Vec<Acc>>,
    lines: Vec<Line>,
    pub prototype: String,
    depth: std::cell::Cell<u32>,
}

fn tok(t: impl Into<String>, k: Tk) -> Tok { Tok { t: t.into(), k, to: None } }
fn op(t: &str) -> Tok { tok(t, Tk::Op) }

pub struct Head { pub name: String, pub start: u32, pub main: Option<String>, pub ret: Option<(u8, bool)>, pub params: Vec<(Option<VarId>, u8, bool)>, pub variadic: bool }

impl<'a, 'b> Printer<'a, 'b> {
    pub fn new(ctx: &'a Ctx<'b>, f: &'a F) -> Self {
        let n = f.vars.len();
        Printer { ctx, f, p: ctx.p, vi: vec![Vi::default(); n], ty: vec![Ty::Int(4, true); n], name: vec![String::new(); n], structs: vec![], obj: vec![], oname: vec![], oacc: vec![vec![]; f.objs.len()], gl: BTreeMap::new(), gacc: BTreeMap::new(), lines: vec![], prototype: String::new(), depth: Default::default() }
    }

    pub fn run(mut self, body: &[N], head: &Head) -> Printed {
        if let Some(m) = &head.main {
            let tys = main_args(m).0;
            for (p, t) in head.params.iter().zip(tys) { if let Some(v) = p.0 { self.vi[v as usize].api = Some(t); } }
        }
        // A Windows function we know, seen from the inside.
        if let Some(s) = known::sig(&head.name, self.p).filter(|_| head.main.is_none()) {
            for (p, t) in head.params.iter().zip(s.args) { if let Some(v) = p.0 { if t.size(self.p) == p.1 && (t.is_ptr() || matches!(t, Ty::Named(..))) && t != Ty::Named("letter", 4) { self.vi[v as usize].api = Some(t); } } }
        }
        for round in 0..3 {
            if round > 0 {
                for v in &mut self.vi { let (api, alone) = (v.api.take(), v.alone); *v = Vi { api, alone, ..Vi::default() }; }
                self.oacc.iter_mut().for_each(|o| o.clear());
                self.gacc.clear();
            }
            self.look(body);
            for p in &head.params { if let (Some(v), _, _) = p { self.vi[*v as usize].sets += 1; } }
        }
        self.decide(body, head);
        self.write(body, head)
    }

    // ── Types ──

    fn look(&mut self, b: &[N]) {
        for n in b {
            match n {
                N::Do(s) => self.look_st(s),
                N::If(c, x, y, _) => { self.see(c, None); self.look(x); self.look(y); }
                N::Loop(k, x, _) => {
                    match k { Kind::Forever => {} Kind::While(c) | Kind::DoWhile(c) => self.see(c, None), Kind::For(a, c, s) => { if let Some(a) = a { self.look_st(a); } self.see(c, None); self.look_st(s); } }
                    self.look(x);
                }
                N::Switch(e, c, _) => { self.see(e, Some(Ty::Int(e.w, true))); for c in c { self.look(&c.body); } }
                N::Return(Some(e), _) => self.see(e, None),
                _ => {}
            }
        }
    }
    fn look_st(&mut self, s: &St) {
        match &s.s {
            S::Set(v, e) => {
                let t = self.known_type(e);
                let boolean = e.is_bool() || matches!(e.as_c(), Some(0 | 1));
                let real = e.is_bool();
                let i = &mut self.vi[*v as usize];
                i.sets += 1;
                i.boolean = if i.sets == 1 { boolean } else { i.boolean && boolean };
                if real { i.sign += 0; }
                if i.api.is_none() { i.api = t.clone(); }
                if let K::B(Op::Add, x, c) = &e.k { if x.as_v() == Some(*v) { if let Some(c) = c.as_c() { i.step.push(sext(c, e.w)); } } }
                if let K::V(u) = e.k { if t.is_none() { let api = self.vi[u as usize].api.clone(); if self.vi[*v as usize].api.is_none() { self.vi[*v as usize].api = api; } } }
                let h = self.vi[*v as usize].api.clone();
                self.see(e, h);
            }
            S::Store(a, v) => {
                let t = self.known_type(v);
                self.mem(a, v.w, v.f, 0, t);
                self.see(v, None);
            }
            S::Eff(e) => self.see(e, None),
        }
    }

    /// The type of a value when something says what it is.
    fn known_type(&self, e: &E) -> Option<Ty> {
        match &e.k {
            K::Call(c) => { let s = super::ssa::known_sig(self.ctx, c)?; if s.ret == Ty::Void { None } else { Some(s.ret) } }
            K::C(v) if e.w == self.p && !e.f => self.text(*v, false).map(|t| if t.1 { Ty::Wide.ptr() } else { Ty::Char.ptr() }),
            K::V(v) => self.vi[*v as usize].api.clone(),
            K::B(Op::Add, x, _) if e.w == self.p => self.known_type(x).filter(|t| t.is_ptr()),
            K::Sel(_, a, b) => self.known_type(a).or_else(|| self.known_type(b)),
            K::U(Un::Zx | Un::Sx, x) if x.w >= 4 => self.known_type(x),
            K::Ld(a) => {
                let (b, off, _) = self.split(a);
                let Base::Var(v) = b? else { return None };
                match self.vi[v as usize].api.as_ref()? { Ty::Ptr(t) if t.is_ptr() && off % self.p as i64 == 0 => Some((**t).clone()), _ => None }
            }
            _ => None,
        }
    }

    fn vote(&mut self, e: &E, s: i32) {
        match &e.k {
            K::V(v) => self.vi[*v as usize].sign += s,
            K::Ld(a) => {
                let (b, off, _) = self.split(a);
                let l = match b { Some(Base::Var(v)) => &mut self.vi[v as usize].acc, Some(Base::Obj(o)) => &mut self.oacc[o], Some(Base::Glob(g)) => self.gacc.entry(g).or_default(), None => return };
                if let Some(x) = l.iter_mut().rev().find(|x| x.off == off && x.w == e.w) { x.sign += s; }
            }
            K::B(Op::Add | Op::Sub | Op::Mul, a, b) => { self.vote(a, s); self.vote(b, s); }
            _ => {}
        }
    }

    fn see(&mut self, e: &E, hint: Option<Ty>) {
        let hint = hint.map(|h| if h == Ty::Named("letter", 4) { Ty::Int(4, true) } else { h });
        match &e.k {
            K::V(v) => { if let Some(h) = hint { let i = &mut self.vi[*v as usize]; let better = match (&i.api, &h) { (None, _) => true, (Some(Ty::Ptr(a)), Ty::Ptr(b)) => **a == Ty::Void && **b != Ty::Void, (Some(Ty::Int(..)), Ty::Ptr(_) | Ty::Named(..)) => true, _ => false }; if better && (h.is_ptr() || matches!(h, Ty::Named(..))) && e.w == self.p { i.api = Some(h); } else if let Ty::Int(_, s) = h { i.sign += if s { 1 } else { -1 }; } } }
            K::Ld(a) => { let h = hint.filter(|h| h.is_ptr() || matches!(h, Ty::Named(..)) || *h == Ty::Char || *h == Ty::Wide); self.mem(a, e.w, e.f, 0, h); }
            K::Stk(o) => { if let Some(Ty::Ptr(t)) = hint { if let Some((i, d)) = self.obj_at(*o) { if *t != Ty::Void { self.oacc[i].push(Acc { off: d, w: 0, f: false, idx: None, sign: 0, ty: Some(*t) }); } } } }
            K::C(c) if e.w == self.p => { if let Some(Ty::Ptr(t)) = hint { if let Some(r) = self.global(*c) { if *t != Ty::Void { self.gacc.entry(r).or_default().push(Acc { off: 0, w: 0, f: false, idx: None, sign: 0, ty: Some(*t) }); } } } }
            K::B(o, a, b) => {
                use Op::*;
                self.see(a, if matches!(o, Add) && e.w == self.p { hint.clone().filter(|h| h.is_ptr()) } else { None });
                self.see(b, None);
                match o {
                    LtS | LeS | GtS | GeS | DivS | ModS => { self.vote(a, 2); self.vote(b, 2); }
                    LtU | LeU | GtU | GeU | DivU | ModU => { self.vote(a, -1); self.vote(b, -1); }
                    Sar => self.vote(a, 2),
                    Shr => self.vote(a, -2),
                    Eq | Ne if a.w == 1 && b.as_c().is_some_and(|c| c == 0 || (0x20..0x7f).contains(&c)) => { if let K::V(v) = a.k { self.vi[v as usize].text = true; } }
                    _ => {}
                }
                // Two of the same kind of pointer.
                if matches!(o, Eq | Ne | LtU | GtU | LeU | GeU | Sub) && a.w == self.p {
                    if let (K::V(x), Some(t)) = (&a.k, self.known_type(b)) { if t.is_ptr() && self.vi[*x as usize].api.is_none() { self.vi[*x as usize].api = Some(t); } }
                }
            }
            K::U(u, a) => { self.see(a, None); match u { Un::Sx => self.vote(a, 2), Un::Zx if !a.is_bool() => self.vote(a, -1), Un::I2F => self.vote(a, 2), _ => {} } }
            K::Call(c) => {
                let s = super::ssa::known_sig(self.ctx, c);
                if let Tgt::Ptr(t) = &c.target { self.see(t, None); }
                let mut tys: Vec<Ty> = s.as_ref().map(|s| s.args.clone()).unwrap_or_default();
                if s.as_ref().is_some_and(|s| s.variadic) {
                    if let Some(t) = c.args.iter().take(tys.len()).filter_map(|a| a.as_c().and_then(|v| self.text(v, false))).next_back() {
                        let scan = Lifter::target_name(self.ctx, &c.target).is_some_and(|n| n.contains("scanf"));
                        tys.extend(known::format_args(&t.0, scan));
                    }
                }
                for (i, a) in c.args.iter().enumerate() { let h = tys.get(i).cloned(); self.see(a, h); }
            }
            K::Fun(n, args) if n == "vec_const" => self.mem(&args[2], 16, false, 0, None),
            K::Fun(n, args) => {
                for (i, a) in args.iter().enumerate() {
                    let h = match (n.as_str(), i) { ("strlen", 0) => Some(Ty::Char.ptr()), ("wcslen", 0) => Some(Ty::Wide.ptr()), (_, 0) if n.starts_with("_Interlocked") => Some(Ty::Int(args.get(1).map(|a| a.w).unwrap_or(e.w), true).ptr()), _ => None };
                    self.see(a, h);
                }
            }
            K::Sel(c, a, b) => { self.see(c, None); self.see(a, hint.clone()); self.see(b, hint); }
            _ => for k in e.kids() { self.see(k, None) },
        }
    }

    fn mem(&mut self, a: &E, w: u8, f: bool, sign: i32, ty: Option<Ty>) {
        let (b, off, idx) = self.split(a);
        let nv = idx.iter().filter(|i| i.0.as_v().is_some() && i.1 == 1).count();
        for i in &idx { self.see(&i.0, None); }
        let acc = Acc { off, w, f, idx: idx.iter().map(|i| i.1).max(), sign, ty };
        match b {
            Some(Base::Var(v)) => { if nv == 0 { self.vi[v as usize].alone = true; } self.vi[v as usize].acc.push(acc); }
            Some(Base::Obj(o)) => self.oacc[o].push(acc),
            Some(Base::Glob(g)) => self.gacc.entry(g).or_default().push(acc),
            None => for t in terms(a).0 { self.see(&t, None) },
        }
    }

    fn obj_at(&self, o: i64) -> Option<(usize, i64)> {
        let i = self.f.objs.partition_point(|x| x.off <= o);
        if i == 0 { return None; }
        let x = &self.f.objs[i - 1];
        Some((i - 1, o - x.off))
    }
    /// A fixed address inside the program's data.
    fn global(&self, v: u64) -> Option<u32> {
        let r = self.ctx.a.img.va_to_rva(v).filter(|&r| r >= 0x1000)?;
        self.ctx.a.img.section_of(r).map(|_| r)
    }
    fn text(&self, v: u64, sure: bool) -> Option<(String, bool)> {
        let r = self.global(v)?;
        let img = &self.ctx.a.img;
        if img.is_code(r) { return None; }
        if img.section_of(r)?.write {
            // Text the program could change: only when nothing reads or writes it directly.
            if self.gacc.get(&r).is_some_and(|a| a.iter().any(|x| x.w > 0)) || !(sure || self.ctx.a.string_at(r).is_some()) { return None; }
            return crate::util::text_at(img.slice(r, 4096), 1).filter(|t| t.0.chars().all(|c| c.is_ascii()));
        }
        // A single letter counts when nothing uses it as a number.
        let single = r % 4 == 0 && !self.gacc.get(&r).is_some_and(|a| a.iter().any(|x| x.w > 0));
        let min = if sure { 0 } else if single { 1 } else { 2 };
        if sure && img.mem.get(r as usize) == Some(&0) { return Some((String::new(), false)); }
        crate::util::text_at(img.slice(r, 4096), min).filter(|t| t.0.chars().all(|c| c.is_ascii()))
    }

    /// Splits an address into what it starts from, a fixed distance, and scaled indexes.
    fn split(&self, a: &E) -> (Option<Base>, i64, Vec<(E, u64)>) {
        let (ts, c) = terms(a);
        let c = sext(c, self.p);
        let mut idx: Vec<(E, u64)> = vec![];
        let mut stk = None;
        for t in ts {
            match t.k {
                K::Stk(o) if stk.is_none() => stk = Some(o),
                K::B(Op::Mul, x, n) if n.as_c().is_some() => idx.push((*x, n.as_c().unwrap())),
                k => idx.push((E { k, w: t.w, f: t.f }, 1)),
            }
        }
        if let Some(o) = stk {
            return match self.obj_at(o + c).filter(|_| idx.is_empty()).or_else(|| self.obj_at(o)) { Some((i, _)) => (Some(Base::Obj(i)), o + c - self.f.objs[i].off, idx), None => (None, 0, vec![]) };
        }
        if let Some(r) = self.global(c as u64 & mask(self.p)) { return (Some(Base::Glob(r)), 0, idx); }
        let is_var = |i: &(E, u64)| i.1 == 1 && i.0.w == self.p && i.0.as_v().is_some();
        let good = |i: &(E, u64)| i.0.as_v().is_some_and(|v| { let x = &self.vi[v as usize]; x.api.as_ref().is_some_and(|t| t.is_ptr()) || x.alone });
        let pick = idx.iter().position(|i| is_var(i) && good(i)).or_else(|| idx.iter().position(is_var));
        match pick {
            Some(n) => { let v = idx.remove(n).0.as_v().unwrap(); (Some(Base::Var(v)), c, idx) }
            None => (None, c, idx),
        }
    }

    fn plain(w: u8, f: bool, sign: i32) -> Ty {
        if f { return Ty::Flt(w); }
        match w { 1 => if sign < 0 { Ty::Int(1, false) } else { Ty::Char }, 0 => Ty::Char, 16 => Ty::Named("__m128i", 16), w => Ty::Int(w, sign >= 0) }
    }

    /// Reads a list of uses: one thing, a row of equal things, or a structure?
    fn arrange(&mut self, acc: &[Acc], size: Option<i64>, api: Option<Ty>, step: &[i64]) -> Shape {
        let hint = acc.iter().find_map(|a| a.ty.clone().filter(|_| a.w == 0 && a.off == 0));
        let real: Vec<&Acc> = acc.iter().filter(|a| a.w > 0).collect();
        let one = |s: &Self, w: u8, of: &[&Acc]| -> Ty {
            let ty = of.iter().filter(|a| a.w == w).find_map(|a| a.ty.clone()).filter(|t| t.size(s.p) == w);
            ty.unwrap_or_else(|| Self::plain(w, of.iter().any(|a| a.f), of.iter().map(|a| a.sign).sum()))
        };
        if let Some(Ty::Ptr(t)) = &api { if **t != Ty::Void { let n = size.unwrap_or(0) / (t.size(self.p).max(1) as i64); return Shape::Array((**t).clone(), n); } }
        if real.is_empty() {
            let t = hint.unwrap_or(match size { Some(4) => Ty::Int(4, true), Some(8) => Ty::Int(8, true), _ => Ty::Char });
            let n = size.map(|s| s / t.size(self.p).max(1) as i64).unwrap_or(0);
            return if n == 1 { Shape::One(t) } else { Shape::Array(t, n.max(1)) };
        }
        let w = real[0].w;
        let same = real.iter().all(|a| a.w == w && a.off % w as i64 == 0 && a.idx.is_none_or(|s| s == w as u64));
        let row = real.iter().any(|a| a.idx.is_some()) || step.iter().any(|s| *s != 0 && s % w as i64 == 0) || real.iter().any(|a| a.off < 0);
        if same && (row || real.iter().all(|a| a.off == 0)) && hint.as_ref().is_none_or(|h| h.size(self.p) == w || size == Some(w as i64)) {
            let t = hint.filter(|h| h.size(self.p) == w).unwrap_or_else(|| one(self, w, &real));
            return match size { Some(s) if s > w as i64 || row => Shape::Array(t, (s / w as i64).max(1)), Some(_) => Shape::One(t), None => Shape::Array(t, 0) };
        }
        // Filled in big steps, used in small ones: the small ones say what it is.
        let core: Vec<&Acc> = { let i: Vec<&Acc> = real.iter().filter(|a| a.idx.is_some()).copied().collect(); if i.is_empty() { real.iter().filter(|a| a.w < 16).copied().collect() } else { i } };
        if let Some(c) = core.first() {
            let w = c.w;
            let row = core.iter().any(|a| a.idx.is_some()) || core.len() < real.len();
            if row && core.iter().all(|a| a.w == w && a.off % w as i64 == 0 && a.idx.is_none_or(|s| s == w as u64)) { return Shape::Array(one(self, w, &core), size.unwrap_or(0) / w as i64); }
        }
        if let Some(h) = &hint { if h.size(self.p) > 0 { let n = size.unwrap_or(0) / h.size(self.p) as i64; return Shape::Array(h.clone(), n); } }
        // The same thing several times in a row: a list.
        let mut offs: Vec<i64> = real.iter().map(|a| a.off).collect();
        offs.sort_unstable();
        offs.dedup();
        if same && offs.len() >= if size.is_some() { 2 } else { 4 } && offs.iter().enumerate().all(|(i, o)| *o == i as i64 * w as i64) {
            let ts: Vec<Ty> = offs.iter().map(|o| one(self, w, &real.iter().filter(|a| a.off == *o).copied().collect::<Vec<_>>())).collect();
            if ts.iter().all(|t| *t == ts[0]) { return Shape::Array(ts[0].clone(), size.unwrap_or(0) / w as i64); }
        }
        // Different things at fixed places: a structure.
        let mut fields: BTreeMap<i64, (u8, Vec<&Acc>)> = BTreeMap::new();
        for a in &real { let e = fields.entry(a.off).or_insert((a.w, vec![])); if a.w == e.0 { e.1.push(a); } }
        let apart = fields.iter().zip(fields.iter().skip(1)).all(|((o, (w, _)), (o2, _))| o + *w as i64 <= *o2);
        if real.iter().all(|a| a.idx.is_none() && a.off >= 0 && a.off < 0x10000 && a.off % a.w.min(8) as i64 == 0 && a.w <= 8) && apart {
            let f: BTreeMap<i64, Ty> = fields.iter().map(|(o, (w, l))| (*o, one(self, *w, l))).collect();
            let end = f.iter().next_back().map(|(o, t)| o + t.size(self.p) as i64).unwrap();
            if f.len() == 1 && size.is_none() && f.contains_key(&0) { return Shape::Array(f[&0].clone(), 0); }
            let size = size.unwrap_or(end).max(end);
            if let Some(i) = self.structs.iter().position(|s| s.fields == f && s.size == size) { return Shape::Struct(i); }
            self.structs.push(Struct { fields: f, size });
            return Shape::Struct(self.structs.len() - 1);
        }
        Shape::Array(if size.is_some() || true { Ty::Char } else { Ty::Void }, size.unwrap_or(0))
    }

    fn decide(&mut self, body: &[N], head: &Head) {
        for v in 0..self.f.vars.len() {
            let (x, i) = (self.f.vars[v].clone(), self.vi[v].clone());
            let mut t = match &i.api { Some(t) if t.size(self.p) == x.w && !x.f => Some(t.clone()), _ => None };
            if x.f { t = Some(Ty::Flt(x.w)); }
            if !i.acc.is_empty() && x.w == self.p {
                let api = t.clone().filter(|t| matches!(t, Ty::Ptr(e) if **e != Ty::Void));
                t = Some(match self.arrange(&i.acc, None, api, &i.step) { Shape::Struct(s) => Ty::Struct(s).ptr(), Shape::Array(e, _) | Shape::One(e) => e.ptr() });
            }
            self.ty[v] = t.unwrap_or(match x.w {
                1 => if i.boolean && i.sets > 0 { Ty::Bool } else if i.text && i.sign >= 0 || i.sign > 0 { Ty::Char } else { Ty::Int(1, false) },
                16 => Ty::Named("__m128i", 16),
                w => Ty::Int(w, i.sign >= 0),
            });
        }
        let objs = self.f.objs.clone();
        for (i, o) in objs.iter().enumerate() { let a = self.oacc[i].clone(); let s = self.arrange(&a, Some(o.size), None, &[]); self.obj.push(s); }
        for (g, a) in self.gacc.clone() {
            let t = match self.arrange(&a, None, None, &[]) { Shape::Array(t, _) | Shape::One(t) => t, Shape::Struct(_) => Self::plain(a[0].w, a[0].f, 0) };
            self.gl.insert(g, (t, a.iter().any(|x| x.idx.is_some() || x.w == 0)));
        }
        self.oname = vec![String::new(); self.obj.len()];
        for _ in 0..3 { self.spread(body); }
        self.oname.clear();
        self.names(body, head);
    }

    /// A plain number that only ever gets pointers is a pointer.
    fn spread(&mut self, body: &[N]) {
        let mut all: Vec<(VarId, Option<Ty>)> = vec![];
        fn st(p: &Printer, s: &St, out: &mut Vec<(VarId, Option<Ty>)>) {
            let S::Set(v, e) = &s.s else { return };
            if e.w != p.p || e.f || e.as_c() == Some(0) { return; }
            out.push((*v, if p.is_pointer(e) && !matches!(e.k, K::Stk(_)) { Some(p.ex(e).ty).filter(|t| t.is_ptr()) } else { None }));
        }
        fn go(p: &Printer, b: &[N], out: &mut Vec<(VarId, Option<Ty>)>) {
            for n in b {
                match n {
                    N::Do(s) => st(p, s, out),
                    N::Loop(k, x, _) => { if let Kind::For(a, _, s) = k { if let Some(a) = a { st(p, a, out); } st(p, s, out); } go(p, x, out); }
                    N::If(_, x, y, _) => { go(p, x, out); go(p, y, out); }
                    N::Switch(_, c, _) => c.iter().for_each(|c| go(p, &c.body, out)),
                    _ => {}
                }
            }
        }
        go(self, body, &mut all);
        let vars: HashSet<VarId> = all.iter().map(|a| a.0).collect();
        for v in vars {
            if !matches!(self.ty[v as usize], Ty::Int(..)) || !self.vi[v as usize].acc.is_empty() { continue; }
            let mut t = None;
            let ok = all.iter().filter(|a| a.0 == v).all(|a| match (&a.1, &t) { (Some(x), None) => { t = Some(x.clone()); true } (Some(x), Some(y)) => x == y, _ => false });
            if let (true, Some(t)) = (ok, t) { self.ty[v as usize] = t; }
        }
    }

    // ── Names ──

    fn names(&mut self, body: &[N], head: &Head) {
        let mut used: HashSet<String> = ["int", "char", "if", "for", "while", "do", "short", "long", "float", "double", "return", "switch", "case", "default"].iter().map(|s| s.to_string()).collect();
        let mains: &[&str] = head.main.as_ref().map(|m| main_args(m).1).unwrap_or(&[]);
        for (n, p) in head.params.iter().enumerate() {
            let name = mains.get(n).map(|s| s.to_string()).unwrap_or(format!("arg{}", n + 1));
            used.insert(name.clone());
            if let Some(v) = p.0 { self.name[v as usize] = name; }
        }
        let give = |want: &str, used: &mut HashSet<String>| { let mut n = want.to_string(); let mut k = 2; while !used.insert(n.clone()) { n = format!("{want}{k}"); k += 1; } n };
        // Counters first: i, j, k.
        let mut count: Vec<(VarId, usize)> = vec![];
        fn counters(b: &[N], depth: usize, out: &mut Vec<(VarId, usize)>) {
            for n in b {
                match n {
                    N::Loop(k, x, _) => { if let Kind::For(_, _, St { s: S::Set(v, e), .. }) = k { if matches!(&e.k, K::B(Op::Add, a, c) if a.as_v() == Some(*v) && c.as_c().is_some()) { out.push((*v, depth)); } } counters(x, depth + 1, out); }
                    N::If(_, x, y, _) => { counters(x, depth, out); counters(y, depth, out); }
                    N::Switch(_, c, _) => c.iter().for_each(|c| counters(&c.body, depth, out)),
                    _ => {}
                }
            }
        }
        counters(body, 0, &mut count);
        let mut letters = "ijkmn".chars();
        for (v, _) in count { if self.name[v as usize].is_empty() && matches!(self.ty[v as usize], Ty::Int(4 | 8, _)) { if let Some(c) = letters.next() { self.name[v as usize] = give(&c.to_string(), &mut used); } } }
        // Results of well-known functions, then everything else in order of appearance.
        let mut order: Vec<(VarId, Option<&'static str>)> = vec![];
        self.first_seen(body, &mut order);
        let mut k = 0;
        for (v, hint) in order {
            let v = v as usize;
            if !self.name[v].is_empty() { continue; }
            self.name[v] = match hint {
                Some(h) => give(h, &mut used),
                None => loop { k += 1; let n = format!("v{k}"); if used.insert(n.clone()) { break n; } },
            };
        }
        for v in 0..self.name.len() {
            if self.name[v].is_empty() { self.name[v] = match self.f.vars[v].loc { Loc::Gpr(r) => { let r = iced_x86::Register::EAX + r as u32; format!("{r:?}").to_lowercase() } _ => format!("v_{v}") }; }
        }
        let refs = self.used_objs(body);
        let mut n = 0;
        for i in 0..self.obj.len() {
            if !refs.contains(&i) { self.oname.push(String::new()); continue; }
            let w = match &self.obj[i] { Shape::Array(Ty::Char | Ty::Wide, s) if *s > 1 => "buffer", Shape::Array(..) => "list", Shape::Struct(_) => "info", Shape::One(_) => { n += 1; self.oname.push(give(&format!("local{n}"), &mut used)); continue; } };
            self.oname.push(give(w, &mut used));
        }
    }

    fn used_objs(&self, body: &[N]) -> HashSet<usize> {
        let mut refs: HashSet<usize> = HashSet::new();
        let mut es = vec![];
        shape::exprs(body, &mut es);
        for e in es { e.walk(&mut |x| if let K::Stk(o) = x.k { refs.extend(self.obj_at(o).map(|o| o.0)); }); }
        refs
    }

    fn first_seen(&self, b: &[N], out: &mut Vec<(VarId, Option<&'static str>)>) {
        let mut have = vec![usize::MAX; self.f.vars.len()];
        self.first_in(b, out, &mut have);
    }
    fn first_in(&self, b: &[N], out: &mut Vec<(VarId, Option<&'static str>)>, have: &mut Vec<usize>) {
        fn see(e: &E, out: &mut Vec<(VarId, Option<&'static str>)>, have: &mut [usize]) { e.walk(&mut |x| if let K::V(v) = x.k { if have[v as usize] == usize::MAX { have[v as usize] = out.len(); out.push((v, None)); } }); }
        let st = |s: &St, out: &mut Vec<(VarId, Option<&'static str>)>, have: &mut Vec<usize>| {
            for e in super::ssa::st_exprs(&s.s) { see(e, out, have); }
            if let S::Set(v, e) = &s.s {
                let mut c = e;
                while let K::U(_, x) = &c.k { c = x; }
                let h = if let K::Call(c) = &c.k { super::ssa::known_sig(self.ctx, c).map(|s| s.hint).filter(|h| !h.is_empty()) } else { None };
                let at = have[*v as usize];
                if at != usize::MAX { let o = &mut out[at]; if o.1.is_none() && self.vi[*v as usize].sets == 1 { o.1 = h } } else { have[*v as usize] = out.len(); out.push((*v, h.filter(|_| self.vi[*v as usize].sets == 1))); }
            }
        };
        for n in b {
            match n {
                N::Do(s) => st(s, out, have),
                N::If(c, x, y, _) => { see(c, out, have); self.first_in(x, out, have); self.first_in(y, out, have); }
                N::Loop(k, x, _) => {
                    match k { Kind::Forever => {} Kind::While(c) => see(c, out, have), Kind::DoWhile(_) => {} Kind::For(a, c, s) => { if let Some(a) = a { st(a, out, have); } see(c, out, have); st(s, out, have); } }
                    self.first_in(x, out, have);
                    if let Kind::DoWhile(c) = k { see(c, out, have); }
                }
                N::Switch(e, c, _) => { see(e, out, have); c.iter().for_each(|c| self.first_in(&c.body, out, have)); }
                N::Return(Some(e), _) => see(e, out, have),
                _ => {}
            }
        }
    }

    pub fn type_name(&self, t: &Ty) -> String {
        match t {
            Ty::Void => "void".into(),
            Ty::Int(w, s) => {
                let w = if *w == 0 { self.p } else { *w };
                let n = match w { 1 => "char", 2 => "short", 4 => "int", _ => "__int64" };
                if *s { if w == 1 { "signed char".into() } else { n.into() } } else { format!("unsigned {n}") }
            }
            Ty::Char => "char".into(),
            Ty::Wide => "wchar_t".into(),
            Ty::Bool => "bool".into(),
            Ty::Flt(4) => "float".into(),
            Ty::Flt(_) => "double".into(),
            Ty::Ptr(t) => { let n = self.type_name(t); if n.ends_with('*') { format!("{n}*") } else { format!("{n} *") } }
            Ty::Struct(i) => format!("struct s{}", i + 1),
            Ty::Named(n, _) => n.to_string(),
        }
    }
    fn decl(&self, t: &Ty, name: &str) -> String { let n = self.type_name(t); if n.ends_with('*') { format!("{n}{name}") } else { format!("{n} {name}") } }

    // ── Expressions ──

    fn paren(p: P, min: u8) -> Vec<Tok> { if p.prec < min { let mut v = vec![op("(")]; v.extend(p.t); v.push(op(")")); v } else { p.t } }
    fn cast(&self, t: Ty, p: P) -> P {
        let mut v = vec![op("("), tok(self.type_name(&t), Tk::Type), op(")")];
        v.extend(Self::paren(p, 15));
        P { t: v, prec: 15, ty: t, lit: false }
    }
    fn signed(&self, t: &Ty) -> Option<bool> { match t { Ty::Int(_, s) => Some(*s), Ty::Char | Ty::Wide => Some(*t == Ty::Char), Ty::Bool => Some(false), Ty::Named("SOCKET", _) => Some(false), _ => None } }
    fn width(&self, t: &Ty) -> u8 { t.size(self.p) }

    fn num(&self, v: u64, w: u8, unsigned: bool, hex: bool) -> Tok {
        let s = sext(v, w);
        let u = v & mask(w);
        let round = |x: u64| x >= 0x1000 && (x.trailing_zeros() >= 8 || x.trailing_ones() >= 12);
        let t = if (0..=9).contains(&s) { format!("{s}") }
            else if hex { format!("0x{u:X}") }
            else if s < 0 && (!unsigned || s > -10 && w < 8) && s > -0x10000 { if unsigned { format!("0x{u:X}") } else { format!("{s}") } }
            else if s < 0 || round(u) || u > 99_999_999 { format!("0x{u:X}") }
            else { format!("{u}") };
        let big = u > 0xffff_ffff && t.starts_with("0x") || s.unsigned_abs() > 0x7fff_ffff && !t.starts_with("0x");
        tok(if big { format!("{t}{}", if unsigned { "ULL" } else { "LL" }) } else { t }, Tk::Num)
    }

    fn quote(t: &str, wide: bool) -> String {
        let mut s = String::from(if wide { "L\"" } else { "\"" });
        for c in t.chars() { match c { '\n' => s += "\\n", '\r' => s += "\\r", '\t' => s += "\\t", '"' => s += "\\\"", '\\' => s += "\\\\", c => s.push(c) } }
        s.push('"');
        s
    }
    pub fn func_name(&self, r: u32) -> String {
        self.ctx.names.get(&r).cloned().or_else(|| self.ctx.a.names.get(&r).cloned()).or_else(|| self.ctx.a.func_at(r).filter(|f| f.start == r).map(|f| f.name.clone())).unwrap_or(format!("func_{r:X}"))
    }
    fn data_name(&self, r: u32) -> String { self.ctx.names.get(&r).or_else(|| self.ctx.a.names.get(&r)).cloned().unwrap_or(format!("data_{r:X}")) }

    fn konst(&self, v: u64, w: u8, f: bool, want: Option<bool>, hint: Option<&Ty>) -> P {
        if w == 16 && v == 0 { return self.call_text(tok("_mm_setzero_si128", Tk::Func), vec![], Ty::Named("__m128i", 16)); }
        if f || matches!(hint, Some(Ty::Flt(_))) {
            let t = if w == 4 { let x = f32::from_bits(v as u32); if x.is_finite() { format!("{x:?}f") } else { format!("as_float(0x{v:X})") } } else { let x = f64::from_bits(v); if x.is_finite() { format!("{x:?}") } else { format!("as_double(0x{v:X})") } };
            return P { t: vec![tok(t, Tk::Num)], prec: 16, ty: Ty::Flt(w), lit: true };
        }
        if w == self.p && v != 0 {
            if let Some(r) = self.global(v) {
                let sure = matches!(hint, Some(Ty::Ptr(t)) if **t == Ty::Char);
                if let Some((t, wide)) = self.text(v, sure) {
                    return P { t: vec![Tok { t: Self::quote(&t, wide), k: Tk::Str, to: Some(r) }], prec: 16, ty: if wide { Ty::Wide.ptr() } else { Ty::Char.ptr() }, lit: false };
                }
                if self.ctx.a.img.is_code(r) {
                    if self.ctx.a.funcs.binary_search_by_key(&r, |f| f.start).is_ok() { return P { t: vec![Tok { t: self.func_name(r), k: Tk::Func, to: Some(r) }], prec: 16, ty: Ty::Void.ptr(), lit: false }; }
                } else {
                    let (t, arr) = self.gl.get(&r).cloned().unwrap_or((Ty::Char, false));
                    let n = Tok { t: self.data_name(r), k: Tk::Data, to: Some(r) };
                    return P { t: if arr { vec![n] } else { vec![op("&"), n] }, prec: if arr { 16 } else { 15 }, ty: t.ptr(), lit: false };
                }
            }
        }
        if let Some(Ty::Named("letter", _)) = hint { return self.konst(v, w, f, want, if (0x20..0x7f).contains(&v) { Some(&Ty::Char) } else { None }); }
        if let Some(Ty::Ptr(_) | Ty::Named(..)) = hint { if v == 0 { return P { t: vec![tok("NULL", Tk::Num)], prec: 16, ty: Ty::Void.ptr(), lit: true }; } }
        if matches!(hint, Some(Ty::Char)) && (0x20..0x7f).contains(&v) {
            let c = v as u8 as char;
            return P { t: vec![tok(match c { '\'' => "'\\''".into(), '\\' => "'\\\\'".into(), c => format!("'{c}'") }, Tk::Str)], prec: 16, ty: Ty::Char, lit: true };
        }
        P { t: vec![self.num(v, w, want == Some(false), false)], prec: if sext(v, w) < 0 && want != Some(false) { 15 } else { 16 }, ty: Ty::Int(w, want != Some(false)), lit: true }
    }

    /// An expression whose C type has the given signedness.
    fn want(&self, e: &E, s: bool) -> P {
        match &e.k {
            K::C(v) => return self.konst(*v, e.w, e.f, Some(s), None),
            K::U(Un::Tr, a) if a.w <= 8 && !a.f => { let p = self.int(a); return self.cast(Ty::Int(e.w, s), p); }
            _ => {}
        }
        let p = self.int(e);
        if p.lit { return p; }
        // Never negative, so it makes no difference.
        if !s && e.w >= 4 && never_negative(e) { return P { ty: Ty::Int(e.w, false), ..p }; }
        match self.signed(&p.ty) { Some(x) if x == s => p, Some(_) if e.w < 4 && !s && matches!(p.ty, Ty::Bool) => p, _ => self.cast(Ty::Int(e.w, s), p) }
    }
    /// An expression as a whole number, never a pointer.
    fn int(&self, e: &E) -> P {
        let p = self.ex(e);
        match p.ty { Ty::Ptr(_) => self.cast(Ty::Int(self.p, true), p), Ty::Named(n, _) if n != "SOCKET" && !n.starts_with("__m") => self.cast(Ty::Int(self.p, true), p), Ty::Flt(w) if !e.f => { let mut v = vec![tok(if w == 4 { "as_int" } else { "as_int64" }, Tk::Func), op("(")]; v.extend(p.t); v.push(op(")")); P { t: v, prec: 16, ty: Ty::Int(w, true), lit: false } } _ => p }
    }
    fn flt(&self, e: &E) -> P {
        if let K::C(v) = e.k { return self.konst(v, e.w, true, None, None); }
        let p = self.ex(e);
        if matches!(p.ty, Ty::Flt(_)) { return p; }
        let mut v = vec![tok(if e.w == 4 { "as_float" } else { "as_double" }, Tk::Func), op("(")];
        v.extend(p.t);
        v.push(op(")"));
        P { t: v, prec: 16, ty: Ty::Flt(e.w), lit: false }
    }

    fn call_text(&self, name: Tok, args: Vec<Vec<Tok>>, ty: Ty) -> P {
        let mut v = vec![name, op("(")];
        for (i, a) in args.into_iter().enumerate() { if i > 0 { v.push(op(", ")); } v.extend(a); }
        v.push(op(")"));
        P { t: v, prec: 16, ty, lit: false }
    }

    fn arg(&self, e: &E, ty: Option<&Ty>) -> Vec<Tok> {
        if let K::C(v) = e.k { return self.konst(v, e.w, e.f, None, ty).t; }
        // Widening an argument needs no mention.
        let mut e = e;
        if ty.is_none() { while let K::U(Un::Zx, x) = &e.k { if x.w < 4 && !x.is_bool() { break; } e = x; } }
        if let (K::U(Un::Zx, x), Some(Ty::Int(..))) = (&e.k, ty) { if x.is_bool() { return self.ex(x).t; } }
        self.rhs(e, ty.cloned().unwrap_or(Ty::Int(e.w, true))).t
    }

    fn ex(&self, e: &E) -> P {
        // A mistake here must never bring the whole app down.
        struct Deeper<'c>(&'c std::cell::Cell<u32>);
        impl Drop for Deeper<'_> { fn drop(&mut self) { self.0.set(self.0.get() - 1); } }
        self.depth.set(self.depth.get() + 1);
        let _d = Deeper(&self.depth);
        if self.depth.get() > 3000 { return P { t: vec![tok("too_deep", Tk::Comment)], prec: 16, ty: Ty::Int(e.w, true), lit: false }; }
        let w = e.w;
        match &e.k {
            K::C(v) => self.konst(*v, w, e.f, None, None),
            K::J => P { t: vec![tok("undefined", Tk::Comment)], prec: 16, ty: Ty::Int(w, true), lit: true },
            K::V(v) => P { t: vec![tok(self.name[*v as usize].clone(), Tk::Var)], prec: 16, ty: self.ty[*v as usize].clone(), lit: false },
            K::R(r) => P { t: vec![tok(format!("r{r}"), Tk::Var)], prec: 16, ty: Ty::Int(w, true), lit: false },
            K::Imp(k) => P { t: vec![Tok { t: self.ctx.a.img.imports[*k].name.clone(), k: Tk::Func, to: Some(self.ctx.a.img.imports[*k].iat) }], prec: 16, ty: Ty::Void.ptr(), lit: false },
            K::Stk(_) => self.address(e),
            K::Ld(a) => {
                if w == 16 { let p = self.address(a); let p = self.cast(Ty::Named("__m128i", 16).ptr(), p); return self.call_text(tok("_mm_loadu_si128", Tk::Func), vec![p.t], Ty::Named("__m128i", 16)); }
                self.deref(a, w, e.f)
            }
            K::Call(c) => {
                let sig = super::ssa::known_sig(self.ctx, c);
                let mut tys: Vec<Ty> = sig.as_ref().map(|s| s.args.clone()).unwrap_or_default();
                if sig.as_ref().is_some_and(|s| s.variadic) {
                    if let Some(t) = c.args.iter().take(tys.len()).filter_map(|a| a.as_c().and_then(|v| self.text(v, false))).next_back() { tys.extend(known::format_args(&t.0, false)); }
                }
                let args = c.args.iter().enumerate().map(|(i, a)| self.arg(a, tys.get(i))).collect();
                let ty = sig.map(|s| s.ret).filter(|t| t.size(self.p) == w && *t != Ty::Void).unwrap_or(if e.f { Ty::Flt(w) } else { Ty::Int(w, true) });
                match &c.target {
                    Tgt::Func(r) => self.call_text(Tok { t: self.func_name(*r), k: Tk::Func, to: Some(*r) }, args, ty),
                    Tgt::Import(k) => self.call_text(Tok { t: self.ctx.a.img.imports[*k].name.clone(), k: Tk::Func, to: Some(self.ctx.a.img.imports[*k].iat) }, args, ty),
                    Tgt::Named(n) => self.call_text(tok(n.clone(), Tk::Func), args, ty),
                    Tgt::Ptr(t) => {
                        // A function whose address is only known while running.
                        let p = self.ex(t);
                        let mut v = if self.ctx.strict { let mut v = vec![op("(("), tok("__int64 (*)()", Tk::Type), op(")")]; v.extend(Self::paren(p, 15)); v.push(op(")")); v } else if p.prec < 16 { let mut v = vec![op("(")]; v.extend(p.t); v.push(op(")")); v } else { p.t };
                        v.push(op("("));
                        for (i, a) in args.into_iter().enumerate() { if i > 0 { v.push(op(", ")); } v.extend(a); }
                        v.push(op(")"));
                        P { t: v, prec: 16, ty, lit: false }
                    }
                }
            }
            K::Fun(n, a) => {
                if n == "extra_args" { return P { t: vec![tok("extra_args", Tk::Var)], prec: 16, ty: Ty::Named("va_list", 0), lit: false }; }
                if n == "vec_const" { return self.ex(&E::ld(a[2].clone(), 16)); }
                if n.starts_with("__asm") || n.starts_with("asm_") { return P { t: vec![tok(n.clone(), Tk::Comment)], prec: 16, ty: Ty::Int(w, true), lit: false }; }
                let args = a.iter().enumerate().map(|(i, x)| match (n.as_str(), i) {
                    ("memset", 1) => self.konst_or(x),
                    ("memset" | "memcpy" | "strlen" | "wcslen", 0) | ("memcpy", 1) => if x.as_c().is_some() { self.ex(x).t } else { self.address(x).t },
                    ("fabs" | "fabsf" | "sqrt" | "sqrtf" | "isunordered" | "sin" | "cos" | "lrint" | "llrint", _) => self.flt(x).t,
                    _ => if n.starts_with("_Interlocked") && i == 0 { let p = self.address(x); let want = if x.w == self.p { match e.w { 1 => "char", 2 => "short", 8 => "__int64", _ => "long" } } else { "long" }; let mut v = vec![op("("), tok(format!("{want} *"), Tk::Type), op(")")]; v.extend(Self::paren(p, 15)); v } else if n.starts_with("_rot") && i == 0 { self.want(x, false).t } else { self.rhs(x, Ty::Int(x.w, true)).t },
                }).collect();
                let ty = if e.f { Ty::Flt(w) } else if w == 16 { Ty::Named("__m128i", 16) } else { Ty::Int(w, !n.starts_with("_rot")) };
                self.call_text(tok(n.clone(), Tk::Func), args, ty)
            }
            K::Sel(c, a, b) => {
                let c = self.ex(c);
                let t = self.known_ty(a).or_else(|| self.known_ty(b));
                let (pa, pb) = if e.f { (self.flt(a), self.flt(b)) } else { (self.konst_hint(a, t.as_ref()), self.konst_hint(b, t.as_ref())) };
                let ty = if pa.lit { pb.ty.clone() } else { pa.ty.clone() };
                let (pa, pb) = if pa.ty.is_ptr() != pb.ty.is_ptr() && !pa.lit && !pb.lit { (self.int(a), self.int(b)) } else { (pa, pb) };
                let ty = if self.width(&ty) == w || ty.is_ptr() { ty } else { Ty::Int(w, true) };
                let mut v = Self::paren(c, 4);
                v.push(op(" ? "));
                v.extend(Self::paren(pa, 4));
                v.push(op(" : "));
                v.extend(Self::paren(pb, 3));
                P { t: v, prec: 3, ty, lit: false }
            }
            K::Ins(bit, a, b) => {
                // Only part of the value is replaced.
                let m = mask(b.w) << bit;
                let (a, b) = (self.int(a), self.want(b, false));
                let mut v = Self::paren(a, 8);
                v.push(op(" & "));
                v.push(tok(format!("0x{:X}", !m & mask(w)), Tk::Num));
                let mut v = vec![op("(")].into_iter().chain(v).collect::<Vec<_>>();
                v.push(op(") | "));
                if *bit > 0 { v.push(op("(")); v.extend(Self::paren(b, 11)); v.push(op(format!(" << {bit})").as_str())); } else { v.extend(Self::paren(b, 6)); }
                P { t: v, prec: 6, ty: Ty::Int(w, true), lit: false }
            }
            K::Cc(c, x) if matches!(&x.k, K::Fl(Fk::Logic, ..)) => { let K::Fl(_, _, _, Some(r)) = &x.k else { unreachable!() }; let p = self.call_text(tok("__popcnt", Tk::Func), vec![self.ex(r).t], Ty::Int(4, true)); let mut v = p.t; v.push(op(if *c == Cc::P { " % 2 == 0" } else { " % 2 != 0" })); P { t: v, prec: 9, ty: Ty::Int(4, true), lit: false } }
            K::Fl(..) | K::Cc(..) => P { t: vec![tok("flags", Tk::Comment)], prec: 16, ty: Ty::Int(4, true), lit: false },
            K::U(u, a) => self.unary(*u, a, w, e.f),
            K::B(o, a, b) => {
                // Keeping some bits of a small number never makes it negative.
                if w < 4 && *o == Op::And && b.as_c().is_some() && roomy(a, 4).is_none() { let mut p = self.binary(*o, a, b, w); p.ty = Ty::Int(w, false); return p; }
                if w < 4 && !o.is_cmp() { if let Some(x) = roomy(e, 4) { let p = self.int(&x); return self.cast(Ty::Int(w, false), p); } }
                let p = self.binary(*o, a, b, w);
                // C calculates small numbers as int; cut the result back.
                if w < 4 && !o.is_cmp() { return self.cast(Ty::Int(w, false), p); }
                p
            }
        }
    }
    fn konst_or(&self, x: &E) -> Vec<Tok> { match x.as_c() { Some(v) => vec![self.num(v & 0xff, 4, true, false)], None => self.ex(x).t } }
    fn konst_hint(&self, e: &E, t: Option<&Ty>) -> P { if let K::C(v) = e.k { self.konst(v, e.w, e.f, None, t) } else { self.ex(e) } }
    fn known_ty(&self, e: &E) -> Option<Ty> {
        match &e.k { K::V(v) => Some(self.ty[*v as usize].clone()), K::Ld(_) => Some(self.ex(e).ty), K::C(_) if e.w == self.p => Some(self.ex(e).ty).filter(|t| t.is_ptr()), K::Call(_) => Some(self.ex(e).ty), _ => None }
    }

    fn unary(&self, u: Un, a: &E, w: u8, f: bool) -> P {
        let pre = |s: &str, p: P, ty: Ty| { let mut v = vec![op(s)]; let q = Self::paren(p, 15); if q[0].t.starts_with('-') && s == "-" { v.push(op(" ")); } v.extend(q); P { t: v, prec: 15, ty, lit: false } };
        match u {
            Un::Neg => { let p = self.int(a); let t = p.ty.clone(); let r = pre("-", p, t); if w < 4 { self.cast(Ty::Int(w, false), r) } else { r } }
            Un::Not => { let p = self.int(a); let t = p.ty.clone(); let r = pre("~", p, t); if w < 4 { self.cast(Ty::Int(w, false), r) } else { r } }
            Un::LNot => pre("!", self.ex(a), Ty::Int(4, true)),
            Un::FNeg => { let p = self.flt(a); let t = p.ty.clone(); pre("-", p, t) }
            Un::Zx if a.is_bool() => { let mut p = self.ex(a); p.ty = Ty::Int(w, true); p }
            Un::Zx | Un::Sx if w == 16 => { let p = self.ex(a); let n = if matches!(p.ty, Ty::Flt(4)) { "_mm_set_ss_bits" } else if matches!(p.ty, Ty::Flt(_)) { "_mm_set_sd_bits" } else if a.w == 8 { "_mm_cvtsi64_si128" } else { "_mm_cvtsi32_si128" }; if a.as_c() == Some(0) { return self.call_text(tok("_mm_setzero_si128", Tk::Func), vec![], Ty::Named("__m128i", 16)); } self.call_text(tok(n, Tk::Func), vec![p.t], Ty::Named("__m128i", 16)) }
            Un::Zx | Un::Sx => {
                let s = u == Un::Sx;
                let p = self.want(a, s);
                // Small numbers become int by themselves.
                if w <= 4 && !p.lit { return P { ty: Ty::Int(w.max(4), true), ..p }; }
                self.cast(Ty::Int(w, s), p)
            }
            Un::Tr if a.w == 16 => { let p = self.ex(a); let (n, t) = match (f, w) { (true, 4) => ("_mm_low_float", Ty::Flt(4)), (true, _) => ("_mm_low_double", Ty::Flt(8)), (_, 4) => ("_mm_cvtsi128_si32", Ty::Int(4, true)), (_, 8) => ("_mm_cvtsi128_si64", Ty::Int(8, true)), _ => ("_mm_cvtsi128_si32", Ty::Int(4, true)) }; self.call_text(tok(n, Tk::Func), vec![p.t], t) }
            Un::Tr => { let p = self.int(a); self.cast(if w == 4 { Ty::Int(4, true) } else { Ty::Int(w, false) }, p) }
            Un::I2F => { let p = self.want(a, true); self.cast(Ty::Flt(w), p) }
            Un::F2F => { let p = self.flt(a); self.cast(Ty::Flt(w), p) }
            Un::F2I => { let p = self.flt(a); self.cast(Ty::Int(w, true), p) }
            Un::Bits => { let p = if f { self.int(a) } else { self.flt(a) }; let (n, t) = match (f, w) { (true, 4) => ("as_float", Ty::Flt(4)), (true, _) => ("as_double", Ty::Flt(8)), (_, 4) => ("as_int", Ty::Int(4, true)), _ => ("as_int64", Ty::Int(8, true)) }; self.call_text(tok(n, Tk::Func), vec![p.t], t) }
        }
    }

    fn binary(&self, o: Op, a: &E, b: &E, w: u8) -> P {
        use Op::*;
        let (s, prec) = match o {
            Add | FAdd => ("+", 12), Sub | FSub => ("-", 12), Mul | FMul => ("*", 13), DivS | DivU | FDiv => ("/", 13), ModS | ModU => ("%", 13),
            And => ("&", 8), Or => ("|", 6), Xor => ("^", 7), Shl => ("<<", 11), Shr | Sar => (">>", 11),
            Eq | FEq => ("==", 9), Ne | FNe => ("!=", 9), LtS | LtU | FLt => ("<", 10), LeS | LeU | FLe => ("<=", 10), GtS | GtU | FGt => (">", 10), GeS | GeU | FGe => (">=", 10),
            LAnd => ("&&", 5), LOr => ("||", 4), MulHs | MulHu => ("", 0),
        };
        let join = |a: P, b: P, ty: Ty| {
            // Mixed & | ^ and comparisons are clearer with brackets, even where C does not need them.
            let min = if (6..=8).contains(&prec) { 11 } else if prec == 4 { 6 } else { prec };
            let mut v = Self::paren(a, if (6..=8).contains(&prec) { 12.min(prec.max(11)) } else { min });
            v.push(op(&format!(" {s} ")));
            v.extend(Self::paren(b, if min == prec { prec + 1 } else { min }));
            P { t: v, prec, ty, lit: false }
        };
        let int = Ty::Int(4, true);
        match o {
            LAnd | LOr => { let (x, y) = (self.ex(a), self.ex(b)); // a chain of the same kind needs no brackets
                let mut v = Self::paren(x, if o == LOr { 4 } else { 5 }); if o == LOr && matches!(a.k, K::B(LAnd, ..)) { v = std::iter::once(op("(")).chain(v).chain([op(")")]).collect(); }
                v.push(op(&format!(" {s} ")));
                let mut y = Self::paren(y, if o == LOr { 4 } else { 5 }); if o == LOr && matches!(b.k, K::B(LAnd, ..)) { y = std::iter::once(op("(")).chain(y).chain([op(")")]).collect(); }
                v.extend(y);
                P { t: v, prec, ty: int, lit: false } }
            FAdd | FSub | FMul | FDiv => join(self.flt(a), self.flt(b), Ty::Flt(w)),
            FEq | FNe | FLt | FLe | FGt | FGe => join(self.flt(a), self.flt(b), int),
            MulHs | MulHu => { let (x, y) = (self.want(a, o == MulHs), self.want(b, o == MulHs)); self.call_text(tok(match (o, w) { (MulHs, 8) => "__mulh", (_, 8) => "__umulh", (MulHs, _) => "mul_high", _ => "mul_high_unsigned" }, Tk::Func), vec![x.t, y.t], Ty::Int(w, o == MulHs)) }
            Add | Sub if w == self.p && self.is_pointer(a) => {
                // Distances between pointers are plain numbers; everything else moves the pointer.
                if self.is_pointer(b) { return if o == Sub { let (x, y) = (self.int(a), self.int(b)); join(x, y, Ty::Int(w, true)) } else { join(self.int(a), self.int(b), Ty::Int(w, true)) }; }
                if o == Add { return self.address_from(a, b); }
                let p = self.ex(a);
                let p = if matches!(&p.ty, Ty::Ptr(t) if self.width(t) == 1) { p } else { self.cast(Ty::Char.ptr(), p) };
                let q = self.index(b);
                join(p, q, Ty::Char.ptr())
            }
            Add if w == self.p && self.is_pointer(b) => self.address_from(b, a),
            Add | Sub | Mul | And | Or | Xor => {
                let bits = matches!(o, And | Or | Xor);
                // x + -3  ->  x - 3
                if o == Add { if let Some(c) = b.as_c() { let c = sext(c, w); if c < 0 && c > -0x4000_0000 { let p = self.side(a, b, w); let t = p.ty.clone(); let mut v = Self::paren(p, 12); v.push(op(" - ")); v.push(self.num(c.unsigned_abs(), w, false, false)); return P { t: v, prec: 12, ty: t, lit: false }; } } }
                let mut x = self.side(a, b, w);
                let mut y = if let (true, Some(c)) = (bits, b.as_c()) { P { t: vec![self.num(c, w, true, c > 9)], prec: 16, ty: Ty::Int(w, true), lit: true } } else { self.side(b, a, w) };
                if w == 8 && self.width(&x.ty) < 8 && (self.width(&y.ty) < 8 || y.lit) { x = self.cast(Ty::Int(8, self.signed(&x.ty).unwrap_or(true)), x); }
                if x.lit && y.lit { y.lit = false; }
                let uns = self.signed(&x.ty) == Some(false) && self.width(&x.ty) >= 4 || self.signed(&y.ty) == Some(false) && self.width(&y.ty) >= 4 && !y.lit;
                join(x, y, Ty::Int(w, !uns))
            }
            Shl => { let x = self.int(a); let x = if w == 8 && self.width(&x.ty) < 8 { self.cast(Ty::Int(8, false), x) } else { x }; let t = x.ty.clone(); let y = self.shift(b); let mut p = join(x, y, if matches!(t, Ty::Int(..)) && w >= 4 { Ty::Int(w, self.signed(&t).unwrap_or(true)) } else { Ty::Int(w.max(4), true) }); if w < 4 { p.ty = Ty::Int(w, true); } p }
            Shr | Sar => { let x = self.want(a, o == Sar); let x = if x.lit { self.cast(Ty::Int(w, o == Sar), x) } else { x }; let y = self.shift(b); join(x, y, Ty::Int(w, o == Sar)) }
            DivS | ModS | DivU | ModU => { let s = matches!(o, DivS | ModS); let (x, y) = (self.want(a, s), self.want(b, s)); join(x, y, Ty::Int(w, s)) }
            Eq | Ne => {
                let ta = self.known_ty(a);
                if let (Some(c), Some(t)) = (b.as_c(), &ta) {
                    if matches!(t, Ty::Ptr(_) | Ty::Named(..)) { return join(self.ex(a), self.konst(c, b.w, false, None, Some(t)), int); }
                }
                if self.is_pointer(a) || self.is_pointer(b) { return join(self.ex(a), self.konst_hint(b, ta.as_ref()), int); }
                if a.w >= 4 { let (x, y) = (self.int(a), self.int(b)); return join(x, y, int); }
                // Small numbers: both sides must be widened the same way.
                let x = self.int(a);
                let s = self.signed(&x.ty).unwrap_or(false);
                let y = match b.as_c() { Some(c) => { let c = self.konst(c, b.w, false, Some(s), Some(&x.ty)); if s && !matches!(c.t[0].k, Tk::Str) { P { t: vec![tok(format!("{}", sext(b.as_c().unwrap(), b.w)), Tk::Num)], ..c } } else { c } } None => self.want(b, s) };
                join(x, y, int)
            }
            LtS | LeS | GtS | GeS | LtU | LeU | GtU | GeU => {
                let s = matches!(o, LtS | LeS | GtS | GeS);
                if self.is_pointer(a) && self.is_pointer(b) && !s { return join(self.ex(a), self.ex(b), int); }
                let (x, y) = if a.w >= 4 && !s {
                    // One unsigned side is enough.
                    let (x, y) = (self.int(a), self.int(b));
                    if !x.lit && self.signed(&x.ty) == Some(false) && self.width(&x.ty) == a.w || !y.lit && self.signed(&y.ty) == Some(false) && self.width(&y.ty) == a.w { let y = if y.lit { self.want(b, false) } else { y }; let x = if x.lit { self.want(a, false) } else { x }; (x, y) } else { (self.want(a, false), self.want(b, false)) }
                } else { (self.want(a, s), self.want(b, s)) };
                let y = if a.w == 1 { if let (Some(c), Ty::Char) = (b.as_c(), &x.ty) { self.konst(c, 1, false, Some(s), Some(&Ty::Char)) } else { y } } else { y };
                join(x, y, int)
            }
        }
    }
    fn shift(&self, b: &E) -> P { match b.as_c() { Some(c) => P { t: vec![tok(format!("{c}"), Tk::Num)], prec: 16, ty: Ty::Int(4, true), lit: true }, None => { let wide = masked(b, 4); let mut e = wide.as_ref().unwrap_or(b); while let K::U(Un::Tr | Un::Zx, x) = &e.k { if x.w > 8 { break; } e = x; } self.int(e) } } }

    /// One side of + - * & | ^; widening is left to C where the other side forces it anyway.
    fn side(&self, e: &E, other: &E, w: u8) -> P {
        if let K::U(u @ (Un::Zx | Un::Sx), x) = &e.k {
            let other_wide = !matches!(other.k, K::U(Un::Zx | Un::Sx, _) | K::C(_));
            if w == 8 && x.w >= 4 && other_wide && !x.is_bool() { let mut p = self.want(x, *u == Un::Sx); if !p.lit { p.ty = Ty::Int(8, true); } return p; }
        }
        self.int(e)
    }

    fn is_pointer(&self, e: &E) -> bool {
        if e.w != self.p { return false; }
        match &e.k {
            K::V(v) => self.ty[*v as usize].is_ptr(),
            K::Stk(_) | K::Imp(_) => true,
            K::C(c) => self.global(*c).is_some(),
            K::Ld(a) => self.deref(a, e.w, false).ty.is_ptr(),
            K::B(Op::Add, a, b) => self.is_pointer(a) || self.is_pointer(b),
            K::Call(_) => self.ex(e).ty.is_ptr(),
            _ => false,
        }
    }

    /// An index, without the widening that C does by itself.
    fn index(&self, e: &E) -> P {
        match &e.k { K::U(u @ (Un::Zx | Un::Sx), x) if !x.is_bool() && x.w >= 4 => self.want(x, *u == Un::Sx), _ => self.int(e) }
    }

    fn address_from(&self, a: &E, b: &E) -> P { self.address(&E::new(K::B(Op::Add, Box::new(a.clone()), Box::new(b.clone())), a.w)) }

    /// Writes an address as a pointer.
    fn address(&self, a: &E) -> P {
        let (b, off, idx) = self.split(a);
        let Some(b) = b else { return match &a.k { K::Stk(o) => P { t: vec![tok(format!("stack_{:X}", o.unsigned_abs()), Tk::Var)], prec: 16, ty: Ty::Char.ptr(), lit: false }, K::B(o, x, y) => { if self.is_pointer(x) && !matches!(x.k, K::B(..)) { let p = self.ex(x); let p = self.cast(Ty::Char.ptr(), p); let q = self.index(y); let mut v = p.t; v.push(op(" + ")); v.extend(Self::paren(q, 13)); return P { t: v, prec: 12, ty: Ty::Char.ptr(), lit: false }; } let (x, y) = (self.int(x), self.int(y)); let mut v = Self::paren(x, 12); v.push(op(if *o == Op::Sub { " - " } else { " + " })); v.extend(Self::paren(y, 13)); P { t: v, prec: 12, ty: Ty::Int(self.p, true), lit: false } } _ => self.ex(a) } };
        // `&name[3]`, `&info.field_8`
        let (name, el, addr_name): (Tok, Ty, bool) = match b {
            Base::Var(v) => (tok(self.name[v as usize].clone(), Tk::Var), match &self.ty[v as usize] { Ty::Ptr(t) => (**t).clone(), _ => {
                // Not a pointer after all: plain arithmetic.
                let mut p = P { t: vec![tok(self.name[v as usize].clone(), Tk::Var)], prec: 16, ty: Ty::Int(self.p, true), lit: false };
                if matches!(self.ty[v as usize], Ty::Named(..)) { p = self.cast(Ty::Int(self.p, true), p); }
                return self.sum(p, off, &idx, Ty::Int(self.p, true));
            } }, false),
            Base::Obj(o) => match &self.obj[o] { Shape::One(t) => (tok(self.oname[o].clone(), Tk::Var), t.clone(), true), Shape::Array(t, _) => (tok(self.oname[o].clone(), Tk::Var), t.clone(), false), Shape::Struct(s) => (tok(self.oname[o].clone(), Tk::Var), Ty::Struct(*s), true) },
            Base::Glob(g) => {
                if idx.is_empty() { return self.konst(self.ctx.a.img.base + g as u64, self.p, false, None, None); }
                let (t, arr) = self.gl.get(&g).cloned().unwrap_or((Ty::Char, true));
                (Tok { t: self.data_name(g), k: Tk::Data, to: Some(g) }, t, !arr)
            }
        };
        let base = || if addr_name { P { t: vec![op("&"), name.clone()], prec: 15, ty: el.clone().ptr(), lit: false } } else { P { t: vec![name.clone()], prec: 16, ty: el.clone().ptr(), lit: false } };
        if off == 0 && idx.is_empty() { return base(); }
        if let Ty::Struct(s) = el {
            if idx.is_empty() && self.structs[s].fields.contains_key(&off) {
                return P { t: vec![op("&"), name, op(if addr_name { "." } else { "->" }), tok(format!("field_{off:X}"), Tk::Var)], prec: 15, ty: self.structs[s].fields[&off].clone().ptr(), lit: false };
            }
        }
        let w = self.width(&el) as i64;
        if w > 0 && off % w == 0 && idx.len() <= 1 && idx.iter().all(|i| i.1 == w as u64) {
            let ty = el.clone().ptr();
            return self.scaled(base(), off / w, idx.first().map(|i| &i.0), ty);
        }
        self.sum(if w == 1 { base() } else { self.cast(Ty::Char.ptr(), base()) }, off, &idx, Ty::Char.ptr())
    }
    fn scaled(&self, b: P, n: i64, idx: Option<&E>, ty: Ty) -> P {
        let mut v = Self::paren(b, 12);
        if let Some(i) = idx { v.push(op(" + ")); v.extend(Self::paren(self.index(i), 13)); }
        if n != 0 { v.push(op(if n < 0 { " - " } else { " + " })); v.push(tok(format!("{}", n.unsigned_abs()), Tk::Num)); }
        P { t: v, prec: 12, ty, lit: false }
    }
    fn sum(&self, b: P, off: i64, idx: &[(E, u64)], ty: Ty) -> P {
        let mut v = Self::paren(b, 12);
        for (i, s) in idx {
            v.push(op(" + "));
            if *s == 1 { v.extend(Self::paren(self.index(i), 13)); } else {
                let p = self.index(i);
                let p = if self.p == 8 && self.width(&p.ty) < 8 { self.cast(Ty::Int(8, true), p) } else { p };
                v.extend(Self::paren(p, 13)); v.push(op(" * ")); v.push(tok(format!("{}", *s as i64), Tk::Num));
            }
        }
        if off != 0 { v.push(op(if off < 0 { " - " } else { " + " })); v.push(self.num(off.unsigned_abs(), 8, false, false)); }
        P { t: v, prec: 12, ty, lit: false }
    }

    /// Writes what is stored at an address.
    fn deref(&self, a: &E, w: u8, f: bool) -> P {
        let (b, off, idx) = self.split(a);
        let fallback = |s: &Self| {
            let p = s.address(a);
            let t = Self::plain(w, f, 0);
            if p.ty == t.clone().ptr() { let mut v = vec![op("*")]; v.extend(Self::paren(p, 15)); return P { t: v, prec: 15, ty: t, lit: false }; }
            let p = s.cast(t.clone().ptr(), p);
            let mut v = vec![op("*")];
            v.extend(p.t);
            P { t: v, prec: 15, ty: t, lit: false }
        };
        let Some(b) = b else {
            // table[i] where the table's address was itself just loaded
            if let (1, 0, [(x, 1)]) = (idx.len(), off, &idx[..]) { if let K::Ld(_) = x.k { return fallback(self); } }
            return fallback(self);
        };
        let (name, el, direct) = match b {
            Base::Var(v) => match &self.ty[v as usize] { Ty::Ptr(t) => (tok(self.name[v as usize].clone(), Tk::Var), (**t).clone(), false), _ => return fallback(self) },
            Base::Obj(o) => match &self.obj[o] {
                Shape::One(t) => (tok(self.oname[o].clone(), Tk::Var), t.clone(), true),
                Shape::Struct(s) => (tok(self.oname[o].clone(), Tk::Var), Ty::Struct(*s), true),
                Shape::Array(t, _) => (tok(self.oname[o].clone(), Tk::Var), t.clone(), false),
            },
            Base::Glob(g) => { let (t, arr) = self.gl.get(&g).cloned().unwrap_or((Self::plain(w, f, 0), false)); (Tok { t: self.data_name(g), k: Tk::Data, to: Some(g) }, t, !arr) }
        };
        if let Ty::Struct(s) = el {
            return match self.structs[s].fields.get(&off) {
                Some(t) if idx.is_empty() && self.width(t) == w => P { t: vec![name, op(if direct { "." } else { "->" }), tok(format!("field_{off:X}"), Tk::Var)], prec: 16, ty: t.clone(), lit: false },
                _ => fallback(self),
            };
        }
        if self.width(&el) != w || (matches!(el, Ty::Flt(_)) != f && f) { return fallback(self); }
        if direct { return if off == 0 && idx.is_empty() { P { t: vec![name], prec: 16, ty: el, lit: false } } else { fallback(self) }; }
        let w = w as i64;
        if off % w != 0 || idx.len() > 1 || idx.iter().any(|i| i.1 != w as u64) { return fallback(self); }
        if idx.is_empty() && off == 0 && matches!(b, Base::Var(_)) { return P { t: vec![op("*"), name], prec: 15, ty: el, lit: false }; }
        let mut v = vec![name, op("[")];
        let n = off / w;
        match idx.first() {
            Some((i, _)) => {
                let p = self.index(i);
                v.extend(if n != 0 { Self::paren(p, 12) } else { p.t });
                if n != 0 { v.push(op(if n < 0 { " - " } else { " + " })); v.push(tok(format!("{}", n.unsigned_abs()), Tk::Num)); }
            }
            None => v.push(tok(format!("{n}"), Tk::Num)),
        }
        v.push(op("]"));
        P { t: v, prec: 16, ty: el, lit: false }
    }

    /// The right side of an assignment to something of type `t`: C converts by itself.
    fn rhs(&self, e: &E, t: Ty) -> P {
        let tw = self.width(&t);
        match &e.k {
            K::C(v) => return self.konst(*v, e.w, matches!(t, Ty::Flt(_)), Some(self.signed(&t).unwrap_or(true)), Some(&t)),
            K::U(Un::Tr, a) if !e.f && a.w <= 8 && t != Ty::Bool => return self.int(a),
            K::U(u @ (Un::Zx | Un::Sx), a) if tw == e.w && e.w <= 8 && !a.is_bool() => return self.want(a, *u == Un::Sx),
            K::U(Un::Zx, a) if a.is_bool() => return self.ex(a),
            K::U(Un::I2F, a) if tw == e.w => return self.want(a, true),
            K::B(..) if e.w < 4 && !e.is_bool() && !e.f && t != Ty::Bool && roomy(e, 4).is_some() => return self.int(&roomy(e, 4).unwrap()),
            K::B(o, a, b) if e.w < 4 && !o.is_cmp() && !e.f && t != Ty::Bool => return self.binary(*o, a, b, e.w),
            _ => {}
        }
        if matches!(t, Ty::Flt(_)) && e.w <= 8 { return self.flt(e); }
        let p = self.ex(e);
        if matches!(p.ty, Ty::Flt(_)) && !e.f && !matches!(t, Ty::Flt(_)) { return self.int(e); }
        p
    }

    // ── Statements ──

    fn assign(&self, s: &S) -> Vec<Tok> {
        let (l, e) = match s {
            S::Set(v, e) => (P { t: vec![tok(self.name[*v as usize].clone(), Tk::Var)], prec: 16, ty: self.ty[*v as usize].clone(), lit: false }, e),
            S::Store(a, e) => {
                if e.w == 16 { let p = self.address(a); let p = self.cast(Ty::Named("__m128i", 16).ptr(), p); let v = self.ex(e).t; return self.call_text(tok("_mm_storeu_si128", Tk::Func), vec![p.t, v], Ty::Void).t; }
                (self.deref(a, e.w, e.f), e)
            }
            S::Eff(e) => return self.ex(e).t,
        };
        // x = x + 1  ->  x++   and   x = x * 2  ->  x *= 2
        let e2 = if let K::U(Un::Tr, x) = &e.k { &**x } else { e };
        if let K::B(o, a, b) = &e2.k {
            let sym = match o { Op::Add | Op::FAdd => "+", Op::Sub | Op::FSub => "-", Op::Mul | Op::FMul => "*", Op::And => "&", Op::Or => "|", Op::Xor => "^", Op::Shl => "<<", Op::Shr | Op::Sar => ">>", Op::DivS | Op::DivU | Op::FDiv => "/", Op::ModS | Op::ModU => "%", _ => "" };
            let me = |x: &E| { let p = self.ex(x); p.t.len() == l.t.len() && p.t.iter().zip(&l.t).all(|(a, b)| a.t == b.t) };
            let kind_ok = match o { Op::Shr | Op::DivU | Op::ModU => self.signed(&l.ty) == Some(false), Op::Sar | Op::DivS | Op::ModS => self.signed(&l.ty) == Some(true) || matches!(l.ty, Ty::Char), _ => true } && matches!(l.ty, Ty::Int(..) | Ty::Char | Ty::Flt(_) | Ty::Ptr(_));
            if !sym.is_empty() && e.w == e2.w && kind_ok && me(a) && !a.has_call() {
                let mut v = l.t.clone();
                if let Ty::Ptr(t) = &l.ty {
                    let n = self.width(t) as i64;
                    if let (Op::Add, Some(c)) = (o, b.as_c()) {
                        let c = sext(c, b.w);
                        if n > 0 && c % n == 0 {
                            let k = c / n;
                            if k == 1 { v.push(op("++")); } else if k == -1 { v.push(op("--")); } else { v.push(op(if k < 0 { " -= " } else { " += " })); v.push(tok(format!("{}", k.unsigned_abs()), Tk::Num)); }
                            return if l.prec < 16 && k.abs() == 1 { let mut x = vec![op("(")]; x.extend(l.t); x.push(op(if k > 0 { ")++" } else { ")--" })); x } else { v };
                        }
                    }
                } else {
                    let c = b.as_c().map(|c| sext(c, b.w));
                    match (o, c) {
                        (Op::Add, Some(c @ (1 | -1))) => { if l.prec < 16 { v.insert(0, op("(")); v.push(op(")")); } v.push(op(if c == 1 { "++" } else { "--" })); return v; }
                        (Op::Add, Some(c)) if c < 0 && c > -0x4000_0000 => { v.push(op(" -= ")); v.push(self.num(c.unsigned_abs(), b.w, false, false)); return v; }
                        _ => {}
                    }
                    v.push(op(&format!(" {sym}= ")));
                    let p = match o { Op::Shl | Op::Shr | Op::Sar => self.shift(b), Op::DivS | Op::ModS => self.want(b, true), Op::DivU | Op::ModU => self.want(b, false), Op::FAdd | Op::FSub | Op::FMul | Op::FDiv => self.flt(b), Op::And | Op::Or | Op::Xor if b.as_c().is_some_and(|c| c > 9) => P { t: vec![self.num(b.as_c().unwrap(), b.w, true, true)], prec: 16, ty: Ty::Int(b.w, false), lit: true }, _ => self.rhs(b, l.ty.clone()) };
                    v.extend(p.t);
                    return v;
                }
            }
        }
        let r = self.rhs(e, l.ty.clone());
        let mut v = l.t;
        v.push(op(" = "));
        v.extend(r.t);
        v
    }

    fn line(&mut self, ind: usize, t: Vec<Tok>, at: Vec<u32>) { self.lines.push(Line { indent: ind, toks: t, at }); }

    fn write(mut self, body: &[N], head: &Head) -> Printed {
        // First line: what it returns, its name, what it takes.
        let ret = if head.main.is_some() && head.ret.is_some() { Ty::Int(4, true) } else { match head.ret { None => Ty::Void, Some((w, true)) => Ty::Flt(w), Some((w, _)) => self.ret_type(body, w) } };
        let rt = self.type_name(&ret);
        let sp = if rt.ends_with('*') { "" } else { " " };
        let mut t = vec![tok(rt, Tk::Type), op(sp), Tok { t: head.name.clone(), k: Tk::Func, to: Some(head.start) }, op("(")];
        for (n, (v, w, f)) in head.params.iter().enumerate() {
            if n > 0 { t.push(op(", ")); }
            let (ty, name) = match v { Some(v) => (self.ty[*v as usize].clone(), self.name[*v as usize].clone()), None => match &head.main { Some(m) => { let (t, s) = main_args(m); (t.get(n).cloned().unwrap_or(Ty::Int(*w, true)), s.get(n).map(|s| s.to_string()).unwrap_or(format!("arg{}", n + 1))) } None => (if *f { Ty::Flt(*w) } else { Ty::Int(*w, true) }, format!("arg{}", n + 1)) } };
            let s = self.type_name(&ty);
            t.push(tok(s.clone(), Tk::Type));
            if !s.ends_with('*') { t.push(op(" ")); }
            t.push(tok(name, Tk::Var));
        }
        if head.variadic { t.push(op(if head.params.is_empty() { "..." } else { ", ..." })); }
        if head.params.is_empty() && !head.variadic { t.push(tok("void", Tk::Type)); }
        t.push(op(")"));
        self.prototype = t.iter().map(|t| t.t.as_str()).collect::<String>() + ";";
        self.line(0, t, vec![head.start]);
        self.line(0, vec![op("{")], vec![]);
        // Variables, grouped by type.
        let mut order = vec![];
        self.first_seen(body, &mut order);
        let params: HashSet<VarId> = head.params.iter().filter_map(|p| p.0).collect();
        let mut groups: Vec<(String, Vec<String>)> = vec![];
        for (v, _) in order {
            if params.contains(&v) { continue; }
            let t = self.type_name(&self.ty[v as usize]);
            let n = self.name[v as usize].clone();
            match groups.iter_mut().find(|g| g.0 == t && !t.ends_with('*') && g.1.len() < 8) { Some(g) => g.1.push(n), None => groups.push((t, vec![n])) }
        }
        let had = !groups.is_empty();
        for (t, n) in groups { let sp = if t.ends_with('*') { "" } else { " " }; self.line(1, vec![tok(t, Tk::Type), op(sp), tok(n.join(", "), Tk::Var), op(";")], vec![]); }
        let refs = self.used_objs(body);
        let mut objs = false;
        for i in 0..self.obj.len() {
            if !refs.contains(&i) { continue; }
            objs = true;
            let n = self.oname[i].clone();
            let (t, s) = match self.obj[i].clone() { Shape::One(t) => (t, n), Shape::Array(t, k) => (t, format!("{n}[{k}]")), Shape::Struct(k) => (Ty::Struct(k), n) };
            let ty = self.type_name(&t);
            let sp = if ty.ends_with('*') { "" } else { " " };
            self.line(1, vec![tok(ty, Tk::Type), op(sp), tok(s, Tk::Var), op(";")], vec![]);
        }
        let extra = { let mut es = vec![]; shape::exprs(body, &mut es); es.iter().any(|e| e.any(&|x| matches!(&x.k, K::Fun(n, _) if n == "extra_args"))) };
        if extra { self.line(1, vec![tok("va_list", Tk::Type), op(" "), tok("extra_args", Tk::Var), op(";")], vec![]); }
        if had || objs || extra { self.line(0, vec![], vec![]); }
        if extra {
            let last = head.params.last().map(|p| p.0.map(|v| self.name[v as usize].clone()).unwrap_or(format!("arg{}", head.params.len()))).unwrap_or_default();
            self.line(1, vec![tok("va_start", Tk::Func), op("("), tok("extra_args", Tk::Var), op(", "), tok(last, Tk::Var), op(");")], vec![]);
        }
        self.block(body, 1);
        self.line(0, vec![op("}")], vec![]);
        let mut used: HashSet<usize> = HashSet::new();
        for l in &self.lines { for t in &l.toks { if t.k == Tk::Type { for w in t.t.split(|c: char| !c.is_alphanumeric()) { if let Some(n) = w.strip_prefix('s').and_then(|n| n.parse::<usize>().ok()) { used.insert(n - 1); } } } } }
        let mut st = vec![];
        for (i, s) in self.structs.iter().enumerate() {
            if !used.contains(&i) { continue; }
            st.push(Line { indent: 0, toks: vec![tok(format!("struct s{}", i + 1), Tk::Type), op(" {")], at: vec![] });
            let mut o = 0;
            let mut pads = 0;
            for (off, t) in &s.fields {
                if *off > o { pads += 1; st.push(Line { indent: 1, toks: vec![tok("char", Tk::Type), op(" "), tok(format!("unknown{pads}[{}]", off - o), Tk::Var), op(";")], at: vec![] }); }
                st.push(Line { indent: 1, toks: vec![tok(self.decl(t, &format!("field_{off:X}")), Tk::Var), op(";")], at: vec![] });
                o = off + self.width(t) as i64;
            }
            if s.size > o { st.push(Line { indent: 1, toks: vec![tok("char", Tk::Type), op(" "), tok(format!("rest[{}]", s.size - o), Tk::Var), op(";")], at: vec![] }); }
            st.push(Line { indent: 0, toks: vec![op("};")], at: vec![] });
        }
        let data = self.gl.iter().map(|(r, (t, a))| (*r, self.type_name(t), *a)).collect();
        Printed { lines: self.lines, structs: st, prototype: self.prototype, data }
    }

    fn ret_type(&self, b: &[N], w: u8) -> Ty {
        let mut es = vec![];
        returns(b, &mut es);
        let tys: Vec<Ty> = es.iter().filter(|e| e.as_c().is_none() || self.is_pointer(e)).map(|e| match &e.k { K::U(Un::Tr, _) => Ty::Int(w, w >= 4), _ => self.ex(e).ty }).filter(|t| t.size(self.p) == w).collect();
        if es.iter().all(|e| e.is_bool() || matches!(&e.k, K::U(Un::Zx, x) if x.is_bool()) || matches!(e.as_c(), Some(0 | 1))) { return if w == 1 { Ty::Bool } else { Ty::Int(w, true) }; }
        if let Some(p) = tys.iter().find(|t| t.is_ptr() || matches!(t, Ty::Named(..))) { return p.clone(); }
        if w == 1 && tys.contains(&Ty::Char) { return Ty::Char; }
        if !tys.is_empty() && tys.iter().all(|t| self.signed(t) == Some(false)) { return Ty::Int(w, false); }
        Ty::Int(w, w >= 2 || true)
    }

    fn cond_line(&self, word: &str, c: &E, end: &str) -> Vec<Tok> {
        let mut t = vec![tok(word, Tk::Key), op(" (")];
        t.extend(self.ex(c).t);
        t.push(op(")"));
        t.push(op(end));
        t
    }

    fn block(&mut self, b: &[N], ind: usize) {
        for n in b {
            match n {
                N::Do(s) => { let mut t = self.assign(&s.s); let asm = t.first().is_some_and(|t| t.t.starts_with("__asm")); if !asm { t.push(op(";")); } self.line(ind, t, s.at.clone()); }
                N::If(c, yes, no, at) => {
                    self.if_chain(c, yes, no, at, ind, false);
                }
                N::Loop(k, body, at) => {
                    match k {
                        Kind::Forever => self.line(ind, vec![tok("while", Tk::Key), op(" ("), tok("true", Tk::Num), op(") {")], at.clone()),
                        Kind::While(c) => {
                            if body.is_empty() { let t = self.cond_line("while", c, ";"); self.line(ind, t, at.clone()); continue; }
                            let t = self.cond_line("while", c, " {"); self.line(ind, t, at.clone());
                        }
                        Kind::DoWhile(_) => self.line(ind, vec![tok("do", Tk::Key), op(" {")], vec![]),
                        Kind::For(a, c, s) => {
                            let mut t = vec![tok("for", Tk::Key), op(" (")];
                            let mut ats = at.clone();
                            if let Some(a) = a { t.extend(self.assign(&a.s)); ats.extend(&a.at); }
                            t.push(op("; "));
                            t.extend(self.ex(c).t);
                            t.push(op("; "));
                            t.extend(self.assign(&s.s));
                            ats.extend(&s.at);
                            t.push(op(if body.is_empty() { ");" } else { ") {" }));
                            self.line(ind, t, ats);
                            if body.is_empty() { continue; }
                        }
                    }
                    self.block(body, ind + 1);
                    if let Kind::DoWhile(c) = k { let mut t = vec![op("} ")]; t.extend(self.cond_line("while", c, ";")); self.line(ind, t, at.clone()); } else { self.line(ind, vec![op("}")], vec![]); }
                }
                N::Switch(e, cases, at) => {
                    let p = self.int(e);
                    let chars = matches!(p.ty, Ty::Char) || cases.iter().flat_map(|c| &c.values).all(|v| (0x20..0x7f).contains(v)) && cases.iter().flat_map(|c| &c.values).any(|v| (*v as u8).is_ascii_alphabetic()) && e.any(&|x| x.w == 1);
                    let mut t = vec![tok("switch", Tk::Key), op(" (")];
                    t.extend(p.t);
                    t.push(op(") {"));
                    self.line(ind, t, at.clone());
                    for Case { values, default, body } in cases {
                        let mut row = vec![];
                        for v in values { row.extend([tok("case", Tk::Key), op(" "), if chars { tok(format!("'{}'", *v as u8 as char), Tk::Str) } else { tok(format!("{v}"), Tk::Num) }, op(": ")]); if row.len() >= 32 { self.line(ind, std::mem::take(&mut row), vec![]); } }
                        if *default { row.extend([tok("default", Tk::Key), op(":")]); }
                        if !row.is_empty() { self.line(ind, row, vec![]); }
                        self.block(body, ind + 1);
                    }
                    self.line(ind, vec![op("}")], vec![]);
                }
                N::Break => self.line(ind, vec![tok("break", Tk::Key), op(";")], vec![]),
                N::Continue => self.line(ind, vec![tok("continue", Tk::Key), op(";")], vec![]),
                N::Goto(l) => self.line(ind, vec![tok("goto", Tk::Key), op(" "), tok(self.label(*l), Tk::Label), op(";")], vec![]),
                N::Label(l) => self.line(ind.saturating_sub(1), vec![tok(self.label(*l), Tk::Label), op(":;")], vec![]),
                N::Return(e, at) => {
                    let mut t = vec![tok("return", Tk::Key)];
                    if let Some(e) = e { t.push(op(" ")); let ty = if e.f { Ty::Flt(e.w) } else { Ty::Int(e.w, true) }; let p = if matches!(e.k, K::U(Un::Tr, _)) || e.f { self.rhs(e, ty) } else { self.ex(e) }; t.extend(p.t); }
                    t.push(op(";"));
                    self.line(ind, t, at.clone());
                }
                N::Never => {}
            }
        }
    }
    fn if_chain(&mut self, c: &E, yes: &[N], no: &[N], at: &[u32], ind: usize, chain: bool) {
        let mut t = if chain { vec![op("} "), tok("else", Tk::Key), op(" ")] } else { vec![] };
        t.extend(self.cond_line("if", c, " {"));
        self.line(ind, t, at.to_vec());
        self.block(yes, ind + 1);
        if let [N::If(c2, y2, n2, a2)] = no { return self.if_chain(c2, y2, n2, a2, ind, true); }
        if !no.is_empty() {
            self.line(ind, vec![op("} "), tok("else", Tk::Key), op(" {")], vec![]);
            self.block(no, ind + 1);
        }
        self.line(ind, vec![op("}")], vec![]);
    }
    fn label(&self, b: usize) -> String { format!("L{b}") }
}

fn returns<'a>(b: &'a [N], out: &mut Vec<&'a E>) {
    for n in b {
        match n {
            N::Return(Some(e), _) => out.push(e),
            N::If(_, x, y, _) => { returns(x, out); returns(y, out); }
            N::Loop(_, x, _) => returns(x, out),
            N::Switch(_, c, _) => c.iter().for_each(|c| returns(&c.body, out)),
            _ => {}
        }
    }
}

fn never_negative(e: &E) -> bool {
    match &e.k {
        K::B(Op::And, a, b) => b.as_c().is_some_and(|c| sext(c, e.w) >= 0) || never_negative(a) || never_negative(b),
        K::U(Un::Zx, _) => true,
        K::B(Op::Shr, _, c) => c.as_c().is_some_and(|c| c > 0),
        K::Sel(_, a, b) => never_negative(a) && never_negative(b),
        K::C(c) => sext(*c, e.w) >= 0,
        _ => false,
    }
}

/// What the first function of a program is always given.
fn main_args(kind: &str) -> (Vec<Ty>, &'static [&'static str]) {
    let c = if kind.starts_with('w') { Ty::Wide } else { Ty::Char };
    if kind.to_lowercase().contains("winmain") { (vec![Ty::Named("HINSTANCE", 0), Ty::Named("HINSTANCE", 0), c.ptr(), Ty::Int(4, true)], &["hInstance", "hPrevInstance", "lpCmdLine", "nShowCmd"]) } else { (vec![Ty::Int(4, true), c.clone().ptr().ptr(), c.ptr().ptr()], &["argc", "argv", "envp"]) }
}

/// Takes a sum apart: its parts, and the fixed numbers added up.
fn terms(a: &E) -> (Vec<E>, u64) {
    match &a.k {
        K::B(Op::Add, x, y) => { let (mut p, c) = terms(x); let (q, d) = terms(y); p.extend(q); (p, c.wrapping_add(d)) }
        K::B(Op::Sub, x, y) if y.as_c().is_some() => { let (p, c) = terms(x); (p, c.wrapping_sub(y.as_c().unwrap())) }
        K::C(c) => (vec![], *c),
        _ => (vec![a.clone()], 0),
    }
}

