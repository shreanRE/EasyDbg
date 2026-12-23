//! Gives every value its own name, tidies up, and folds small steps into readable expressions.

use super::expr::*;
use super::graph::Info;
use super::known;
use super::lift::{Lifted, Lifter, Loc, Obj, St, S, T};
use super::Ctx;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug)]
pub struct Var {
    pub loc: Loc,
    pub w: u8,
    pub f: bool,
    /// Has its value from before the function started.
    pub entry: bool,
}

pub struct B {
    pub rva: u32,
    pub preds: Vec<usize>,
    pub phis: Vec<(VarId, Vec<E>)>,
    pub st: Vec<St>,
    pub term: T,
    pub tat: Vec<u32>,
    /// Instructions behind each value that arrives at a meeting point.
    pub phi_at: HashMap<(VarId, usize), Vec<u32>>,
}

pub struct F {
    pub b: Vec<B>,
    pub vars: Vec<Var>,
    pub objs: Vec<Obj>,
    pub p: u8,
    /// Registers that carry arguments: general, floating point (one bit each).
    pub given: (u32, u32),
}

pub fn succ(t: &T) -> Vec<usize> {
    match t {
        T::Jmp(a) => vec![*a],
        T::Br(_, a, b) => vec![*a, *b],
        T::Switch(_, c, d) => { let mut v: Vec<usize> = c.iter().map(|c| c.1).chain(*d).collect(); v.sort_unstable(); v.dedup(); v }
        _ => vec![],
    }
}
pub fn retarget(t: &mut T, from: usize, to: usize) {
    let r = |x: &mut usize| if *x == from { *x = to };
    match t {
        T::Jmp(a) => r(a),
        T::Br(_, a, b) => { r(a); r(b); }
        T::Switch(_, c, d) => { c.iter_mut().for_each(|c| r(&mut c.1)); if let Some(d) = d { r(d) } }
        _ => {}
    }
}
pub fn term_exprs(t: &T) -> Vec<&E> {
    match t { T::Br(e, ..) | T::Switch(e, ..) => vec![e], T::Ret(a, b) => a.iter().chain(b).collect(), _ => vec![] }
}
pub fn term_exprs_mut(t: &mut T) -> Vec<&mut E> {
    match t { T::Br(e, ..) | T::Switch(e, ..) => vec![e], T::Ret(a, b) => a.iter_mut().chain(b).collect(), _ => vec![] }
}
pub fn st_exprs(s: &S) -> Vec<&E> { match s { S::Set(_, e) | S::Eff(e) => vec![e], S::Store(a, v) => vec![a, v] } }
pub fn st_exprs_mut(s: &mut S) -> Vec<&mut E> { match s { S::Set(_, e) | S::Eff(e) => vec![e], S::Store(a, v) => vec![a, v] } }

/// Blocks in the order they naturally run.
pub fn order(n: usize, next: &dyn Fn(usize) -> Vec<usize>) -> Vec<usize> {
    let mut seen = vec![false; n];
    let mut out = vec![];
    let mut stack = vec![(0usize, next(0), 0usize)];
    seen[0] = true;
    while let Some((b, s, i)) = stack.last_mut() {
        // Visit the last successor first, so the first one ends up right after its parent.
        if *i < s.len() {
            let x = s[s.len() - 1 - *i];
            *i += 1;
            if !seen[x] { seen[x] = true; stack.push((x, next(x), 0)); }
        } else { out.push(*b); stack.pop(); }
    }
    out.reverse();
    out
}

struct Build { defs: Vec<HashMap<u32, VarId>>, sealed: Vec<bool>, open: Vec<Vec<(u32, VarId)>>, locs: Vec<(Loc, u8)> }

impl F {
    pub fn build(l: Lifted, p: u8) -> F {
        let mut b: Vec<B> = l.blocks.into_iter().map(|b| B { rva: b.rva, preds: vec![], phis: vec![], st: b.st, term: b.term, tat: b.tat, phi_at: HashMap::new() }).collect();
        // An edge from a fork to a meeting point gets a block of its own.
        let mut count = vec![0; b.len()];
        for x in &b { for s in succ(&x.term) { count[s] += 1; } }
        for i in 0..b.len() {
            let s = succ(&b[i].term);
            if s.len() < 2 { continue; }
            for t in s {
                if count[t] > 1 {
                    let n = b.len();
                    let rva = b[t].rva;
                    b.push(B { rva, preds: vec![], phis: vec![], st: vec![], term: T::Jmp(t), tat: vec![], phi_at: HashMap::new() });
                    retarget(&mut b[i].term, t, n);
                }
            }
        }
        let mut f = F { b, vars: vec![], objs: l.objs, p, given: (0, 0) };
        f.preds();
        let ord = order(f.b.len(), &|i| succ(&f.b[i].term));
        let n = f.b.len();
        let mut bd = Build { defs: vec![HashMap::new(); n], sealed: vec![false; n], open: vec![vec![]; n], locs: l.locs };
        let mut done = vec![false; n];
        for &i in &ord {
            if f.b[i].preds.iter().all(|&p| done[p]) { f.seal(&mut bd, i); }
            let mut st = std::mem::take(&mut f.b[i].st);
            for s in &mut st {
                for e in st_exprs_mut(&mut s.s) { f.rename(&mut bd, i, e); }
                if let S::Set(l, e) = &mut s.s {
                    let v = f.new_var(&bd, *l);
                    f.vars[v as usize].f = e.f;
                    f.vars[v as usize].w = if e.w == 0 { 0 } else { e.w };
                    bd.defs[i].insert(*l, v);
                    *l = v;
                }
            }
            f.b[i].st = st;
            let mut t = std::mem::replace(&mut f.b[i].term, T::End);
            for e in term_exprs_mut(&mut t) { f.rename(&mut bd, i, e); }
            f.b[i].term = t;
            done[i] = true;
            for k in succ(&f.b[i].term) { if !bd.sealed[k] && f.b[k].preds.iter().all(|&p| done[p]) { f.seal(&mut bd, k); } }
        }
        f
    }

    /// Everything so far, for finding mistakes.
    pub fn dump(&self, what: &str) {
        eprintln!("── {what}");
        for (i, b) in self.b.iter().enumerate() {
            eprintln!("B{i} {:X} from {:?}", b.rva, b.preds);
            for (v, a) in &b.phis { eprintln!("  v{v}:{}{:?} = meet {}", self.vars[*v as usize].w, self.vars[*v as usize].loc, a.iter().map(show).collect::<Vec<_>>().join(", ")); }
            for s in &b.st { eprintln!("  {:X}: {}", s.at.first().unwrap_or(&0), match &s.s { S::Set(v, e) => format!("v{v}:{}{:?} = {}", self.vars[*v as usize].w, self.vars[*v as usize].loc, show(e)), S::Store(a, v) => format!("[{}] = {}", show(a), show(v)), S::Eff(e) => show(e) }); }
            eprintln!("  -> {}", match &b.term { T::Jmp(t) => format!("{t}"), T::Br(c, a, b) => format!("{} ? {a} : {b}", show(c)), T::Ret(a, b) => format!("ret {} {}", a.as_ref().map(show).unwrap_or_default(), b.as_ref().map(show).unwrap_or_default()), t => format!("{t:?}") });
        }
    }

    pub fn preds(&mut self) {
        let ord: HashSet<usize> = order(self.b.len(), &|i| succ(&self.b[i].term)).into_iter().collect();
        for b in &mut self.b { b.preds.clear(); }
        for i in 0..self.b.len() {
            if !ord.contains(&i) { self.b[i].st.clear(); self.b[i].term = T::End; continue; }
            for s in succ(&self.b[i].term) { self.b[s].preds.push(i); }
        }
    }

    fn new_var(&mut self, bd: &Build, l: u32) -> VarId {
        let (loc, w) = bd.locs[l as usize];
        self.vars.push(Var { loc, w, f: matches!(loc, Loc::Fpu), entry: false });
        self.vars.len() as u32 - 1
    }
    fn rename(&mut self, bd: &mut Build, b: usize, e: &mut E) {
        if let K::R(l) = e.k {
            let v = self.read(bd, l, b);
            e.k = K::V(v);
            // Slots keep the size of the variable; the reader asks for what it needs.
            e.w = self.vars[v as usize].w;
            return;
        }
        for k in e.kids_mut() { self.rename(bd, b, k); }
    }
    fn read(&mut self, bd: &mut Build, l: u32, b: usize) -> VarId {
        if let Some(v) = bd.defs[b].get(&l) { return *v; }
        let v = if !bd.sealed[b] {
            let v = self.new_var(bd, l);
            bd.open[b].push((l, v));
            v
        } else if self.b[b].preds.is_empty() {
            let v = self.new_var(bd, l);
            self.vars[v as usize].entry = true;
            v
        } else if self.b[b].preds.len() == 1 {
            let p = self.b[b].preds[0];
            self.read(bd, l, p)
        } else {
            let v = self.new_var(bd, l);
            bd.defs[b].insert(l, v);
            self.fill(bd, l, b, v);
            v
        };
        bd.defs[b].insert(l, v);
        v
    }
    fn fill(&mut self, bd: &mut Build, l: u32, b: usize, v: VarId) {
        let args = self.b[b].preds.clone().into_iter().map(|p| { let x = self.read(bd, l, p); E::v(x, self.vars[x as usize].w) }).collect();
        self.b[b].phis.push((v, args));
    }
    fn seal(&mut self, bd: &mut Build, b: usize) {
        if bd.sealed[b] { return; }
        bd.sealed[b] = true;
        for (l, v) in std::mem::take(&mut bd.open[b]) { self.fill(bd, l, b, v); }
    }

    // ── Tidying up ──

    fn every(&mut self, f: &mut dyn FnMut(&mut E, &mut Vec<u32>)) {
        for b in &mut self.b {
            for (v, a) in &mut b.phis { for (i, e) in a.iter_mut().enumerate() { let mut at = b.phi_at.remove(&(*v, i)).unwrap_or_default(); f(e, &mut at); if !at.is_empty() { b.phi_at.insert((*v, i), at); } } }
            for s in &mut b.st { let St { s, at } = s; for e in st_exprs_mut(s) { f(e, at); } }
            for e in term_exprs_mut(&mut b.term) { f(e, &mut b.tat); }
        }
    }

    pub fn clean(&mut self) {
        for _ in 0..14 {
            let mut rep: Vec<Option<(E, u32)>> = vec![None; self.vars.len()];
            for b in &self.b {
                for s in &b.st { if let S::Set(v, e) = &s.s { if cheap(e) { rep[*v as usize] = Some((e.clone(), s.at.first().copied().unwrap_or(0))); } } }
                for (v, args) in &b.phis {
                    let mut one: Option<&E> = None;
                    let mut same = true;
                    for a in args {
                        if a.as_v() == Some(*v) { continue; }
                        match one { None => one = Some(a), Some(o) if o == a => {} _ => { same = false; break } }
                    }
                    if same { rep[*v as usize] = Some((one.cloned().unwrap_or(E::junk(self.vars[*v as usize].w)), 0)); }
                }
            }
            // Follow chains of copies to their start, minding circles.
            for v in 0..rep.len() {
                let mut hops = 0;
                while let Some((E { k: K::V(u), .. }, at)) = &rep[v] {
                    let (u, at) = (*u as usize, *at);
                    hops += 1;
                    if u == v || hops > 40 { rep[v] = None; break; }
                    match &rep[u] { Some((e, _)) if e.w == self.vars[v].w || e.w == self.vars[u].w => rep[v] = Some((e.clone(), at)), _ => break }
                }
            }
            let mut changed = false;
            self.every(&mut |e, at| {
                let old = std::mem::replace(e, E::junk(0));
                *e = old.rewrite(&mut |x| {
                    let K::V(v) = x.k else { return None };
                    let (r, a) = rep[v as usize].as_ref()?;
                    changed = true;
                    if *a != 0 && !at.contains(a) && at.len() < 40 { at.push(*a); }
                    let mut r = r.clone();
                    if r.w != x.w && r.w != 0 { r = if r.w > x.w { E::tr(r, x.w) } else { E::zx(r, x.w) }; }
                    Some(r)
                });
            });
            let gone = self.sweep();
            if !changed && !gone { break; }
        }
    }

    /// Was a guess about the stack wrong?
    pub fn lost(&self) -> bool {
        let bad = |e: &E| e.any(&|x| matches!(&x.k, K::Fun(n, _) if n == "lost"));
        self.b.iter().any(|b| b.st.iter().any(|s| st_exprs(&s.s).into_iter().any(bad)) || b.phis.iter().any(|p| p.1.iter().any(bad)) || term_exprs(&b.term).into_iter().any(bad))
    }

    /// Where two paths meet with different flags, decide the condition on each path instead.
    pub fn split_flags(&mut self) {
        let mut made: HashMap<(VarId, Cc), VarId> = HashMap::new();
        loop {
            let mut home: HashMap<VarId, (usize, usize)> = HashMap::new();
            for (bi, b) in self.b.iter().enumerate() { for (i, (v, _)) in b.phis.iter().enumerate() { if self.vars[*v as usize].loc == Loc::Flags { home.insert(*v, (bi, i)); } } }
            let mut want: Vec<(VarId, Cc)> = vec![];
            let next = self.vars.len() as u32;
            self.every(&mut |e, _| {
                let x = std::mem::replace(e, E::junk(0));
                *e = x.rewrite(&mut |x| {
                    let K::Cc(c, f) = &x.k else { return None };
                    let v = f.as_v().filter(|v| home.contains_key(v))?;
                    let n = *made.entry((v, *c)).or_insert_with(|| { want.push((v, *c)); next + want.len() as u32 - 1 });
                    Some(E::v(n, 1))
                });
            });
            if want.is_empty() { return; }
            for (v, c) in want {
                let (b, i) = home[&v];
                let n = self.vars.len() as u32;
                self.vars.push(Var { loc: Loc::Tmp, w: 1, f: false, entry: false });
                let args = self.b[b].phis[i].1.iter().map(|a| E::new(K::Cc(c, Box::new(a.clone())), 1)).collect();
                self.b[b].phis.push((n, args));
            }
        }
    }

    pub fn uses(&self) -> Vec<u32> {
        let mut n = vec![0u32; self.vars.len()];
        let mut c = |e: &E| e.walk(&mut |x| if let K::V(v) = x.k { n[v as usize] += 1 });
        for b in &self.b {
            for (_, a) in &b.phis { a.iter().for_each(&mut c); }
            for s in &b.st { st_exprs(&s.s).into_iter().for_each(&mut c); }
            term_exprs(&b.term).into_iter().for_each(&mut c);
        }
        n
    }

    /// Drops everything whose result nobody uses.
    pub fn sweep(&mut self) -> bool {
        let mut live = vec![false; self.vars.len()];
        let mut defs: Vec<Vec<(usize, usize, bool)>> = vec![vec![]; self.vars.len()];
        let mut todo: Vec<VarId> = vec![];
        fn mark(e: &E, live: &mut [bool], todo: &mut Vec<VarId>) { e.walk(&mut |x| if let K::V(v) = x.k { if !live[v as usize] { live[v as usize] = true; todo.push(v); } }); }
        for (bi, b) in self.b.iter().enumerate() {
            for (i, (v, _)) in b.phis.iter().enumerate() { defs[*v as usize].push((bi, i, true)); }
            for (i, s) in b.st.iter().enumerate() {
                match &s.s {
                    S::Set(v, e) => { defs[*v as usize].push((bi, i, false)); if e.has_call() { mark(e, &mut live, &mut todo); } }
                    S::Store(a, v) if matches!(a.k, K::Stk(_)) && v.k == K::J => {}
                    s => for e in st_exprs(s) { mark(e, &mut live, &mut todo); },
                }
            }
            for e in term_exprs(&b.term) { mark(e, &mut live, &mut todo); }
        }
        while let Some(v) = todo.pop() {
            for (b, i, phi) in defs[v as usize].clone() {
                if phi { for a in &self.b[b].phis[i].1 { mark(a, &mut live, &mut todo); } }
                else if let S::Set(_, e) = &self.b[b].st[i].s { mark(e, &mut live, &mut todo); }
            }
        }
        let mut any = false;
        for b in &mut self.b {
            let n = b.phis.len() + b.st.len();
            b.phis.retain(|p| live[p.0 as usize]);
            b.st.retain_mut(|s| match &mut s.s {
                S::Set(v, _) if live[*v as usize] => true,
                S::Set(_, e) => { if e.has_call() { let e = std::mem::replace(e, E::junk(0)); s.s = S::Eff(e); true } else { false } }
                S::Store(a, v) => !(matches!(a.k, K::Stk(_)) && v.k == K::J),
                S::Eff(e) => e.has_call(),
            });
            any |= n != b.phis.len() + b.st.len();
        }
        any
    }

    /// What each variable was set to, if that is simple arithmetic.
    fn pure_defs(&self) -> HashMap<VarId, &E> {
        self.b.iter().flat_map(|b| &b.st).filter_map(|s| if let S::Set(v, e) = &s.s { Some((*v, e)) } else { None }).filter(|(_, e)| !e.has_call() && !e.has_load()).collect()
    }

    // ── Guesses about calls and results ──

    fn junky(&self) -> Vec<bool> {
        // The function's own arguments are fine; other registers hold leftovers of the caller.
        let own = |l: Loc| match l { Loc::Gpr(r) => if self.p == 8 { matches!(r, 1 | 2 | 8 | 9) && self.given.0 & 1 << r != 0 } else { matches!(r, 1 | 2) && self.given.0 & 1 << r != 0 }, Loc::Xmm(r) => self.given.1 & 1 << r != 0, _ => true };
        let mut j: Vec<bool> = self.vars.iter().map(|v| v.entry && !own(v.loc)).collect();
        loop {
            let mut more = false;
            for b in &self.b { for (v, a) in &b.phis { if !j[*v as usize] && a.iter().any(|e| is_junk(e, &j)) { j[*v as usize] = true; more = true; } } }
            if !more { return j; }
        }
    }

    pub fn trim_calls(&mut self) {
        let j = self.junky();
        let p = self.p;
        let vars = self.vars.clone();
        self.every(&mut |e, _| {
            let old = std::mem::replace(e, E::junk(0));
            *e = trim(old, &j, p, &vars);
        });
        // An argument of this very function, still sitting in its register.
        fn untouched(e: &E, vars: &[Var]) -> bool { e.as_v().is_some_and(|v| vars[v as usize].entry && matches!(vars[v as usize].loc, Loc::Gpr(_))) }
        fn trim(mut e: E, j: &[bool], p: u8, vars: &[Var]) -> E {
            for k in e.kids_mut() { let t = std::mem::replace(k, E::junk(0)); *k = trim(t, j, p, vars); }
            if let K::Call(c) = &mut e.k {
                while c.args.len() > c.weak && (is_junk(c.args.last().unwrap(), j) || p == 8 && untouched(c.args.last().unwrap(), vars)) { c.args.pop(); }
                if p == 8 && c.weak < c.args.len() {
                    // Leftovers: the function's own address, or something already passed.
                    if let Tgt::Ptr(t) = &c.target { if let Some(n) = c.args.iter().position(|a| a == t) { c.args.truncate(n.max(c.weak)); } }
                    while c.args.len() > c.weak.max(2) && c.args[..c.args.len() - 1].contains(c.args.last().unwrap()) && c.args.last().unwrap().as_c().is_none() { c.args.pop(); }
                }
                if p == 4 && c.weak < c.args.len() {
                    // Maybe an object pointer in ecx.
                    let this = c.args.pop().unwrap();
                    let in_target = matches!(&c.target, Tgt::Ptr(t) if this.as_v().is_some_and(|v| matches!(&t.k, K::Ld(a) if matches!(&a.k, K::V(x) if *x == v) || matches!(&a.k, K::B(Op::Add, x, _) if x.as_v() == Some(v)))));
                    if !in_target && this.as_v().is_some() { c.args.insert(0, this); }
                }
                c.weak = usize::MAX;
            }
            e
        }
    }

    /// Decides what the function gives back.
    pub fn results(&mut self, ctx: &Ctx, start: u32, info: &Info, is_main: bool) {
        let j = self.junky();
        let uses = self.uses();
        let rets: Vec<usize> = (0..self.b.len()).filter(|&i| matches!(self.b[i].term, T::Ret(..))).collect();
        if rets.is_empty() { return; }
        let float = if self.p == 8 { info.ret_float.is_some() } else { rets.iter().all(|&i| matches!(&self.b[i].term, T::Ret(_, Some(e)) if !is_junk(e, &j))) };
        if float && !is_main && rets.iter().all(|&i| matches!(&self.b[i].term, T::Ret(_, Some(e)) if !is_junk(e, &j))) {
            let w = info.ret_float.unwrap_or(8);
            for &i in &rets { if let T::Ret(a, Some(e)) = &mut self.b[i].term { *a = None; let x = std::mem::replace(e, E::junk(0)); let mut x = if self.p == 8 { E::tr(x, w) } else { x }; if matches!(x.k, K::C(_) | K::V(_)) { x.f = true; } *e = x; } }
            return;
        }
        let mut callers = callers_read(ctx, start);
        // Functions offered to other programs have callers we cannot see.
        if callers.0 == Some(false) && ctx.a.img.exports.iter().any(|e| e.rva == start) { callers.0 = None; }
        let sig = ctx.names.get(&start).or_else(|| ctx.a.names.get(&start)).and_then(|n| known::sig(n, self.p));
        if let Some(s) = &sig { callers.0 = Some(s.ret != known::Ty::Void); }
        let mut pairs = vec![];
        for &i in &rets { if let T::Ret(a, f) = &mut self.b[i].term { *f = None; if let Some(E { k: K::Fun(n, v), .. }) = a { if n == "pair" { let d = v.pop().unwrap(); *a = v.pop(); pairs.push((i, d)); } } } }
        let val = |i: usize| if let T::Ret(Some(e), _) = &self.b[i].term { Some(e) } else { None };
        let defs = self.all_defs();
        let bad = rets.iter().any(|&i| val(i).is_none_or(|e| is_junk(e, &j)));
        let mut void = (bad || sig.is_some_and(|s| s.ret == known::Ty::Void)) && !is_main;
        if !void && !is_main {
            let sure = rets.iter().any(|&i| self.on_purpose(val(i).unwrap(), &uses, &defs, 0));
            let from_call = rets.iter().all(|&i| self.is_call_result(val(i).unwrap(), &defs));
            void = !sure && match callers.0 { Some(used) => !used, None => !from_call && false };
        }
        if void { for &i in &rets { self.b[i].term = T::Ret(None, None); } return; }
        // One 64-bit value split over both registers can only be a 64-bit answer.
        let whole = |i: usize, d: &E| val(i).is_some_and(|lo| self.one_number(lo, d, &defs, 0));
        let wide = callers.1 || pairs.iter().any(|(i, d)| whole(*i, d));
        if wide && pairs.len() == rets.len() && pairs.iter().all(|(_, d)| !is_junk(d, &j)) {
            for (i, d) in pairs {
                if let T::Ret(Some(a), _) = &mut self.b[i].term {
                    let lo = std::mem::replace(a, E::junk(0));
                    let lo = E::tr(lo, 4);
                    let nice = { let defs = self.b.iter().flat_map(|b| &b.st).filter_map(|s| if let S::Set(v, e) = &s.s { Some((*v, vec![e])) } else { None }).collect(); join64(&lo, &d).or_else(|| join64(&self.open(&lo, &defs, 8), &self.open(&d, &defs, 8))).filter(|x| x.size() < 30) };
                    self.b[i].term = T::Ret(Some(nice.unwrap_or_else(|| pair(lo, d))), None);
                }
            }
            return;
        }
        let mut w = 0;
        let mut small = 0;
        for &i in &rets { if let Some(e) = val(i) { match self.width(e, &defs, 0) { Some(n @ (1 | 2)) => small = n, Some(n) => w = w.max(n), None => {} } } }
        let w = if is_main { 4 } else if small > 0 { small } else if w == 0 { 4 } else { w.min(self.p) };
        for &i in &rets { if let T::Ret(Some(a), _) = &mut self.b[i].term { let x = std::mem::replace(a, E::junk(0)); *a = E::tr(x, w); } }
    }

    fn all_defs(&self) -> HashMap<VarId, Vec<&E>> {
        let mut m: HashMap<VarId, Vec<&E>> = HashMap::new();
        for b in &self.b {
            for s in &b.st { if let S::Set(v, e) = &s.s { m.entry(*v).or_default().push(e); } }
            for (v, a) in &b.phis { m.insert(*v, a.iter().collect()); }
        }
        m
    }
    fn one_number(&self, lo: &E, hi: &E, defs: &HashMap<VarId, Vec<&E>>, depth: u32) -> bool {
        if let (Some(a), Some(b)) = (lo.as_v().and_then(|v| defs.get(&v)), hi.as_v().and_then(|v| defs.get(&v))) {
            // The same choice of paths for both halves.
            // Loaded from two places right next to each other.
            if let ([E { k: K::Ld(x), .. }], [E { k: K::Ld(y), .. }]) = (&a[..], &b[..]) { if **y == E::add((**x).clone(), E::c(4, x.w)) { return true; } }
            if a.len() > 1 && a.len() == b.len() && depth < 4 { return a.iter().zip(b).any(|(a, b)| self.one_number(a, b, defs, depth + 1)); }
        }
        if lo.w == 4 && lo.as_c().is_none() && join64(lo, hi).is_some_and(|x| !matches!(x.k, K::U(Un::Zx, _))) { return true; }
        let (lo, hi) = (self.open(lo, defs, 8), self.open(hi, defs, 8));
        if lo.as_c().is_some() || lo.w != 4 { return false; }
        join64(&lo, &hi).is_some_and(|x| !matches!(x.k, K::U(Un::Zx, _)))
    }
    /// Replaces names by the plain arithmetic behind them.
    fn open(&self, e: &E, defs: &HashMap<VarId, Vec<&E>>, depth: u32) -> E {
        if depth == 0 { return e.clone(); }
        e.clone().rewrite(&mut |x| { let d = x.as_v().and_then(|v| defs.get(&v)).filter(|d| d.len() == 1 && !d[0].has_call() && !d[0].has_load() && d[0].w == x.w && d[0].size() < 12)?; Some(self.open(d[0], defs, depth - 1)) })
    }

    /// 32-bit programs pass 64-bit numbers in two halves. Where both halves are only
    /// ever used together, treat them as one argument.
    pub fn wide_args(&mut self) {
        if self.p == 8 { return; }
        let mut found: Vec<(VarId, VarId)> = vec![];
        self.every(&mut |e, _| e.walk(&mut |x| {
            if let K::B(Op::Or, h, l) = &x.k {
                if let (K::B(Op::Shl, h, n), K::U(Un::Zx, l)) = (&h.k, &l.k) { if n.as_c() == Some(32) { if let K::U(Un::Zx, h) = &h.k { if let (K::V(h), K::V(l)) = (&h.k, &l.k) { if !found.contains(&(*h, *l)) { found.push((*h, *l)); } } } } }
            }
        }));
        for (h, l) in found {
            let (a, b) = (self.vars[h as usize].clone(), self.vars[l as usize].clone());
            let (Loc::Slot(x), Loc::Slot(y)) = (a.loc, b.loc) else { continue };
            if !a.entry || !b.entry || x != y + 4 || a.w != 4 || b.w != 4 { continue; }
            let n = self.vars.len() as u32;
            self.vars.push(Var { loc: Loc::Slot(y), w: 8, f: false, entry: true });
            self.every(&mut |e, _| {
                let q = std::mem::replace(e, E::junk(0));
                *e = q.rewrite(&mut |q| match q.k { K::V(v) if v == l => Some(E::tr(E::v(n, 8), 4)), K::V(v) if v == h => Some(E::tr(E::bin(Op::Shr, E::v(n, 8), E::c(32, 1)), 4)), _ => None });
            });
        }
    }

    fn core(e: &E) -> &E { match &e.k { K::U(Un::Zx | Un::Sx | Un::Tr, x) | K::Ins(_, _, x) => Self::core(x), _ => e } }
    fn on_purpose(&self, e: &E, uses: &[u32], defs: &HashMap<VarId, Vec<&E>>, depth: u32) -> bool {
        let e = Self::core(e);
        match &e.k {
            K::C(_) | K::Stk(_) | K::Imp(_) => true,
            K::V(v) => {
                let Some(d) = defs.get(v) else { return self.vars[*v as usize].entry };
                if depth > 6 { return false; }
                if d.len() > 1 { return d.iter().any(|x| self.on_purpose(x, uses, defs, depth + 1)); }
                !d[0].has_call() && uses[*v as usize] == 1
            }
            _ => true,
        }
    }
    fn is_call_result(&self, e: &E, defs: &HashMap<VarId, Vec<&E>>) -> bool {
        Self::core(e).as_v().and_then(|v| defs.get(&v)).is_some_and(|d| d.iter().all(|x| x.has_call()))
    }
    fn width(&self, e: &E, defs: &HashMap<VarId, Vec<&E>>, depth: u32) -> Option<u8> {
        match &e.k {
            K::C(_) | K::J => None,
            K::Ins(0, _, v) => Some(v.w),
            K::U(Un::Zx, x) if x.w < 4 => Some(4),
            K::U(Un::Zx, x) => Some(self.width(x, defs, depth + 1).filter(|&n| n >= 4).unwrap_or(x.w)),
            K::V(v) => {
                let Some(d) = defs.get(v) else { return Some(e.w) };
                if depth > 5 { return None; }
                if d.len() > 1 {
                    let ws: Vec<u8> = d.iter().filter(|x| x.as_v() != Some(*v)).filter_map(|x| self.width(x, defs, depth + 1)).collect();
                    return ws.iter().copied().find(|w| *w < 4).or(ws.iter().copied().max());
                }
                if matches!(d[0].k, K::V(_) | K::U(..) | K::Ins(..)) { self.width(d[0], defs, depth + 1) } else { Some(e.w) }
            }
            _ => Some(e.w),
        }
    }

    // ── Sizes ──

    /// Registers are wide, but the program often uses only part. Shrink variables to what matters.
    pub fn narrow(&mut self) {
        let n = self.vars.len();
        let mut need = vec![0u8; n];
        for b in &self.b {
            for s in &b.st {
                match &s.s {
                    S::Set(_, e) => if e.has_call() || e.has_load() { demand(e, e.w, &mut need) },
                    S::Store(a, v) => { demand(a, a.w, &mut need); demand(v, v.w, &mut need); }
                    S::Eff(e) => demand(e, e.w, &mut need),
                }
            }
            for e in term_exprs(&b.term) { demand(e, e.w, &mut need); }
        }
        loop {
            let before = need.clone();
            for b in self.b.iter().rev() {
                for s in b.st.iter().rev() { if let S::Set(v, e) = &s.s { let d = need[*v as usize]; if d > 0 { demand(e, d.min(e.w), &mut need); } } }
                for (v, a) in &b.phis { let d = need[*v as usize]; if d > 0 { for e in a { demand(e, d.min(e.w), &mut need); } } }
            }
            if before == need { break; }
        }
        // Values that never have anything in their upper half.
        let mut small = vec![0u8; n];
        for (v, x) in self.vars.iter().enumerate() { if x.entry { small[v] = x.w; } }
        loop {
            let before = small.clone();
            for b in &self.b {
                for s in &b.st { if let S::Set(v, e) = &s.s { small[*v as usize] = small[*v as usize].max(fits(e, &small)); } }
                for (v, a) in &b.phis { for e in a { small[*v as usize] = small[*v as usize].max(fits(e, &small)); } }
            }
            if before == small { break; }
        }
        let mut new: Vec<u8> = self.vars.iter().map(|v| v.w).collect();
        for v in 0..n {
            let w = self.vars[v].w;
            if w <= 1 { continue; }
            let round = |x: u8| match x { 0 => w, 1 => 1, 2 => 2, 3 | 4 => 4, 5..=8 => 8, _ => 16 };
            let mut t = round(need[v]).min(w);
            // Tiny numbers held in a full register are still ordinary numbers.
            let s = round(small[v]);
            if s < t { t = t.min(s.max(4)); }
            new[v] = t;
        }
        let old: Vec<u8> = self.vars.iter().map(|v| v.w).collect();
        for b in &mut self.b {
            for s in &mut b.st { if let S::Set(v, e) = &mut s.s { let v = *v as usize; if new[v] < e.w { let x = std::mem::replace(e, E::junk(0)); *e = shrink(x, new[v]); } } }
            for (v, a) in &mut b.phis { let v = *v as usize; for e in a { if new[v] < e.w { let x = std::mem::replace(e, E::junk(0)); *e = shrink(x, new[v]); } } }
        }
        for v in 0..n { self.vars[v].w = new[v]; }
        self.every(&mut |e, _| {
            let x = std::mem::replace(e, E::junk(0));
            *e = x.rewrite(&mut |x| {
                let K::V(v) = x.k else { return None };
                let v = v as usize;
                if new[v] >= x.w || old[v] == new[v] { return None; }
                Some(E::zx(E { k: x.k.clone(), w: new[v], f: false }, x.w))
            });
        });
    }

    /// Marks which variables hold floating point numbers.
    pub fn kinds(&mut self) {
        for _ in 0..6 {
            let mut f: Vec<bool> = self.vars.iter().map(|v| v.f && v.w >= 4 && v.w <= 8 && v.entry).collect();
            for b in &self.b {
                for s in &b.st { if let S::Set(v, e) = &s.s { f[*v as usize] = e.f && e.w <= 8; } }
            }
            for _ in 0..3 { for b in &self.b { for (v, a) in &b.phis { f[*v as usize] = self.vars[*v as usize].w <= 8 && a.iter().any(|e| if let K::V(x) = e.k { f[x as usize] } else { e.f }); } } }
            // Arguments that arrive in a floating point register.
            for (v, x) in self.vars.iter().enumerate() { if x.entry && matches!(x.loc, Loc::Xmm(_)) && x.w <= 8 { f[v] = true; } }
            let changed = self.vars.iter().zip(&f).any(|(v, f)| v.f != *f);
            for (v, f) in self.vars.iter_mut().zip(&f) { v.f = *f; }
            // A stack argument read by floating point code.
            let mut wants: HashSet<VarId> = HashSet::new();
            self.every(&mut |e, _| {
                let x = std::mem::replace(e, E::junk(0));
                *e = set_kind(x, &f, &mut wants);
            });
            for v in wants { let x = &mut self.vars[v as usize]; if x.entry && !x.f { x.f = true; } }
            if !changed { break; }
        }
    }

    // ── Recognising how compilers divide ──

    pub fn division(&mut self) {
        let mut new: Vec<(usize, usize, E)> = vec![];
        {
            let defs = self.pure_defs();
            for (bi, b) in self.b.iter().enumerate() {
                for (i, s) in b.st.iter().enumerate() {
                    if let S::Set(_, e) = &s.s { if !e.f && !e.has_load() && !e.has_call() { if let Some(n) = as_division(e, &defs) { new.push((bi, i, n)); } } }
                }
            }
        }
        for (b, i, n) in new { if let S::Set(_, e) = &mut self.b[b].st[i].s { *e = n; } }
        let mut mods = vec![];
        {
            let defs = self.pure_defs();
            for (bi, b) in self.b.iter().enumerate() {
                for (i, s) in b.st.iter().enumerate() {
                    if let S::Set(_, E { k: K::B(Op::Sub, x, m), .. }) = &s.s {
                        if let K::B(Op::Mul, q, d) = &m.k {
                            if let Some(E { k: K::B(o @ (Op::DivS | Op::DivU), n, d2), .. }) = q.as_v().and_then(|q| defs.get(&q)) {
                                if n == x && d2 == d { mods.push((bi, i, E::bin(if *o == Op::DivS { Op::ModS } else { Op::ModU }, (**x).clone(), (**d).clone()))); }
                            }
                        }
                    }
                }
            }
        }
        for (b, i, n) in mods { if let S::Set(_, e) = &mut self.b[b].st[i].s { *e = n; } }
    }

    // ── Folding steps into expressions ──

    /// `return x` at the end of several paths becomes a return on each path.
    pub fn split_returns(&mut self) {
        loop {
            let mut hit = None;
            for (i, b) in self.b.iter().enumerate() {
                if i == 0 || !b.st.is_empty() || b.preds.len() < 2 { continue; }
                let T::Ret(a, f) = &b.term else { continue };
                let Some(e) = a.as_ref().or(f.as_ref()) else { continue };
                let has_phi = b.phis.iter().any(|p| e.uses(p.0));
                if e.size() <= 4 && has_phi && b.preds.iter().all(|&p| matches!(self.b[p].term, T::Jmp(_))) { hit = Some(i); break; }
            }
            let Some(i) = hit else { break };
            let phis = std::mem::take(&mut self.b[i].phis);
            let term = std::mem::replace(&mut self.b[i].term, T::End);
            for (k, p) in self.b[i].preds.clone().into_iter().enumerate() {
                let mut t = term.clone();
                for e in term_exprs_mut(&mut t) {
                    let x = std::mem::replace(e, E::junk(0));
                    *e = x.rewrite(&mut |x| { let K::V(v) = x.k else { return None }; phis.iter().find(|p| p.0 == v).map(|p| { let mut a = p.1[k].clone(); if matches!(a.k, K::C(_)) { a.f = x.f; } a }) });
                }
                if let T::Ret(_, Some(e)) = &mut t { if matches!(e.k, K::C(_)) { e.f = true; } }
                self.b[p].term = t;
                let mut tat: Vec<u32> = phis.iter().filter_map(|x| self.b[i].phi_at.get(&(x.0, k))).flatten().copied().collect();
                tat.extend(&self.b[i].tat);
                self.b[p].tat.extend(tat);
            }
            self.b[i].preds.clear();
        }
        self.sweep();
    }

    /// Compilers test `x == 1`, `x == 2`, `x == 3` by taking 1 away each time.
    /// Say it in terms of x again.
    pub fn undo_countdown(&mut self) {
        let mut good: HashMap<VarId, E> = self.b.iter().flat_map(|b| &b.st).filter_map(|s| match &s.s { S::Set(v, e) => match &e.k { K::B(Op::Add, x, c) if x.as_v().is_some() && c.as_c().is_some() => Some((*v, e.clone())), _ => None }, _ => None }).collect();
        loop {
            let mut bad: HashSet<VarId> = HashSet::new();
            // Every use must be a comparison with a number, or one more step down.
            fn look(e: &E, good: &HashMap<VarId, E>, bad: &mut HashSet<VarId>) {
                match &e.k {
                    K::V(v) => { bad.insert(*v); }
                    K::B(Op::Eq | Op::Ne, a, b) if a.as_v().is_some() && b.as_c().is_some() => {}
                    _ => for k in e.kids() { look(k, good, bad) },
                }
            }
            for b in &self.b {
                for (_, a) in &b.phis { for e in a { look(e, &good, &mut bad); } }
                for s in &b.st { match &s.s { S::Set(v, _) if good.contains_key(v) => {} s => for e in st_exprs(s) { look(e, &good, &mut bad) } } }
                for e in term_exprs(&b.term) { look(e, &good, &mut bad); }
            }
            let n = good.len();
            good.retain(|v, _| !bad.contains(v));
            if good.len() == n { break; }
        }
        if good.is_empty() { return; }
        for _ in 0..12 { self.every(&mut |e, _| { let x = std::mem::replace(e, E::junk(0)); *e = x.rewrite(&mut |x| if let K::B(Op::Eq | Op::Ne, a, _) = &x.k { let d = good.get(&a.as_v()?)?; let K::B(o, _, c) = &x.k else { return None }; Some(E::bin(*o, d.clone(), (**c).clone())) } else { None }); }); }
        self.sweep();
    }

    /// Blocks that simply follow each other become one.
    pub fn join(&mut self) {
        for i in 0..self.b.len() {
            if i > 0 && self.b[i].preds.is_empty() { continue; }
            while let T::Jmp(t) = self.b[i].term {
                if t == i || t == 0 || self.b[t].preds != [i] { break; }
                // With one way in there is nothing to choose between.
                for (v, a) in std::mem::take(&mut self.b[t].phis) { let e = a.into_iter().next().unwrap(); let at = self.b[t].phi_at.remove(&(v, 0)).unwrap_or_default(); self.b[i].st.push(St { s: S::Set(v, e), at }); }
                let st = std::mem::take(&mut self.b[t].st);
                self.b[i].st.extend(st);
                self.b[i].term = std::mem::replace(&mut self.b[t].term, T::End);
                let tat = std::mem::take(&mut self.b[t].tat);
                self.b[i].tat.extend(tat);
                self.b[t].preds.clear();
                for s in succ(&self.b[i].term) { for p in &mut self.b[s].preds { if *p == t { *p = i; } } }
            }
        }
    }

    pub fn inline(&mut self, depth_of: &[usize]) {
        let mut uses = self.uses();
        for b in 0..self.b.len() {
            let mut st: Vec<Option<St>> = std::mem::take(&mut self.b[b].st).into_iter().map(Some).collect();
            let mut term = std::mem::replace(&mut self.b[b].term, T::End);
            let mut tat = std::mem::take(&mut self.b[b].tat);
            let n = st.len();
            for j in 0..=n {
                loop {
                    // Variables this statement needs that are set earlier in the block.
                    let mut want: Vec<(usize, VarId)> = vec![];
                    let mut size = 0;
                    {
                        let ex: Vec<&E> = if j < n { match &st[j] { Some(s) => st_exprs(&s.s), None => vec![] } } else { term_exprs(&term) };
                        for e in &ex { size += e.size(); e.walk(&mut |x| if let K::V(v) = x.k { if uses[v as usize] == 1 { if let Some(i) = st[..j].iter().rposition(|s| matches!(s, Some(St { s: S::Set(d, _), .. }) if *d == v)) { want.push((i, v)); } } }); }
                    }
                    want.sort_by_key(|w| std::cmp::Reverse(w.0));
                    let mut did = false;
                    for (i, v) in want {
                        let S::Set(_, d) = &st[i].as_ref().unwrap().s else { continue };
                        if d.size() + size > 46 || d.size() > 26 { continue; }
                        let ex: Vec<&E> = if j < n { st_exprs(&st[j].as_ref().unwrap().s) } else { term_exprs(&term) };
                        let between = || st[i + 1..j].iter().flatten();
                        let (call, load) = (d.has_call(), d.has_load());
                        let ok = if call {
                            between().all(|s| matches!(&s.s, S::Set(_, e) if !e.has_call() && !e.has_load())) && ex.iter().all(|e| inside_all(e, v, true)) && !in_branch(&ex, v)
                        } else if load {
                            between().all(|s| match &s.s { S::Set(_, e) => !e.has_call(), S::Store(a, x) => !clash(d, a, x.w), S::Eff(_) => false }) && ex.iter().all(|e| inside_all(e, v, false))
                        } else { true };
                        if !ok { continue; }
                        let S::Set(_, d) = st[i].take().map(|s| { if j < n { let at = &mut st[j].as_mut().unwrap().at; at.extend(s.at.iter().filter(|a| !at.contains(a)).copied().collect::<Vec<_>>()); } else { tat.extend(s.at.iter()); } s.s }).unwrap() else { unreachable!() };
                        let put = |e: &mut E| { let x = std::mem::replace(e, E::junk(0)); *e = x.rewrite(&mut |x| if x.k == K::V(v) { let mut d = d.clone(); if matches!(d.k, K::C(_) | K::Ld(_)) { d.f |= x.f; } Some(d) } else { None }); };
                        if j < n { st_exprs_mut(&mut st[j].as_mut().unwrap().s).into_iter().for_each(put) } else { term_exprs_mut(&mut term).into_iter().for_each(put) }
                        uses[v as usize] = 0;
                        did = true;
                        break;
                    }
                    if !did { break; }
                }
            }
            tat.dedup();
            self.b[b].st = st.into_iter().flatten().collect();
            self.b[b].term = term;
            self.b[b].tat = tat;
        }
        // Small calculations used once in another block.
        let uses = self.uses();
        let mut home: HashMap<VarId, (usize, E, Vec<u32>)> = HashMap::new();
        for (bi, b) in self.b.iter().enumerate() {
            for s in &b.st { if let S::Set(v, e) = &s.s { if uses[*v as usize] == 1 && e.size() <= 5 && !e.has_call() && !e.has_load() { home.insert(*v, (bi, e.clone(), s.at.clone())); } } }
        }
        let mut gone = HashSet::new();
        for bi in 0..self.b.len() {
            let b = &mut self.b[bi];
            let mut put = |e: &mut E, at: &mut Vec<u32>| {
                let x = std::mem::replace(e, E::junk(0));
                *e = x.rewrite(&mut |x| {
                    let K::V(v) = x.k else { return None };
                    let (hb, d, a) = home.get(&v)?;
                    if *hb == bi || depth_of[bi] > depth_of[*hb] || d.any(&|q| matches!(q.k, K::V(u) if home.contains_key(&u))) { return None; }
                    gone.insert(v);
                    at.extend(a);
                    Some(d.clone())
                });
            };
            for s in &mut b.st { let St { s, at } = s; for e in st_exprs_mut(s) { put(e, at); } }
            for e in term_exprs_mut(&mut b.term) { put(e, &mut b.tat); }
        }
        for b in &mut self.b { b.st.retain(|s| !matches!(&s.s, S::Set(v, _) if gone.contains(v))); }
    }

    // ── Back to ordinary variables ──

    /// Joins values that can share a name and turns meeting points into assignments.
    pub fn leave(&mut self) {
        let n = self.vars.len();
        let nb = self.b.len();
        // Which variables are still needed at the end of each block.
        let mut live_in: Vec<BTreeSet<VarId>> = vec![BTreeSet::new(); nb];
        let ord = order(nb, &|i| succ(&self.b[i].term));
        let vars_in = |e: &E, s: &mut BTreeSet<VarId>| e.walk(&mut |x| if let K::V(v) = x.k { s.insert(v); });
        let out_of = |f: &F, live_in: &[BTreeSet<VarId>], b: usize| {
            let mut o = BTreeSet::new();
            for s in succ(&f.b[b].term) {
                o.extend(live_in[s].iter().copied());
                let k = f.b[s].preds.iter().position(|&p| p == b);
                if let Some(k) = k { for (_, a) in &f.b[s].phis { vars_in(&a[k], &mut o); } }
            }
            o
        };
        loop {
            let mut changed = false;
            for &b in ord.iter().rev() {
                let mut l = out_of(self, &live_in, b);
                for e in term_exprs(&self.b[b].term) { vars_in(e, &mut l); }
                for s in self.b[b].st.iter().rev() {
                    if let S::Set(v, _) = &s.s { l.remove(v); }
                    for e in st_exprs(&s.s) { vars_in(e, &mut l); }
                }
                for (v, _) in &self.b[b].phis { l.remove(v); }
                if l != live_in[b] { live_in[b] = l; changed = true; }
            }
            if !changed { break; }
        }
        let mut cross: HashSet<(VarId, VarId)> = HashSet::new();
        let mut add = |a: VarId, b: VarId| if a != b { cross.insert((a.min(b), a.max(b))); };
        for &b in &ord {
            let mut l = out_of(self, &live_in, b);
            for e in term_exprs(&self.b[b].term) { vars_in(e, &mut l); }
            for s in self.b[b].st.iter().rev() {
                if let S::Set(v, _) = &s.s { l.remove(v); for &u in &l { add(*v, u); } }
                for e in st_exprs(&s.s) { vars_in(e, &mut l); }
            }
            for (v, _) in &self.b[b].phis { for &u in &l { add(*v, u); } }
            if b == 0 { let e: Vec<VarId> = l.iter().copied().collect(); for (i, &x) in e.iter().enumerate() { for &y in &e[i + 1..] { add(x, y); } } }
        }
        let mut near: Vec<HashSet<VarId>> = vec![HashSet::new(); n];
        for (a, b) in cross { near[a as usize].insert(b); near[b as usize].insert(a); }
        let mut root: Vec<VarId> = (0..n as u32).collect();
        let mut members: Vec<Vec<VarId>> = (0..n as u32).map(|v| vec![v]).collect();
        fn find(r: &mut [VarId], v: VarId) -> VarId { let mut v = v; while r[v as usize] != v { r[v as usize] = r[r[v as usize] as usize]; v = r[v as usize]; } v }
        let vars = self.vars.clone();
        let mut join = |a: VarId, b: VarId, root: &mut Vec<VarId>, near: &mut Vec<HashSet<VarId>>| -> bool {
            let (a, b) = (find(root, a), find(root, b));
            if a == b { return true; }
            if vars[a as usize].w != vars[b as usize].w || vars[a as usize].f != vars[b as usize].f { return false; }
            let (big, less) = if members[a as usize].len() >= members[b as usize].len() { (a, b) } else { (b, a) };
            if members[less as usize].iter().any(|m| near[*m as usize].iter().any(|x| find(root, *x) == big)) { return false; }
            if members[big as usize].iter().any(|m| vars[*m as usize].entry) && members[less as usize].iter().any(|m| vars[*m as usize].entry) { return false; }
            root[less as usize] = big;
            let m = std::mem::take(&mut members[less as usize]);
            members[big as usize].extend(m);
            true
        };
        for &b in &ord {
            for (v, a) in &self.b[b].phis { for e in a { if let K::V(u) = e.k { join(*v, u, &mut root, &mut near); } } }
        }
        // The same stack slot is most likely the same variable of the original program.
        let mut slots: HashMap<i64, VarId> = HashMap::new();
        let alive: BTreeSet<VarId> = self.b.iter().flat_map(|b| b.st.iter().filter_map(|s| if let S::Set(v, _) = &s.s { Some(*v) } else { None }).chain(b.phis.iter().map(|p| p.0)).collect::<Vec<_>>()).chain(live_in[0].iter().copied()).collect();
        for &v in &alive {
            if let Loc::Slot(o) = self.vars[v as usize].loc { match slots.get(&o) { Some(&u) => { join(u, v, &mut root, &mut near); } None => { slots.insert(o, v); } } }
        }
        // Assignments at the end of each path into a meeting point.
        for b in 0..nb {
            let phis = std::mem::take(&mut self.b[b].phis);
            for (k, p) in self.b[b].preds.clone().into_iter().enumerate() {
                let mut moves: Vec<(VarId, E, Vec<u32>)> = vec![];
                for (v, a) in &phis {
                    let mut e = a[k].clone();
                    if e.k == K::J || e.as_v().is_some_and(|u| find(&mut root, u) == find(&mut root, *v)) { continue; }
                    if matches!(e.k, K::C(_)) { e.f = self.vars[*v as usize].f; }
                    // Fold in a small calculation made only for this.
                    let mut at = self.b[b].phi_at.get(&(*v, k)).cloned().unwrap_or_default();
                    if let K::V(u) = e.k {
                        let last = self.b[p].st.iter().rposition(|s| matches!(&s.s, S::Set(d, _) if *d == u));
                        if let Some(i) = last { if let S::Set(_, d) = &self.b[p].st[i].s { if !d.has_call() && !d.has_load() && self.count(u, &phis) == 1 && d.size() < 12 {
                            let safe = !self.b[p].st[i + 1..].iter().any(|s| matches!(&s.s, S::Set(x, _) if d.any(&|q| matches!(q.k, K::V(y) if look(&root, y) == look(&root, *x)))));
                            if safe { e = d.clone(); at.splice(0..0, self.b[p].st.remove(i).at); }
                        } } }
                    }
                    moves.push((*v, e, at));
                }
                // All of these happen at once; order them so none overwrites what another still needs.
                while !moves.is_empty() {
                    let free = moves.iter().position(|(v, _, _)| { let r = find(&mut root, *v); !moves.iter().any(|(o, e, _)| o != v && e.any(&|q| matches!(q.k, K::V(y) if look(&root, y) == r))) });
                    match free {
                        Some(i) => { let (v, e, at) = moves.remove(i); self.b[p].st.push(St { s: S::Set(v, e), at }); }
                        None => {
                            // A circle: put one aside first.
                            let v = moves[0].0;
                            let x = self.vars[v as usize].clone();
                            let t = self.vars.len() as u32;
                            self.vars.push(Var { loc: Loc::Tmp, entry: false, ..x.clone() });
                            root.push(t);
                            let r = find(&mut root, v);
                            let mut e = E::v(v, x.w);
                            e.f = x.f;
                            self.b[p].st.push(St { s: S::Set(t, e), at: vec![] });
                            for (o, e, _) in &mut moves { if *o != v { let y = std::mem::replace(e, E::junk(0)); let rt = &mut root; *e = y.rewrite(&mut |q| if let K::V(z) = q.k { if find(rt, z) == r { Some(E { k: K::V(t), w: q.w, f: q.f }) } else { None } } else { None }); } }
                        }
                    }
                }
            }
        }
        // One name per group.
        for v in 0..self.vars.len() as u32 { let r = find(&mut root, v); if self.vars[v as usize].entry && r != v { self.vars[r as usize].entry = true; self.vars[r as usize].loc = self.vars[v as usize].loc; } else if matches!(self.vars[v as usize].loc, Loc::Slot(_)) && !self.vars[r as usize].entry { self.vars[r as usize].loc = self.vars[v as usize].loc; } }
        self.every(&mut |e, _| rename_all(e, &mut root));
        for b in &mut self.b {
            for s in &mut b.st { if let S::Set(v, _) = &mut s.s { *v = find(&mut root, *v); } }
            b.st.retain(|s| !matches!(&s.s, S::Set(v, e) if e.as_v() == Some(*v)));
        }
        fn rename_all(e: &mut E, root: &mut Vec<VarId>) { if let K::V(v) = &mut e.k { *v = find(root, *v); } for k in e.kids_mut() { rename_all(k, root); } }
    }

    fn count(&self, v: VarId, phis: &[(VarId, Vec<E>)]) -> usize {
        let mut n = 0;
        let mut c = |e: &E| e.walk(&mut |x| if x.k == K::V(v) { n += 1 });
        for b in &self.b {
            for (_, a) in &b.phis { a.iter().for_each(&mut c); }
            for s in &b.st { st_exprs(&s.s).into_iter().for_each(&mut c); }
            term_exprs(&b.term).into_iter().for_each(&mut c);
        }
        for (_, a) in phis { a.iter().for_each(&mut c); }
        n
    }
}

fn look(r: &[VarId], v: VarId) -> VarId { let mut v = v; while r[v as usize] != v { v = r[v as usize]; } v }

fn pair(lo: E, hi: E) -> E {
    if hi.as_c() == Some(0) { return E::zx(lo, 8); }
    super::lift::two(hi, lo)
}

fn is_junk(e: &E, j: &[bool]) -> bool {
    match &e.k { K::J => true, K::V(v) => j[*v as usize], K::U(Un::Zx | Un::Sx | Un::Tr, x) => is_junk(x, j), _ => false }
}

fn cheap(e: &E) -> bool {
    match &e.k {
        K::C(_) | K::V(_) | K::Stk(_) | K::Imp(_) | K::J | K::Fl(..) => true,
        // The upper half of a 64-bit value.
        K::U(Un::Tr, x) if e.w == 4 && matches!(&x.k, K::B(Op::Shr, y, c) if y.as_v().is_some() && c.as_c() == Some(32)) => true,
        K::U(Un::Zx | Un::Sx | Un::Tr, x) => cheap(x) && !matches!(x.k, K::Fl(..)),
        K::Ins(_, a, b) => cheap(a) && cheap(b),
        K::Fun(n, _) => n == "ah_flags" || n == "lost" || n == "vec_const",
        K::B(Op::Sar, x, c) => matches!(x.k, K::V(_)) && c.as_c() == Some(e.w as u64 * 8 - 1),
        _ => false,
    }
}

/// Notes how many low bytes of each variable are needed to know `d` bytes of `e`.
fn demand(e: &E, d: u8, need: &mut [u8]) {
    match &e.k {
        K::V(v) => { let n = &mut need[*v as usize]; *n = (*n).max(d); }
        K::B(Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor, a, b) => {
            // A mask limits what can come through.
            let d2 = if let (K::B(Op::And, ..), Some(c)) = (&e.k, b.as_c()) { d.min(bytes(c)) } else { d };
            demand(a, d2, need);
            demand(b, d, need);
        }
        K::B(Op::Shl, a, b) => { demand(a, d, need); demand(b, b.w, need); }
        K::U(Un::Neg | Un::Not, a) => demand(a, d, need),
        K::U(Un::Tr, a) => demand(a, d.min(e.w), need),
        K::U(Un::Zx | Un::Sx, a) => demand(a, d.min(a.w), need),
        K::Ins(0, base, v) => { if d > v.w { demand(base, d, need); } demand(v, d.min(v.w), need); }
        K::Sel(c, a, b) => { demand(c, c.w, need); demand(a, d, need); demand(b, d, need); }
        _ => for k in e.kids() { demand(k, k.w, need); },
    }
}
fn bytes(c: u64) -> u8 { ((64 - c.leading_zeros()).div_ceil(8) as u8).max(1) }

/// How many bytes a value can fill.
fn fits(e: &E, small: &[u8]) -> u8 {
    match &e.k {
        K::C(c) => if e.w > 8 { e.w } else { bytes(*c) },
        K::J => 0,
        K::V(v) => small[*v as usize].min(e.w),
        K::U(Un::Zx, x) => fits(x, small),
        K::B(Op::And, a, b) => fits(a, small).min(fits(b, small)),
        K::B(Op::Or | Op::Xor, a, b) => fits(a, small).max(fits(b, small)),
        K::Sel(_, a, b) => fits(a, small).max(fits(b, small)),
        _ => e.w,
    }
}

fn shrink(e: E, w: u8) -> E {
    if e.w <= w { return e; }
    match e.k {
        K::B(o @ (Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor), a, b) if !e.f => E::bin(o, shrink(*a, w), shrink(*b, w)),
        K::B(Op::Shl, a, b) if b.as_c().is_some_and(|c| c < w as u64 * 8) => E::bin(Op::Shl, shrink(*a, w), *b),
        K::U(o @ (Un::Neg | Un::Not), a) => E::un(o, shrink(*a, w)),
        K::U(o @ (Un::Zx | Un::Sx), a) => if a.w >= w { shrink(*a, w) } else { E::conv(o, *a, w) },
        K::Sel(c, a, b) => { let (a, b) = (shrink(*a, w), shrink(*b, w)); let f = a.f || b.f; fold(E { k: K::Sel(c, Box::new(a), Box::new(b)), w, f }) }
        k @ K::Call(_) => E { k, w, f: e.f },
        k => { let f = e.f; E::tr(E { k, w: e.w, f }, w) }
    }
}

fn set_kind(mut e: E, f: &[bool], wants: &mut HashSet<VarId>) -> E {
    if let K::V(v) = e.k {
        if e.f && e.w <= 8 { wants.insert(v); }
        e.f = f[v as usize] && e.w <= 8;
        return e;
    }
    // Floating point steps need floating point numbers.
    let float = matches!(e.k, K::B(Op::FAdd | Op::FSub | Op::FMul | Op::FDiv | Op::FEq | Op::FNe | Op::FLt | Op::FLe | Op::FGt | Op::FGe, ..) | K::U(Un::FNeg | Un::F2I | Un::F2F, _));
    let w = e.w;
    for k in e.kids_mut() {
        let mut x = std::mem::replace(k, E::junk(0));
        if float { if let K::V(v) = x.k { if x.w <= 8 { wants.insert(v); } } }
        x = set_kind(x, f, wants);
        if float && matches!(x.k, K::C(_) | K::Ld(_)) { x.f = true; }
        *k = x;
    }
    match &e.k {
        K::Sel(_, a, b) => e.f = (a.f || b.f) && w <= 8,
        K::U(Un::Tr, a) => e.f = a.f && a.w == w || e.f && a.w == 16 && w <= 8,
        K::U(Un::Zx, a) if a.w == w => return *match e.k { K::U(_, a) => a, _ => unreachable!() },
        _ => {}
    }
    e
}

/// May storing `w` bytes at `a` change what `d` loads?
fn clash(d: &E, a: &E, w: u8) -> bool {
    let place = |e: &E| match &e.k { K::Stk(o) => Some((0, *o)), K::C(c) => Some((1, *c as i64)), _ => None };
    d.any(&|e| match &e.k {
        K::Ld(x) => match (place(x), place(a)) {
            (Some((k1, o1)), Some((k2, o2))) => k1 == k2 && o1 < o2 + w as i64 && o2 < o1 + e.w as i64,
            _ => true,
        },
        K::Fun(n, _) => n == "strlen" || n == "wcslen",
        _ => false,
    })
}

/// Is every call (and load) in `e` one that takes `v`? Then `v` is worked out before all of them.
pub fn inside_all(e: &E, v: VarId, loads: bool) -> bool {
    let here = e.is_effect() || loads && matches!(e.k, K::Ld(_));
    if here && !e.uses(v) { return false; }
    e.kids().iter().all(|k| inside_all(k, v, loads))
}
/// Is `v` only needed on one side of a choice?
pub fn in_branch(ex: &[&E], v: VarId) -> bool {
    ex.iter().any(|e| e.any(&|x| match &x.k { K::Sel(_, a, b) => a.uses(v) || b.uses(v), K::B(Op::LAnd | Op::LOr, _, b) => b.uses(v), _ => false }))
}

fn as_division(e: &E, defs: &HashMap<VarId, &E>) -> Option<E> {
    if !matches!(e.k, K::B(Op::Add | Op::Sub | Op::Shr | Op::Sar | Op::MulHs | Op::MulHu, ..) | K::U(Un::Tr | Un::Zx | Un::Sx, _)) || e.w < 4 { return None; }
    let mut t = e.clone();
    for _ in 0..11 {
        let mut leaf: Option<(VarId, u8)> = None;
        let (mut one, mut trick, mut done) = (true, false, false);
        t.walk(&mut |x| match &x.k {
            K::V(v) => match leaf { None => leaf = Some((*v, x.w)), Some((l, _)) if l == *v => {} _ => one = false },
            K::B(Op::MulHs | Op::MulHu, _, c) => trick |= c.as_c().is_some(),
            K::B(Op::Mul, _, c) if x.w == 8 => trick |= c.as_c().is_some_and(|c| c > 0xffff && c < 1 << 34),
            K::B(Op::Sar, a, c) => trick |= c.as_c() == Some(a.w as u64 * 8 - 1),
            K::B(Op::DivS | Op::DivU | Op::ModS | Op::ModU, ..) => done = true,
            _ => {}
        });
        if done || t.size() > 70 { return None; }
        if let (true, true, Some((v, w))) = (one, trick, leaf) { if let Some(r) = test_division(&t, E::v(v, w)) { return Some(r); } }
        // The number being divided goes into the big multiplication as it is; don't take it apart too.
        let mut keep: Vec<VarId> = vec![];
        fn inner(e: &E) -> Option<VarId> { match &e.k { K::U(Un::Zx | Un::Sx, x) => inner(x), _ => e.as_v() } }
        t.walk(&mut |x| match &x.k {
            K::B(Op::MulHs | Op::MulHu, a, c) if c.as_c().is_some() => keep.extend(inner(a)),
            K::B(Op::Mul, a, c) if x.w == 8 && c.as_c().is_some_and(|c| c > 0xffff && c < 1 << 34) => keep.extend(inner(a)),
            _ => {}
        });
        if keep.is_empty() { t.walk(&mut |x| if let K::B(Op::Sar, a, c) = &x.k { if c.as_c() == Some(a.w as u64 * 8 - 1) { keep.extend(a.as_v()); } }); }
        let next = t.clone().rewrite(&mut |x| x.as_v().filter(|v| !keep.contains(v)).and_then(|v| defs.get(&v)).map(|d| (*d).clone()).filter(|d| d.w == x.w));
        if next == t { return None; }
        t = next;
    }
    None
}

/// Finds out by trying numbers whether a formula is really a division.
fn test_division(t: &E, x: E) -> Option<E> {
    let w = x.w;
    if w < 4 { return None; }
    let signed = t.any(&|e| matches!(e.k, K::B(Op::MulHs, ..)) || matches!(&e.k, K::B(Op::Sar, a, c) if c.as_c() == Some(a.w as u64 * 8 - 1)) || matches!(e.k, K::U(Un::Sx, _)));
    let max = if signed { mask(w) >> 1 } else { mask(w) };
    let f = |v: u64| eval(t, v);
    let make = |op: Op, d: u64| { let e = E::bin(op, x.clone(), E::c(d, w)); if t.w > w { if signed { E::sx(e, t.w) } else { E::zx(e, t.w) } } else { E::tr(e, t.w) } };
    let right = |op: Op, d: u64| -> bool {
        let e = E::new(K::B(op, Box::new(x.clone()), Box::new(E::c(d, w))), w);
        let full = if t.w > w { E::new(K::U(if signed { Un::Sx } else { Un::Zx }, Box::new(e)), t.w) } else if t.w < w { E::new(K::U(Un::Tr, Box::new(e)), t.w) } else { e };
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut tests: Vec<u64> = (0..40).chain([max, max - 1, max / 2, d, d - 1, d + 1, 2 * d - 1, 2 * d, max / d * d, (max / d * d).wrapping_sub(1), mask(w), mask(w) - 1, mask(w) / 2 + 1]).collect();
        for _ in 0..160 { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; tests.push(seed); tests.push(seed >> 40); let q = seed % (max / d + 1); tests.push(q * d); tests.push((q * d).wrapping_sub(1)); }
        for n in 1..40 { tests.push(0u64.wrapping_sub(n)); }
        tests.iter().all(|v| { let v = v & mask(w); f(v) == eval(&full, v) })
    };
    let (dop, mop) = if signed { (Op::DivS, Op::ModS) } else { (Op::DivU, Op::ModU) };
    if f(0)? != 0 { return None; }
    if f(1)? == 1 {
        // Rest of a division: counts up, then starts again at 0.
        let d = (2..=4096u64).find(|&v| f(v) == Some(0))?;
        return right(mop, d).then(|| make(mop, d));
    }
    if f(max)? == 0 { return None; }
    let (mut lo, mut hi) = (0u64, max);
    while hi - lo > 1 { let m = lo + (hi - lo) / 2; if f(m)? == 0 { lo = m } else { hi = m } }
    (hi >= 2 && right(dop, hi)).then(|| make(dop, hi))
}

/// Do the callers look at the result? And at the upper half of a 64-bit one (32-bit programs)?
fn callers_read(ctx: &Ctx, start: u32) -> (Option<bool>, bool) {
    use iced_x86::{FlowControl, InstructionInfoFactory, OpAccess};
    let mut fac = InstructionInfoFactory::new();
    let mut known = None;
    let mut high = false;
    let mut unsure = false;
    for x in ctx.a.refs(start).iter().filter(|x| x.kind == crate::analysis::RefKind::Call).take(24) {
        let mut at = x.from;
        let Some(i) = ctx.decode(at) else { continue };
        at += i.len() as u32;
        known.get_or_insert(false);
        let (mut ax, mut dx) = (true, true);
        for _ in 0..10 {
            let Some(i) = ctx.decode(at) else { break };
            at += i.len() as u32;
            for u in fac.info(&i).used_registers() {
                let r = super::graph::gpr(u.register());
                let reads = matches!(u.access(), OpAccess::Read | OpAccess::ReadWrite | OpAccess::CondRead | OpAccess::ReadCondWrite) && !(i.mnemonic() == iced_x86::Mnemonic::Xor && i.op0_register() == i.op1_register());
                if r == Some(0) && ax { if reads { known = Some(true); } ax = false; }
                if r == Some(2) && dx { if reads { high = true; } dx = false; }
            }
            if i.flow_control() == FlowControl::UnconditionalBranch { match ctx.target(&i) { Some(t) => at = t, None => break } continue; }
            // Handed on to the caller's caller: can't tell.
            if i.flow_control() == FlowControl::Return && ax { unsure = true; }
            if !matches!(i.flow_control(), FlowControl::Next | FlowControl::ConditionalBranch) { break; }
        }
    }
    if unsure && known == Some(false) { known = None; }
    (known, high && ctx.p == 4)
}

/// Name of a call's target as used in the table of known functions.
pub fn known_sig(ctx: &Ctx, c: &Call) -> Option<known::Sig> { Lifter::target_name(ctx, &c.target).and_then(|n| known::sig(&n, ctx.p)) }

fn show(e: &E) -> String {
    let k = |v: Vec<&E>| v.into_iter().map(show).collect::<Vec<_>>().join(", ");
    let s = match &e.k {
        K::C(c) => format!("{:#x}", c), K::J => "junk".into(), K::V(v) => format!("v{v}"), K::R(r) => format!("r{r}"), K::Stk(o) => format!("stack{o:+#x}"), K::Imp(i) => format!("imp{i}"),
        K::B(o, a, b) => format!("({} {o:?} {})", show(a), show(b)), K::U(u, a) => format!("{u:?}({})", show(a)), K::Ld(a) => format!("[{}]", show(a)),
        K::Fun(n, a) => format!("{n}({})", k(a.iter().collect())), K::Fl(f, ..) => format!("{f:?}<{}>", k(e.kids())), K::Cc(c, a) => format!("{c:?}?{}", show(a)),
        K::Ins(b, x, y) => format!("ins{b}({}, {})", show(x), show(y)), K::Sel(..) => format!("sel({})", k(e.kids())), K::Call(c) => format!("call {:?}({})", match &c.target { Tgt::Ptr(p) => show(p), t => format!("{t:?}") }, k(c.args.iter().collect())),
    };
    format!("{s}:{}{}", e.w, if e.f { "f" } else { "" })
}
