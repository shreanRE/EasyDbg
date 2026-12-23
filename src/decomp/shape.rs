//! Turns jumps back into if, while, for and switch.

use super::expr::*;
use super::lift::{St, S, T};
use super::ssa::{order, retarget, st_exprs, succ, F};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq)]
pub enum N {
    Do(St),
    /// Condition, what to do when true, otherwise, instructions of the test.
    If(E, Vec<N>, Vec<N>, Vec<u32>),
    Loop(Kind, Vec<N>, Vec<u32>),
    Switch(E, Vec<Case>, Vec<u32>),
    Break,
    Continue,
    Goto(usize),
    Label(usize),
    Return(Option<E>, Vec<u32>),
    /// The program never gets past this point.
    Never,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    Forever,
    While(E),
    DoWhile(E),
    /// Start, condition, step.
    For(Option<St>, E, St),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Case {
    pub values: Vec<i64>,
    pub default: bool,
    pub body: Vec<N>,
}

pub struct Dom { pub order: Vec<usize>, pub num: Vec<usize>, pub idom: Vec<usize> }

pub fn dominators(n: usize, next: &dyn Fn(usize) -> Vec<usize>, preds: &dyn Fn(usize) -> Vec<usize>) -> Dom {
    let order = order(n, next);
    let mut num = vec![usize::MAX; n];
    for (i, &b) in order.iter().enumerate() { num[b] = i; }
    let mut idom = vec![usize::MAX; n];
    idom[0] = 0;
    loop {
        let mut changed = false;
        for &b in &order[1..] {
            let mut d = usize::MAX;
            for p in preds(b) {
                if num[p] == usize::MAX || idom[p] == usize::MAX { continue; }
                d = if d == usize::MAX { p } else {
                    let (mut a, mut c) = (p, d);
                    while a != c { while num[a] > num[c] { a = idom[a]; } while num[c] > num[a] { c = idom[c]; } }
                    a
                };
            }
            if d != idom[b] { idom[b] = d; changed = true; }
        }
        if !changed { return Dom { order, num, idom }; }
    }
}
impl Dom {
    pub fn over(&self, a: usize, mut b: usize) -> bool {
        if self.num[b] == usize::MAX { return false; }
        while self.num[b] > self.num[a] { b = self.idom[b]; }
        a == b
    }
}

/// Loop start -> all blocks inside.
fn loops(f: &F, d: &Dom) -> HashMap<usize, HashSet<usize>> {
    let mut out: HashMap<usize, HashSet<usize>> = HashMap::new();
    for &b in &d.order {
        for h in succ(&f.b[b].term) {
            if !d.over(h, b) { continue; }
            let set = out.entry(h).or_insert_with(|| HashSet::from([h]));
            let mut todo = vec![b];
            while let Some(x) = todo.pop() { if set.insert(x) { todo.extend(f.b[x].preds.iter().copied()); } }
        }
    }
    out
}

fn dom_of(f: &F) -> Dom { dominators(f.b.len(), &|i| succ(&f.b[i].term), &|i| f.b[i].preds.clone()) }

pub fn loop_depth(f: &F) -> Vec<usize> {
    let d = dom_of(f);
    let l = loops(f, &d);
    (0..f.b.len()).map(|b| l.values().filter(|s| s.contains(&b)).count()).collect()
}

/// Removes empty blocks and joins conditions into && and ||.
pub fn tidy(f: &mut F) {
    // Empty blocks: go straight to where they lead.
    f.preds();
    let n = f.b.len();
    let mut to: Vec<usize> = (0..n).collect();
    for i in 1..n {
        let mut x = i;
        let mut hops = 0;
        while let T::Jmp(t) = f.b[x].term { if !f.b[x].st.is_empty() || t == x || x == 0 || hops > n { break; } x = t; hops += 1; }
        to[i] = if hops > n { i } else { x };
    }
    for b in &mut f.b { for s in succ(&b.term) { if to[s] != s { retarget(&mut b.term, s, to[s]); } } }
    f.preds();
    let swap = |f: &mut F, x: usize, from: usize, new: usize| {
        let had = f.b[x].preds.contains(&new);
        if had { f.b[x].preds.retain(|p| *p != from) } else { f.b[x].preds.iter_mut().for_each(|p| if *p == from { *p = new }) }
    };
    loop {
        let mut changed = false;
        for i in 0..n {
            if i > 0 && f.b[i].preds.is_empty() { continue; }
            loop {
                let mut again = false;
                if let T::Br(c, a, b) = &f.b[i].term {
                    if a == b {
                        let (c, a) = (c.clone(), *a);
                        if c.has_call() { let at = f.b[i].tat.clone(); f.b[i].st.push(St { s: S::Eff(c), at }); }
                        f.b[i].term = T::Jmp(a);
                        again = true;
                    }
                }
                // One block after another without a choice: make it one.
                if let T::Jmp(t) = f.b[i].term {
                    if t != i && t != 0 && f.b[t].preds == [i] {
                        let st = std::mem::take(&mut f.b[t].st);
                        let term = std::mem::replace(&mut f.b[t].term, T::End);
                        let tat = std::mem::take(&mut f.b[t].tat);
                        for s in succ(&term) { swap(f, s, t, i); }
                        f.b[t].preds.clear();
                        f.b[i].st.extend(st);
                        f.b[i].term = term;
                        f.b[i].tat.extend(tat);
                        again = true;
                    }
                }
                // if (a) if (b) X  ->  if (a && b) X
                if let T::Br(c1, t1, f1) = f.b[i].term.clone() {
                    for (via, other, when) in [(t1, f1, true), (f1, t1, false)] {
                        if via == i || via == other || f.b[via].preds != [i] || !f.b[via].st.is_empty() { continue; }
                        let T::Br(c2, t2, f2) = f.b[via].term.clone() else { continue };
                        if t2 == via || f2 == via || c1.size() + c2.size() > 60 { continue; }
                        let c1 = if when { c1.clone() } else { E::not(c1.clone()) };
                        let new = if f2 == other { Some((E::bin(Op::LAnd, c1.clone(), c2.clone()), t2, other)) }
                            else if t2 == other { Some((E::bin(Op::LAnd, c1.clone(), E::not(c2.clone())), f2, other)) } else { None };
                        if let Some((c, a, b)) = new {
                            f.b[i].term = T::Br(c, a, b);
                            let tat = std::mem::take(&mut f.b[via].tat);
                            f.b[i].tat.extend(tat);
                            f.b[via].term = T::End;
                            f.b[via].preds.clear();
                            swap(f, a, via, i);
                            swap(f, b, via, i);
                            again = true;
                            break;
                        }
                    }
                }
                if !again { break; }
                changed = true;
            }
        }
        if !changed { break; }
    }
    // `if (x > 5) goto other; switch (x)`: the range check is the default case.
    for i in 0..f.b.len() {
        let T::Br(c, a, b) = f.b[i].term.clone() else { continue };
        for (sw, other, c) in [(b, a, c.clone()), (a, b, E::not(c.clone()))] {
            if !f.b[sw].st.is_empty() || f.b[sw].preds.len() != 1 { continue; }
            let T::Switch(e, cases, None) = f.b[sw].term.clone() else { continue };
            let K::B(op @ (Op::GtU | Op::GeU), x, n) = &c.k else { continue };
            let Some(n) = n.as_c() else { continue };
            let n = if *op == Op::GtU { n + 1 } else { n };
            if n < cases.len() as u64 { continue; }
            let strip = |e: &E| { let mut e = e.clone(); while let K::U(Un::Zx | Un::Sx | Un::Tr, x) = e.k { e = *x; } e };
            if strip(x) != strip(&e) { continue; }
            f.b[i].term = T::Switch(e, cases, Some(other));
            let tat = std::mem::take(&mut f.b[sw].tat);
            f.b[i].tat.extend(tat);
            f.b[sw].term = T::End;
            break;
        }
    }
    // A value worked out only for the switch.
    for i in 0..f.b.len() {
        let T::Switch(e, ..) = &f.b[i].term else { continue };
        let mut v = e;
        while let K::U(Un::Zx | Un::Sx, x) = &v.k { v = x; }
        let Some(v) = v.as_v() else { continue };
        let Some(St { s: S::Set(d, x), at }) = f.b[i].st.last().cloned() else { continue };
        if d != v || x.has_call() || x.has_load() || f.uses()[v as usize] != 1 || f.b.iter().flat_map(|b| &b.st).filter(|s| matches!(&s.s, S::Set(d, _) if *d == v)).count() != 1 { continue; }
        f.b[i].st.pop();
        f.b[i].tat.extend(at);
        if let T::Switch(e, ..) = &mut f.b[i].term { let y = std::mem::replace(e, E::junk(0)); *e = y.rewrite(&mut |q| if q.k == K::V(v) { Some(x.clone()) } else { None }); }
    }
    // switch (x - 'a') with cases 0, 1  ->  switch (x) with 'a', 'b'
    for b in &mut f.b {
        if let T::Switch(e, cases, _) = &mut b.term {
            loop {
                let k = std::mem::replace(&mut e.k, K::J);
                match k {
                    K::U(Un::Zx | Un::Sx, x) => *e = *x,
                    K::B(Op::Add, x, c) if c.as_c().is_some() => {
                        let c = sext(c.as_c().unwrap(), e.w);
                        for v in cases.iter_mut() { v.0 -= c; }
                        *e = *x;
                    }
                    k => { e.k = k; break; }
                }
            }
        }
    }
    f.preds();
}

struct Shape<'a> {
    f: &'a F,
    d: Dom,
    loops: HashMap<usize, HashSet<usize>>,
    merge: Vec<bool>,
    /// Blocks written after a loop instead of inside it.
    after: HashSet<usize>,
    kids: Vec<Vec<usize>>,
}

#[derive(Clone, Copy)]
struct Go { next: Option<usize>, brk: Option<usize>, cont: Option<usize> }

pub fn build(f: &F) -> Vec<N> {
    let d = dom_of(f);
    let loops = loops(f, &d);
    let n = f.b.len();
    let mut merge = vec![false; n];
    let mut kids = vec![vec![]; n];
    for &b in &d.order {
        if b == 0 { continue; }
        kids[d.idom[b]].push(b);
        let forward = f.b[b].preds.iter().filter(|&&p| d.num[p] != usize::MAX && !d.over(b, p)).count();
        merge[b] = forward > 1 || forward == 1 && f.b[b].preds.iter().any(|&p| !d.over(b, p) && d.idom[b] != p);
    }
    let mut s = Shape { f, d, loops, merge, after: HashSet::new(), kids };
    let mut out = s.tree(0, Go { next: None, brk: None, cont: None });
    polish(&mut out, f);
    out
}

fn falls(b: &[N]) -> bool {
    match b.last() {
        None => true,
        Some(N::Break | N::Continue | N::Goto(_) | N::Return(..) | N::Never) => false,
        Some(N::If(_, a, b, _)) => b.is_empty() || falls(a) || falls(b),
        Some(N::Loop(Kind::Forever, b, _)) => has_break(b),
        _ => true,
    }
}
fn has_break(b: &[N]) -> bool {
    b.iter().any(|n| match n { N::Break => true, N::If(_, a, b, _) => has_break(a) || has_break(b), _ => false })
}

impl Shape<'_> {
    fn jump(&self, t: usize, g: Go) -> Vec<N> {
        if g.next == Some(t) { return vec![]; }
        if g.brk == Some(t) { return vec![N::Break]; }
        if g.cont == Some(t) { return vec![N::Continue]; }
        if let T::Ret(a, f) = &self.f.b[t].term { if self.f.b[t].st.is_empty() { return vec![N::Return(a.clone().or(f.clone()), self.f.b[t].tat.clone())]; } }
        vec![N::Goto(t)]
    }
    fn edge(&mut self, from: usize, t: usize, g: Go) -> Vec<N> {
        if self.d.over(t, from) || self.merge[t] || self.after.contains(&t) { self.jump(t, g) } else { self.tree(t, g) }
    }

    fn tree(&mut self, b: usize, g: Go) -> Vec<N> {
        let Some(set) = self.loops.get(&b).cloned() else { return self.body(b, g, None) };
        // Where does the program go when the loop is over?
        let exits = |x: usize| succ(&self.f.b[x].term).into_iter().filter(|t| !set.contains(t)).collect::<Vec<_>>();
        let all: Vec<usize> = set.iter().flat_map(|&x| exits(x)).collect();
        let mut cands: Vec<usize> = all.iter().copied().filter(|&t| set.contains(&self.d.idom[t]) ).collect();
        for &x in &self.d.order { if !set.contains(&x) && x != 0 && set.contains(&self.d.idom[x]) && !cands.contains(&x) { cands.push(x); } }
        // Not the ones an outer loop has already claimed.
        cands.retain(|t| !self.after.contains(t));
        let head = exits(b);
        let latch: Vec<usize> = self.f.b[b].preds.iter().filter(|&&p| self.d.over(b, p)).flat_map(|&p| exits(p)).collect();
        let short = |t: usize| matches!(self.f.b[t].term, T::Ret(..) | T::End) && self.f.b[t].st.len() <= 1;
        let mut follow = None;
        if g.next.is_none_or(|n| !all.contains(&n)) {
            let rank = |t: usize| (self.merge[t], !short(t), head.contains(&t), latch.contains(&t), self.d.num[t]);
            follow = cands.iter().copied().filter(|&t| !short(t) || head.contains(&t) || latch.contains(&t) || self.merge[t]).max_by_key(|&t| rank(t));
        }
        if let Some(t) = follow { self.after.insert(t); }
        let brk = follow.or(g.next.filter(|n| all.contains(n)));
        let inner = self.body(b, Go { next: Some(b), brk, cont: Some(b) }, None);
        let mut out = vec![N::Label(b), N::Loop(Kind::Forever, inner, vec![])];
        if let Some(t) = follow { out.push(N::Label(t)); self.after.remove(&t); out.extend(self.tree(t, g)); }
        out
    }

    fn body(&mut self, b: usize, g: Go, _x: Option<()>) -> Vec<N> {
        let mut later: Vec<usize> = self.kids[b].iter().copied().filter(|&k| self.merge[k] && !self.after.contains(&k)).collect();
        later.sort_by_key(|&k| self.d.num[k]);
        let first = later.first().copied().or(g.next);
        let blk = &self.f.b[b];
        let mut out: Vec<N> = blk.st.iter().cloned().map(N::Do).collect();
        let (term, tat) = (blk.term.clone(), blk.tat.clone());
        let h = Go { next: first, ..g };
        match term {
            T::Jmp(t) => out.extend(self.edge(b, t, h)),
            T::Br(c, t, f) => {
                let yes = self.edge(b, t, h);
                let no = self.edge(b, f, h);
                match (yes.is_empty(), no.is_empty()) {
                    (true, true) => if c.has_call() { out.push(N::Do(St { s: S::Eff(c), at: tat })); },
                    (true, _) => out.push(N::If(E::not(c), no, vec![], tat)),
                    (_, true) => out.push(N::If(c, yes, vec![], tat)),
                    _ if !falls(&yes) && (falls(&no) || weight(&yes) <= weight(&no)) => { out.push(N::If(c, yes, vec![], tat)); out.extend(no); }
                    _ if !falls(&no) => { out.push(N::If(E::not(c), no, vec![], tat)); out.extend(yes); }
                    _ => out.push(N::If(E::not(c), no, yes, tat)),
                }
            }
            T::Switch(e, cases, def) => {
                let mut targets: Vec<usize> = cases.iter().map(|c| c.1).chain(def).collect();
                targets.sort_by_key(|&t| self.d.num[t]);
                targets.dedup();
                // The place all cases meet again comes right after the switch.
                let meet = later.iter().copied().filter(|t| !targets.contains(t)).min_by_key(|&t| self.d.num[t])
                    .or_else(|| def.filter(|d| later.contains(d) && self.f.b[*d].preds.len() > 2 + cases.iter().filter(|c| c.1 == *d).count().min(1)))
                    .or(g.next.filter(|_| later.iter().all(|t| targets.contains(t))));
                let mine: Vec<usize> = targets.iter().copied().filter(|&t| self.d.idom[t] == b && Some(t) != meet && !self.d.over(t, b)).collect();
                later.retain(|t| !mine.contains(t));
                let mut out_cases: Vec<Case> = vec![];
                for (n, &t) in targets.iter().enumerate() {
                    let values: Vec<i64> = cases.iter().filter(|c| c.1 == t).map(|c| c.0).collect();
                    let default = def == Some(t);
                    let next = targets.get(n + 1).copied().filter(|x| mine.contains(x));
                    let g2 = Go { next, brk: meet, cont: g.cont };
                    let body = if mine.contains(&t) { let mut v = vec![N::Label(t)]; v.extend(self.tree(t, g2)); v } else { let mut v = self.jump(t, Go { next: None, ..g2 }); if v.is_empty() { v.push(N::Break); } v };
                    if default && values.is_empty() && body == [N::Break] { continue; }
                    // Cases that only leave the switch need not be written.
                    if !default && body == [N::Break] && def.is_none_or(|d| Some(d) == meet) { continue; }
                    let body = if next.is_none() && falls(&body) && body.last() != Some(&N::Break) { let mut b = body; b.push(N::Break); b } else { body };
                    out_cases.push(Case { values, default, body });
                }
                out.push(N::Switch(e, out_cases, tat));
                if let Some(m) = meet { if !later.contains(&m) && g.next != Some(m) { out.extend(self.jump(m, g)); } else if later.first() != Some(&m) && later.contains(&m) { out.push(N::Goto(m)); } else if later.first().is_some() && !later.contains(&m) { out.push(N::Goto(m)); } }
            }
            T::Ret(a, f) => out.push(N::Return(a.or(f), tat)),
            T::End => out.push(N::Never),
        }
        for (i, &m) in later.iter().enumerate() {
            let next = later.get(i + 1).copied().or(g.next);
            out.push(N::Label(m));
            out.extend(self.tree(m, Go { next, ..g }));
        }
        out
    }
}

fn weight(b: &[N]) -> usize {
    b.iter().map(|n| match n { N::If(_, a, b, _) => 1 + weight(a) + weight(b), N::Loop(_, b, _) => 1 + weight(b), N::Switch(_, c, _) => 1 + c.iter().map(|c| weight(&c.body)).sum::<usize>(), N::Label(_) => 0, _ => 1 }).sum()
}

// ── Making it read naturally ──

fn gotos(b: &[N], out: &mut HashMap<usize, usize>) {
    for n in b {
        match n {
            N::Goto(t) => *out.entry(*t).or_default() += 1,
            N::If(_, a, b, _) => { gotos(a, out); gotos(b, out); }
            N::Loop(_, b, _) => gotos(b, out),
            N::Switch(_, c, _) => c.iter().for_each(|c| gotos(&c.body, out)),
            _ => {}
        }
    }
}
fn drop_labels(b: &mut Vec<N>, used: &HashMap<usize, usize>) {
    b.retain(|n| !matches!(n, N::Label(t) if !used.contains_key(t)));
    for n in b {
        match n {
            N::If(_, a, b, _) => { drop_labels(a, used); drop_labels(b, used); }
            N::Loop(_, b, _) => drop_labels(b, used),
            N::Switch(_, c, _) => c.iter_mut().for_each(|c| drop_labels(&mut c.body, used)),
            _ => {}
        }
    }
}
fn labels(b: &mut Vec<N>) {
    let mut used = HashMap::new();
    gotos(b, &mut used);
    drop_labels(b, &used);
}

fn own_continue(b: &[N]) -> bool {
    b.iter().any(|n| match n { N::Continue => true, N::If(_, a, b, _) => own_continue(a) || own_continue(b), N::Switch(_, c, _) => c.iter().any(|c| own_continue(&c.body)), _ => false })
}

pub fn exprs<'a>(b: &'a [N], out: &mut Vec<&'a E>) {
    for n in b {
        match n {
            N::Do(s) => out.extend(st_exprs(&s.s)),
            N::If(c, a, b, _) => { out.push(c); exprs(a, out); exprs(b, out); }
            N::Loop(k, b, _) => {
                match k { Kind::Forever => {} Kind::While(c) | Kind::DoWhile(c) => out.push(c), Kind::For(a, c, s) => { if let Some(a) = a { out.extend(st_exprs(&a.s)); } out.push(c); out.extend(st_exprs(&s.s)); } }
                exprs(b, out);
            }
            N::Switch(e, c, _) => { out.push(e); c.iter().for_each(|c| exprs(&c.body, out)); }
            N::Return(Some(e), _) => out.push(e),
            _ => {}
        }
    }
}
pub fn sets(b: &[N], out: &mut Vec<VarId>) {
    for n in b {
        match n {
            N::Do(St { s: S::Set(v, _), .. }) => out.push(*v),
            N::If(_, a, b, _) => { sets(a, out); sets(b, out); }
            N::Loop(k, b, _) => { if let Kind::For(a, _, s) = k { for x in a.iter().chain([s]) { if let S::Set(v, _) = &x.s { out.push(*v); } } } sets(b, out); }
            N::Switch(_, c, _) => c.iter().for_each(|c| sets(&c.body, out)),
            _ => {}
        }
    }
}
fn looped(b: &[N], out: &mut Vec<VarId>) {
    for n in b { match n { N::Loop(..) => sets(std::slice::from_ref(n), out), N::If(_, x, y, _) => { looped(x, out); looped(y, out); } N::Switch(_, c, _) => c.iter().for_each(|c| looped(&c.body, out)), _ => {} } }
}
fn mentions(b: &[N], v: VarId) -> usize {
    let mut e = vec![];
    exprs(b, &mut e);
    let mut s = vec![];
    sets(b, &mut s);
    let mut n = s.iter().filter(|x| **x == v).count();
    for x in e { x.walk(&mut |x| if x.k == K::V(v) { n += 1 }); }
    n
}

fn polish(b: &mut Vec<N>, f: &F) {
    labels(b);
    whiles(b);
    labels(b);
    hoist(b);
    let whole = b.clone();
    rotated(b, &whole);
    guarded(b);
    fors(b);
    labels(b);
    flatten(b);
    settled(b);
    {
        // Only for things that never change.
        let mut s = vec![];
        sets(b, &mut s);
        let labels = b.iter().any(holds_label);
        let mut twice: Vec<VarId> = s.iter().copied().filter(|v| s.iter().filter(|x| *x == v).count() > 1).collect();
        // Set once but inside a loop is more than once.
        looped(b, &mut twice);
        if !labels { repeated(b, &mut vec![], &|c| !c.has_call() && !c.has_load() && !c.any(&|x| matches!(x.k, K::V(v) if twice.contains(&v) || s.contains(&v) && f.vars[v as usize].entry))); }
    }
    let whole = b.clone();
    fold_in(b, &whole);
    flatten(b);
    // `return;` at the very end says nothing.
    tail_return(b);
}

fn each(b: &mut Vec<N>, f: &mut dyn FnMut(&mut Vec<N>)) {
    for n in b.iter_mut() {
        match n {
            N::If(_, x, y, _) => { each(x, f); each(y, f); }
            N::Loop(_, x, _) => each(x, f),
            N::Switch(_, c, _) => c.iter_mut().for_each(|c| each(&mut c.body, f)),
            _ => {}
        }
    }
    f(b);
}

/// Both sides of an `if` start by setting the same thing: do that before it.
fn hoist(b: &mut Vec<N>) {
    each(b, &mut |b| {
        let mut i = 0;
        while i < b.len() {
            let mut out = None;
            if let N::If(c, yes, no, _) = &mut b[i] {
                let same = yes.iter().position(|n| {
                    let N::Do(St { s: S::Set(v, e), .. }) = n else { return false };
                    !c.uses(*v) && !e.has_call() && !e.has_load() && no.iter().take_while(|n| simple(n)).any(|m| matches!(m, N::Do(St { s: S::Set(u, d), .. }) if u == v && d == e))
                });
                if let Some(k) = same {
                    let N::Do(St { s: S::Set(v, e), .. }) = yes[k].clone() else { unreachable!() };
                    let j = no.iter().position(|m| matches!(m, N::Do(St { s: S::Set(u, d), .. }) if *u == v && *d == e)).unwrap();
                    // Nothing before it may touch what it uses or sets.
                    let clear = |l: &[N]| l.iter().all(|n| matches!(n, N::Do(St { s: S::Set(u, d), .. }) if simple(n) && !e.uses(*u) && !d.uses(v) && *u != v));
                    if clear(&yes[..k]) && clear(&no[..j]) {
                        let a = yes.remove(k);
                        if let N::Do(x) = no.remove(j) { let N::Do(mut a) = a else { unreachable!() }; a.at.extend(x.at); out = Some(N::Do(a)); }
                    }
                }
            }
            match out { Some(n) => { b.insert(i, n); i += 1; } None => i += 1 }
        }
    });
}
fn simple(n: &N) -> bool { matches!(n, N::Do(St { s: S::Set(_, e), .. }) if !e.has_call() && !e.has_load()) }

/// Endless loops with an `if (...) break;` at one end are while and do-while loops.
fn whiles(b: &mut Vec<N>) {
    each(b, &mut |b| for n in b.iter_mut() {
        let N::Loop(k @ Kind::Forever, body, at) = n else { continue };
        if let Some(N::If(c, yes, no, a)) = body.first() {
            if no.is_empty() && yes[..] == [N::Break] {
                *k = Kind::While(E::not(c.clone()));
                *at = a.clone();
                body.remove(0);
                continue;
            }
            // `if (c) return x;` first: loop while not c, then return.
        }
        if !own_continue(body) {
            if let Some(N::If(c, yes, no, a)) = body.last() {
                if no.is_empty() && yes[..] == [N::Break] {
                    *k = Kind::DoWhile(E::not(c.clone()));
                    *at = a.clone();
                    body.pop();
                    continue;
                }
            }
            // if (c) { rest } break;
            if body.last() == Some(&N::Break) && body.len() >= 2 {
                if let N::If(c, yes, no, a) = &body[body.len() - 2] {
                    if no.is_empty() && yes[..] == [N::Continue] { *k = Kind::DoWhile(c.clone()); *at = a.clone(); body.pop(); body.pop(); continue; }
                }
            }
        }
        if body.len() >= 2 && body.last() == Some(&N::Break) {
            if let (N::If(c, yes, no, a), 2) = (&body[0], body.len()) {
                if no.is_empty() && !falls(yes) && yes.last() == Some(&N::Continue) {
                    let mut y = yes.clone();
                    y.pop();
                    if !has_break(&y) { *k = Kind::While(c.clone()); *at = a.clone(); *body = y; }
                }
            }
        }
    });
}

/// `if (i < n) do { ... } while (i < n);` is how compilers write a while loop.
fn rotated(b: &mut Vec<N>, whole: &[N]) {
    each(b, &mut |b| {
        let mut i = 0;
        while i < b.len() {
            let mut new = None;
            if let N::If(c0, yes, no, a0) = &b[i] {
                let k = yes.iter().take_while(|n| matches!(n, N::Do(St { s: S::Set(_, e), .. }) if !e.has_call() && !e.has_load())).count();
                if let (true, Some(N::Loop(Kind::DoWhile(c), body, a))) = (no.is_empty(), yes.get(k)) {
                    // What the variables hold when the loop is first reached.
                    let mut start: HashMap<VarId, E> = HashMap::new();
                    for n in b[..i].iter().rev().take_while(|n| matches!(n, N::Do(St { s: S::Set(..), .. }))) { if let N::Do(St { s: S::Set(v, e), .. }) = n { start.entry(*v).or_insert(e.clone()); } }
                    let before = start.clone();
                    for n in &yes[..k] { if let N::Do(St { s: S::Set(v, e), .. }) = n { start.insert(*v, e.clone()); } }
                    let sub = |c: &E, m: &HashMap<VarId, E>| c.clone().rewrite(&mut |x| if let K::V(v) = x.k { m.get(&v).filter(|e| e.w == x.w && e.size() < 4).cloned() } else { None });
                    let (one, two) = (sub(c, &start), sub(c0, &before));
                    let inner = yes[..=k].to_vec();
                    let private = yes[..k].iter().all(|n| if let N::Do(St { s: S::Set(v, _), .. }) = n { mentions(whole, *v) == mentions(&inner, *v) } else { false });
                    let rest: Vec<N> = yes[k + 1..].to_vec();
                    if (like(&one, &two) || like(c, c0)) && private && rest.is_empty() && !c.has_call() && !own_continue(body) {
                        let mut at = a0.clone();
                        at.extend(a);
                        let mut v = yes[..k].to_vec();
                        v.push(N::Loop(Kind::While(c.clone()), body.clone(), at));
                        new = Some(v);
                    }
                }
            }
            if let Some(v) = new { let n = v.len(); b.splice(i..=i, v); i += n; } else { i += 1; }
        }
    });
}

/// What the variables hold after a run of plain assignments ending at `i`, and where the run began.
fn starts(b: &[N], i: usize) -> (HashMap<VarId, E>, usize) {
    let mut m: HashMap<VarId, E> = HashMap::new();
    let mut j = i;
    while j > 0 {
        let N::Do(St { s: S::Set(v, e), .. }) = &b[j - 1] else { break };
        if e.has_call() { break; }
        // A later assignment to something this one uses would spoil it.
        if !m.contains_key(v) && !m.keys().any(|k| e.uses(*k)) && !e.has_load() { m.insert(*v, e.clone()); } else { m.entry(*v).or_insert(E::junk(e.w)); }
        j -= 1;
    }
    (m, j)
}

/// `if (n <= 0) return; i = 0; do { ... } while (i < n);` is a while loop too: the test
/// is known to hold the first time.
fn guarded(b: &mut Vec<N>) {
    each(b, &mut |b| for i in 0..b.len() {
        let N::Loop(Kind::DoWhile(c), body, _) = &b[i] else { continue };
        if own_continue(body) || c.has_call() { continue; }
        let (m, j) = starts(b, i);
        if j == 0 { continue; }
        let N::If(g, yes, no, _) = &b[j - 1] else { continue };
        if falls(yes) || !no.is_empty() { continue; }
        let sub = c.clone().rewrite(&mut |x| if let K::V(v) = x.k { m.get(&v).filter(|e| e.w == x.w && e.size() < 5).cloned() } else { None });
        let known = E::not(g.clone());
        // Loops counted in a wider register: compare what is inside.
        let core = |e: &E| { let mut e = e.clone(); if let K::B(o, x, y) = &e.k { if let K::U(Un::Zx | Un::Sx, z) = &x.k { if y.as_c().is_some() { let n = E::c(y.as_c().unwrap(), z.w); e = E::bin(*o, (**z).clone(), n); } } } e };
        if like(&sub, &known) || like(&core(&sub), &core(&known)) || sub.as_c() == Some(1) {
            if let N::Loop(k, ..) = &mut b[i] { let Kind::DoWhile(c) = std::mem::replace(k, Kind::Forever) else { unreachable!() }; *k = Kind::While(c); }
        }
    });
}

/// Inside `if (x == 0)` x is simply 0.
fn settled(b: &mut Vec<N>) {
    fn put(b: &mut [N], v: VarId, c: &E) {
        let mut f = |e: &mut E| { let x = std::mem::replace(e, E::junk(0)); *e = x.rewrite(&mut |x| if x.k == K::V(v) && x.w == c.w { Some(c.clone()) } else { None }); };
        for n in b {
            match n {
                N::Do(s) => super::ssa::st_exprs_mut(&mut s.s).into_iter().for_each(&mut f),
                N::If(c2, x, y, _) => { f(c2); put(x, v, c); put(y, v, c); }
                N::Loop(k, x, _) => { match k { Kind::Forever => {} Kind::While(c) | Kind::DoWhile(c) => f(c), Kind::For(a, c, s) => { if let Some(a) = a { super::ssa::st_exprs_mut(&mut a.s).into_iter().for_each(&mut f); } f(c); super::ssa::st_exprs_mut(&mut s.s).into_iter().for_each(&mut f); } } put(x, v, c); }
                N::Switch(e, cs, _) => { f(e); cs.iter_mut().for_each(|x| put(&mut x.body, v, c)); }
                N::Return(Some(e), _) => f(e),
                _ => {}
            }
        }
    }
    fn facts(c: &E, op: Op, join: Op, out: &mut Vec<(VarId, E)>) {
        match &c.k {
            K::B(o, x, y) if *o == op => if let (Some(v), Some(_)) = (x.as_v(), y.as_c()) { out.push((v, (**y).clone())); },
            K::B(o, x, y) if *o == join => { facts(x, op, join, out); facts(y, op, join, out); }
            _ => {}
        }
    }
    each(b, &mut |b| for n in b.iter_mut() {
        let N::If(c, yes, no, _) = n else { continue };
        let mut f = vec![];
        facts(c, Op::Eq, Op::LAnd, &mut f);
        for (v, c) in f { let mut s = vec![]; sets(yes, &mut s); if !s.contains(&v) && !yes.iter().any(holds_label) { put(yes, v, &c); } }
        let mut f = vec![];
        facts(c, Op::Ne, Op::LOr, &mut f);
        for (v, c) in f { let mut s = vec![]; sets(no, &mut s); if !s.contains(&v) && !no.iter().any(holds_label) { put(no, v, &c); } }
    });
}

/// `if (a) { ...; if (a) { ... } }`: the second test is always true.
fn repeated(b: &mut Vec<N>, known: &mut Vec<E>, fixed: &dyn Fn(&E) -> bool) {
    let mut i = 0;
    while i < b.len() {
        let mut open = None;
        match &mut b[i] {
            N::If(c, yes, no, _) => {
                if known.contains(c) { open = Some(std::mem::take(yes)); }
                else {
                    let n = known.len();
                    if fixed(c) { conditions(c, known); }
                    repeated(yes, known, fixed);
                    known.truncate(n);
                    if fixed(c) { known.push(E::not(c.clone())); }
                    repeated(no, known, fixed);
                    known.truncate(n);
                }
            }
            N::Return(Some(e), _) => answered(e, known),
            N::Do(s) => super::ssa::st_exprs_mut(&mut s.s).into_iter().for_each(|e| answered(e, known)),
            N::Loop(_, x, _) => repeated(x, known, fixed),
            N::Switch(_, c, _) => c.iter_mut().for_each(|c| repeated(&mut c.body, known, fixed)),
            _ => {}
        }
        if let Some(v) = open { b.splice(i..=i, v); } else {
            // `a && rest` where a is known
            if let N::If(c, ..) = &mut b[i] { if let K::B(Op::LAnd, x, y) = &c.k { if known.contains(x) { *c = (**y).clone(); } } }
            i += 1;
        }
    }
}
/// Tests whose answer is already known become plain yes or no.
fn answered(e: &mut E, known: &[E]) {
    if known.is_empty() { return; }
    let x = std::mem::replace(e, E::junk(0));
    *e = x.rewrite(&mut |x| if !x.is_bool() { None } else if known.contains(x) { Some(E::c(1, 1)) } else if known.contains(&E::not(x.clone())) { Some(E::c(0, 1)) } else { None });
}
fn conditions(c: &E, out: &mut Vec<E>) { if let K::B(Op::LAnd, x, y) = &c.k { conditions(x, out); conditions(y, out); } else { out.push(c.clone()); } }

/// `x = f(); if (x == 0)` with no other use of x  ->  `if (f() == 0)`
fn fold_in(b: &mut Vec<N>, whole: &[N]) {
    each(b, &mut |b| {
        let mut i = 0;
        while i + 1 < b.len() {
            let mut hit = false;
            if let N::Do(St { s: S::Set(v, d), at }) = &b[i] {
                let (v, d, at) = (*v, d.clone(), at.clone());
                let e: Option<&E> = match &b[i + 1] { N::If(c, ..) => Some(c), N::Return(Some(e), _) | N::Switch(e, ..) => Some(e), N::Do(St { s: S::Set(_, e) | S::Eff(e), .. }) => Some(e), _ => None };
                if let Some(e) = e {
                    let mut n = 0;
                    e.walk(&mut |x| if x.k == K::V(v) { n += 1 });
                    let ok = n == 1 && e.size() + d.size() < 46 && d.size() < 26 && mentions(whole, v) == 2
                        && (!(d.has_call() || d.has_load()) || super::ssa::inside_all(e, v, d.has_call()) && !super::ssa::in_branch(&[e], v));
                    if ok {
                        let add = |t: &mut Vec<u32>| t.extend(at.iter().filter(|a| !t.contains(a)).copied().collect::<Vec<_>>());
                        let (e, t) = match &mut b[i + 1] { N::If(c, _, _, t) => (c, t), N::Return(Some(e), t) | N::Switch(e, _, t) => (e, t), N::Do(St { s: S::Set(_, e) | S::Eff(e), at }) => (e, at), _ => unreachable!() };
                        add(t);
                        let x = std::mem::replace(e, E::junk(0));
                        *e = x.rewrite(&mut |x| if x.k == K::V(v) { Some(d.clone()) } else { None });
                        hit = true;
                    }
                }
            }
            if hit { b.remove(i); i = i.saturating_sub(1); } else { i += 1; }
        }
    });
}

/// The same test, allowing for `x > 0` and `x != 0` said differently.
fn like(a: &E, b: &E) -> bool {
    if a == b { return true; }
    match (&a.k, &b.k) {
        (K::C(x), K::C(y)) => (*x != 0) == (*y != 0) && a.w == 1,
        (K::B(o1, x1, y1), K::B(o2, x2, y2)) => (x1 == x2 && y1 == y2 && (o1 == o2 || *o1 == Op::Ne && matches!(o2, Op::GtS | Op::GtU | Op::LtS | Op::LtU))) || (*o2 == o1.swap() && x1 == y2 && y1 == x2),
        _ => false,
    }
}

/// `i = 0; while (i < n) { ...; i = i + 1; }`  ->  for
fn fors(b: &mut Vec<N>) {
    each(b, &mut |b| {
        let mut i = 0;
        while i < b.len() {
            let mut take = false;
            if let N::Loop(k @ Kind::While(_), body, _) = &mut b[i] {
                let Kind::While(c) = k.clone() else { unreachable!() };
                if let (Some(N::Do(St { s: S::Set(v, e), .. })), false) = (body.last(), own_continue(body)) {
                    let v = *v;
                    let steps = e.uses(v) && !e.has_call() && c.uses(v) && matches!(e.k, K::B(Op::Add | Op::Sub | Op::Mul | Op::Shl | Op::Shr | Op::Sar | Op::DivS | Op::DivU, ..) | K::Ld(_));
                    if steps {
                        // `goto` the step is what `continue` means in a for loop.
                        let n = body.len();
                        if n >= 2 { if let N::Label(l) = body[n - 2] { let l = l; body.remove(n - 2); cont(body, l, true); } }
                        let Some(N::Do(step)) = body.pop() else { unreachable!() };
                        *k = Kind::For(None, c, step);
                        take = true;
                    }
                }
            }
            if take && i > 0 {
                let v = if let N::Loop(Kind::For(_, _, St { s: S::Set(v, _), .. }), ..) = &b[i] { *v } else { unreachable!() };
                // Look back past other starting values.
                let mut j = i;
                while j > 0 {
                    match &b[j - 1] {
                        N::Do(St { s: S::Set(x, e), .. }) if *x == v => {
                            let clear = !e.has_call() && b[j..i].iter().all(|n| matches!(n, N::Do(St { s: S::Set(y, q), .. }) if !q.uses(v) && !e.uses(*y) && !q.has_call() && !(e.has_load() || q.has_load())));
                            if clear {
                                let N::Do(st) = b.remove(j - 1) else { unreachable!() };
                                i -= 1;
                                if let N::Loop(Kind::For(a, ..), ..) = &mut b[i] { *a = Some(st); }
                            }
                            break;
                        }
                        N::Do(St { s: S::Set(..), .. }) => j -= 1,
                        _ => break,
                    }
                }
            }
            i += 1;
        }
    });
}
fn cont(b: &mut Vec<N>, l: usize, top: bool) {
    for n in b.iter_mut() {
        match n {
            N::Goto(t) if *t == l => *n = N::Continue,
            N::If(_, x, y, _) => { cont(x, l, false); cont(y, l, false); }
            N::Switch(_, c, _) => c.iter_mut().for_each(|c| cont(&mut c.body, l, false)),
            _ => {}
        }
    }
    let _ = top;
}

/// Less nesting: no else after return, no code after a jump, no empty branches.
fn flatten(b: &mut Vec<N>) {
    each(b, &mut |b| {
        let mut i = 0;
        while i < b.len() {
            if let N::Goto(t) = b[i] { if b.get(i + 1) == Some(&N::Label(t)) { b.remove(i); continue; } }
            if matches!(b[i], N::Goto(_) | N::Break | N::Continue | N::Return(..) | N::Never) && b.len() > i + 1 && !matches!(b[i + 1], N::Label(_)) {
                // Nothing can get here.
                let keep = b[i + 1..].iter().position(|n| matches!(n, N::Label(_)) || holds_label(n)).map(|p| i + 1 + p).unwrap_or(b.len());
                b.drain(i + 1..keep);
            }
            if let N::If(c, yes, no, _) = &mut b[i] {
                if yes.is_empty() && !no.is_empty() { *yes = std::mem::take(no); let x = std::mem::replace(c, E::junk(0)); *c = E::not(x); }
                // `if (!a) {...} else {...}` reads better the other way round.
                else if !no.is_empty() && (matches!(c.k, K::U(Un::LNot, _)) || matches!(&c.k, K::B(Op::Ne, _, n) if n.as_c().is_some()) && !(no.len() == 1 && matches!(no[0], N::If(..))) && falls(no)) { std::mem::swap(yes, no); let x = std::mem::replace(c, E::junk(0)); *c = E::not(x); }
            }
            if let N::If(_, yes, no, _) = &mut b[i] { if !no.is_empty() && !falls(yes) { let rest = std::mem::take(no); let at = i + 1; b.splice(at..at, rest); } }
            i += 1;
        }
    });
    labels(b);
}
fn holds_label(n: &N) -> bool {
    match n { N::Label(_) => true, N::If(_, a, b, _) => a.iter().chain(b).any(holds_label), N::Loop(_, b, _) => b.iter().any(holds_label), N::Switch(_, c, _) => c.iter().any(|c| c.body.iter().any(holds_label)), _ => false }
}
fn tail_return(b: &mut Vec<N>) {
    while let Some(N::Return(None, _)) = b.last() { if b.len() > 1 && !matches!(b[b.len() - 2], N::Label(_)) { b.pop(); } else { break; } }
    if let Some(N::If(_, x, y, _)) = b.last_mut() {
        if x.len() > 1 { tail_return(x); }
        if y.len() > 1 { tail_return(y); }
    }
}

