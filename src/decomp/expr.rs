//! Expressions the decompiler works with, and the rules that simplify them.

pub type VarId = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Op {
    Add, Sub, Mul, MulHs, MulHu, DivS, DivU, ModS, ModU,
    And, Or, Xor, Shl, Shr, Sar,
    Eq, Ne, LtS, LeS, GtS, GeS, LtU, LeU, GtU, GeU,
    LAnd, LOr,
    FAdd, FSub, FMul, FDiv, FEq, FNe, FLt, FLe, FGt, FGe,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Un {
    Neg, Not, LNot,
    /// Widen with zeros / with the sign, or keep only the low part.
    Zx, Sx, Tr,
    FNeg,
    /// Signed integer to floating point, and back.
    I2F, F2I,
    /// Between float and double.
    F2F,
    /// Same bits, seen as the other kind (float or integer).
    Bits,
}

/// What the last calculation says about the flags.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Fk { Sub, Add, Logic, Shr, Shl, Float, Bit, Adc, Sbb, Wide, Other }

/// x86 conditions. The odd ones are the opposite of the even ones before them.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Cc { O, No, B, Ae, E, Ne, Be, A, S, Ns, P, Np, L, Ge, Le, G }

#[derive(Clone, PartialEq, Debug)]
pub enum Tgt {
    Func(u32),
    Import(usize),
    Named(String),
    Ptr(E),
}

#[derive(Clone, PartialEq, Debug)]
pub struct Call {
    pub target: Tgt,
    pub args: Vec<E>,
    /// Arguments from this one on are only a guess.
    pub weak: usize,
}

#[derive(Clone, PartialEq, Debug)]
pub enum K {
    /// A number (or address, or the bits of a floating point number).
    C(u64),
    /// Leftovers with no meaning.
    J,
    V(VarId),
    /// A register or stack slot before variables have been worked out.
    R(u32),
    /// Address inside the function's own stack frame.
    Stk(i64),
    /// Address of an imported function.
    Imp(usize),
    B(Op, Box<E>, Box<E>),
    U(Un, Box<E>),
    Ld(Box<E>),
    Fl(Fk, Box<E>, Box<E>, Option<Box<E>>),
    Cc(Cc, Box<E>),
    Sel(Box<E>, Box<E>, Box<E>),
    /// The second value placed over part of the first, starting at this bit.
    Ins(u8, Box<E>, Box<E>),
    Call(Box<Call>),
    /// A compiler built-in or helper, by name.
    Fun(String, Vec<E>),
}

#[derive(Clone, PartialEq, Debug)]
pub struct E {
    pub k: K,
    /// Size in bytes. Conditions have size 1.
    pub w: u8,
    pub f: bool,
}

pub fn mask(w: u8) -> u64 {
    if w >= 8 { u64::MAX } else { (1u64 << (w * 8)) - 1 }
}
pub fn sext(v: u64, w: u8) -> i64 {
    if w >= 8 { v as i64 } else { let s = 64 - w as u32 * 8; ((v << s) as i64) >> s }
}

impl Op {
    pub fn is_cmp(self) -> bool {
        use Op::*;
        matches!(self, Eq | Ne | LtS | LeS | GtS | GeS | LtU | LeU | GtU | GeU | LAnd | LOr | FEq | FNe | FLt | FLe | FGt | FGe)
    }
    pub fn commutes(self) -> bool {
        use Op::*;
        matches!(self, Add | Mul | MulHs | MulHu | And | Or | Xor | Eq | Ne)
    }
    /// The opposite comparison, where that is exact.
    pub fn negate(self) -> Option<Op> {
        use Op::*;
        Some(match self {
            Eq => Ne, Ne => Eq, LtS => GeS, GeS => LtS, GtS => LeS, LeS => GtS,
            LtU => GeU, GeU => LtU, GtU => LeU, LeU => GtU, FEq => FNe, FNe => FEq,
            _ => return None,
        })
    }
    /// The comparison with its sides swapped.
    pub fn swap(self) -> Op {
        use Op::*;
        match self {
            LtS => GtS, GtS => LtS, LeS => GeS, GeS => LeS, LtU => GtU, GtU => LtU, LeU => GeU, GeU => LeU,
            FLt => FGt, FGt => FLt, FLe => FGe, FGe => FLe, o => o,
        }
    }
}

impl E {
    pub fn new(k: K, w: u8) -> E { E { k, w, f: false } }
    pub fn c(v: u64, w: u8) -> E { E::new(K::C(v & mask(w)), w) }
    pub fn junk(w: u8) -> E { E::new(K::J, w) }
    pub fn v(v: VarId, w: u8) -> E { E::new(K::V(v), w) }
    pub fn fl(mut self) -> E { self.f = true; self }
    pub fn bin(op: Op, a: E, b: E) -> E {
        let w = if op.is_cmp() { 1 } else { a.w };
        let f = matches!(op, Op::FAdd | Op::FSub | Op::FMul | Op::FDiv);
        fold(E { k: K::B(op, Box::new(a), Box::new(b)), w, f })
    }
    pub fn un(op: Un, a: E) -> E {
        let w = if op == Un::LNot { 1 } else { a.w };
        let f = op == Un::FNeg;
        fold(E { k: K::U(op, Box::new(a)), w, f })
    }
    /// Changes the size: widening (with or without sign) or cutting.
    pub fn conv(op: Un, a: E, w: u8) -> E {
        let f = matches!(op, Un::I2F | Un::F2F) || (op == Un::Tr && a.f) || (op == Un::Bits && !a.f);
        fold(E { k: K::U(op, Box::new(a)), w, f })
    }
    pub fn tr(a: E, w: u8) -> E { if a.w == w { a } else { E::conv(Un::Tr, a, w) } }
    pub fn zx(a: E, w: u8) -> E { if a.w == w { a } else { E::conv(Un::Zx, a, w) } }
    pub fn sx(a: E, w: u8) -> E { if a.w == w { a } else { E::conv(Un::Sx, a, w) } }
    pub fn add(a: E, b: E) -> E { E::bin(Op::Add, a, b) }
    pub fn not(a: E) -> E { E::un(Un::LNot, a) }
    pub fn ld(a: E, w: u8) -> E { E::new(K::Ld(Box::new(a)), w) }
    pub fn fun(n: &str, a: Vec<E>, w: u8) -> E { E::new(K::Fun(n.into(), a), w) }
    pub fn as_c(&self) -> Option<u64> { if let K::C(v) = self.k { Some(v) } else { None } }
    pub fn as_v(&self) -> Option<VarId> { if let K::V(v) = self.k { Some(v) } else { None } }

    pub fn is_bool(&self) -> bool {
        match &self.k {
            K::B(o, ..) => o.is_cmp(),
            K::U(Un::LNot, _) | K::Cc(..) => true,
            K::Fun(n, _) => n == "isunordered" || n == "overflow",
            _ => false,
        }
    }

    pub fn kids(&self) -> Vec<&E> {
        match &self.k {
            K::C(_) | K::J | K::V(_) | K::R(_) | K::Stk(_) | K::Imp(_) => vec![],
            K::B(_, a, b) | K::Ins(_, a, b) => vec![a, b],
            K::U(_, a) | K::Ld(a) | K::Cc(_, a) => vec![a],
            K::Fl(_, a, b, r) => { let mut v: Vec<&E> = vec![a, b]; if let Some(r) = r { v.push(r) } v }
            K::Sel(a, b, c) => vec![a, b, c],
            K::Call(c) => { let mut v: Vec<&E> = c.args.iter().collect(); if let Tgt::Ptr(p) = &c.target { v.insert(0, p) } v }
            K::Fun(_, a) => a.iter().collect(),
        }
    }
    pub fn kids_mut(&mut self) -> Vec<&mut E> {
        match &mut self.k {
            K::C(_) | K::J | K::V(_) | K::R(_) | K::Stk(_) | K::Imp(_) => vec![],
            K::B(_, a, b) | K::Ins(_, a, b) => vec![a, b],
            K::U(_, a) | K::Ld(a) | K::Cc(_, a) => vec![a],
            K::Fl(_, a, b, r) => { let mut v: Vec<&mut E> = vec![a, b]; if let Some(r) = r { v.push(r) } v }
            K::Sel(a, b, c) => vec![a, b, c],
            K::Call(c) => { let c = &mut **c; let mut v: Vec<&mut E> = vec![]; if let Tgt::Ptr(p) = &mut c.target { v.push(p) } v.extend(c.args.iter_mut()); v }
            K::Fun(_, a) => a.iter_mut().collect(),
        }
    }
    pub fn walk(&self, f: &mut dyn FnMut(&E)) {
        f(self);
        for k in self.kids() { k.walk(f) }
    }
    pub fn any(&self, p: &dyn Fn(&E) -> bool) -> bool {
        p(self) || self.kids().iter().any(|k| k.any(p))
    }
    pub fn uses(&self, v: VarId) -> bool { self.any(&|e| e.k == K::V(v)) }
    pub fn has_call(&self) -> bool { self.any(&|e| e.is_effect()) }
    pub fn has_load(&self) -> bool { self.any(&|e| match &e.k { K::Ld(_) => true, K::Fun(n, _) => n == "strlen" || n == "wcslen", _ => false }) }
    /// Doing it (or not) makes a difference beyond the value.
    pub fn is_effect(&self) -> bool {
        match &self.k { K::Call(_) => true, K::Fun(n, _) => effect_fun(n), _ => false }
    }
    pub fn size(&self) -> usize { 1 + self.kids().iter().map(|k| k.size()).sum::<usize>() }

    /// Rebuilds from the bottom up, replacing where `f` gives something new.
    pub fn rewrite(mut self, f: &mut dyn FnMut(&E) -> Option<E>) -> E {
        if let Some(n) = f(&self) {
            return n;
        }
        for k in self.kids_mut() {
            let t = std::mem::replace(k, E::junk(0));
            *k = t.rewrite(f);
        }
        fold(self)
    }
    pub fn simplify(self) -> E { self.rewrite(&mut |_| None) }
}

/// Built-ins that do something, as opposed to only calculating a value.
pub fn effect_fun(n: &str) -> bool {
    n.starts_with("_Interlocked") || n.starts_with("__asm") || n == "__syscall" || n.starts_with("__mov") || n.starts_with("__sto") || n.starts_with("__rdtsc")
        || matches!(n, "memset" | "memcpy" | "__cpuid" | "__fastfail" | "__debugbreak" | "_mm_pause" | "_mm_mfence" | "_mm_lfence" | "_mm_sfence")
}

/// The condition inside `-(condition)`.
fn minus_bool(x: &E) -> Option<E> { match &x.k { K::U(Un::Zx, q) if q.is_bool() => Some((**q).clone()), _ if x.is_bool() => Some(x.clone()), _ => None } }

/// The same low bits, worked out in a full-size register.
pub fn roomy(e: &E, w: u8) -> Option<E> {
    use Op::*;
    Some(match &e.k {
        K::U(Un::Tr, x) => if x.w >= w { E::tr((**x).clone(), w) } else { E::zx((**x).clone(), w) },
        K::C(c) => E::c(*c, w),
        K::B(o @ (And | Or | Xor | Add | Sub | Mul), a, b) if !e.f => { let (x, y) = (roomy(a, w), roomy(b, w)); if x.is_none() && y.is_none() { return None; } E::bin(*o, x.unwrap_or_else(|| E::zx((**a).clone(), w)), y.unwrap_or_else(|| E::zx((**b).clone(), w))) }
        K::U(o @ (Un::Not | Un::Neg), a) => E::un(*o, roomy(a, w)?),
        _ => return None,
    })
}
/// `(char)x & 15` is the same as `x & 15`.
pub fn masked(e: &E, w: u8) -> Option<E> {
    let K::B(Op::And, x, c) = &e.k else { return None };
    c.as_c()?;
    if e.w >= w { return None; }
    Some(E::bin(Op::And, roomy(x, w)?, E::c(c.as_c()?, w)))
}

fn same(a: &E, b: &E) -> bool { a == b && !a.has_call() }

/// One simplification step at the top of an expression whose parts are already simple.
pub fn fold(e: E) -> E {
    let (w, f) = (e.w, e.f);
    match e.k {
        K::B(op, a, b) => fold_bin(op, *a, *b, w, f),
        K::U(op, a) => fold_un(op, *a, w, f),
        K::Cc(c, x) => match x.k {
            K::Fl(kind, a, b, r) => condition(c, kind, *a, *b, r.map(|r| *r)),
            k => E::new(K::Cc(c, Box::new(E { k, w: x.w, f: x.f })), 1),
        },
        K::Sel(c, a, b) => {
            if let Some(v) = c.as_c() { return if v != 0 { *a } else { *b }; }
            if a == b && !c.has_call() { return *a; }
            match (a.as_c(), b.as_c()) {
                (Some(1), Some(0)) if !f => return E::zx(*c, w),
                (Some(0), Some(1)) if !f => return E::zx(E::not(*c), w),
                _ => {}
            }
            if let K::U(Un::LNot, x) = c.k { return E { k: K::Sel(x, b, a), w, f }; }
            E { k: K::Sel(c, a, b), w, f }
        }
        K::Ins(bit, base, v) => {
            if bit == 0 {
                if v.w >= w { return E::tr(*v, w); }
                match &base.k {
                    K::C(c) if c & !mask(v.w) == 0 => return E::zx(*v, w),
                    K::C(c) => if let Some(x) = v.as_c() { return E::c((c & !mask(v.w)) | x, w); },
                    K::U(Un::Zx, x) if x.w <= v.w => return E::zx(*v, w),
                    K::Ins(0, b2, v2) if v2.w <= v.w => return fold(E { k: K::Ins(0, b2.clone(), v), w, f }),
                    _ => {}
                }
                if let K::U(Un::Tr, x) = &v.k { if **x == *base { return *base; } }
            }
            E { k: K::Ins(bit, base, v), w, f }
        }
        K::Fun(n, a) => fold_fun(n, a, w, f),
        k => E { k, w, f },
    }
}

fn fold_fun(n: String, mut a: Vec<E>, w: u8, f: bool) -> E {
    match n.as_str() {
        // Division takes its number from two registers; usually the upper one is only the sign.
        "udiv" | "umod" if a[0].as_c() == Some(0) => {
            let (d, x) = (a.pop().unwrap(), a.pop().unwrap());
            return E::bin(if n == "udiv" { Op::DivU } else { Op::ModU }, x, d);
        }
        "sdiv" | "smod" => {
            let sign = matches!(&a[0].k, K::B(Op::Sar, x, c) if **x == a[1] && c.as_c() == Some(w as u64 * 8 - 1)) || matches!((a[0].as_c(), a[1].as_c()), (Some(h), Some(l)) if h == (sext(l, w) >> 63) as u64 & mask(w));
            if sign {
                let (d, x) = (a.pop().unwrap(), a.pop().unwrap());
                return E::bin(if n == "sdiv" { Op::DivS } else { Op::ModS }, x, d);
            }
        }
        // Filling with the same byte over and over is memset.
        "__stosb" => return E { k: K::Fun("memset".into(), a), w, f },
        "__stosw" | "__stosd" | "__stosq" => {
            let s = match n.as_str() { "__stosw" => 2u8, "__stosd" => 4, _ => 8 };
            if let Some(v) = a[1].as_c() {
                let b = v & 0xff;
                if v & mask(s) == (b * 0x0101_0101_0101_0101) & mask(s) {
                    let c = a.pop().unwrap();
                    let cw = c.w;
                    return E { k: K::Fun("memset".into(), vec![a.swap_remove(0), E::c(b, 4), E::bin(Op::Mul, c, E::c(s as u64, cw))]), w, f };
                }
            }
        }
        _ => {}
    }
    E { k: K::Fun(n, a), w, f }
}

fn fold_un(op: Un, a: E, w: u8, f: bool) -> E {
    let keep = |a: E| E { k: K::U(op, Box::new(a)), w, f };
    match op {
        Un::Neg => match a.k {
            K::C(v) => E::c(v.wrapping_neg(), w),
            K::U(Un::Neg, x) => *x,
            K::B(Op::Sub, x, y) => E::bin(Op::Sub, *y, *x),
            _ => keep(a),
        },
        Un::Not => match a.k {
            K::C(v) => E::c(!v, w),
            K::U(Un::Not, x) => *x,
            _ => keep(a),
        },
        Un::LNot => match a.k {
            K::C(v) => E::c((v == 0) as u64, 1),
            K::U(Un::LNot, x) if x.is_bool() => *x,
            K::B(o, x, y) if o.negate().is_some() => E::bin(o.negate().unwrap(), *x, *y),
            K::B(Op::LAnd, x, y) => E::bin(Op::LOr, E::not(*x), E::not(*y)),
            K::B(Op::LOr, x, y) => E::bin(Op::LAnd, E::not(*x), E::not(*y)),
            K::U(Un::Zx, x) if x.is_bool() => E::not(*x),
            _ if !a.is_bool() => { let w = a.w; E::bin(Op::Eq, a, E::c(0, w)) }
            _ => keep(a),
        },
        Un::Zx | Un::Sx if a.w == w => a,
        Un::Zx => match a.k {
            K::C(v) => E::c(v, w),
            K::U(Un::Zx, x) => E::zx(*x, w),
            K::B(Op::And, ..) if w <= 8 && a.w < 4 && masked(&a, w.min(4)).is_some() => E::zx(masked(&a, w.min(4)).unwrap(), w),
            K::Sel(c, x, y) if x.as_c().is_some() && y.as_c().is_some() => fold(E::new(K::Sel(c, Box::new(E::zx(*x, w)), Box::new(E::zx(*y, w))), w)),
            K::J => E::junk(w),
            _ => keep(a),
        },
        Un::Sx => match a.k {
            K::C(v) => E::c(sext(v, a.w) as u64, w),
            K::U(Un::Zx, x) => E::zx(*x, w),
            K::U(Un::Sx, x) => E::sx(*x, w),
            K::J => E::junk(w),
            _ => keep(a),
        },
        Un::Tr if a.w == w => a,
        Un::Tr => match a.k {
            K::C(v) if w <= 8 => E { k: K::C(v & mask(w)), w, f },
            K::J => E::junk(w),
            K::U(u @ (Un::Zx | Un::Sx), x) => {
                if x.w >= w { E::tr(*x, w) } else { E::conv(u, *x, w) }
            }
            K::U(Un::Tr, x) => E::tr(*x, w),
            K::Ins(0, base, v) => {
                if v.w >= w { E::tr(*v, w) } else { fold(E::new(K::Ins(0, Box::new(E::tr(*base, w)), v), w)) }
            }
            K::Ins(8, base, _) if w == 1 => E::tr(*base, 1),
            // The second byte of something put together from bytes.
            K::B(Op::Shr, x, c) if w == 1 && c.as_c() == Some(8) && matches!(&x.k, K::Ins(8, ..) | K::Ins(0, _, _)) => {
                match x.k { K::Ins(8, _, v) => *v, K::Ins(_, base, v) if v.w == 1 => E::tr(E::bin(Op::Shr, *base, *c), 1), k => keep(E::new(K::B(Op::Shr, Box::new(E::new(k, x.w)), c), x.w)) }
            }
            K::B(o @ (Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor), x, y) if w >= 4 && a.w == 8 && (cuts_well(&x) && cuts_well(&y)) => E::bin(o, E::tr(*x, w), E::tr(*y, w)),
            K::B(o @ (Op::And | Op::Or | Op::Xor | Op::Add), x, y) if w < 4 && a.w <= 4 && (cuts_well(&x) && cuts_well(&y)) => E::bin(o, E::tr(*x, w), E::tr(*y, w)),
            K::B(Op::Shl, _, ref y) if y.as_c().is_some_and(|c| c >= w as u64 * 8 && c < a.w as u64 * 8) => E::c(0, w),
            K::B(Op::Shl, x, y) if w >= 4 && a.w == 8 && y.as_c().is_some_and(|c| c < w as u64 * 8) && cuts_well(&x) => { let n = E::c(y.as_c().unwrap(), 1); E::bin(Op::Shl, E::tr(*x, w), n) }
            K::U(o @ (Un::Neg | Un::Not), x) if cuts_well(&x) => E::un(o, E::tr(*x, w)),
            // Clearing or flipping the sign of a floating point number.
            K::Fun(ref n, ref v) if (w == 4 || w == 8) && matches!(n.as_str(), "_mm_and_ps" | "_mm_and_pd" | "_mm_xor_ps" | "_mm_xor_pd" | "vec_const") => {
                if n == "vec_const" { return E { k: K::C(v[0].as_c().unwrap_or(0) & mask(w)), w, f }; }
                let bits = |e: &E| match &e.k { K::Fun(n, c) if n == "vec_const" => c[0].as_c().map(|c| c & mask(w)), K::C(c) => Some(c & mask(w)), K::U(Un::Zx, x) if x.w >= w => x.as_c().map(|c| c & mask(w)), _ => None };
                for (x, m) in [(&v[0], &v[1]), (&v[1], &v[0])] {
                    let Some(m) = bits(m) else { continue };
                    let top = 1u64 << (w * 8 - 1);
                    let mut x = E::tr(x.clone(), w);
                    x.f = true;
                    if n.contains("and") && m == top - 1 { return E::fun(if w == 4 { "fabsf" } else { "fabs" }, vec![x], w).fl(); }
                    if n.contains("xor") && m == top { return E::un(Un::FNeg, x); }
                }
                keep(a)
            }
            K::Sel(c, x, y) if cuts_well(&x) || cuts_well(&y) => fold(E { k: K::Sel(c, Box::new(E::tr(*x, w)), Box::new(E::tr(*y, w))), w, f }),
            _ => keep(a),
        },
        Un::Bits => match a.k {
            K::C(v) => E { k: K::C(v), w, f },
            K::U(Un::Bits, x) => *x,
            K::Ld(x) => E { k: K::Ld(x), w, f },
            _ if a.f == f => a,
            _ => keep(a),
        },
        Un::F2F if a.w == w => a,
        Un::F2F => match a.k {
            K::C(v) if a.w == 4 => E::c((f32::from_bits(v as u32) as f64).to_bits(), 8).fl(),
            _ => keep(a),
        },
        _ => keep(a),
    }
}

/// Cutting this down gives something no more complicated.
fn cuts_well(e: &E) -> bool {
    match &e.k {
        K::C(_) | K::U(Un::Zx | Un::Sx | Un::Tr, _) | K::V(_) | K::J => true,
        K::Ins(0, ..) => true,
        K::B(Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor, a, b) => cuts_well(a) && cuts_well(b),
        K::B(Op::Shl, a, b) => (cuts_well(a) || b.as_c() == Some(32)) && b.as_c().is_some(),
        K::U(Un::Neg | Un::Not, a) => cuts_well(a),
        _ => false,
    }
}

fn fold_bin(op: Op, a: E, b: E, w: u8, f: bool) -> E {
    use Op::*;
    let keep = |a: E, b: E| E { k: K::B(op, Box::new(a), Box::new(b)), w, f };
    if f || matches!(op, FEq | FNe | FLt | FLe | FGt | FGe) || a.w > 8 {
        return keep(a, b);
    }
    // Numbers go to the right.
    if a.as_c().is_some() && b.as_c().is_none() && !matches!(op, LAnd | LOr) {
        if op.commutes() { return E::bin(op, b, a); }
        if op.is_cmp() { return E::bin(op.swap(), b, a); }
    }
    if let (Some(x), Some(y)) = (a.as_c(), b.as_c()) {
        if let Some(v) = calc(op, x, y, a.w) { return E::c(v, w); }
    }
    let bc = b.as_c();
    match op {
        Add => {
            if bc == Some(0) { return a; }
            if let Some(c) = bc {
                match a.k {
                    K::B(Add, x, y) if y.as_c().is_some() => { let s = y.as_c().unwrap().wrapping_add(c); return E::add(*x, E::c(s, w)); }
                    // -(condition) + 5  ->  condition ? 4 : 5
                    K::U(Un::Neg, x) if minus_bool(&x).is_some() => { let q = Box::new(minus_bool(&x).unwrap()); return fold(E::new(K::Sel(q, Box::new(E::c(c.wrapping_sub(1), w)), Box::new(b)), w)); }
                    K::B(Sub, x, y) if x.as_c().is_some() => { let s = x.as_c().unwrap().wrapping_add(c); return E::bin(Sub, E::c(s, w), *y); }
                    K::Stk(o) => return E::new(K::Stk(o.wrapping_add(sext(c, w))), w),
                    K::Sel(q, x, y) if x.as_c().is_some() && y.as_c().is_some() => {
                        let (x, y) = (x.as_c().unwrap().wrapping_add(c), y.as_c().unwrap().wrapping_add(c));
                        return fold(E::new(K::Sel(q, Box::new(E::c(x, w)), Box::new(E::c(y, w))), w));
                    }
                    _ => return keep(a, b),
                }
            }
            // Keep numbers at the outside: (x + 1) + y  ->  (x + y) + 1
            if let K::B(Add, x, y) = &a.k { if y.as_c().is_some() { return E::add(E::add((**x).clone(), b), (**y).clone()); } }
            if let K::B(Add, x, y) = &b.k { if y.as_c().is_some() { return E::add(E::add(a, (**x).clone()), (**y).clone()); } }
            if let K::U(Un::Neg, x) = b.k { return E::bin(Sub, a, *x); }
            if let K::U(Un::Neg, x) = a.k { return E::bin(Sub, b, *x); }
            // Collect multiples of the same thing: x*4 + x -> x*5
            let (xa, ca) = factor(&a);
            let (xb, cb) = factor(&b);
            if same(xa, xb) && (ca != 1 || cb != 1 || !xa.has_load()) { return E::bin(Mul, xa.clone(), E::c(ca.wrapping_add(cb), w)); }
            // x + (y + x*2)  ->  x*3 + y
            for (p, q) in [(&a, &b), (&b, &a)] {
                if let K::B(Add, x, y) = &q.k {
                    let (pp, cp) = factor(p);
                    for (m, n) in [(x, y), (y, x)] {
                        let (mm, cm) = factor(m);
                        if (cm != 1 || cp != 1) && same(pp, mm) && !pp.has_load() && pp.as_c().is_none() { return E::add(E::bin(Mul, pp.clone(), E::c(cp.wrapping_add(cm), w)), (**n).clone()); }
                    }
                }
            }
            // x - y + y
            if let K::B(Sub, x, y) = &a.k { if same(y, &b) { return (**x).clone(); } }
            keep(a, b)
        }
        Sub => {
            if let Some(c) = bc { return E::add(a, E::c(c.wrapping_neg(), w)); }
            if same(&a, &b) { return E::c(0, w); }
            if a.as_c() == Some(0) { return E::un(Un::Neg, b); }
            if let K::U(Un::Neg, x) = b.k { return E::add(a, *x); }
            // (x ^ sign) - sign  ->  abs(x)
            if let (K::B(Xor, x, s), K::B(Sar, y, n)) = (&a.k, &b.k) {
                if **s == b && x == y && n.as_c() == Some(w as u64 * 8 - 1) && w >= 4 { return E::fun(if w == 8 { "_abs64" } else { "abs" }, vec![(**x).clone()], w); }
                if **x == b && s == y && n.as_c() == Some(w as u64 * 8 - 1) && w >= 4 { return E::fun(if w == 8 { "_abs64" } else { "abs" }, vec![(**s).clone()], w); }
            }
            if let (K::Stk(x), K::Stk(y)) = (&a.k, &b.k) { return E::c((x - y) as u64, w); }
            let (xa, ca) = factor(&a);
            let (xb, cb) = factor(&b);
            if same(xa, xb) { return E::bin(Mul, xa.clone(), E::c(ca.wrapping_sub(cb), w)); }
            if let K::B(Add, x, y) = &a.k { if y.as_c().is_some() { return E::add(E::bin(Sub, (**x).clone(), b), (**y).clone()); } }
            if let K::B(Add, x, y) = &b.k { if let Some(c) = y.as_c() { return E::add(E::bin(Sub, a, (**x).clone()), E::c(c.wrapping_neg(), w)); } }
            if let K::B(Add, x, y) = &a.k { if same(y, &b) { return (**x).clone(); } if same(x, &b) { return (**y).clone(); } }
            // x - x / d * d  ->  x % d
            if let K::B(Mul, q, d) = &b.k {
                if let K::B(o @ (DivS | DivU), n, d2) = &q.k {
                    if same(n, &a) && d == d2 { return E::bin(if *o == DivS { ModS } else { ModU }, a, (**d).clone()); }
                }
            }
            keep(a, b)
        }
        Mul => {
            match bc {
                Some(0) if !a.has_call() => return E::c(0, w),
                Some(1) => return a,
                Some(c) if c == mask(w) => return E::un(Un::Neg, a),
                Some(c) => {
                    if let K::B(Mul, x, y) = &a.k { if let Some(d) = y.as_c() { return E::bin(Mul, (**x).clone(), E::c(c.wrapping_mul(d), w)); } }
                    if let K::B(Add, x, y) = &a.k { if let Some(d) = y.as_c() { if x.as_v().is_none() || w == 8 { return E::add(E::bin(Mul, (**x).clone(), b), E::c(c.wrapping_mul(d), w)); } } }
                }
                None => {}
            }
            keep(a, b)
        }
        DivS | DivU if bc == Some(1) => a,
        And => {
            if same(&a, &b) { return a; }
            if let Some(c) = bc {
                if c == 0 && !a.has_call() { return b; }
                if c == mask(w) { return a; }
                for n in [1u8, 2, 4] { if n < w && c == mask(n) { return E::zx(E::tr(a, n), w); } }
                match &a.k {
                    K::B(And, x, y) if y.as_c().is_some() => return E::bin(And, (**x).clone(), E::c(c & y.as_c().unwrap(), w)),
                    K::U(Un::Zx, x) if c & !mask(x.w) != 0 || c == mask(x.w) => return E::bin(And, a.clone(), E::c(c & mask(x.w), w)),
                    // The two halves of "condition ? value : 0" as compilers write it.
                    K::U(Un::Neg, x) if minus_bool(x).is_some() => return fold(E::new(K::Sel(Box::new(minus_bool(x).unwrap()), Box::new(b), Box::new(E::c(0, w))), w)),
                    K::U(Un::Zx, x) if w >= 4 && matches!(&x.k, K::U(Un::Neg, q) if minus_bool(q).is_some()) => { let K::U(_, q) = &x.k else { unreachable!() }; return fold(E::new(K::Sel(Box::new(minus_bool(q).unwrap()), Box::new(b), Box::new(E::c(0, w))), w)); }
                    K::U(Un::Zx, x) if w >= 4 && !x.is_bool() && roomy(x, w).is_some() => return E::bin(And, roomy(x, w).unwrap(), b),
                    K::U(Un::Zx, x) if x.is_bool() => return if c & 1 != 0 { a } else { E::c(0, w) },
                    K::Sel(q, x, y) if x.as_c().is_some() && y.as_c().is_some() => {
                        let (x, y) = (x.as_c().unwrap() & c, y.as_c().unwrap() & c);
                        return fold(E::new(K::Sel(q.clone(), Box::new(E::c(x, w)), Box::new(E::c(y, w))), w));
                    }
                    _ => {}
                }
            } else {
                if let K::U(Un::Neg, x) = &a.k { if let Some(q) = minus_bool(x) { if !b.has_call() && !b.has_load() { return fold(E::new(K::Sel(Box::new(q), Box::new(b), Box::new(E::c(0, w))), w)); } } }
            }
            keep(a, b)
        }
        Or => {
            if same(&a, &b) || bc == Some(0) { return a; }
            if w == 8 { if let Some(x) = halves(&a, &b).or_else(|| halves(&b, &a)) { return x; } }
            if bc == Some(mask(w)) && !a.has_call() { return b; }
            if bc.is_some() { if let K::U(Un::Neg, x) = &a.k { if let Some(q) = minus_bool(x) { return fold(E::new(K::Sel(Box::new(q), Box::new(E::c(u64::MAX, w)), Box::new(b)), w)); } } }
            keep(a, b)
        }
        Xor => {
            if same(&a, &b) { return E::c(0, w); }
            if bc == Some(0) { return a; }
            if bc == Some(mask(w)) { return E::un(Un::Not, a); }
            if bc == Some(1) { if let K::U(Un::Zx, x) = &a.k { if x.is_bool() { return E::zx(E::not((**x).clone()), w); } } }
            if bc == Some(1) && a.is_bool() { return E::not(a); }
            keep(a, b)
        }
        Shl => match bc {
            Some(0) => a,
            Some(c) if c >= w as u64 * 8 => E::c(0, w),
            Some(c) if c <= 3 && w >= 4 => E::bin(Mul, a, E::c(1 << c, w)),
            Some(c) => { if let K::B(Mul, x, y) = &a.k { if let Some(d) = y.as_c() { return E::bin(Mul, (**x).clone(), E::c(d << c, w)); } } keep(a, b) }
            _ => keep(a, b),
        },
        Shr | Sar => {
            if bc == Some(0) { return a; }
            if let (Some(c), K::B(Shl, x, y)) = (bc, &a.k) {
                if y.as_c() == Some(c) {
                    let n = match w as u64 * 8 - c.min(w as u64 * 8) { 8 => 1, 16 => 2, 32 => 4, _ => 0 };
                    if n != 0 { let t = E::tr((**x).clone(), n); return if op == Sar { E::sx(t, w) } else { E::zx(t, w) }; }
                }
            }
            if let (Some(c), K::B(o, x, y)) = (bc, &a.k) {
                if *o == op { if let Some(d) = y.as_c() { if c + d < w as u64 * 8 { return E::bin(op, (**x).clone(), E::c(c + d, 1)); } } }
            }
            keep(a, b)
        }
        LAnd | LOr if wide_cmp(op, &a, &b).is_some() => wide_cmp(op, &a, &b).unwrap(),
        LAnd => match (a.as_c(), bc) {
            (Some(0), _) => a, (Some(_), _) => b, (_, Some(c)) if c != 0 => a,
            // "not a number" checks add nothing to != and ==.
            _ if nan_check(&a, &b, true) => b,
            _ if nan_check(&b, &a, true) => a,
            _ => keep(a, b),
        },
        LOr => match (a.as_c(), bc) {
            (Some(0), _) => b, (Some(_), _) => a, (_, Some(0)) => a,
            _ if nan_check(&a, &b, false) => b,
            _ if nan_check(&b, &a, false) => a,
            _ => keep(a, b),
        },
        Eq | Ne | LtS | LeS | GtS | GeS | LtU | LeU | GtU | GeU => fold_cmp(op, a, b),
        _ => keep(a, b),
    }
}

fn nan_check(n: &E, other: &E, and: bool) -> bool {
    let (inner, neg) = match &n.k { K::U(Un::LNot, x) => (&**x, true), _ => (n, false) };
    let K::Fun(name, args) = &inner.k else { return false };
    let K::B(o, a, b) = &other.k else { return false };
    name == "isunordered" && neg == and && (**a == args[0] && **b == args[1] || **a == args[1] && **b == args[0]) && *o == if and { Op::FEq } else { Op::FNe }
}

/// 32-bit programs compare 64-bit numbers half by half:
/// `hi1 <= hi2 && (hi1 < hi2 || lo1 < lo2)` is just `a < b`.
fn wide_cmp(op: Op, a: &E, b: &E) -> Option<E> {
    use Op::*;
    let part = |e: &E| if let K::B(o, x, y) = &e.k { Some((*o, (**x).clone(), (**y).clone())) } else { None };
    let (o1, h1, h2) = part(a)?;
    if h1.w != 4 { return None; }
    let (inner, x, y) = part(b)?;
    if inner != if op == LAnd { LOr } else { LAnd } { return None; }
    let (o2, g1, g2) = part(&x)?;
    let (ol, l1, l2) = part(&y)?;
    if g1 != h1 || g2 != h2 || l1.w != 4 { return None; }
    // The loose test (<=) and the strict one (<), whichever comes first.
    let (loose, strict) = if op == LAnd { (o1, o2) } else { (o2, o1) };
    let pair = |l: Op, s: Op| (loose == l || loose == Eq) && strict == s;
    let (signed, less) = if pair(LeS, LtS) { (true, true) } else if pair(GeS, GtS) { (true, false) } else if pair(LeU, LtU) { (false, true) } else if pair(GeU, GtU) { (false, false) } else { return None };
    if loose == Eq && op == LAnd { return None; }
    let o = match (ol, less, signed) {
        (LtU, true, true) => LtS, (LeU, true, true) => LeS, (GtU, false, true) => GtS, (GeU, false, true) => GeS,
        (LtU, true, false) => LtU, (LeU, true, false) => LeU, (GtU, false, false) => GtU, (GeU, false, false) => GeU,
        (Ne, false, false) if l2.as_c() == Some(0) => GtU, (Ne, false, true) if l2.as_c() == Some(0) => GtS,
        _ => return None,
    };
    let join = |h: E, l: E| super::lift::two(h, l);
    let (p, q) = (join(h1, l1), join(h2, l2));
    // Only when both really are halves of one number.
    let good = |e: &E| !matches!(e.k, K::B(Or, ..));
    (good(&p) && good(&q)).then(|| E::bin(o, p, q))
}

/// Upper and lower half of the same 64-bit value put together again.
fn halves(hi: &E, lo: &E) -> Option<E> {
    let K::B(Op::Shl, h, n) = &hi.k else { return None };
    if n.as_c() != Some(32) { return None; }
    let K::U(Un::Zx, h) = &h.k else { return None };
    if let (K::B(Op::Sar, x, c), K::U(Un::Zx, l)) = (&h.k, &lo.k) { if **x == **l && c.as_c() == Some(31) { return Some(E::sx((**x).clone(), 8)); } }
    let K::U(Un::Zx, l) = &lo.k else { return None };
    if let (K::U(Un::Tr, x), K::U(Un::Tr, y)) = (&h.k, &l.k) { if let K::B(Op::Shr, z, c) = &x.k { if z == y && c.as_c() == Some(32) && y.w == 8 { return Some((**y).clone()); } } }
    if let (K::Ld(x), K::Ld(y)) = (&h.k, &l.k) { if h.w == 4 && l.w == 4 && **x == E::add((**y).clone(), E::c(4, y.w)) { return Some(E::ld((**y).clone(), 8)); } }
    None
}

fn parts(e: &E, o: Op) -> Vec<E> { if let K::B(p, a, b) = &e.k { if *p == o { let mut v = parts(a, o); v.extend(parts(b, o)); return v; } } vec![e.clone()] }

/// The 64-bit calculation behind two halves worked out side by side.
pub fn join64(lo: &E, hi: &E) -> Option<E> {
    use Op::*;
    let plain = super::lift::two(hi.clone(), lo.clone());
    if !matches!(plain.k, K::B(Or, ..) | K::U(Un::Zx, _)) || plain.as_c().is_some() { return Some(plain); }
    if hi.as_c() == Some(0) { return Some(E::zx(lo.clone(), 8)); }
    // The lower half was worked out separately, but means the same.
    if let K::U(Un::Tr, x) = &hi.k { if let K::B(Shr, x, c) = &x.k { if x.w == 8 && c.as_c() == Some(32) && E::tr((**x).clone(), 4) == *lo { return Some((**x).clone()); } } }
    // Minus: neg lo; adc hi, 0; neg hi
    if let (K::U(Un::Neg, l), K::U(Un::Neg, h)) = (&lo.k, &hi.k) {
        if let K::B(Add, h, z) = &h.k { if matches!(&z.k, K::U(Un::Zx, q) if **q == E::bin(Ne, (**l).clone(), E::c(0, 4))) { return Some(E::un(Un::Neg, join64(l, h).unwrap_or_else(|| super::lift::two((**h).clone(), (**l).clone())))); } }
    }
    // Parts joined with ^ or |: pair up what belongs together.
    if let K::B(o @ (Xor | Or), ..) = lo.k {
        if !(o == Or && matches!(hi.k, K::B(Sar | Shr, ..))) {
            let (l, h) = (parts(lo, o), parts(hi, o));
            if l.len() > 2 && h.len() <= l.len() && l.len() < 9 {
                let mut rest = l;
                let mut out: Vec<E> = vec![];
                for x in &h {
                    let n = rest.iter().position(|l| join64(l, x).is_some())?;
                    out.push(join64(&rest.remove(n), x)?);
                }
                out.extend(rest.into_iter().map(|e| E::zx(e, 8)));
                return out.into_iter().reduce(|a, b| E::bin(o, a, b));
            }
        }
    }
    let n32 = |e: &E, n: u64| e.as_c() == Some(32 - n);
    match (&lo.k, &hi.k) {
        // Shifted by n: bits of one half move into the other.
        (K::B(Or, x, y), K::B(o @ (Sar | Shr), h, n)) => {
            let n = n.as_c().filter(|n| *n < 32)?;
            for (a, b) in [(x, y), (y, x)] {
                if let (K::B(Shr, l, m), K::B(Shl, h2, k)) = (&a.k, &b.k) { if m.as_c() == Some(n) && n32(k, n) && h2 == h { return Some(E::bin(*o, join64(l, h)?, E::c(n, 1))); } }
            }
            None
        }
        (_, K::B(Or, x, y)) if !matches!(lo.k, K::B(Or, ..)) => {
            for (a, b) in [(x, y), (y, x)] {
                let (h, n) = match &a.k { K::B(Shl, h, n) => (&**h, n.as_c()?), K::B(Mul, h, c) => (&**h, c.as_c().filter(|c| c.is_power_of_two())?.trailing_zeros() as u64), _ => continue };
                if let K::B(Shr, l, k) = &b.k { if n32(k, n) && E::bin(Shl, (**l).clone(), E::c(n, 1)) == *lo { return Some(E::bin(Shl, join64(l, h)?, E::c(n, 1))); } }
            }
            None
        }
        (K::B(o1 @ (And | Or | Xor), a, b), K::B(o2, c, d)) if o1 == o2 => {
            if let (Some(x), Some(y)) = (join64(a, c), join64(b, d)) { return Some(E::bin(*o1, x, y)); }
            if let (Some(x), Some(y)) = (join64(a, d), join64(b, c)) { return Some(E::bin(*o1, x, y)); }
            None
        }
        _ => None,
    }
}

/// Splits `x * 4` into (x, 4).
fn factor(e: &E) -> (&E, u64) {
    if let K::B(Op::Mul, x, c) = &e.k { if let Some(c) = c.as_c() { return (x, c); } }
    if let K::B(Op::Shl, x, c) = &e.k { if let Some(c) = c.as_c() { if c < 32 { return (x, 1 << c); } } }
    (e, 1)
}

fn fold_cmp(op: Op, a: E, b: E) -> E {
    use Op::*;
    let w = a.w;
    let keep = |a: E, b: E| E::new(K::B(op, Box::new(a), Box::new(b)), 1);
    if same(&a, &b) {
        return E::c(matches!(op, Eq | LeS | GeS | LeU | GeU) as u64, 1);
    }
    if let Some(c) = b.as_c() {
        if c == 0 {
            if matches!(op, Eq | Ne) { if let Some(x) = ah_test(&a, if op == Eq { Cc::E } else { Cc::Ne }) { return x; } }
            match op { LtU => return E::c(0, 1), GeU => return E::c(1, 1), LeU => return E::bin(Eq, a, b), GtU => return E::bin(Ne, a, b), _ => {} }
        }
        if c == 1 { match op { LtU => return E::bin(Eq, a, E::c(0, w)), GeU => return E::bin(Ne, a, E::c(0, w)), _ => {} } }
        if c == mask(w) { match op { GtS => return E::bin(GeS, a, E::c(0, w)), LeS => return E::bin(LtS, a, E::c(0, w)), LtU => return E::bin(Ne, a, b), _ => {} } }
        if c == 1 && op == LtS { return E::bin(LeS, a, E::c(0, w)); }
        if c == 1 && op == GeS { return E::bin(GtS, a, E::c(0, w)); }
        if matches!(op, Eq | Ne) {
            if a.w < 4 { if let Some(x) = masked(&a, 4) { return E::bin(op, x, E::c(c, 4)); } }
            if a.is_bool() && c <= 1 { return if (op == Eq) == (c == 1) { a } else { E::not(a) }; }
            match &a.k {
                K::U(Un::Zx, x) => return if c & !mask(x.w) == 0 { E::bin(op, (**x).clone(), E::c(c, x.w)) } else { E::c((op == Ne) as u64, 1) },
                K::U(Un::Sx, x) if sext(c & mask(x.w), x.w) as u64 & mask(w) == c => return E::bin(op, (**x).clone(), E::c(c, x.w)),
                K::B(Add, x, y) => {
                    if let Some(d) = y.as_c() { return E::bin(op, (**x).clone(), E::c(c.wrapping_sub(d), w)); }
                    if c == 0 { if let K::U(Un::Neg, z) = &y.k { return E::bin(op, (**x).clone(), (**z).clone()); } }
                }
                K::B(Sub | Xor, x, y) if c == 0 => return E::bin(op, (**x).clone(), (**y).clone()),
                K::B(Xor, x, y) if y.as_c().is_some() => return E::bin(op, (**x).clone(), E::c(c ^ y.as_c().unwrap(), w)),
                // With a bit always set it is never 0.
                K::B(Or, x, y) if c == 0 && y.as_c().is_some_and(|c| c != 0) && !x.has_call() => return E::c((op == Ne) as u64, 1),
                // Both halves of a 64-bit number are 0.
                K::B(Or, x, y) if c == 0 && w == 4 && [(x, y), (y, x)].iter().any(|(l, h)| matches!((&l.k, &h.k), (K::U(Un::Tr, p), K::U(Un::Tr, q)) if matches!(&q.k, K::B(Shr, r, n) if r == p && r.w == 8 && n.as_c() == Some(32)))) => {
                    let f = |e: &E| if let K::U(Un::Tr, p) = &e.k { if let K::B(Shr, ..) = p.k { None } else { Some((**p).clone()) } } else { None };
                    let v = f(x).or_else(|| f(y)).unwrap();
                    return E::bin(op, v, E::c(0, 8));
                }
                K::B(Or, x, y) if c == 0 && x.is_bool_like() && y.is_bool_like() => {
                    let e = E::bin(LOr, x.clone().truth(), y.clone().truth());
                    return if op == Ne { e } else { E::not(e) };
                }
                K::U(Un::Neg, x) if c == 0 => return E::bin(op, (**x).clone(), b),
                K::Sel(q, x, y) => if let (Some(x), Some(y)) = (x.as_c(), y.as_c()) {
                    if x != y { let r = if c == x { Some((**q).clone()) } else if c == y { Some(E::not((**q).clone())) } else { None };
                        return match r { Some(r) => if op == Eq { r } else { E::not(r) }, None => E::c((op == Ne) as u64, 1) }; }
                },
                _ => {}
            }
        }
    }
    // Both sides widened the same way: compare the originals.
    if let (K::U(u1, x), K::U(u2, y)) = (&a.k, &b.k) {
        if u1 == u2 && x.w == y.w && (*u1 == Un::Zx || *u1 == Un::Sx) {
            let o = match op { LtS if *u1 == Un::Zx => LtU, LeS if *u1 == Un::Zx => LeU, GtS if *u1 == Un::Zx => GtU, GeS if *u1 == Un::Zx => GeU, o => o };
            if x.w >= 4 || matches!(o, Eq | Ne) { return E::bin(o, (**x).clone(), (**y).clone()); }
        }
    }
    keep(a, b)
}

impl E {
    fn is_bool_like(&self) -> bool { matches!(&self.k, K::U(Un::Zx, x) if x.is_bool()) || self.is_bool() }
    /// As a condition: is it not zero?
    pub fn truth(self) -> E {
        if self.is_bool() { return self; }
        let w = self.w;
        E::bin(Op::Ne, self, E::c(0, w))
    }
}

pub fn calc(op: Op, x: u64, y: u64, w: u8) -> Option<u64> {
    use Op::*;
    let (sx, sy) = (sext(x, w), sext(y, w));
    let bits = w as u32 * 8;
    let b = |v: bool| Some(v as u64);
    let v = match op {
        Add => x.wrapping_add(y),
        Sub => x.wrapping_sub(y),
        Mul => x.wrapping_mul(y),
        MulHs => ((sx as i128 * sy as i128) >> bits) as u64,
        MulHu => ((x as u128 * y as u128) >> bits) as u64,
        DivS => if sy == 0 { return None } else { sx.wrapping_div(sy) as u64 },
        ModS => if sy == 0 { return None } else { sx.wrapping_rem(sy) as u64 },
        DivU => x.checked_div(y)?,
        ModU => x.checked_rem(y)?,
        And => x & y, Or => x | y, Xor => x ^ y,
        Shl => if y >= bits as u64 { 0 } else { x << y },
        Shr => if y >= bits as u64 { 0 } else { x >> y },
        Sar => (sx >> y.min(63)) as u64,
        Eq => return b(x == y), Ne => return b(x != y),
        LtS => return b(sx < sy), LeS => return b(sx <= sy), GtS => return b(sx > sy), GeS => return b(sx >= sy),
        LtU => return b(x < y), LeU => return b(x <= y), GtU => return b(x > y), GeU => return b(x >= y),
        LAnd => return b(x != 0 && y != 0), LOr => return b(x != 0 || y != 0),
        _ => return None,
    };
    Some(v & mask(w))
}

/// Calculates an expression with every variable set to `x`.
pub fn eval(e: &E, x: u64) -> Option<u64> {
    Some(match &e.k {
        K::C(v) => *v,
        K::V(_) => x & mask(e.w),
        K::B(op, a, b) if !e.f => calc(*op, eval(a, x)?, eval(b, x)?, a.w)?,
        K::U(op, a) => {
            let v = eval(a, x)?;
            (match op {
                Un::Neg => v.wrapping_neg(), Un::Not => !v, Un::LNot => (v == 0) as u64, Un::Zx | Un::Tr => v, Un::Sx => sext(v, a.w) as u64,
                _ => return None,
            }) & mask(e.w)
        }
        K::Sel(c, a, b) => if eval(c, x)? != 0 { eval(a, x)? } else { eval(b, x)? },
        _ => return None,
    })
}

/// Turns a flags condition into an ordinary comparison.
fn condition(c: Cc, kind: Fk, a: E, b: E, r: Option<E>) -> E {
    use Op::*;
    let w = a.w;
    // Additions with carry also bring the carry they started with.
    let (r, carry) = match r {
        Some(E { k: K::Fun(n, mut v), .. }) if n == "with" => { let c = v.pop().unwrap(); (v.pop(), Some(c)) }
        r => (r, None),
    };
    // Odd conditions are "not" the even one before them.
    let (even, odd) = match c {
        Cc::No => (Cc::O, true), Cc::Ae => (Cc::B, true), Cc::Ne => (Cc::E, true), Cc::A => (Cc::Be, true),
        Cc::Ns => (Cc::S, true), Cc::Np => (Cc::P, true), Cc::Ge => (Cc::L, true), Cc::G => (Cc::Le, true),
        c => (c, false),
    };
    if kind == Fk::Logic {
        if let Some(x) = r.as_ref().and_then(|r| ah_test(r, c)) { return x; }
        // Parity only makes sense once we know what was compared.
        if matches!(c, Cc::P | Cc::Np) { return E::new(K::Cc(c, Box::new(E::new(K::Fl(kind, Box::new(a), Box::new(b), r.map(Box::new)), 0))), 1); }
    }
    let zero = E::c(0, w);
    let res = || r.clone().unwrap_or_else(|| match kind { Fk::Add => E::add(a.clone(), b.clone()), Fk::Sub => E::bin(Sub, a.clone(), b.clone()), _ => a.clone() });
    let odd_fun = |n: &str| E::fun(n, vec![a.clone(), b.clone()], 1);
    let e = match (kind, even) {
        (Fk::Float, Cc::E) => E::bin(FEq, a, b),
        (Fk::Float, Cc::B) => E::not(E::bin(FGe, a, b)),
        (Fk::Float, Cc::Be) => E::not(E::bin(FGt, a, b)),
        (Fk::Float, Cc::P) => odd_fun("isunordered"),
        (Fk::Float, _) => E::c(0, 1),
        (Fk::Bit, Cc::B) => E::bin(Ne, E::bin(And, E::bin(Shr, a.clone(), b.clone()), E::c(1, w)), zero),
        (Fk::Adc, Cc::B) => E::bin(LOr, E::bin(LtU, res(), a.clone()), E::bin(LAnd, carry.unwrap_or(E::c(0, 1)), E::bin(Eq, res(), a))),
        (Fk::Sbb, Cc::B) => E::bin(LOr, E::bin(LtU, a.clone(), b.clone()), E::bin(LAnd, carry.unwrap_or(E::c(0, 1)), E::bin(Eq, a, b))),
        (Fk::Sbb, Cc::L) => E::bin(LOr, E::bin(LtS, a.clone(), b.clone()), E::bin(LAnd, carry.unwrap_or(E::c(0, 1)), E::bin(Eq, a, b))),
        // 64-bit comparison done in two halves; `res` is the upper half.
        (Fk::Wide, Cc::B) => E::bin(LtU, a, b),
        (Fk::Wide, Cc::L) => E::bin(LtS, a, b),
        (Fk::Wide, Cc::E) => { let r = res(); let z = E::c(0, r.w); E::bin(Eq, r, z) }
        (Fk::Wide, Cc::S) => { let r = res(); let z = E::c(0, r.w); E::bin(LtS, r, z) }
        (Fk::Bit | Fk::Other | Fk::Wide, _) => odd_fun("flag"),
        (Fk::Sub, Cc::E) => if r.is_some() { E::bin(Eq, res(), zero) } else { E::bin(Eq, a, b) },
        (Fk::Sub, Cc::L) => E::bin(LtS, a, b),
        (Fk::Sub, Cc::Le) => E::bin(LeS, a, b),
        (Fk::Sub, Cc::B) => E::bin(LtU, a, b),
        (Fk::Sub, Cc::Be) => E::bin(LeU, a, b),
        (Fk::Add, Cc::B) => E::bin(LtU, res(), a),
        (Fk::Logic, Cc::B | Cc::O) => E::c(0, 1),
        (Fk::Logic, Cc::Be) => E::bin(Eq, res(), zero),
        (Fk::Shr, Cc::B) => match b.as_c() { Some(n) if n > 0 => E::bin(Ne, E::bin(And, E::bin(Shr, a, E::c(n - 1, 1)), E::c(1, w)), zero), _ => odd_fun("carry") },
        (Fk::Shl, Cc::B) => match b.as_c() { Some(n) if n > 0 && n <= w as u64 * 8 => E::bin(Ne, E::bin(And, E::bin(Shr, a, E::c(w as u64 * 8 - n, 1)), E::c(1, w)), zero), _ => odd_fun("carry") },
        (_, Cc::E) => E::bin(Eq, res(), zero),
        (_, Cc::S) => E::bin(LtS, res(), zero),
        (_, Cc::L) => E::bin(LtS, res(), zero),
        (_, Cc::Le) => E::bin(LeS, res(), zero),
        (Fk::Add, Cc::Be) => E::bin(LOr, E::bin(LtU, res(), a.clone()), E::bin(Eq, res(), zero)),
        (_, Cc::O) => odd_fun("overflow"),
        (_, Cc::P) => odd_fun("parity"),
        _ => odd_fun("flag"),
    };
    if odd { E::not(e) } else { e }
}

/// Flags copied into ah and tested there: how older floating point code compares.
fn ah_test(r: &E, c: Cc) -> Option<E> {
    use Op::*;
    let K::B(And, f, m) = &r.k else { return None };
    let (K::Fun(n, v), Some(m)) = (&f.k, m.as_c()) else { return None };
    if n != "ah_flags" { return None; }
    let Some(E { k: K::Fl(Fk::Float, a, b, _), .. }) = v.first() else { return None };
    Some({
        // less, equal, greater, not a number
        let truth = [0x01u64, 0x40, 0, 0x45].map(|f| { let r = f & m; match c { Cc::E | Cc::Be => r == 0, Cc::Ne | Cc::A => r != 0, Cc::P => r.count_ones() % 2 == 0, Cc::Np => r.count_ones() % 2 == 1, _ => false } });
        let (a, b) = ((**a).clone(), (**b).clone());
        match truth {
            [false, true, false, false] => E::bin(FEq, a, b),
            [true, false, true, true] => E::bin(FNe, a, b),
            [true, false, false, false] => E::bin(FLt, a, b),
            [true, true, false, false] => E::bin(FLe, a, b),
            [false, false, true, false] => E::bin(FGt, a, b),
            [false, true, true, false] => E::bin(FGe, a, b),
            [false, true, true, true] => E::not(E::bin(FLt, a, b)),
            [false, false, true, true] => E::not(E::bin(FLe, a, b)),
            [true, true, false, true] => E::not(E::bin(FGt, a, b)),
            [true, false, false, true] => E::not(E::bin(FGe, a, b)),
            [false, false, false, true] => E::fun("isunordered", vec![a, b], 1),
            [true, true, true, false] => E::not(E::fun("isunordered", vec![a, b], 1)),
            [true, true, true, true] => E::c(1, 1),
            [false, false, false, false] => E::c(0, 1),
            [false, true, false, true] => E::bin(LOr, E::bin(FEq, a.clone(), b.clone()), E::fun("isunordered", vec![a, b], 1)),
            [true, false, true, false] => E::bin(LAnd, E::bin(FNe, a.clone(), b.clone()), E::not(E::fun("isunordered", vec![a, b], 1))),
        }
    })
}
