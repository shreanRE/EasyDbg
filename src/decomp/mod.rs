//! Turns a function back into C code, remembering which instructions each line came from.

pub mod expr;
pub mod graph;
pub mod known;
mod lift;
mod print;
mod shape;
mod ssa;

use crate::analysis::Analysis;
use crate::patch::Patch;
use expr::*;
use lift::{Loc, T};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

pub use graph::Cache;

/// Everything the decompiler looks at.
pub struct Ctx<'a> {
    pub a: &'a Analysis,
    /// Names the user gave.
    pub names: &'a BTreeMap<u32, String>,
    pub patches: &'a [Patch],
    pub cache: &'a Cache,
    /// Write calls through pointers so that a C compiler accepts them.
    pub strict: bool,
    /// Size of a pointer.
    p: u8,
}

/// What a piece of text is, for colouring.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tk { Key, Type, Func, Data, Var, Num, Str, Op, Label, Comment }

#[derive(Clone, Debug)]
pub struct Tok {
    pub t: String,
    pub k: Tk,
    /// Where a click leads.
    pub to: Option<u32>,
}

#[derive(Clone, Debug)]
pub struct Line {
    pub indent: usize,
    pub toks: Vec<Tok>,
    /// Instructions this line stands for (offsets from the image base).
    pub at: Vec<u32>,
}

impl Line {
    pub fn text(&self) -> String { "    ".repeat(self.indent) + &self.toks.iter().map(|t| t.t.as_str()).collect::<String>() }
}

pub struct Code {
    pub start: u32,
    pub lines: Vec<Line>,
    /// Structures the code mentions.
    pub structs: Vec<Line>,
    pub prototype: String,
    /// Fixed variables it uses: where, type, and whether it is a list.
    pub data: Vec<(u32, String, bool)>,
    /// The line for every instruction of the function.
    pub line_of: BTreeMap<u32, usize>,
}

impl Code {
    pub fn text(&self) -> String {
        let mut s = String::new();
        for l in self.structs.iter() { s += &l.text(); s.push('\n'); }
        if !self.structs.is_empty() { s.push('\n'); }
        for l in &self.lines { s += &l.text(); s.push('\n'); }
        s
    }
}

impl<'a> Ctx<'a> {
    pub fn new(a: &'a Analysis, names: &'a BTreeMap<u32, String>, patches: &'a [Patch], cache: &'a Cache) -> Self { Ctx { a, names, patches, cache, strict: false, p: if a.img.is64 { 8 } else { 4 } } }
}

/// Decompiles the function that starts at `start`. Never brings the app down: on trouble it says so.
pub fn decompile(a: &Arc<Analysis>, names: &Arc<BTreeMap<u32, String>>, patches: &[Patch], cache: &Arc<Cache>, start: u32) -> Result<Code, String> {
    let (a, names, patches, cache) = (a.clone(), names.clone(), patches.to_vec(), cache.clone());
    // Deeply nested code needs room.
    let t = std::thread::Builder::new().name("decompile".into()).stack_size(256 << 20).spawn(move || run(&Ctx::new(&a, &names, &patches, &cache), start)).map_err(|e| e.to_string())?;
    t.join().unwrap_or_else(|_| Err("This function could not be turned into C code.".into()))
}

pub fn run(ctx: &Ctx, start: u32) -> Result<Code, String> {
    let g = ctx.graph(start)?;
    if g.blocks.iter().all(|b| b.ins.is_empty()) && !matches!(g.blocks.get(1).map(|b| &b.exit), Some(graph::Exit::Tail(_))) { return Err("There is no readable code here.".into()); }
    // Data read as instructions is full of ones that ordinary programs never use.
    let (mut odd, mut all) = (0, 0);
    for i in g.blocks.iter().flat_map(|b| &b.ins) {
        use iced_x86::Mnemonic::*;
        all += 1;
        odd += matches!(i.mnemonic(), In | Out | Insb | Insd | Outsb | Outsd | Arpl | Les | Lds | Bound | Aaa | Aas | Aam | Aad | Daa | Das | Into | Hlt | Cli | Sti | Enter | Retf | Iretd | Salc | Xlatb | Cmc | Pushad | Popad) as usize;
    }
    if odd >= 3 && odd * 60 > all { return Err("This looks like data, not code.".into()); }
    let info = ctx.info(start, 0);
    let main = ctx.a.main.as_ref().filter(|m| m.rva == start).map(|m| m.kind.clone());
    let mut f = ssa::F::build(lift::Lifter::new(ctx, &g).run(true), ctx.p);
    let show = std::env::var_os("EASYDBG_DEBUG").is_some();
    if show { f.dump("built"); }
    f.split_flags();
    f.clean();
    if f.lost() {
        f = ssa::F::build(lift::Lifter::new(ctx, &g).run(false), ctx.p);
        f.split_flags();
        f.clean();
    }
    if show { f.dump("clean"); }
    if ctx.p == 8 { for (k, (_, fl)) in info.params.iter().enumerate().take(4) { if *fl { f.given.1 |= 1 << k } else { f.given.0 |= 1 << [1, 2, 8, 9][k] } } } else { f.given.0 = (info.ecx as u32) << 1 | (info.edx as u32) << 2; }
    f.wide_args();
    f.clean();
    f.trim_calls();
    f.sweep();
    f.clean();
    f.results(ctx, start, &info, main.is_some());
    f.clean();
    f.narrow();
    f.clean();
    f.kinds();
    f.clean();
    f.division();
    f.clean();
    // Some parts turn out to be smaller than they looked at first.
    f.narrow();
    f.clean();
    f.kinds();
    f.clean();
    f.undo_countdown();
    f.split_returns();
    f.join();
    f.clean();
    let depth = shape::loop_depth(&f);
    f.inline(&depth);
    f.clean();
    f.inline(&depth);
    if show { f.dump("folded"); }
    f.leave();
    shape::tidy(&mut f);
    let body = shape::build(&f);

    // What the function is given: registers and stack slots that had a value from the start.
    let mut es = vec![];
    shape::exprs(&body, &mut es);
    let mut seen: HashSet<VarId> = HashSet::new();
    for e in es { e.walk(&mut |x| if let K::V(v) = x.k { seen.insert(v); }); }
    let mut set = vec![];
    shape::sets(&body, &mut set);
    seen.extend(set);
    let mut at: HashMap<i64, VarId> = HashMap::new();
    let mut other = vec![];
    for &v in &seen {
        let x = &f.vars[v as usize];
        if !x.entry { continue; }
        let k = match (ctx.p, x.loc) {
            (8, Loc::Gpr(r)) => [1u8, 2, 8, 9].iter().position(|&n| n == r).map(|n| n as i64),
            (8, Loc::Xmm(r)) if r < 4 => Some(r as i64),
            (8, Loc::Slot(o)) if (0x28..0x28 + 8 * 60).contains(&o) => Some((o - 8) / 8),
            (4, Loc::Gpr(1)) if main.is_none() && info.ecx => Some(-2),
            (4, Loc::Gpr(2)) if main.is_none() && info.edx => Some(-1),
            (4, Loc::Slot(o)) if (4..4 + 4 * 60).contains(&o) => Some((o - 4) / 4),
            _ => None,
        };
        match k { Some(k) => { at.entry(k).or_insert(v); } None => other.push(v) }
    }
    let mut params = vec![];
    if ctx.p == 8 {
        let n = if info.variadic { info.params.len() as i64 } else { at.keys().max().map(|m| m + 1).unwrap_or(0).max(info.params.len() as i64) };
        for k in 0..n {
            let (w, fl) = info.params.get(k as usize).copied().unwrap_or((8, false));
            params.push(match at.get(&k) { Some(&v) => (Some(v), f.vars[v as usize].w, f.vars[v as usize].f), None => (None, w, fl) });
        }
    } else {
        for k in [-2, -1] { if let Some(&v) = at.get(&k) { params.push((Some(v), 4, false)); } }
        let n = at.iter().map(|(k, v)| k + f.vars[*v as usize].w.div_ceil(4) as i64).max().unwrap_or(0).max(info.purge as i64 / 4).max(info.params.iter().map(|p| p.0.div_ceil(4) as i64).sum::<i64>());
        let mut k = 0;
        while k < n { match at.get(&k) { Some(&v) => { let w = f.vars[v as usize].w; params.push((Some(v), w, f.vars[v as usize].f)); k += w.div_ceil(4) as i64; } None => { params.push((None, 4, false)); k += 1; } } }
    }
    let ret = f.b.iter().find_map(|b| if let T::Ret(a, x) = &b.term { a.as_ref().or(x.as_ref()).map(|e| (e.w, e.f)) } else { None });
    let func = ctx.a.func_at(start);
    let name = ctx.names.get(&start).cloned().or_else(|| ctx.a.names.get(&start).cloned()).or_else(|| func.map(|f| f.name.clone())).unwrap_or(format!("func_{start:X}"));
    let head = print::Head { name, start, main, ret, params, variadic: info.variadic };
    let print::Printed { lines, structs, prototype, data } = print::Printer::new(ctx, &f).run(&body, &head);

    // Which line belongs to each instruction. A line's own instruction counts most; what was
    // folded into it (from nearby, or from far away) only when nothing better is at hand.
    let (mut own, mut any): (HashMap<u32, usize>, HashMap<u32, usize>) = Default::default();
    for (n, l) in lines.iter().enumerate() { if let Some(a) = l.at.first() { own.entry(*a).or_insert(n); } }
    for (n, l) in lines.iter().enumerate() { for a in &l.at { any.entry(*a).or_insert(n); } }
    let last = lines.len() - 1;
    let mut line_of: BTreeMap<u32, usize> = BTreeMap::new();
    for b in &g.blocks {
        let at: Vec<u32> = b.ins.iter().map(|i| ctx.rva(i)).collect();
        let first = b.start == start;
        let mut opening = first;
        for (i, a) in at.iter().enumerate() {
            use iced_x86::{Mnemonic::*, OpKind, Register};
            // Putting registers away and making room belongs to the function's first line.
            let x = &b.ins[i];
            let stack = matches!(x.memory_base(), Register::RSP | Register::ESP) || x.op_count() > 0 && x.op0_kind() == OpKind::Register && matches!(x.op0_register(), Register::RSP | Register::ESP | Register::RBP | Register::EBP);
            opening &= *a == start || !own.contains_key(a) && (matches!(x.mnemonic(), Push | Sub) || matches!(x.mnemonic(), Mov | Lea | Movaps) && stack);
            let next = |m: &HashMap<u32, usize>| at[i..].iter().find_map(|x| m.get(x)).copied();
            let prev = |m: &HashMap<u32, usize>| at[..i].iter().rev().find_map(|x| m.get(x)).copied();
            // The way out of a function that returns nothing is its closing bracket.
            let leaving = matches!(b.exit, graph::Exit::Ret) && at[i..].iter().all(|x| !any.contains_key(x));
            let l = if *a == start || opening { Some(0) } else if leaving { Some(last) } else { next(&own).or_else(|| any.get(a).copied()).or_else(|| prev(&own)).or_else(|| next(&any)).or_else(|| prev(&any)) };
            if let Some(l) = l { line_of.insert(*a, l); }
        }
    }
    let all: Vec<u32> = g.blocks.iter().flat_map(|b| b.ins.iter().map(|i| ctx.rva(i))).collect();
    for a in all { if !line_of.contains_key(&a) { let l = line_of.range(..a).next_back().map(|x| *x.1).unwrap_or(0); line_of.insert(a, l); } }
    for b in &g.blocks { if let Some(x) = &b.idiom { let l = x.at.iter().find_map(|a| any.get(a)).copied().unwrap_or(0); for a in &x.at { line_of.insert(*a, l); } } }
    // Leftovers the program never reaches still belong to the line before them.
    if let Some(f) = func.filter(|f| f.start == start) {
        for i in ctx.a.body(f) {
            let r = ctx.rva(&i);
            if !line_of.contains_key(&r) { let l = line_of.range(..r).next_back().map(|x| *x.1).unwrap_or(0); line_of.insert(r, l); }
        }
    }
    Ok(Code { start, lines, structs, prototype, data, line_of })
}
