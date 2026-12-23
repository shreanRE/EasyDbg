//! Decompiles as many functions as fit in 45 seconds, spread over the program: `sweep -- file.exe [threads]`
use easydbg::{analysis::Analysis, decomp};
use std::sync::{atomic::{AtomicUsize, Ordering::Relaxed}, Arc};
use std::{collections::BTreeMap, time::Instant};
fn main() {
    let t0 = Instant::now();
    let a = Arc::new(Analysis::of_file(std::path::Path::new(&std::env::args().nth(1).expect("which program?"))).unwrap());
    eprintln!("studied in {:.2} s", t0.elapsed().as_secs_f64());
    let threads = std::env::args().nth(2).and_then(|n| n.parse().ok()).unwrap_or(4);
    let (next, bad, done) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let (names, cache, began, n) = (Arc::new(BTreeMap::new()), Arc::new(decomp::Cache::default()), Instant::now(), a.funcs.len());
    // A step without common factors visits every function once, in a mixed order.
    let step = (n / 7 * 3 + 1..).find(|s| { let (mut x, mut y) = (*s, n); while y > 0 { (x, y) = (y, x % y); } x == 1 }).unwrap();
    std::thread::scope(|s| for _ in 0..threads { s.spawn(|| while began.elapsed().as_secs() < 45 {
        let i = next.fetch_add(1, Relaxed);
        if i >= n { break; }
        let f = &a.funcs[i * step % n];
        if std::env::var_os("EASYDBG_TRACE").is_some() { eprintln!("at {:X}", f.start); }
        match decomp::decompile(&a, &names, &[], &cache, f.start) {
            Ok(c) => { done.fetch_add(1, Relaxed); assert!(c.line_of.values().all(|l| *l < c.lines.len())); }
            Err(e) => if e.contains("could not") { bad.fetch_add(1, Relaxed); eprintln!("{:X}: {e}", f.start); },
        }
    }); });
    println!("{} of {n} functions fine, {} failed, {:.0} s", done.load(Relaxed), bad.load(Relaxed), began.elapsed().as_secs_f64());
}
