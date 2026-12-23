//! Prints functions as C code: `decompile -- file.exe main 1a40` (names or addresses; `all` for every function, `some` for 1500 spread over the program)
use easydbg::{analysis::Analysis, decomp};
use std::{collections::BTreeMap, sync::Arc, time::Instant};
fn main() {
    let path = std::env::args().nth(1).expect("which program?");
    let a = Arc::new(Analysis::of_file(std::path::Path::new(&path)).unwrap());
    let (names, cache) = (Arc::new(BTreeMap::new()), Arc::new(decomp::Cache::default()));
    for s in std::env::args().skip(2) {
        if s == "all" || s == "some" {
            let step = if s == "all" { 1 } else { (a.funcs.len() / 1500).max(1) };
            let began = Instant::now();
            let (mut ok, mut lines, mut gotos, mut slow) = (0, 0, 0, (0.0, 0));
            for f in a.funcs.iter().step_by(step) {
                if began.elapsed().as_secs() > 40 { println!("stopped after 40 s"); break; }
                if std::env::var_os("EASYDBG_TRACE").is_some() { eprintln!("at {:X}", f.start); }
                let t = Instant::now();
                match decomp::decompile(&a, &names, &[], &cache, f.start) {
                    Ok(c) => { ok += 1; lines += c.lines.len(); gotos += c.text().matches("goto ").count(); }
                    Err(e) => println!("{:X} {}: {e}", f.start, f.name),
                }
                let t = t.elapsed().as_secs_f64();
                if t > 0.4 { eprintln!("slow: {:X} {t:.2}s", f.start); }
                if t > slow.0 { slow = (t, f.start); }
            }
            println!("{ok} of {} functions, {lines} lines, {gotos} gotos, slowest {:.2}s at {:X}", a.funcs.len(), slow.0, slow.1);
            continue;
        }
        let r = if s == "main" { a.main.as_ref().map(|m| m.rva) } else { a.funcs.iter().find(|f| f.name == s).map(|f| f.start).or_else(|| u32::from_str_radix(&s, 16).ok()) };
        let Some(r) = r else { println!("no {s}"); continue };
        match decomp::decompile(&a, &names, &[], &cache, r) {
            Ok(c) => println!("{}", c.text()),
            Err(e) => println!("{s}: {e}"),
        }
    }
}
