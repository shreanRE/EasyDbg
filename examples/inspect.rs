//! Prints what the analysis finds. `cargo run --example inspect -- file.exe [more.exe]`
use easydbg::analysis::Analysis;
fn main() {
    for p in std::env::args().skip(1) {
        let t = std::time::Instant::now();
        match Analysis::of_file(std::path::Path::new(&p)) {
            Ok(a) => {
                let m = a.main.as_ref().map(|m| format!("{:X} {} {:?}", m.rva, m.kind, m.confidence));
                println!("{p}\n   main={m:?} lang={} packed={:?} pdb={} funcs={} strings={} xrefs={} lines={} [{:?}]",
                    a.report.language, a.report.packed, a.has_pdb, a.funcs.len(), a.strings.len(), a.xrefs.len(), a.lines.len(), t.elapsed());
            }
            Err(e) => println!("{p}\n   ERR {e}"),
        }
    }
}
