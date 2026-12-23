//! Compares function starts with the real ones from a .pdb. `cargo run --example funcs -- file.exe`
//! The names are hidden from the analysis by copying the program somewhere without its .pdb.
use easydbg::{analysis::Analysis, pe::Image, symbols};
use std::{collections::BTreeSet, path::Path, sync::Arc};
fn main() {
    for p in std::env::args().skip(1) {
        let mut img = Image::load(Path::new(&p)).unwrap();
        let syms = symbols::load_pdb(Path::new(&p), img.base, img.mem.len() as u32).expect("needs a .pdb").funcs;
        let truth: BTreeSet<u32> = syms.iter().filter(|f| f.1 > 0).map(|f| f.0).collect();
        let all: BTreeSet<u32> = syms.iter().map(|f| f.0).collect();
        img.path = Path::new("nowhere.exe").into();
        let a = Analysis::run(Arc::new(img));
        let found: BTreeSet<u32> = a.funcs.iter().map(|f| f.start).collect();
        let cut: Vec<String> = found.iter().filter(|r| !all.contains(r) && syms.iter().any(|f| f.1 > 0 && **r > f.0 && **r < f.0 + f.1)).map(|r| format!("{r:X}")).collect();
        println!("{p}: real {} found {} missed {} wrongly cut {} {:?}", truth.len(), found.len(), truth.difference(&found).count(), cut.len(), &cut[..cut.len().min(8)]);
    }
}
