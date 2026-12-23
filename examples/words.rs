//! Prints the plain-words sentence of every instruction: `words -- file.exe`
use easydbg::{analysis::*, explain::explain};
fn main() {
    let a = Analysis::of_file(std::path::Path::new(&std::env::args().nth(1).unwrap())).unwrap();
    let mut out = String::new();
    for f in &a.funcs {
        let mut prev = None;
        for i in a.body(f) {
            out += &format!("{i}\t{}\n", explain(&i, prev.as_ref(), &|_| None));
            prev = Some(i);
        }
    }
    print!("{out}");
}
