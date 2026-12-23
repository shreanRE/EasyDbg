//! Prints functions as the analysis sees them: `disasm -- file.exe 1000 1a40` (0 = entry point)
use easydbg::analysis::*;
fn main() {
    let a = Analysis::of_file(std::path::Path::new(&std::env::args().nth(1).unwrap())).unwrap();
    for s in std::env::args().skip(2) {
        let r = match u32::from_str_radix(&s, 16).unwrap() { 0 => a.img.entry, r => r };
        let Some(f) = a.func_at(r) else { println!("{r:X}: no function"); continue };
        println!("== {} {:X}..{:X}, {} callers", f.name, f.start, f.end, f.callers);
        for i in a.body(f) {
            println!("  {:X}  {i}  {}", i.ip() - a.img.base, data_ref(&a.img, &i).and_then(|r| a.import_name(r)).unwrap_or(""));
        }
    }
}
