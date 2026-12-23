//! Saved copies must really run and behave differently.
use easydbg::analysis::{decode_at, Analysis};
use easydbg::patch::*;
use std::path::PathBuf;
use std::process::Command;

fn bin(n: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/bin").join(n)
}
fn exit(p: &PathBuf, arg: &str) -> i32 {
    Command::new(p).arg(arg).output().unwrap().status.code().unwrap()
}

fn all_ways(arch: &str) {
    for opt in ["O2", "Od"] {
        let src = bin(&format!("crackme_{arch}_MD_{opt}.exe"));
        let a = Analysis::of_file(&src).unwrap();
        assert_eq!((exit(&src, "open"), exit(&src, "bad")), (7, 3));
        let text = a.strings.iter().find(|s| s.text.starts_with("Correct password!")).unwrap();
        let j = a.deciding_jump(a.refs(text.rva)[0].from).unwrap();
        let i = decode_at(&a.img, j).unwrap();
        let old = a.img.slice(j, i.len()).to_vec();
        let try_it = |name: &str, rva: u32, old: Vec<u8>, new: Vec<u8>, want: (i32, i32)| {
            let out = bin(&format!("edited_{arch}_{opt}_{name}.exe"));
            save_copy(&a.img, &[Patch { rva, old, new, what: name.into(), enabled: true }], &out).unwrap();
            assert_eq!((exit(&out, "open"), exit(&out, "bad")), want, "{name}");
        };
        try_it("never", j, old.clone(), never_jump(&i).unwrap(), (7, 7));
        try_it("always", j, old.clone(), always_jump(&i, &old).unwrap(), (3, 3));
        try_it("invert", j, old.clone(), invert_jump(&i, &old).unwrap(), (3, 7));
        // main itself contains fixed addresses on 32-bit, which tests the relocation fix.
        let m = a.func_at(a.main.as_ref().unwrap().rva).unwrap();
        let ret = return_value(&a, m, 42).unwrap();
        try_it("return", m.start, vec![], [ret, vec![0x90; 24]].concat(), (42, 42));
        assert!(save_copy(&a.img, &[], &src).is_err(), "must refuse to overwrite the original");
    }
}

#[test]
fn x64() { all_ways("x64") }
#[test]
fn x86() { all_ways("x86") }
