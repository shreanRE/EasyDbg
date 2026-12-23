//! Takes programs apart into C, compiles that C again, and checks that it still gives the same answers.
//! Needs Visual Studio's C++ compiler. Results are kept in tests/bin/decomp.

use easydbg::{analysis::Analysis, decomp};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

fn newest(dir: &str, under: &str) -> PathBuf {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir).unwrap_or_else(|_| panic!("{dir} is missing")).flatten().map(|e| e.path().join(under)).filter(|p| p.exists()).collect();
    v.sort();
    v.pop().unwrap()
}

fn cl(arch: &str, dir: &Path, args: &[&str]) -> (bool, String) {
    // Visual Studio itself, or the free Build Tools (they go to the other folder)
    let home = [r"C:\Program Files\Microsoft Visual Studio\2022", r"C:\Program Files (x86)\Microsoft Visual Studio\2022"];
    let has = |d: &&&str| std::fs::read_dir(d).is_ok_and(|mut e| e.any(|e| e.is_ok_and(|e| e.path().join(r"VC\Tools\MSVC").exists())));
    let vs = newest(home.iter().find(has).expect("Visual Studio 2022 with C++ was not found"), r"VC\Tools\MSVC");
    let vc = newest(vs.to_str().unwrap(), "include").parent().unwrap().to_path_buf();
    let kit = r"C:\Program Files (x86)\Windows Kits\10";
    let (inc, lib) = (newest(&format!(r"{kit}\Include"), "um").parent().unwrap().to_path_buf(), newest(&format!(r"{kit}\Lib"), "um").parent().unwrap().to_path_buf());
    let j = |v: Vec<PathBuf>| v.iter().map(|p| p.display().to_string()).collect::<Vec<_>>().join(";");
    let o = Command::new(vc.join(format!(r"bin\Hostx64\{arch}\cl.exe")))
        .current_dir(dir)
        .env("INCLUDE", j(vec![vc.join("include"), inc.join("ucrt"), inc.join("um"), inc.join("shared")]))
        .env("LIB", j(vec![vc.join("lib").join(arch), lib.join("ucrt").join(arch), lib.join("um").join(arch)]))
        .args(["/nologo", "/D_CRT_SECURE_NO_WARNINGS", "/D_CRT_NONSTDC_NO_WARNINGS"])
        .args(args)
        .output()
        .expect("the C compiler could not be started");
    (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned())
}

fn round_trip(arch: &str, opt: &str, crt: &str) -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let tag = format!("{arch}_{opt}_{crt}");
    let dir = root.join("tests/bin/decomp").join(&tag);
    std::fs::create_dir_all(&dir).unwrap();
    let src = root.join("tests/decomp");
    let file = |n: &str| src.join(n).display().to_string();
    let (ok, out) = cl(arch, &dir, &["/w", &format!("/{opt}"), &format!("/{crt}"), &file("pure.c"), "/Fe:pure.exe", "/Fm:pure.map", "/link", "/OPT:NOICF"]);
    assert!(ok, "{out}");

    let a = Arc::new(Analysis::of_file(&dir.join("pure.exe")).unwrap());
    // Give functions their real names, with a mark so both versions fit in one program.
    let map = String::from_utf8_lossy(&std::fs::read(dir.join("pure.map")).unwrap()).into_owned();
    let mut names = BTreeMap::new();
    let (mut mine, mut helpers) = (vec![], vec![]);
    for l in map.lines() {
        let c: Vec<&str> = l.split_whitespace().collect();
        if c.len() < 4 || c[3] != "f" { continue; }
        let Ok(va) = u64::from_str_radix(c[2], 16) else { continue };
        let Some(r) = a.img.va_to_rva(va) else { continue };
        let n = if arch == "x86" { c[1].strip_prefix('_').unwrap_or(c[1]) } else { c[1] };
        if n.len() > 2 && n.as_bytes()[1] == b'_' && "tslfq".contains(&n[..1]) && c.last() == Some(&"pure.obj") && n != "t_args6" {
            names.insert(r, format!("d_{n}"));
            mine.push((n.to_string(), r));
        } else if c.last() == Some(&"pure.obj") && n != "main" && !n.contains("printf") {
            // Helpers are taken apart too, but only called from the others.
            names.insert(r, format!("d_{n}"));
            helpers.push((n.to_string(), r));
        } else {
            names.insert(r, n.to_string());
        }
    }
    let names = Arc::new(names);
    let cache = Arc::new(decomp::Cache::default());
    let (mut protos, mut bodies, mut data) = (String::new(), String::new(), BTreeMap::new());
    let mut bad = vec![];
    let mut pairs = String::new();
    let mut externs = String::new();
    for (n, r, call) in mine.iter().map(|x| (&x.0, &x.1, true)).chain(helpers.iter().map(|x| (&x.0, &x.1, false))) {
        let mut ctx = decomp::Ctx::new(&a, &names, &[], &cache);
        ctx.strict = true;
        match decomp::run(&ctx, *r) {
            Ok(c) => {
                let own = |s: String| s.replace("struct s", &format!("struct {n}_s"));
                let text = own(c.text());
                if text.contains("undefined") || text.contains("__asm") || text.contains("flags") { bad.push(format!("{tag} {n}: unclear code")); }
                protos += &own(format!("{}\n", c.structs.iter().filter(|l| l.indent == 0 && l.toks.len() == 2).map(|l| format!("{};", l.toks[0].t)).collect::<String>()));
                protos += &own(c.prototype.clone());
                protos.push('\n');
                bodies += &text;
                bodies.push('\n');
                for (r, t, arr) in c.data { data.insert(r, (own(t), arr)); }
                if !call { continue; }
                externs += &format!("extern int {n}();\n");
                pairs += &format!("    {{ \"{n}\", (void *){n}, (void *)d_{n} }},\n");
                // Every instruction must lead to a line, and lines must not claim others' instructions.
                assert!(c.line_of.len() > 1 && c.line_of.values().all(|l| *l < c.lines.len()), "{n}");
                if let Some(f) = a.func_at(*r).filter(|f| f.start == *r) { let missing = a.body(f).iter().filter(|i| !matches!(i.mnemonic(), iced_x86::Mnemonic::Nop | iced_x86::Mnemonic::Int3) && !i.is_invalid()).filter(|i| !c.line_of.contains_key(&((i.ip() - a.img.base) as u32))).count();
                if missing > 0 && !text.contains("switch") { bad.push(format!("{tag} {n}: {missing} instructions have no line")); } }
            }
            Err(e) => bad.push(format!("{tag} {n}: {e}")),
        }
    }
    let mut c = String::from("#include \"prelude.h\"\n");
    for (r, (t, arr)) in &data { c += &if *arr { format!("#define data_{r:X} (({t} *)(img + 0x{r:X}))\n") } else { format!("#define data_{r:X} (*({t} *)(img + 0x{r:X}))\n") }; }
    c += &format!("{protos}\n{bodies}\n{externs}\ntypedef struct {{ const char *name; void *a, *b; }} pair;\npair pairs[] = {{\n{pairs}}};\nint npairs = sizeof pairs / sizeof *pairs;\n");
    std::fs::write(dir.join("again.c"), c).unwrap();
    std::fs::write(dir.join("image.bin"), a.img.relocated(0, a.img.mem.len(), 0x2_0000_0000 >> if arch == "x86" { 4 } else { 0 })).unwrap();
    let (ok, out) = cl(arch, &dir, &["/w", "/Od", "/MD", "/I", &src.display().to_string(), "again.c", &file("runner.c"), "/Dmain=main", "/c"]);
    if !ok { bad.extend(out.lines().filter(|l| l.contains("error")).take(12).map(|l| format!("{tag} {l}"))); return bad; }
    let (ok, out) = cl(arch, &dir, &["/w", "/O2", "/MD", "/Dmain=unused_main", "/c", &file("pure.c")]);
    assert!(ok, "{out}");
    let (ok, out) = cl(arch, &dir, &["again.obj", "runner.obj", "pure.obj", "/Fe:run.exe"]);
    if !ok { bad.extend(out.lines().filter(|l| l.contains("error")).take(12).map(|l| format!("{tag} {l}"))); return bad; }
    let mut from = 0;
    loop {
        let o = Command::new(dir.join("run.exe")).current_dir(&dir).args(["image.bin", &from.to_string()]).output().unwrap();
        let text = String::from_utf8_lossy(&o.stdout).into_owned();
        bad.extend(text.lines().filter(|l| !l.starts_with("GOOD") && !l.starts_with("RUN")).map(|l| format!("{tag} {l}")));
        if text.contains("GOOD") { break; }
        // It went down with the function it was in; carry on with the next one.
        let Some(last) = text.lines().rev().find_map(|l| l.strip_prefix("RUN ")) else { bad.push(format!("{tag} the test program did not start")); break };
        let (n, name) = last.split_once(' ').unwrap();
        bad.push(format!("{tag} STOPPED in {name}: {:?}", o.status.code()));
        from = n.parse::<usize>().unwrap() + 1;
    }
    bad
}

#[test]
fn decompiled_code_gives_the_same_answers() {
    let all: Vec<Vec<String>> = std::thread::scope(|s| {
        let mut t = vec![];
        for arch in ["x64", "x86"] { for (opt, crt) in [("Od", "MD"), ("O1", "MD"), ("O2", "MD"), ("O2", "MT")] { t.push(std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, move || round_trip(arch, opt, crt)).unwrap()); } }
        t.into_iter().map(|t| t.join().unwrap_or_else(|_| vec!["crashed".into()])).collect()
    });
    let bad: Vec<String> = all.into_iter().flatten().collect();
    assert!(bad.is_empty(), "{} problems:\n{}", bad.len(), bad.join("\n"));
}
