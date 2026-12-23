//! Compares the main finder with the linker's own map files.
//! Build the programs first: `bash tests/build_fixtures.sh`

use easydbg::analysis::Analysis;

#[test]
fn finds_main_in_every_build() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/bin");
    let maps: Vec<_> = std::fs::read_dir(dir).unwrap().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|e| e == "map")).collect();
    assert!(maps.len() >= 100, "only {} test programs found", maps.len());
    let mut wrong = vec![];
    for map in &maps {
        let text = String::from_utf8_lossy(&std::fs::read(map).unwrap()).into_owned();
        let a = Analysis::of_file(&map.with_extension("exe")).unwrap();
        // Map lines look like: 0001:00000070  _main  00401070 f crackme.obj
        let truth = text
            .lines()
            .find_map(|l| {
                let c: Vec<_> = l.split_whitespace().collect();
                let named = c.len() >= 3 && ["main", "_main", "wmain", "_wmain", "WinMain", "_WinMain@16"].contains(&c[1]);
                named.then(|| u64::from_str_radix(c[2], 16).unwrap() - a.img.base)
            })
            .expect("main is in the map");
        let found = a.main.as_ref().map(|m| m.rva as u64);
        if found != Some(truth) {
            wrong.push(format!("{}: main is at {truth:X}, found {found:X?}", map.display()));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
