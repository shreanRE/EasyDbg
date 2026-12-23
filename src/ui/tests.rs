//! Drives the whole window without showing it: real clicks and keys at real positions.
//! Build the test programs first: `bash tests/build_fixtures.sh`

use super::*;
use eframe::egui::{pos2, Event, PointerButton, Pos2, RawInput, Rect};

struct Hand { ctx: egui::Context, app: App, t: f64, _turn: std::sync::MutexGuard<'static, ()> }

impl Hand {
    fn open(exe: &str) -> Hand {
        // Settings live in one place, so one test at a time, each starting fresh.
        static TURN: std::sync::Mutex<()> = std::sync::Mutex::new(());
        let turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
        let data = std::env::temp_dir().join(format!("easydbg_ui_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&data);
        std::env::set_var("EASYDBG_DATA", &data);
        let ctx = egui::Context::default();
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/bin").join(exe);
        assert!(path.exists(), "{} is missing: run tests/build_fixtures.sh", path.display());
        let app = App::create(&ctx, Some(path));
        let mut h = Hand { ctx, app, t: 0.0, _turn: turn };
        h.until("the C code", |a| a.c.code().is_some());
        h.frame(vec![]);
        h
    }
    fn frame(&mut self, events: Vec<Event>) {
        self.t += 0.05;
        let input = RawInput { screen_rect: Some(Rect::from_min_size(Pos2::ZERO, vec2(1500.0, 860.0))), time: Some(self.t), events, focused: true, ..Default::default() };
        let (ctx, app) = (self.ctx.clone(), &mut self.app);
        let _ = ctx.run(input, |ctx| app.frame(ctx));
    }
    fn until(&mut self, what: &str, ok: impl Fn(&App) -> bool) {
        let start = Instant::now();
        while !ok(&self.app) {
            assert!(start.elapsed().as_secs() < 8, "waited too long for {what}: dll {:?}, shown {:X?}, at {:X} {}, toast {:?}, {}", self.app.c.dll(), self.app.c.shown, self.app.sel, self.app.names.place(self.app.sel), self.app.toast.as_ref().map(|t| &t.1), text(&self.app));
            self.frame(vec![]);
            std::thread::sleep(Duration::from_millis(5));
        }
    }
    fn click(&mut self, p: Pos2, b: PointerButton) {
        // Far enough apart not to count as a double click.
        self.t += 1.0;
        self.frame(vec![Event::PointerMoved(p)]);
        for pressed in [true, false] { self.frame(vec![Event::PointerButton { pos: p, button: b, pressed, modifiers: Modifiers::NONE }]); }
        self.frame(vec![]);
    }
    fn key(&mut self, key: Key) {
        for pressed in [true, false] { self.frame(vec![Event::Key { key, physical_key: None, pressed, repeat: false, modifiers: Modifiers::NONE }]); }
    }
    fn line_with(&self, text: &str) -> (usize, Rect) {
        let c = self.app.c.code().unwrap();
        let c = c.as_ref().as_ref().unwrap();
        *self.app.c.drawn.iter().find(|(n, _)| c.lines[*n].text().contains(text)).unwrap_or_else(|| panic!("no line on screen with {text}"))
    }
    /// The C line that belongs to the selected instruction.
    fn current(&self) -> Option<String> {
        let c = self.app.c.code()?;
        let c = c.as_ref().as_ref().ok()?;
        let l = *c.line_of.get(&self.app.names.rva(self.app.sel)?)?;
        Some(c.lines[l].text().trim().to_string())
    }
}

#[test]
fn both_panes_follow_each_other() {
    for exe in ["crackme_x64_MD_O2.exe", "crackme_x86_MD_O2.exe"] {
        let mut h = Hand::open(exe);
        // From C to instructions: every line leads to one of its own instructions.
        let lines: Vec<(usize, Rect)> = h.app.c.drawn.clone();
        let mut tried = 0;
        for (n, r) in lines {
            let c = h.app.c.code().unwrap();
            let line = c.as_ref().as_ref().unwrap().lines[n].clone();
            if line.at.is_empty() { continue; }
            h.click(pos2(r.left() + 300.0, r.center().y), PointerButton::Primary);
            let rva = h.app.names.rva(h.app.sel).unwrap();
            assert!(line.at.contains(&rva), "{exe}: line {} went to {rva:X}", n + 1);
            assert!(h.app.rows.iter().any(|x| x.0 == h.app.sel), "{exe}: the instruction is not on screen");
            assert!(h.app.c.group.contains(&rva));
            tried += 1;
        }
        assert!(tried > 12, "{exe}: only {tried} lines");
        // From instructions to C.
        h.app.show(h.app.names.base + h.app.analysis.as_ref().unwrap().main.as_ref().unwrap().rva as u64);
        h.frame(vec![]);
        h.frame(vec![]);
        for (addr, y) in h.app.rows.clone().into_iter().take(30) {
            h.click(pos2(500.0, y), PointerButton::Primary);
            assert_eq!(h.app.sel, addr);
            let n = { let c = h.app.c.code().unwrap(); c.as_ref().as_ref().unwrap().line_of[&h.app.names.rva(addr).unwrap()] };
            assert!(h.app.c.drawn.iter().any(|d| d.0 == n), "{exe}: line {} is not on screen for {addr:X}", n + 1);
        }
    }
}

#[test]
fn stepping_moves_through_the_c_code() {
    for exe in ["crackme_x64_MD_O2.exe", "crackme_x86_MD_O2.exe"] {
        let mut h = Hand::open(exe);
        h.app.args = "wrong".into();
        h.key(Key::F9);
        h.until("main", |a| a.names.s.state == State::Paused && a.names.s.stops == a.seen_stop && a.seen_stop > 0);
        let mut seen: Vec<String> = vec![];
        for _ in 0..90 {
            // Back in the code that called main: done.
            let Some(now) = h.current() else { break };
            if seen.last() != Some(&now) { seen.push(now); }
            let n = h.app.names.s.stops;
            h.key(Key::F8);
            h.until("the next step", |a| a.names.s.stops != n && a.names.s.stops == a.seen_stop || !a.names.s.alive());
            if !h.app.names.s.alive() { break; }
        }
        // The program was given one wrong word: these lines run, in this order.
        let mut at = 0;
        for want in ["int main(", "if (argc > 1) {", "v1 = argv[1];", "if (argc > 2) {", "func_", "if (func_", "puts(\"Wrong password, sorry.\");", "return 3;"] {
            let Some(i) = seen[at..].iter().position(|s| s.starts_with(want)) else { panic!("{exe}: \"{want}\" did not come up in {seen:#?}") };
            at += i;
        }
        assert!(!seen.iter().any(|s| s.contains("Correct") || s.contains("nothing") || s.contains("Sleep")), "{exe}: {seen:#?}");
        h.app.engine.send(Cmd::Kill);
        h.until("the end", |a| !a.names.s.alive());
    }
}

#[test]
fn the_c_pane_can_open_functions_set_stops_and_hide() {
    let mut h = Hand::open("crackme_x64_MD_O2.exe");
    // The bar in the middle can be dragged.
    let x = h.app.c.drawn[0].1.left() - 1.0;
    h.frame(vec![Event::PointerMoved(pos2(x, 500.0))]);
    h.frame(vec![Event::PointerButton { pos: pos2(x, 500.0), button: PointerButton::Primary, pressed: true, modifiers: Modifiers::NONE }]);
    for k in 1..=4 { h.frame(vec![Event::PointerMoved(pos2(x - 50.0 * k as f32, 500.0))]); }
    h.frame(vec![Event::PointerButton { pos: pos2(x - 200.0, 500.0), button: PointerButton::Primary, pressed: false, modifiers: Modifiers::NONE }]);
    h.frame(vec![]);
    let moved = x - h.app.c.drawn[0].1.left();
    assert!((180.0..220.0).contains(&moved), "the bar moved {moved}");
    h.t += 1.0;
    // A click in the margin sets a stop at that line, another one removes it.
    let (_, r) = h.line_with("puts(\"Correct password!\")");
    for want in [1, 0] {
        h.click(pos2(r.left() + 14.0, r.center().y), PointerButton::Primary);
        h.until("the stop", |a| a.bp_addrs().len() == want);
    }
    // A double click on a function opens it.
    let main = h.app.c.shown;
    let (n, r) = h.line_with("if (func_1030(v1) == 0)");
    let _ = n;
    let p = pos2(r.left() + 130.0, r.center().y);
    h.t += 1.0;
    h.frame(vec![Event::PointerMoved(p)]);
    for pressed in [true, false, true, false] { h.frame(vec![Event::PointerButton { pos: p, button: PointerButton::Primary, pressed, modifiers: Modifiers::NONE }]); }
    h.until("the other function", |a| a.c.shown != main && a.c.code().is_some());
    h.frame(vec![]);
    h.line_with("== 434");
    h.key(Key::Escape);
    h.until("main again", |a| a.c.shown == main);
    // A new name shows up in the code.
    h.app.project.names.insert(0x1030, "check_password".into());
    h.until("the new name", |a| a.c.code().is_some_and(|c| c.as_ref().as_ref().unwrap().text().contains("check_password(v1)")));
    // Changing the program changes the code.
    h.app.project.names.clear();
    h.key(Key::C);
    assert!(!h.app.settings.c_code);
    h.key(Key::C);
    assert!(h.app.settings.c_code);
}

fn start(h: &mut Hand) {
    h.key(Key::F9);
    h.until("main", |a| a.names.s.state == State::Paused && a.names.s.stops == a.seen_stop && a.seen_stop > 0);
}
fn text(a: &App) -> String { match a.c.code().as_deref() { Some(Ok(c)) => c.text(), _ => String::new() } }

#[test]
fn stepping_into_the_programs_own_dll_shows_its_c_code() {
    for x in ["x64", "x86"] {
        let mut h = Hand::open(&format!("host_{x}.exe"));
        start(&mut h);
        let dll = format!("plugin_{x}.dll");
        for _ in 0..40 {
            if h.app.names.s.module_at(h.app.sel).is_some_and(|m| m.name == dll) { break; }
            let n = h.app.names.s.stops;
            h.key(Key::F7);
            h.until("the next step", |a| a.names.s.stops != n && a.names.s.stops == a.seen_stop);
        }
        h.until("the DLL's C code", |a| a.c.dll() == Some(&dll) && text(a).contains("\"banana\""));
        let c = text(&h.app);
        assert!(c.contains("check_key(char *arg1)") && c.contains("strlen(arg1)") && c.contains("== 42"), "{c}");
        h.frame(vec![]);
        // Both sides still belong together.
        for (n, r) in h.app.c.drawn.clone() {
            let line = { let c = h.app.c.code().unwrap(); c.as_ref().as_ref().unwrap().lines[n].clone() };
            if line.at.is_empty() { continue; }
            h.click(pos2(r.left() + 300.0, r.center().y), PointerButton::Primary);
            assert!(line.at.contains(&((h.app.sel - h.app.c.base()) as u32)), "{x}: line {}", n + 1);
            assert!(h.app.rows.iter().any(|x| x.0 == h.app.sel));
        }
        // A stop set in the DLL's C code really stops there.
        let (_, r) = h.line_with("== 42");
        h.click(pos2(r.left() + 14.0, r.center().y), PointerButton::Primary);
        h.until("the stop", |a| a.names.s.bps.len() == 1);
        let go = |h: &mut Hand, c: Cmd| { let n = h.app.names.s.stops; h.app.engine.send(c); h.until("the next stop", |a| a.names.s.stops != n && a.names.s.stops == a.seen_stop); h.frame(vec![]); };
        go(&mut h, Cmd::Run);
        assert_eq!(h.app.c.dll(), Some(&dll[..]));
        let l = { let c = h.app.c.code().unwrap(); let c = c.as_ref().as_ref().unwrap(); c.lines[c.line_of[&((h.app.sel - h.app.c.base()) as u32)]].text() };
        assert!(l.contains("== 42"), "{l}");
        // Back out: the program's own code returns.
        go(&mut h, Cmd::StepOut);
        h.until("the program's C code", |a| a.c.dll().is_none() && text(a).contains("Key accepted"));
        h.app.engine.send(Cmd::Kill);
        h.until("the end", |a| !a.names.s.alive());
    }
}

#[test]
fn windows_functions_open_from_the_c_code() {
    for x in ["x64", "x86"] {
        let mut h = Hand::open(&format!("crackme_{x}_MD_O2.exe"));
        let open = |h: &mut Hand| {
            let (_, r) = h.line_with("puts(\"Correct");
            let p = pos2(r.left() + 95.0, r.center().y);
            h.t += 1.0;
            h.frame(vec![Event::PointerMoved(p)]);
            for pressed in [true, false, true, false] { h.frame(vec![Event::PointerButton { pos: p, button: PointerButton::Primary, pressed, modifiers: Modifiers::NONE }]); }
            h.frame(vec![]);
        };
        // Not running yet: there is no DLL to look into, and the app says so.
        open(&mut h);
        assert!(h.app.c.dll().is_none() && h.app.toast.as_ref().is_some_and(|t| t.1.contains("puts is in a DLL")));
        start(&mut h);
        // The message would lie over the line.
        h.app.toast = None;
        h.frame(vec![]);
        open(&mut h);
        h.until("the C code of puts", |a| a.c.dll().is_some() && !text(a).is_empty());
        assert!(text(&h.app).contains("puts(char *arg1)"), "{}", text(&h.app));
        h.key(Key::Escape);
        h.until("main again", |a| a.c.dll().is_none() && text(a).contains("Correct password!"));
        // Paused deep inside Windows
        h.app.engine.send(Cmd::Kill);
        h.until("the end", |a| !a.names.s.alive());
    }
}

#[test]
fn a_pause_inside_windows_shows_c_code_too() {
    for x in ["x64", "x86"] {
        let mut h = Hand::open(&format!("crackme_{x}_MD_O2.exe"));
        h.app.args = "a sleep".into();
        h.app.settings.stop_at_main = false;
        h.app.start();
        h.until("running", |a| a.names.s.state == State::Running);
        std::thread::sleep(Duration::from_millis(300));
        h.app.engine.send(Cmd::Pause);
        h.until("the pause", |a| a.names.s.state == State::Paused && a.names.s.stops == a.seen_stop);
        h.until("the C code", |a| a.c.dll().is_some() && !text(a).is_empty());
        let (dll, c) = (h.app.c.dll().unwrap().to_lowercase(), text(&h.app));
        assert!(dll == "ntdll.dll" && c.contains("DelayExecution"), "{dll}: {c}");
        h.app.engine.send(Cmd::Kill);
        h.until("the end", |a| !a.names.s.alive());
    }
}
