//! The window: toolbar, status sentence, panels, and what happens on each click.

mod ccode;
mod code;
mod dialogs;
mod names;
mod panels;
mod theme;

use crate::analysis::Analysis;
use crate::apis;
use crate::engine::*;
use crate::patch::{self, Patch};
use crate::project::{Project, Settings};
use crate::util::{one_line, parse_hex};
use eframe::egui::{self, vec2, Align, Align2, Color32, Key, Layout, Margin, Modifiers, RichText, Stroke};
use names::Names;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{channel, Receiver};
use std::sync::Arc;
use std::time::{Duration, Instant};
use theme::{sans, Colors};

/// Things the user can ask for. Collected while drawing, carried out afterwards.
pub enum Act {
    Cmd(Cmd),
    Open(PathBuf),
    PickFile,
    ShowAttach,
    ShowStart,
    Start,
    Restart,
    Goto(u64),
    /// Code goes to the code view, data to the memory view.
    Follow(u64),
    Back,
    Forward,
    GotoText(String),
    ToggleBp(u64),
    StopAtUses(u32),
    Patch { rva: u32, new: Vec<u8>, what: String },
    Undo(u32),
    SaveCopy,
    Rename(u32),
    EditNote(u32),
    Refs(u64),
    Memory(u64),
    FuncInfo(u32),
    FindMain,
    Checkup,
    FindCheck(u32),
    CatchMessages,
    LogEverything(bool),
    SlowMotion,
    EditReg(usize),
    Copy(String),
    Tab(Tab),
    Help,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Tab {
    Tools,
    Functions,
    Text,
    Stops,
    Activity,
}

pub enum Dialog {
    Start { args: String },
    Attach { list: Vec<ProcInfo>, filter: String, windows: bool },
    Checkup,
    Function(u32),
    Refs { title: String, list: Vec<u64> },
    Rename { rva: u32, text: String },
    Note { rva: u32, text: String },
    Reg { index: usize, text: String },
    Help,
}

pub struct App {
    engine: Handle,
    k: Colors,
    settings: Settings,
    saved_settings: Settings,
    names: Names,
    analysis: Option<Arc<Analysis>>,
    project: Project,
    saved_project: Project,
    /// Breakpoints sent to the engine that it hasn't confirmed yet.
    sent_bps: Option<Vec<Breakpoint>>,
    loading: Option<(PathBuf, Receiver<Result<Analysis, String>>)>,
    /// Start as soon as loading is done.
    start_after_load: bool,
    args: String,

    top: u64,
    sel: u64,
    visible: (u64, u64),
    scroll_rest: f32,
    back: Vec<u64>,
    forward: Vec<u64>,

    tab: Tab,
    dialog: Option<Dialog>,
    focus_dialog: bool,
    goto: String,
    focus_goto: bool,
    find_func: String,
    only_main: bool,
    find_text: String,
    picked_text: Option<u32>,
    /// What the lists show, with a key describing the search they belong to.
    func_list: (String, Arc<Vec<usize>>),
    text_list: (String, Arc<Vec<usize>>),
    log_filter: String,
    memory: Option<u64>,
    memory_box: String,
    memory_sel: u64,
    memory_edit: String,

    seen_stop: u64,
    seen_session: u64,
    seen_error: u64,
    toast: Option<(Instant, String, bool)>,
    slow: Option<Instant>,
    unnoticed: bool,
    c: ccode::CPane,
    libs: ccode::Libs,
    #[cfg(test)]
    rows: Vec<(u64, f32)>,
}

impl App {
    pub fn new(cc: &eframe::CreationContext, open: Option<PathBuf>) -> Self {
        Self::create(&cc.egui_ctx, open)
    }

    fn create(ctx: &egui::Context, open: Option<PathBuf>) -> Self {
        let settings = Settings::load();
        theme::install_fonts(ctx);
        let k = theme::apply(ctx, settings.dark);
        ctx.set_zoom_factor(settings.zoom.clamp(0.6, 2.5));
        let engine = spawn();
        let wake = ctx.clone();
        engine.set_wake(move || wake.request_repaint());
        let names = Names { a: None, s: engine.snap(), user: Arc::new(BTreeMap::new()), base: 0, libs: Default::default() };
        let mut app = App {
            engine, k, saved_settings: settings.clone(), settings, names,
            analysis: None, project: Project::default(), saved_project: Project::default(), sent_bps: None, loading: None, start_after_load: false, args: String::new(),
            top: 0, sel: 0, visible: (0, 0), scroll_rest: 0.0, back: vec![], forward: vec![],
            tab: Tab::Tools, dialog: None, focus_dialog: false, goto: String::new(), focus_goto: false, find_func: String::new(), only_main: true,
            find_text: String::new(), picked_text: None, func_list: Default::default(), text_list: Default::default(), log_filter: String::new(), memory: None, memory_box: String::new(), memory_sel: 0, memory_edit: String::new(),
            seen_stop: 0, seen_session: 0, seen_error: 0, toast: None, slow: None, unnoticed: false, c: Default::default(), libs: Default::default(),
            #[cfg(test)]
            rows: vec![],
        };
        app.send_options();
        if let Some(p) = open {
            app.open(p, ctx);
        }
        app
    }

    fn send_options(&self) {
        self.engine.send(Cmd::Options(Options {
            enter_windows_code: self.settings.enter_windows_code,
            stop_on_handled_errors: self.settings.stop_on_handled_errors,
            stay_unnoticed: self.unnoticed,
        }));
    }

    fn say(&mut self, t: impl Into<String>, bad: bool) {
        self.toast = Some((Instant::now(), t.into(), bad));
    }

    // ── Opening programs ──

    fn open(&mut self, path: PathBuf, ctx: &egui::Context) {
        if self.names.s.alive() {
            self.engine.send(Cmd::Kill);
        }
        self.begin_load(path, ctx);
    }

    fn begin_load(&mut self, path: PathBuf, ctx: &egui::Context) {
        let (tx, rx) = channel();
        let (p, c) = (path.clone(), ctx.clone());
        std::thread::spawn(move || {
            let _ = tx.send(Analysis::of_file(&p));
            c.request_repaint();
        });
        self.dialog = None;
        self.loading = Some((path, rx));
    }

    fn finish_load(&mut self, path: PathBuf, r: Result<Analysis, String>) {
        let a = match r {
            Ok(a) => Arc::new(a),
            Err(e) => {
                self.start_after_load = false;
                return self.say(e, true);
            }
        };
        self.save_project();
        self.args = self.settings.recent.iter().find(|r| r.path == path).map(|r| r.args.clone()).unwrap_or_default();
        self.settings.remember(&path, &self.args.clone());
        self.project = Project::load(&a.img);
        if self.names.s.alive() && self.names.s.attached {
            // Saved changes are not in a program that was already running.
            self.project.patches.iter_mut().for_each(|p| p.enabled = false);
        }
        self.saved_project = self.project.clone();
        self.sent_bps = Some(self.project.breakpoints.clone());
        self.engine.send(Cmd::SetBreakpoints(self.project.breakpoints.clone()));
        self.analysis = Some(a.clone());
        self.back.clear();
        self.forward.clear();
        self.picked_text = None;
        self.memory = None;
        self.c = Default::default();
        self.only_main = a.main.as_ref().is_some_and(|m| m.confidence > crate::mainfinder::Confidence::Low);
        self.refresh_names();
        if self.names.s.state != State::Paused {
            let r = a.main.as_ref().map(|m| m.rva).unwrap_or(a.img.entry);
            self.show(self.names.base + r as u64);
        }
        if !a.report.warnings.is_empty() {
            self.dialog = Some(Dialog::Checkup);
        }
        if std::mem::take(&mut self.start_after_load) {
            self.start();
        }
    }

    fn refresh_names(&mut self) {
        let s = self.engine.snap();
        let base = match (&self.analysis, s.main_module()) {
            (Some(_), Some(m)) if s.alive() => m.base,
            (Some(a), _) => a.img.base,
            _ => 0,
        };
        let old = self.names.base;
        if old != base && old != 0 && base != 0 {
            // The program moved (it does on every run); keep looking at the same spot.
            let size = self.analysis.as_ref().map(|a| a.img.mem.len() as u64).unwrap_or(0);
            let fix = |v: &mut u64| if v.wrapping_sub(old) < size { *v = *v - old + base };
            fix(&mut self.top);
            fix(&mut self.sel);
            fix(&mut self.memory_sel);
            self.memory.iter_mut().for_each(fix);
            self.back.iter_mut().for_each(fix);
            self.forward.iter_mut().for_each(fix);
            self.visible = (0, 0);
        }
        let user = if *self.names.user == self.project.names { self.names.user.clone() } else { Arc::new(self.project.names.clone()) };
        let libs = self.libs.loaded(&s);
        self.names = Names { a: self.analysis.clone(), s, user, base, libs };
    }

    fn save_project(&mut self) {
        if let Some(a) = &self.analysis {
            if self.project != self.saved_project {
                self.project.save(&a.img);
                self.saved_project = self.project.clone();
            }
        }
    }

    fn bp_addrs(&self) -> Vec<(u64, bool)> {
        let s = &self.names.s;
        let main = self.main_name();
        s.bps
            .iter()
            .filter_map(|b| {
                let at = if s.alive() { s.bp_addr(b) } else if b.module == main { Some(self.names.base + b.rva) } else { None };
                at.map(|a| (a, b.enabled))
            })
            .collect()
    }
    fn main_name(&self) -> String {
        self.analysis.as_ref().map(|a| a.img.file_name().to_lowercase()).unwrap_or_default()
    }

    // ── Moving around ──

    /// Shows an address without adding to the history.
    fn show(&mut self, addr: u64) {
        self.sel = addr;
        self.reveal(addr);
    }
    fn go(&mut self, addr: u64) {
        if self.sel != addr {
            self.back.push(self.sel);
            self.forward.clear();
        }
        self.show(addr);
    }

    fn goto_text(&mut self, t: &str) {
        let q = t.trim();
        if q.is_empty() {
            return;
        }
        let low = q.to_lowercase();
        let mut hit = None;
        if let Some(a) = &self.analysis {
            let named = |exact: bool| {
                let ok = |n: &str| if exact { n.eq_ignore_ascii_case(q) } else { n.to_lowercase().contains(&low) };
                self.project.names.iter().find(|(_, n)| ok(n)).map(|(r, _)| *r).or_else(|| a.funcs.iter().find(|f| ok(&f.name)).map(|f| f.start))
            };
            hit = named(true).map(|r| self.names.base + r as u64);
            if hit.is_none() {
                hit = parse_hex(q).filter(|v| self.names.rva(*v).is_some() || self.names.s.proc.as_ref().is_some_and(|p| !p.read(*v, 1).is_empty()));
            }
            // Small numbers are taken as an offset into the program.
            if hit.is_none() {
                hit = parse_hex(q).filter(|&v| v >= 0x1000 && v < a.img.mem.len() as u64).map(|v| self.names.base + v);
            }
        }
        if hit.is_none() {
            hit = self.names.s.modules.iter().filter(|m| m.native).find_map(|m| m.exports.iter().find(|e| e.forward.is_none() && e.name.eq_ignore_ascii_case(q)).map(|e| m.base + e.rva as u64));
        }
        if hit.is_none() {
            hit = self.analysis.as_ref().and_then(|a| a.funcs.iter().find(|f| f.name.to_lowercase().contains(&low))).map(|f| self.names.base + f.start as u64);
        }
        match hit {
            Some(a) => {
                self.goto.clear();
                self.follow(a);
            }
            None => self.say(format!("Nothing called \"{q}\" was found. Type a function name or an address such as 401000."), true),
        }
    }

    fn follow(&mut self, addr: u64) {
        // The place where the address of a DLL's function is kept: go to the function itself.
        if let Some(n) = self.names.import(addr) {
            let s = self.names.s.clone();
            let Some(to) = s.proc.as_ref().and_then(|p| p.read_ptr(addr)).filter(|t| s.module_at(*t).is_some()) else {
                return self.say(format!("{n} is in a DLL. Start the program first, then you can look inside."), false);
            };
            return self.go(to);
        }
        let code = match (self.names.rva(addr), &self.analysis) {
            (Some(r), Some(a)) => a.img.is_code(r),
            _ => self.names.s.module_at(addr).is_some(),
        };
        if code { self.go(addr) } else { self.show_memory(addr) }
    }
    fn show_memory(&mut self, addr: u64) {
        self.memory = Some(addr & !15);
        self.memory_sel = addr;
        self.memory_box = format!("{addr:X}");
        self.memory_edit.clear();
    }

    // ── Actions ──

    fn start(&mut self) {
        let Some(a) = self.analysis.clone() else { return };
        if a.img.is_dll {
            return self.say("A DLL cannot be started by itself. Open the program that uses it.", true);
        }
        let main = a.main.as_ref().map(|m| m.rva);
        let entry = main.is_none();
        self.engine.send(Cmd::Launch(Launch {
            path: a.img.path.clone(),
            args: self.args.clone(),
            dir: None,
            stop_main: main.filter(|_| self.settings.stop_at_main),
            entry: a.img.entry,
            stop_entry: entry && self.settings.stop_at_main,
            patches: self.project.patches.iter().filter(|p| p.enabled).map(|p| (p.rva, p.new.clone())).collect(),
            no_window: false,
        }));
    }

    fn act(&mut self, act: Act, ctx: &egui::Context) {
        let base = self.names.base;
        match act {
            Act::Cmd(c) => {
                if matches!(c, Cmd::Kill | Cmd::Detach | Cmd::Pause | Cmd::Run) {
                    self.slow = None;
                }
                self.engine.send(c);
            }
            Act::Open(p) => self.open(p, ctx),
            Act::PickFile => {
                if let Some(p) = rfd::FileDialog::new().set_title("Open a program").add_filter("Programs", &["exe", "dll", "scr"]).add_filter("All files", &["*"]).pick_file() {
                    self.open(p, ctx);
                }
            }
            Act::ShowAttach => self.set_dialog(Dialog::Attach { list: list_processes(), filter: String::new(), windows: false }),
            Act::ShowStart => self.set_dialog(Dialog::Start { args: self.args.clone() }),
            Act::Start | Act::Restart => {
                self.slow = None;
                self.start();
            }
            Act::Goto(a) => self.go(a),
            Act::Follow(a) => self.follow(a),
            Act::Back => {
                if let Some(a) = self.back.pop() {
                    self.forward.push(self.sel);
                    self.show(a);
                }
            }
            Act::Forward => {
                if let Some(a) = self.forward.pop() {
                    self.back.push(self.sel);
                    self.show(a);
                }
            }
            Act::GotoText(t) => self.goto_text(&t),
            Act::ToggleBp(addr) => match self.names.rva(addr) {
                Some(r) => self.engine.send(Cmd::ToggleBreakpointIn { module: self.main_name(), rva: r as u64 }),
                None => self.engine.send(Cmd::ToggleBreakpoint(addr)),
            },
            Act::StopAtUses(rva) => {
                let Some(a) = self.analysis.clone() else { return };
                let have = self.bp_addrs();
                let mut n = 0;
                for x in a.refs(rva).iter().filter(|x| a.img.is_code(x.from)) {
                    if !have.iter().any(|h| h.0 == base + x.from as u64) {
                        self.engine.send(Cmd::ToggleBreakpointIn { module: self.main_name(), rva: x.from as u64 });
                        n += 1;
                    }
                }
                self.say(if n == 0 { "Already set to stop there.".into() } else { format!("The program will stop when it reaches this text ({n} place{}).", if n == 1 { "" } else { "s" }) }, false);
            }
            Act::Patch { rva, new, what } => {
                let Some(a) = self.analysis.clone() else { return };
                let end = rva + new.len() as u32;
                let overlapping: Vec<u32> = self.project.patches.iter().filter(|p| rva < p.rva + p.new.len() as u32 && p.rva < end).map(|p| p.rva).collect();
                overlapping.into_iter().for_each(|r| self.undo(r));
                let old = a.img.slice(rva, new.len()).to_vec();
                if self.names.s.alive() {
                    self.engine.send(Cmd::Write(base + rva as u64, new.clone()));
                }
                self.say(format!("Changed: {what}. The file itself is untouched; see My changes in Tools to undo or save a copy."), false);
                self.project.patches.push(Patch { rva, old, new, what, enabled: true });
            }
            Act::Undo(rva) => self.undo(rva),
            Act::SaveCopy => self.save_copy(),
            Act::Rename(rva) => {
                let text = self.names.func(rva).unwrap_or_default();
                self.set_dialog(Dialog::Rename { rva, text });
            }
            Act::EditNote(rva) => {
                let text = self.project.notes.get(&rva).cloned().unwrap_or_default();
                self.set_dialog(Dialog::Note { rva, text });
            }
            Act::Refs(addr) => {
                let Some(a) = self.analysis.clone() else { return };
                let Some(r) = self.names.rva(addr) else { return self.say("Uses can only be listed for the program's own code.", true) };
                // On an ordinary line people mean the function around it.
                let mut at = r;
                if a.refs(r).is_empty() {
                    if let Some(f) = a.func_at(r) {
                        at = f.start;
                    }
                }
                let list: Vec<u64> = a.refs(at).iter().map(|x| base + x.from as u64).collect();
                let what = self.names.any(base + at as u64, |t| format!("\"{}\"", one_line(t, 40))).unwrap_or_else(|| format!("{:X}", base + at as u64));
                self.set_dialog(Dialog::Refs { title: what, list });
            }
            Act::Memory(a) => self.show_memory(a),
            Act::FuncInfo(r) => self.set_dialog(Dialog::Function(r)),
            Act::FindMain => {
                let Some(a) = self.analysis.clone() else { return };
                match &a.main {
                    Some(m) => {
                        self.go(base + m.rva as u64);
                        self.top = self.sel;
                        use crate::mainfinder::Confidence::*;
                        let sure = match m.confidence { High => "Found it.", Medium => "Probably this one.", Low => "Best guess." };
                        self.say(format!("{sure} {}", m.how), false);
                    }
                    None if a.img.is_dotnet() => self.say("This is a .NET program, so it has no machine-code main. Use dnSpyEx or ILSpy for it.", true),
                    None => self.say("DLLs have no main function.", true),
                }
            }
            Act::Checkup => self.set_dialog(Dialog::Checkup),
            Act::FindCheck(rva) => {
                let Some(a) = self.analysis.clone() else { return };
                let use_at = a.refs(rva).iter().map(|x| x.from).find(|&f| a.img.is_code(f));
                match use_at.and_then(|u| a.deciding_jump(u)) {
                    Some(j) => {
                        self.go(base + j as u64);
                        self.say("This jump most likely decides whether the text is shown. Right-click it to change what it does.", false);
                    }
                    None => self.say("No deciding jump was found. The decision may be made in the function that calls this one.", true),
                }
            }
            Act::CatchMessages => {
                let g = apis::group_index("message").unwrap();
                self.engine.send(Cmd::SetApi(g, ApiMode::Stop));
                self.tab = Tab::Stops;
                self.say("The program will stop just before it shows a message box. Now run it and make the message appear.", false);
            }
            Act::LogEverything(on) => {
                for i in 0..apis::GROUPS.len() {
                    let now = self.names.s.api[i];
                    if on && now == ApiMode::Off {
                        self.engine.send(Cmd::SetApi(i, ApiMode::Log));
                    } else if !on && now == ApiMode::Log {
                        self.engine.send(Cmd::SetApi(i, ApiMode::Off));
                    }
                }
                if on {
                    self.tab = Tab::Activity;
                }
            }
            Act::SlowMotion => self.slow = if self.slow.is_some() { None } else { Some(Instant::now()) },
            Act::EditReg(i) => {
                let v = if i == 16 { self.names.s.regs.ip } else { self.names.s.regs.g[i] };
                self.set_dialog(Dialog::Reg { index: i, text: format!("0x{v:X}") });
            }
            Act::Copy(t) => ctx.copy_text(t),
            Act::Tab(t) => self.tab = t,
            Act::Help => self.set_dialog(Dialog::Help),
        }
    }

    fn set_dialog(&mut self, d: Dialog) {
        self.dialog = Some(d);
        self.focus_dialog = true;
    }

    fn undo(&mut self, rva: u32) {
        let Some(i) = self.project.patches.iter().position(|p| p.rva <= rva && rva < p.rva + p.new.len() as u32) else { return };
        let p = self.project.patches.remove(i);
        if p.enabled && self.names.s.alive() {
            if let Some(a) = &self.analysis {
                let old = a.img.relocated(p.rva, p.new.len(), self.names.base);
                self.engine.send(Cmd::Write(self.names.base + p.rva as u64, old));
            }
        }
    }

    fn save_copy(&mut self) {
        let Some(a) = self.analysis.clone() else { return };
        // Not "-patched": Windows insists on administrator rights for 32-bit
        // programs with "patch" in the name.
        let stem = a.img.path.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
        let dlg = rfd::FileDialog::new().set_title("Save the changed copy").set_file_name(format!("{stem}-edited.exe")).set_directory(a.img.path.parent().unwrap_or(Path::new(".")));
        if let Some(out) = dlg.add_filter("Program", &["exe", "dll"]).save_file() {
            match patch::save_copy(&a.img, &self.project.patches, &out) {
                Ok(()) => self.say(format!("Saved {}. The original is unchanged.", out.display()), false),
                Err(e) => self.say(e, true),
            }
        }
    }

    // ── Each frame ──

    fn react(&mut self, ctx: &egui::Context) {
        if let Some((_, rx)) = &self.loading {
            if let Ok(r) = rx.try_recv() {
                let (p, _) = self.loading.take().unwrap();
                self.finish_load(p, r);
            }
        }
        self.refresh_names();
        let s = self.names.s.clone();

        let key = |v: &[Breakpoint]| v.iter().map(|b| (b.module.clone(), b.rva, b.enabled)).collect::<Vec<_>>();
        if self.sent_bps.as_ref().is_some_and(|b| key(b) == key(&s.bps)) {
            self.sent_bps = None;
        }
        if self.sent_bps.is_none() && self.analysis.is_some() && key(&s.bps) != key(&self.project.breakpoints) {
            self.project.breakpoints = s.bps.clone();
        }
        self.save_project();

        if let Some((n, e)) = &s.error {
            if *n != self.seen_error {
                self.seen_error = *n;
                self.say(e.clone(), true);
            }
        }
        if s.session != self.seen_session {
            // Attached to something we haven't analysed yet?
            if let Some(m) = s.main_module() {
                self.seen_session = s.session;
                if s.attached && !self.analysis.as_ref().is_some_and(|a| same_file(&a.img.path, &m.path)) {
                    self.begin_load(m.path.clone(), ctx);
                }
            }
        }
        if s.state == State::Paused && s.stops != self.seen_stop {
            self.seen_stop = s.stops;
            let at = match &s.reason {
                // Show the program's own call, not the inside of Windows.
                Reason::Api { caller, .. } if s.in_user_code(*caller) => self.call_before(*caller),
                Reason::Watch { .. } => self.call_before(s.regs.ip),
                _ => s.regs.ip,
            };
            self.show(at);
            if !matches!(s.reason, Reason::Step) {
                ctx.send_viewport_cmd(egui::ViewportCommand::RequestUserAttention(egui::UserAttentionType::Informational));
            }
            if self.slow.is_some() && !matches!(s.reason, Reason::Step | Reason::Main | Reason::Start) {
                self.slow = None;
            }
        }
        if let Some(t) = self.slow {
            if !s.alive() {
                self.slow = None;
            } else if s.state == State::Paused && t.elapsed() > Duration::from_millis(450) {
                self.slow = Some(Instant::now());
                self.engine.send(Cmd::StepOver);
            }
            ctx.request_repaint_after(Duration::from_millis(60));
        }
        if self.settings != self.saved_settings {
            self.settings.save();
            self.saved_settings = self.settings.clone();
            self.send_options();
        }
        if s.state == State::Running && self.tab == Tab::Activity {
            ctx.request_repaint_after(Duration::from_millis(200));
        }
    }

    /// The instruction that ends right before `addr`.
    fn call_before(&self, addr: u64) -> u64 {
        code::Reader { names: &self.names, patches: &[] }.before(addr, 1).first().map(|i| i.ip()).unwrap_or(addr)
    }

    fn keys(&mut self, ctx: &egui::Context, acts: &mut Vec<Act>) {
        if self.dialog.is_some() {
            if ctx.input(|i| i.key_pressed(Key::Escape)) {
                self.dialog = None;
            }
            return;
        }
        let s = self.names.s.clone();
        let paused = s.state == State::Paused;
        let hit = |m: Modifiers, k: Key| ctx.input_mut(|i| i.consume_key(m, k));
        if hit(Modifiers::CTRL, Key::F9) && paused { acts.push(Act::Cmd(Cmd::StepOut)); }
        if hit(Modifiers::CTRL, Key::F2) && self.analysis.is_some() { acts.push(Act::Restart); }
        if hit(Modifiers::CTRL, Key::O) { acts.push(Act::PickFile); }
        if hit(Modifiers::CTRL, Key::G) { self.focus_goto = true; }
        if hit(Modifiers::CTRL, Key::F) { self.tab = Tab::Text; }
        if hit(Modifiers::NONE, Key::F9) {
            if paused { acts.push(Act::Cmd(Cmd::Run)) } else if !s.alive() && self.analysis.is_some() { acts.push(Act::Start) }
        }
        if hit(Modifiers::NONE, Key::F12) && s.state == State::Running { acts.push(Act::Cmd(Cmd::Pause)); }
        if hit(Modifiers::NONE, Key::F7) && paused { acts.push(Act::Cmd(Cmd::StepInto)); }
        if hit(Modifiers::NONE, Key::F8) && paused { acts.push(Act::Cmd(Cmd::StepOver)); }
        if hit(Modifiers::NONE, Key::F4) && paused { acts.push(Act::Cmd(Cmd::RunTo(self.sel))); }
        if hit(Modifiers::NONE, Key::F2) && self.analysis.is_some() { acts.push(Act::ToggleBp(self.sel)); }
        if hit(Modifiers::NONE, Key::F1) { acts.push(Act::Help); }
        if hit(Modifiers::ALT, Key::ArrowLeft) { acts.push(Act::Back); }
        if hit(Modifiers::ALT, Key::ArrowRight) { acts.push(Act::Forward); }
        if ctx.memory(|m| m.focused().is_some()) || self.analysis.is_none() {
            return;
        }
        if hit(Modifiers::NONE, Key::C) { self.settings.c_code = !self.settings.c_code; }
        if hit(Modifiers::NONE, Key::Escape) { acts.push(Act::Back); }
        if hit(Modifiers::NONE, Key::PageDown) { self.scroll_code(20); }
        if hit(Modifiers::NONE, Key::PageUp) { self.scroll_code(-20); }
        let r = code::Reader { names: &self.names, patches: &self.project.patches };
        if hit(Modifiers::NONE, Key::ArrowDown) {
            if let Some(i) = r.decode(self.sel) {
                let n = i.next_ip();
                let next = r.rows(n, 30.0).iter().find_map(|x| if let code::Row::Code { ins, .. } = x { Some(ins.ip()) } else { None }).unwrap_or(n);
                self.show(next);
            }
        } else if hit(Modifiers::NONE, Key::ArrowUp) {
            if let Some(i) = r.before(self.sel, 1).first() {
                let a = i.ip();
                self.show(a);
            }
        }
        let rva = self.names.rva(self.sel);
        if hit(Modifiers::NONE, Key::Enter) {
            let r = code::Reader { names: &self.names, patches: &self.project.patches };
            if let Some(t) = r.decode(self.sel).and_then(|i| code::target(&i, &self.names)) { acts.push(Act::Follow(t)); }
        }
        if hit(Modifiers::NONE, Key::X) { acts.push(Act::Refs(self.sel)); }
        if hit(Modifiers::NONE, Key::N) {
            if let Some(f) = rva.and_then(|r| self.analysis.as_ref()?.func_at(r)) { acts.push(Act::Rename(f.start)); }
        }
        if hit(Modifiers::NONE, Key::Semicolon) {
            if let Some(r) = rva { acts.push(Act::EditNote(r)); }
        }
    }

    fn toolbar(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let s = self.names.s.clone();
        let (paused, running, loaded) = (s.state == State::Paused, matches!(s.state, State::Running | State::Starting), self.analysis.is_some());
        ui.horizontal(|ui| {
            ui.menu_button("Open", |ui| {
                ui.set_min_width(320.0);
                if ui.add(egui::Button::new("Open a program…").shortcut_text("Ctrl+O").frame(false)).clicked() {
                    acts.push(Act::PickFile);
                    ui.close();
                }
                if ui.add(egui::Button::new("Look inside a program that is already running…").frame(false)).clicked() {
                    acts.push(Act::ShowAttach);
                    ui.close();
                }
                if !self.settings.recent.is_empty() {
                    ui.separator();
                    ui.label(RichText::new("Recent").color(k.dim).size(12.0));
                    for r in &self.settings.recent {
                        let name = r.path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
                        if ui.add(egui::Button::new(name).frame(false)).on_hover_text(r.path.display().to_string()).clicked() {
                            acts.push(Act::Open(r.path.clone()));
                            ui.close();
                        }
                    }
                }
            });
            ui.separator();
            let main_button = |ui: &mut egui::Ui, on: bool, text: &str, tip: &str| {
                ui.add_enabled(on, egui::Button::new(RichText::new(text).color(if on { k.on_accent } else { k.dim }).strong()).fill(if on { k.accent } else { k.raised }).min_size(vec2(96.0, 28.0))).on_hover_text(tip).clicked()
            };
            if running {
                if main_button(ui, true, "⏸ Pause", "Freeze the program and look around (F12)") {
                    acts.push(Act::Cmd(Cmd::Pause));
                }
            } else if paused {
                if main_button(ui, true, "▶ Continue", "Let the program run until the next stop (F9)") {
                    acts.push(Act::Cmd(Cmd::Run));
                }
            } else {
                if main_button(ui, loaded, "▶ Start", "Run the program and stop at its main function (F9)") {
                    acts.push(Act::Start);
                }
                if ui.add_enabled(loaded, egui::Button::new("Options…")).on_hover_text("Give the program arguments, choose where to stop first").clicked() {
                    acts.push(Act::ShowStart);
                }
            }
            for (text, tip, make) in [
                ("Step over", "Run one line. Function calls are run in one go. (F8)", (|| Cmd::StepOver) as fn() -> Cmd),
                ("Step into", "Run one line. If it calls a function of this program, go inside. (F7)", || Cmd::StepInto),
                ("Finish function", "Run until this function returns to its caller (Ctrl+F9)", || Cmd::StepOut),
            ] {
                if ui.add_enabled(paused, egui::Button::new(text)).on_hover_text(tip).clicked() {
                    acts.push(Act::Cmd(make()));
                }
            }
            if s.alive() {
                ui.separator();
                if !s.attached && ui.button("Restart").on_hover_text("Close the program and start it again (Ctrl+F2)").clicked() {
                    acts.push(Act::Restart);
                }
                let (t, tip) = if s.attached { ("Let go", "Stop debugging; the program keeps running") } else { ("Stop", "Close the program") };
                if ui.button(t).on_hover_text(tip).clicked() {
                    acts.push(Act::Cmd(if s.attached { Cmd::Detach } else { Cmd::Kill }));
                }
            }
            ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                ui.menu_button("Settings", |ui| self.settings_menu(ui, acts));
                if ui.button("Help").on_hover_text("Shortcuts and a short introduction (F1)").clicked() {
                    acts.push(Act::Help);
                }
                if loaded {
                    let on = self.settings.c_code;
                    if ui.add(egui::Button::new(RichText::new("C code").color(if on { k.accent } else { k.text })).selected(false)).on_hover_text(if on { "Hide the C code (C)" } else { "Show the function as C code next to the instructions (C)" }).clicked() {
                        self.settings.c_code = !on;
                    }
                    let e = ui.add(egui::TextEdit::singleline(&mut self.goto).hint_text(RichText::new("Go to a name or address").color(k.faint)).desired_width(190.0).margin(Margin::symmetric(8, 5)));
                    if std::mem::take(&mut self.focus_goto) {
                        e.request_focus();
                    }
                    if e.lost_focus() && ui.input(|i| i.key_pressed(Key::Enter)) {
                        acts.push(Act::GotoText(self.goto.clone()));
                    }
                    if ui.add_enabled(!self.forward.is_empty(), egui::Button::new("→")).on_hover_text("Forward (Alt+Right)").clicked() {
                        acts.push(Act::Forward);
                    }
                    if ui.add_enabled(!self.back.is_empty(), egui::Button::new("←")).on_hover_text("Back to where you were looking (Esc)").clicked() {
                        acts.push(Act::Back);
                    }
                }
            });
        });
    }

    fn settings_menu(&mut self, ui: &mut egui::Ui, _acts: &mut Vec<Act>) {
        ui.set_min_width(330.0);
        let st = &mut self.settings;
        theme::tick(ui, &mut st.explain, "Explain every line in plain words");
        theme::tick(ui, &mut st.c_code, "Show C code next to the instructions");
        theme::tick(ui, &mut st.advanced, "Show more detail (bytes, stack, flags, threads)");
        ui.separator();
        theme::tick(ui, &mut st.stop_at_main, "Stop at the main function when starting");
        theme::tick(ui, &mut st.enter_windows_code, "Let \"Step into\" enter Windows' own code");
        theme::tick(ui, &mut st.stop_on_handled_errors, "Also stop on errors the program handles itself");
        ui.separator();
        let mut dark = st.dark;
        ui.horizontal(|ui| {
            ui.label("Colours");
            ui.selectable_value(&mut dark, true, "Dark");
            ui.selectable_value(&mut dark, false, "Light");
        });
        if dark != st.dark {
            st.dark = dark;
            self.k = theme::apply(ui.ctx(), dark);
        }
        ui.horizontal(|ui| {
            ui.label("Size");
            let z = &mut self.settings.zoom;
            let old = *z;
            if ui.button("−").clicked() { *z = (*z - 0.1).max(0.7); }
            ui.label(format!("{:.0}%", *z * 100.0));
            if ui.button("+").clicked() { *z = (*z + 0.1).min(2.0); }
            if *z != old {
                ui.ctx().set_zoom_factor(*z);
            }
        });
    }

    /// One sentence about what is going on, plus the buttons that make sense right now.
    fn banner(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let s = self.names.s.clone();
        let n = self.names.clone();
        let file = self.analysis.as_ref().map(|a| a.img.file_name()).unwrap_or_default();
        let ip = s.regs.ip;
        let mut buttons: Vec<(String, Act)> = vec![];
        let (color, title, more) = match s.state {
            _ if self.loading.is_some() => (k.dim, "Reading the program…".to_string(), String::new()),
            State::Idle => {
                buttons.push(("Program check-up".into(), Act::Checkup));
                (k.dim, format!("{file} is open, not running."), "You are looking at its code. Press Start to run it.".into())
            }
            State::Starting => (k.warn, "Starting…".into(), String::new()),
            State::Running => {
                let set = s.bps.iter().filter(|b| b.enabled).count() + s.api.iter().filter(|a| **a == ApiMode::Stop).count() + s.watches.len();
                (k.good, format!("{file} is running."), match set {
                    0 => "Nothing is set to stop it. Press Pause to look around.".into(),
                    1 => "It will stop at the 1 place you chose.".into(),
                    n => format!("It will stop at any of the {n} places you chose."),
                })
            }
            State::Exited(c) => {
                buttons.push(("Start again".into(), Act::Start));
                let meaning = match c {
                    0 => "0 usually means everything went well.".to_string(),
                    c if c >= 0xC000_0000 => format!("It crashed: {}.", exception_name(c).to_lowercase()),
                    _ => "A number other than 0 often means something went wrong, but each program decides.".into(),
                };
                (k.dim, format!("The program ended with code {}.", c as i32), meaning)
            }
            State::Paused => {
                let here = n.place(ip);
                let outside = !s.in_user_code(ip);
                let has_way_back = outside && s.frames.iter().skip(1).any(|&f| s.in_user_code(f));
                let way_back = "Run until back in my program";
                match &s.reason {
                    Reason::Main => (k.accent, "Stopped at the start of the program's own code.".into(), "Use Step over to run it line by line, or Continue to let it go.".into()),
                    Reason::Start => (k.accent, "Stopped at the very first instruction.".into(), "No separate main function was found.".into()),
                    Reason::Step => (k.accent, format!("Paused in {here}."), String::new()),
                    Reason::RunTo => (k.accent, format!("Reached the line you chose, in {here}."), String::new()),
                    Reason::Returned => {
                        let v = s.regs.g[0];
                        let t = n.hint(v).map(|h| h.0).unwrap_or_else(|| crate::explain::number(if s.proc.as_ref().is_some_and(|p| p.is32) { v as u32 as i32 as i64 } else { v as i64 }));
                        (k.accent, format!("The function returned to {here}."), format!("Its answer (if it gives one) is {t}."))
                    }
                    Reason::Breakpoint => {
                        let hits = s.bps.iter().find(|b| s.bp_addr(b) == Some(ip)).map(|b| b.hits).unwrap_or(1);
                        (k.stop, format!("Reached your stop in {here}."), if hits > 1 { format!("Reached {hits} times so far.") } else { String::new() })
                    }
                    Reason::Api { group, name, args, caller } => {
                        if s.in_user_code(*caller) {
                            buttons.push(("Show the code that did this".into(), Act::Goto(self.call_before(*caller))));
                        }
                        buttons.push(("Run it and come back".into(), Act::Cmd(Cmd::StepOut)));
                        buttons.push(("Don't stop for this again".into(), Act::Cmd(Cmd::SetApi(*group, ApiMode::Off))));
                        let a = if args.is_empty() { format!("It is calling {name}.") } else { format!("{name}: {args}") };
                        (k.stop, format!("The program is about to {}.", apis::GROUPS[*group].doing), a)
                    }
                    Reason::Watch { addr, old, new } => {
                        let w = s.watches.iter().position(|w| w.addr == *addr);
                        if let Some(i) = w {
                            buttons.push(("Stop watching".into(), Act::Cmd(Cmd::RemoveWatch(i))));
                        }
                        (k.stop, format!("The watched value changed from {} to {}.", crate::explain::number(*old as i64), crate::explain::number(*new as i64)), format!("The line that changed it is selected, in {here}."))
                    }
                    Reason::Crash { code, final_chance, access, .. } => {
                        let why = match access {
                            Some((kind, a)) => {
                                let verb = match kind { 0 => "read from", 1 => "write to", _ => "run code at" };
                                let null = if *a < 0x10000 { " An address this low almost always means a pointer that was never set (null)." } else { "" };
                                format!("It tried to {verb} address {a:X}, which it may not use.{null}")
                            }
                            None => format!("This happened in {here}."),
                        };
                        if has_way_back {
                            if let Some(&f) = s.frames.iter().skip(1).find(|&&f| s.in_user_code(f)) {
                                buttons.push(("Show my code".into(), Act::Goto(self.call_before(f))));
                            }
                        }
                        (k.stop, format!("{}: {}.", if *final_chance { "The program crashed" } else { "An error happened" }, exception_name(*code)), why)
                    }
                    Reason::ProgramBreak => (k.warn, "The program itself asked the debugger to stop here.".into(), "Press Continue to go on.".into()),
                    Reason::Paused | Reason::Attached | Reason::None => {
                        let t = if s.reason == Reason::Attached { "Connected and paused.".to_string() } else { "Paused.".into() };
                        let m = if outside { format!("Right now it is inside Windows ({here}), probably waiting for something.") } else { format!("It is in {here}.") };
                        if has_way_back {
                            buttons.push((way_back.into(), Act::Cmd(Cmd::ReturnToProgram)));
                        }
                        (k.accent, t, m)
                    }
                }
            }
        };
        if s.state == State::Paused && !matches!(s.reason, Reason::Api { .. }) && !(self.visible.0 <= ip && ip < self.visible.1) {
            buttons.push(("Go to where it is paused".into(), Act::Goto(ip)));
        }
        ui.horizontal(|ui| {
            let (r, _) = ui.allocate_exact_size(vec2(10.0, 22.0), egui::Sense::hover());
            ui.painter().circle_filled(r.center(), 5.0, color);
            ui.label(RichText::new(title).size(15.0).strong());
            ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                for (t, a) in buttons.into_iter().rev() {
                    if ui.button(t).clicked() {
                        acts.push(a);
                    }
                }
                ui.with_layout(Layout::left_to_right(Align::Center), |ui| {
                    ui.add(egui::Label::new(RichText::new(&more).color(k.dim)).truncate()).on_hover_text(&more);
                });
            });
        });
    }

    fn welcome(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let hovering = ui.ctx().input(|i| !i.raw.hovered_files.is_empty());
        ui.vertical_centered(|ui| {
            ui.add_space((ui.available_height() * 0.16).max(20.0));
            ui.label(RichText::new("See how a program works").size(28.0).strong());
            ui.label(RichText::new("Open any 64-bit or 32-bit Windows program. EasyDbg finds its main function and explains each line.").size(15.0).color(k.dim));
            ui.add_space(22.0);
            let (rect, _) = ui.allocate_exact_size(vec2(520.0, 130.0), egui::Sense::hover());
            ui.painter().rect(rect, 12.0, if hovering { k.here } else { k.panel }, Stroke::new(if hovering { 2.0 } else { 1.0 }, if hovering { k.accent } else { k.line }), egui::StrokeKind::Inside);
            ui.scope_builder(egui::UiBuilder::new().max_rect(rect.shrink(18.0)), |ui| {
                ui.vertical_centered(|ui| {
                    if self.loading.is_some() {
                        ui.add_space(24.0);
                        ui.spinner();
                        ui.label("Reading the program…");
                        return;
                    }
                    ui.label(RichText::new("Drop an .exe here").size(16.0));
                    ui.add_space(8.0);
                    if ui.add(egui::Button::new(RichText::new("Open a program…").color(k.on_accent).strong()).fill(k.accent).min_size(vec2(200.0, 32.0))).clicked() {
                        acts.push(Act::PickFile);
                    }
                    if ui.link("or look inside one that is already running").clicked() {
                        acts.push(Act::ShowAttach);
                    }
                });
            });
            if !self.settings.recent.is_empty() {
                ui.add_space(20.0);
                ui.label(RichText::new("Recent").color(k.dim));
                for r in self.settings.recent.iter().take(5) {
                    let name = r.path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
                    if ui.link(name).on_hover_text(r.path.display().to_string()).clicked() {
                        acts.push(Act::Open(r.path.clone()));
                    }
                }
            }
            ui.add_space(24.0);
            ui.label(RichText::new("Opening a program only reads it. Pressing Start really runs it, so don't start programs you believe are harmful.").size(12.5).color(k.faint));
        });
    }
}

impl eframe::App for App {
    fn update(&mut self, ctx: &egui::Context, _: &mut eframe::Frame) {
        self.frame(ctx);
    }

    fn on_exit(&mut self, _: Option<&eframe::glow::Context>) {
        self.save_project();
        self.settings.save();
        self.engine.quit();
    }
}

impl App {
    /// Draws everything once and carries out what was clicked.
    fn frame(&mut self, ctx: &egui::Context) {
        self.react(ctx);
        let mut acts: Vec<Act> = vec![];
        if let Some(p) = ctx.input(|i| i.raw.dropped_files.first().and_then(|f| f.path.clone())) {
            acts.push(Act::Open(p));
        }
        self.keys(ctx, &mut acts);
        let k = self.k;
        let bar = |fill: Color32| egui::Frame::new().fill(fill).inner_margin(Margin::symmetric(12, 7));
        egui::TopBottomPanel::top("toolbar").frame(bar(k.panel)).show(ctx, |ui| self.toolbar(ui, &mut acts));
        if self.analysis.is_some() || self.names.s.alive() {
            egui::TopBottomPanel::top("banner").frame(bar(k.bg)).show(ctx, |ui| self.banner(ui, &mut acts));
            egui::SidePanel::left("left").default_width(290.0).width_range(240.0..=520.0).frame(egui::Frame::new().fill(k.panel).inner_margin(Margin::same(10))).show(ctx, |ui| self.left(ui, &mut acts));
            if self.names.s.state == State::Paused {
                egui::SidePanel::right("right").default_width(300.0).width_range(220.0..=520.0).frame(egui::Frame::new().fill(k.panel).inner_margin(Margin::same(10))).show(ctx, |ui| self.right(ui, &mut acts));
            }
            if self.memory.is_some() {
                egui::TopBottomPanel::bottom("memory").resizable(true).default_height(210.0).height_range(120.0..=500.0).frame(egui::Frame::new().fill(k.panel).inner_margin(Margin::same(10))).show(ctx, |ui| self.memory_view(ui, &mut acts));
            }
            egui::CentralPanel::default().frame(egui::Frame::new().fill(k.bg)).show(ctx, |ui| {
                if !self.settings.c_code {
                    return self.code_view(ui, &mut acts);
                }
                self.follow_c(ctx);
                // Instructions on the left, C on the right, and a bar between them to drag.
                let all = ui.max_rect();
                let x = all.left() + all.width() * (1.0 - self.settings.c_share.clamp(0.2, 0.8));
                let grip = egui::Rect::from_x_y_ranges(x - 4.0..=x + 4.0, all.y_range());
                let r = ui.interact(grip, ui.id().with("split"), egui::Sense::drag()).on_hover_cursor(egui::CursorIcon::ResizeHorizontal);
                if let Some(p) = r.interact_pointer_pos().filter(|_| r.dragged()) {
                    self.settings.c_share = (1.0 - (p.x - all.left()) / all.width()).clamp(0.2, 0.8);
                }
                let (mut left, mut right) = (all, all);
                left.max.x = x - 1.0;
                right.min.x = x + 1.0;
                ui.scope_builder(egui::UiBuilder::new().max_rect(left).id_salt("asm"), |ui| self.code_view(ui, &mut acts));
                ui.scope_builder(egui::UiBuilder::new().max_rect(right).id_salt("c"), |ui| { ui.set_clip_rect(right); self.c_view(ui, &mut acts) });
                ui.painter().vline(x, all.y_range(), Stroke::new(if r.hovered() || r.dragged() { 3.0 } else { 1.0 }, if r.hovered() || r.dragged() { k.accent } else { k.line }));
            });
        } else {
            egui::CentralPanel::default().frame(egui::Frame::new().fill(k.bg)).show(ctx, |ui| self.welcome(ui, &mut acts));
        }
        self.dialogs(ctx, &mut acts);
        if let Some((t, text, bad)) = &self.toast {
            let left = 9.0 - t.elapsed().as_secs_f32();
            if left > 0.0 {
                let r = egui::Area::new("toast".into()).anchor(Align2::CENTER_BOTTOM, vec2(0.0, -22.0)).order(egui::Order::Foreground).show(ctx, |ui| {
                    egui::Frame::new().fill(k.raised).stroke(Stroke::new(1.0, if *bad { k.stop } else { k.accent })).corner_radius(8).inner_margin(Margin::symmetric(16, 10)).show(ui, |ui| {
                        ui.set_max_width(640.0);
                        ui.label(RichText::new(text).font(sans(14.0)));
                    });
                });
                let close = r.response.interact(egui::Sense::click()).clicked();
                ctx.request_repaint_after(Duration::from_secs_f32(left));
                if close {
                    self.toast = None;
                }
            } else {
                self.toast = None;
            }
        }
        for a in acts {
            self.act(a, ctx);
        }
    }
}

/// A "play" triangle with a stop dot, drawn here so no image file is needed.
fn icon() -> egui::IconData {
    let n = 64usize;
    let mut rgba = vec![0u8; n * n * 4];
    for y in 0..n {
        for x in 0..n {
            let (fx, fy) = (x as f32, y as f32);
            // Distance to the centre of the nearest rounded corner.
            let (cx, cy) = (fx.clamp(13.0, 50.0), fy.clamp(13.0, 50.0));
            if (fx - cx).hypot(fy - cy) > 13.0 {
                continue;
            }
            let triangle = (22.0..50.0).contains(&fx) && (fy - 32.0).abs() < (50.0 - fx) * 0.62;
            let dot = (fx - 14.0).hypot(fy - 32.0) < 5.0;
            let c = if triangle { [0x4F, 0xC3, 0xA1] } else if dot { [0xF0, 0x71, 0x6A] } else { [0x1B, 0x1F, 0x27] };
            rgba[(y * n + x) * 4..][..4].copy_from_slice(&[c[0], c[1], c[2], 255]);
        }
    }
    egui::IconData { rgba, width: n as u32, height: n as u32 }
}

pub fn run(open: Option<PathBuf>) -> eframe::Result {
    let vp = egui::ViewportBuilder::default().with_title("EasyDbg").with_icon(icon()).with_inner_size([1500.0, 860.0]).with_min_inner_size([900.0, 560.0]).with_drag_and_drop(true);
    eframe::run_native("EasyDbg", eframe::NativeOptions { viewport: vp, ..Default::default() }, Box::new(|cc| Ok(Box::new(App::new(cc, open)))))
}

#[cfg(test)]
mod tests;
