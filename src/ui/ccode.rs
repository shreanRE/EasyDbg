//! The C pane: the current function as C code, in step with the instructions beside it.

use super::theme::{mono, sans};
use super::{Act, App};
use crate::analysis::Analysis;
use crate::apis;
use crate::decomp::{self, Code, Tk};
use crate::engine::{Cmd, Snapshot, State};
use eframe::egui::{self, pos2, text::LayoutJob, vec2, Align2, Color32, Rect, RichText, Sense, Stroke, TextFormat};
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::mpsc::{channel, Receiver, TryRecvError};
use std::sync::Arc;
use std::time::Instant;

const LINE: f32 = 20.0;
const GUTTER: f32 = 30.0;

pub type Answer = Arc<Result<Code, String>>;

/// The program itself or one of its DLLs.
#[derive(Clone)]
pub struct Unit {
    a: Arc<Analysis>,
    base: u64,
    /// Name of the DLL, or nothing for the program itself.
    dll: Option<String>,
}

/// What has been worked out for one file.
#[derive(Default)]
struct Work {
    /// Changes whenever names or changes to the program make old results useless.
    version: u64,
    cache: Arc<decomp::Cache>,
    done: HashMap<u32, Answer>,
}

#[derive(Default)]
pub struct CPane {
    work: HashMap<PathBuf, Work>,
    working: Option<(PathBuf, u64, u32, Instant, Receiver<Answer>)>,
    unit: Option<Unit>,
    /// The function on show.
    pub shown: Option<u32>,
    /// Why there is nothing to show.
    why: Option<String>,
    /// The line that was last brought into view.
    seen: Option<(u32, usize)>,
    /// Instructions that belong to the selected line (offsets from the image base).
    pub group: HashSet<u32>,
    /// Where each line was drawn, for the tests.
    #[cfg(test)]
    pub drawn: Vec<(usize, egui::Rect)>,
}

impl CPane {
    pub fn code(&self) -> Option<Answer> { self.work.get(&self.unit.as_ref()?.a.img.path)?.done.get(&self.shown?).cloned() }
    /// Where the file on show is loaded.
    pub fn base(&self) -> u64 { self.unit.as_ref().map(|u| u.base).unwrap_or(0) }
    #[cfg(test)]
    pub fn dll(&self) -> Option<&str> { self.unit.as_ref()?.dll.as_deref() }
}

type Loading = Receiver<Result<Analysis, String>>;

/// DLLs are studied the first time someone looks inside.
#[derive(Default)]
pub struct Libs {
    ready: HashMap<PathBuf, (Result<Arc<Analysis>, String>, Instant)>,
    loading: Option<(PathBuf, Loading)>,
    list: Arc<Vec<(u64, Arc<Analysis>)>>,
}

impl Libs {
    /// The studied DLLs of the running program.
    pub fn loaded(&mut self, s: &Snapshot) -> Arc<Vec<(u64, Arc<Analysis>)>> {
        if let Some((p, rx)) = &self.loading {
            // The thread is gone without an answer when something went wrong inside.
            let r = match rx.try_recv() { Ok(r) => Some(r), Err(TryRecvError::Disconnected) => Some(Err("This DLL could not be read.".into())), Err(TryRecvError::Empty) => None };
            if let Some(r) = r {
                self.ready.insert(p.clone(), (r.map(Arc::new), Instant::now()));
                self.loading = None;
            }
        }
        if !s.alive() { if !self.list.is_empty() { self.list = Default::default(); } return self.list.clone(); }
        let now: Vec<(u64, Arc<Analysis>)> = s.modules.iter().filter(|m| m.native && !m.is_main).filter_map(|m| Some((m.base, self.ready.get(&m.path)?.0.as_ref().ok()?.clone()))).collect();
        if now.len() != self.list.len() || now.iter().zip(self.list.iter()).any(|(a, b)| a.0 != b.0 || !Arc::ptr_eq(&a.1, &b.1)) { self.list = Arc::new(now); }
        self.list.clone()
    }
    fn get(&mut self, path: &Path, ctx: &egui::Context) -> Option<Result<Arc<Analysis>, String>> {
        if let Some((r, used)) = self.ready.get_mut(path) { *used = Instant::now(); return Some(r.clone()); }
        if self.loading.is_none() {
            // They take a fair amount of memory, so keep only the ones used last.
            while self.ready.len() >= 10 {
                let Some(old) = self.ready.iter().min_by_key(|x| x.1.1).map(|x| x.0.clone()) else { break };
                self.ready.remove(&old);
            }
            let (tx, rx) = channel();
            let (p, c) = (path.to_path_buf(), ctx.clone());
            std::thread::spawn(move || { let _ = tx.send(Analysis::of_file(&p)); c.request_repaint(); });
            self.loading = Some((path.to_path_buf(), rx));
        }
        None
    }
}

impl App {
    /// The file the selected instruction belongs to.
    fn unit_here(&mut self, ctx: &egui::Context) -> Result<Unit, String> {
        if let (Some(a), Some(_)) = (&self.analysis, self.names.rva(self.sel)) { return Ok(Unit { a: a.clone(), base: self.names.base, dll: None }); }
        let Some(m) = self.names.s.module_at(self.sel).cloned() else { return Err("This code belongs to no file, so there is nothing to work from.".into()) };
        if !m.native { return Err(format!("{} is a hidden helper that lets 32-bit programs run on 64-bit Windows.", m.name)); }
        match self.libs.get(&m.path, ctx) {
            Some(Ok(a)) => Ok(Unit { a, base: m.base, dll: Some(m.name.clone()) }),
            Some(Err(e)) => Err(format!("{}: {e}", m.name)),
            None => Err(format!("Studying {}…", m.name)),
        }
    }

    /// Finds the function being looked at and gets its C code ready in the background.
    pub fn follow_c(&mut self, ctx: &egui::Context) {
        let unit = self.unit_here(ctx);
        let c = &mut self.c;
        if let Some((path, v, f, _, rx)) = &c.working {
            match rx.try_recv() {
                Ok(r) => { if let Some(w) = c.work.get_mut(path).filter(|w| w.version == *v) { w.done.insert(*f, r); } c.working = None; }
                Err(TryRecvError::Disconnected) => c.working = None,
                Err(TryRecvError::Empty) => {}
            }
        }
        c.group.clear();
        let u = match unit {
            Ok(u) => u,
            Err(e) => { c.why = Some(e); c.unit = None; c.shown = None; return; }
        };
        c.why = None;
        if c.unit.as_ref().is_none_or(|x| !Arc::ptr_eq(&x.a, &u.a)) { c.shown = None; c.seen = None; }
        c.unit = Some(u.clone());
        let (a, own) = (&u.a, u.dll.is_none());
        let mut h = std::collections::hash_map::DefaultHasher::new();
        (Arc::as_ptr(a) as usize).hash(&mut h);
        if own {
            self.names.user.hash(&mut h);
            for p in self.project.patches.iter().filter(|p| p.enabled) { (p.rva, &p.new).hash(&mut h); }
        }
        let v = h.finish();
        let w = c.work.entry(a.img.path.clone()).or_default();
        if w.version != v { *w = Work { version: v, ..Default::default() }; }
        let Some(r) = self.sel.checked_sub(u.base).map(|r| r as u32).filter(|&r| a.img.is_code(r)) else { return };
        let f = a.func_at(r).map(|f| f.start).unwrap_or(r);
        let inside = |s: u32| matches!(w.done.get(&s).map(|d| &**d), Some(Ok(d)) if d.line_of.contains_key(&r));
        // Parts of a function can lie far away from it.
        let f = match c.shown { Some(s) if s != f && inside(s) && !w.done.contains_key(&f) => s, _ => f };
        c.shown = Some(f);
        if !w.done.contains_key(&f) && c.working.is_none() {
            if w.done.len() > 300 { w.done.clear(); }
            let (tx, rx) = channel();
            let (names, patches) = if own { (self.names.user.clone(), self.project.patches.clone()) } else { Default::default() };
            let (a, cache, ctx) = (a.clone(), w.cache.clone(), ctx.clone());
            c.working = Some((a.img.path.clone(), v, f, Instant::now(), rx));
            std::thread::spawn(move || {
                let _ = tx.send(Arc::new(decomp::decompile(&a, &names, &patches, &cache, f)));
                ctx.request_repaint();
            });
        }
        if let Some(Ok(d)) = w.done.get(&f).map(|d| &**d) {
            if let Some(l) = d.line_of.get(&r) { c.group.extend(d.line_of.iter().filter(|x| x.1 == l).map(|x| *x.0)); }
        }
    }

    pub fn c_view(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let answer = self.c.code();
        let own = self.c.unit.as_ref().is_some_and(|u| u.dll.is_none());
        let title = match (&self.c.unit, self.c.shown) {
            (Some(Unit { dll: Some(d), a, .. }), Some(f)) => format!("{} in {d}", a.func_at(f).map(|f| f.name.clone()).unwrap_or(format!("func_{f:X}"))),
            (Some(_), Some(f)) => self.names.func(f).unwrap_or_default(),
            _ => String::new(),
        };
        ui.horizontal(|ui| {
            ui.set_height(26.0);
            ui.add_space(10.0);
            ui.label(RichText::new("C code").strong());
            ui.add(egui::Label::new(RichText::new(&title).color(k.dim)).truncate()).on_hover_text("Worked out from the instructions, so names and types are guesses. The highlighted line belongs to the instruction selected on the left. Click a line to find its instructions.");
        });
        let area = ui.available_rect_before_wrap();
        let note = |ui: &egui::Ui, t: &str| { ui.painter().text(area.center(), Align2::CENTER_CENTER, t, sans(14.0), k.dim); };
        let code = match answer.as_deref() {
            None => {
                if let Some(w) = &self.c.why { note(ui, w); }
                else if self.c.shown.is_none() { note(ui, "Select a line of the program to see its C code."); }
                else if self.c.working.as_ref().is_some_and(|w| w.3.elapsed().as_millis() > 250) { note(ui, "Working out the C code…"); }
                ui.ctx().request_repaint_after(std::time::Duration::from_millis(120));
                return;
            }
            Some(Err(e)) => return note(ui, e),
            Some(Ok(c)) => c,
        };
        let base = self.c.base();
        let size = self.c.unit.as_ref().map(|u| u.a.img.mem.len() as u64).unwrap_or(0);
        let rva = |addr: u64| addr.checked_sub(base).filter(|r| *r < size).map(|r| r as u32);
        let paused = self.names.s.state == State::Paused;
        let at = |addr: u64| rva(addr).and_then(|r| code.line_of.get(&r)).copied();
        let here = if paused { at(self.names.s.regs.ip) } else { None };
        let sel = at(self.sel);
        let bps: HashSet<u32> = self.bp_addrs().iter().filter(|b| b.1).filter_map(|b| rva(b.0)).collect();

        // Structures come last: they matter less than the code itself.
        let extra = if code.structs.is_empty() { 0 } else { code.structs.len() + 2 };
        let total = code.lines.len() + extra;
        let digits = code.lines.len().to_string().len() as f32;
        let x_text = GUTTER + digits * 7.5 + 10.0;
        let mut area = egui::ScrollArea::both().id_salt(("c", base, code.start)).auto_shrink([false, false]);
        if let Some(l) = sel {
            // Bring the line into view when it changes, but leave the user's own scrolling alone.
            if self.c.seen != Some((code.start, l)) {
                let id = ui.make_persistent_id(egui::Id::new(("c", base, code.start)));
                let now = egui::scroll_area::State::load(ui.ctx(), id).map(|s| s.offset.y).unwrap_or(0.0);
                let (y, h) = (l as f32 * LINE, ui.available_height());
                if y < now + LINE || y > now + h - LINE * 3.0 { area = area.vertical_scroll_offset((y - h * 0.35).max(0.0)); }
                self.c.seen = Some((code.start, l));
            }
        }
        let wide = code.lines.iter().chain(&code.structs).map(|l| l.indent * 4 + l.toks.iter().map(|t| t.t.len()).sum::<usize>()).max().unwrap_or(0) as f32 * 7.4 + x_text + 30.0;
        let mut go: Option<u32> = None;
        area.show_viewport(ui, |ui, view| {
            let width = wide.max(view.width());
            ui.set_width(width);
            ui.set_height(total as f32 * LINE + 60.0);
            let origin = ui.min_rect().min;
            let clip = ui.clip_rect();
            let first = (view.top() / LINE).max(0.0) as usize;
            let last = ((view.bottom() / LINE) as usize + 1).min(total);
            #[cfg(test)]
            self.c.drawn.clear();
            for n in first..last {
                let y = origin.y + n as f32 * LINE;
                let row = Rect::from_min_max(pos2(clip.left(), y), pos2(clip.right(), y + LINE));
                let p = ui.painter().clone();
                let is_code = n < code.lines.len();
                let line = if is_code { &code.lines[n] } else if n == code.lines.len() { continue } else if n == code.lines.len() + 1 {
                    p.text(pos2(origin.x + x_text, y + LINE / 2.0), Align2::LEFT_CENTER, "Structures used above", sans(12.5), k.faint);
                    continue;
                } else { &code.structs[n - code.lines.len() - 2] };
                let resp = ui.interact(row, ui.id().with(("cl", n)), Sense::click());
                if is_code {
                    if here == Some(n) {
                        p.rect_filled(row, 0.0, k.here);
                        p.rect_filled(Rect::from_min_size(row.min, vec2(3.0, LINE)), 0.0, k.accent);
                    } else if sel == Some(n) {
                        p.rect_filled(row, 0.0, k.select);
                        p.rect_filled(Rect::from_min_size(row.min, vec2(3.0, LINE)), 0.0, k.faint);
                    } else if resp.hovered() && !line.at.is_empty() {
                        p.rect_filled(row, 0.0, k.select.gamma_multiply(0.5));
                    }
                    p.text(pos2(origin.x + x_text - 10.0, y + LINE / 2.0), Align2::RIGHT_CENTER, format!("{}", n + 1), mono(11.5), k.faint.gamma_multiply(0.8));
                }
                let job = paint(line, &k);
                let g = p.layout_job(job);
                let text_at = pos2(origin.x + x_text, y + (LINE - g.size().y) / 2.0);
                p.galley(text_at, g.clone(), k.text);
                if !is_code { continue; }
                #[cfg(test)]
                self.c.drawn.push((n, row));

                // The instruction this line starts with.
                let start = line.at.iter().copied().min();
                let stop = line.at.iter().copied().filter(|a| code.line_of.get(a) == Some(&n)).min().or(start);
                let dot = pos2(clip.left() + 14.0, y + LINE / 2.0);
                if let Some(s) = stop {
                    let marked = line.at.iter().find(|a| bps.contains(a)).copied();
                    let dr = ui.interact(Rect::from_center_size(dot, vec2(22.0, LINE)), ui.id().with(("cd", n)), Sense::click());
                    if marked.is_some() { p.circle_filled(dot, 5.0, k.stop); } else if dr.hovered() { p.circle_stroke(dot, 4.5, Stroke::new(1.0, k.faint)); }
                    if dr.on_hover_text(if marked.is_some() { "Don't stop here any more" } else { "Stop when the program gets here" }).clicked() { acts.push(Act::ToggleBp(base + marked.unwrap_or(s) as u64)); }
                }
                // Which word is the mouse on?
                let word = resp.hover_pos().and_then(|m| {
                    if m.x < text_at.x { return None; }
                    let c = g.cursor_from_pos(m - text_at).index;
                    let mut n = line.indent * 4;
                    line.toks.iter().find(|t| { n += t.t.chars().count(); c < n })
                });
                let link = word.and_then(|w| w.to.map(|r| (r, w)));
                let mut resp = resp;
                if let Some(w) = word {
                    let about = match w.k {
                        Tk::Func => { let open = if w.to.is_some() { format!("Double-click to look inside {}", w.t) } else { String::new() }; Some(match apis::describe(&w.t) { Some(d) => format!("{}: {d}\n{open}", w.t), None => open }).filter(|t| !t.trim().is_empty()) },
                        Tk::Data => Some(format!("{} is a fixed place in the program's memory. Double-click to see what is stored there.", w.t)),
                        Tk::Str if w.to.is_some() => Some("Double-click to see this text in memory".into()),
                        _ => None,
                    };
                    if let Some(t) = about { resp = resp.on_hover_text_at_pointer(t); }
                }
                if resp.clicked() || resp.secondary_clicked() { if let Some(s) = stop { go = Some(s); } }
                if resp.double_clicked() { if let Some((r, _)) = link.or_else(|| line.toks.iter().find(|t| t.k == Tk::Func && t.to.is_some_and(|r| r != code.start)).and_then(|t| t.to.map(|r| (r, t)))) { acts.push(Act::Follow(base + r as u64)); go = None; } }
                resp.context_menu(|ui| {
                    let mut item = |ui: &mut egui::Ui, text: &str, act: Act| if ui.add(egui::Button::new(text).frame(false).min_size(vec2(250.0, 24.0))).clicked() { acts.push(act); ui.close(); };
                    if let Some(s) = stop {
                        let marked = line.at.iter().find(|a| bps.contains(a)).copied();
                        item(ui, if marked.is_some() { "Don't stop here any more" } else { "Stop here" }, Act::ToggleBp(base + marked.unwrap_or(s) as u64));
                        if paused { item(ui, "Run to here", Act::Cmd(Cmd::RunTo(base + s as u64))); }
                    }
                    for t in line.toks.iter().filter(|t| t.k == Tk::Func) {
                        if let Some(r) = t.to {
                            if r != code.start { item(ui, &format!("Go to {}", crate::util::one_line(&t.t, 30)), Act::Follow(base + r as u64)); }
                            if own && self.analysis.as_ref().is_some_and(|a| a.img.is_code(r)) { item(ui, &format!("Rename {}…", crate::util::one_line(&t.t, 30)), Act::Rename(r)); }
                        }
                    }
                    ui.separator();
                    item(ui, "Copy this line", Act::Copy(line.text().trim().to_string()));
                    item(ui, "Copy the whole function", Act::Copy(code.text()));
                });
            }
        });
        if let Some(r) = go {
            let addr = base + r as u64;
            if rva(self.sel).and_then(|r| code.line_of.get(&r)) != code.line_of.get(&r) {
                self.sel = addr;
                // The line was clicked here, so there is no need to scroll to it.
                self.c.seen = code.line_of.get(&r).map(|l| (code.start, *l));
            }
            self.reveal(self.sel);
            ui.memory_mut(|m| if let Some(f) = m.focused() { m.surrender_focus(f) });
        }
    }
}

fn paint(l: &decomp::Line, k: &super::theme::Colors) -> LayoutJob {
    let mut j = LayoutJob::default();
    let mut add = |t: &str, c: Color32| j.append(t, 0.0, TextFormat { font_id: mono(13.0), color: c, ..Default::default() });
    add(&"    ".repeat(l.indent), k.text);
    for t in &l.toks {
        add(&t.t, match t.k { Tk::Key => k.jump, Tk::Type | Tk::Num => k.number, Tk::Func => k.call, Tk::Data => k.good, Tk::Str => k.string, Tk::Op => k.dim, Tk::Label => k.warn, Tk::Comment => k.faint, Tk::Var => k.text });
    }
    j
}
