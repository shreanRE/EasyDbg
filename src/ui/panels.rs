//! Left side (tools and lists), right side (values), and the memory view.

use super::theme::{mono, Colors};
use super::{Act, App, Tab};
use crate::apis;
use crate::engine::*;
use crate::explain;
use crate::util::{one_line, parse_hex, parse_value};
use std::sync::Arc;
use eframe::egui::{self, pos2, vec2, Align, Align2, Layout, Margin, Rect, RichText, ScrollArea, Sense};

fn title(ui: &mut egui::Ui, t: &str, k: &Colors) {
    ui.add_space(6.0);
    ui.label(RichText::new(t).size(12.5).strong().color(k.dim));
}

/// A wide button with a one-line explanation under its name.
fn tool(ui: &mut egui::Ui, k: &Colors, name: &str, about: &str, on: bool) -> bool {
    let w = ui.available_width();
    let about_g = ui.painter().layout(about.into(), super::sans(12.0), k.dim, w - 22.0);
    let (r, resp) = ui.allocate_exact_size(vec2(w, 30.0 + about_g.size().y), Sense::click());
    let fill = if on { k.here } else if resp.hovered() { k.line } else { k.raised };
    ui.painter().rect_filled(r, 7.0, fill);
    ui.painter().text(r.min + vec2(11.0, 6.0), Align2::LEFT_TOP, name, super::sans(14.0), if on { k.accent } else { k.text });
    ui.painter().galley(r.min + vec2(11.0, 25.0), about_g, k.dim);
    resp.widget_info(|| egui::WidgetInfo::labeled(egui::WidgetType::Button, true, name));
    resp.on_hover_cursor(egui::CursorIcon::PointingHand).clicked()
}

impl App {
    pub fn left(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        ui.horizontal(|ui| {
            ui.spacing_mut().item_spacing.x = 2.0;
            ui.spacing_mut().button_padding.x = 7.0;
            for (t, name) in [(Tab::Tools, "Tools"), (Tab::Functions, "Functions"), (Tab::Text, "Text"), (Tab::Stops, "Stops"), (Tab::Activity, "Activity")] {
                let on = self.tab == t;
                let b = egui::Button::new(RichText::new(name).size(13.0).color(if on { k.text } else { k.dim })).fill(if on { k.raised } else { k.panel });
                if ui.add(b).clicked() {
                    self.tab = t;
                }
            }
        });
        ui.add_space(4.0);
        match self.tab {
            Tab::Tools => self.tools(ui, acts),
            Tab::Functions => self.functions(ui, acts),
            Tab::Text => self.texts(ui, acts),
            Tab::Stops => self.stops(ui, acts),
            Tab::Activity => self.activity(ui, acts),
        }
    }

    fn tools(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let s = self.names.s.clone();
        ScrollArea::vertical().auto_shrink(false).show(ui, |ui| {
            title(ui, "Find", &k);
            if tool(ui, &k, "Find the main function", "Jump to where the program's own code begins.", false) {
                acts.push(Act::FindMain);
            }
            if tool(ui, &k, "Find by text", "See every text in the program and the code that uses it.", false) {
                acts.push(Act::Tab(Tab::Text));
            }
            if tool(ui, &k, "Explain this function", "What it calls, which texts it uses, how it decides.", false) {
                if let Some(f) = self.names.rva(self.sel).and_then(|r| self.analysis.as_ref()?.func_at(r)) {
                    acts.push(Act::FuncInfo(f.start));
                }
            }
            if tool(ui, &k, "Program check-up", "Type, compiler, packed or not, what it is able to do.", false) {
                acts.push(Act::Checkup);
            }
            title(ui, "Watch it run", &k);
            let g = apis::group_index("message").unwrap();
            if tool(ui, &k, "Catch the next message box", "Stop right before a message appears and show who caused it.", s.api[g] == ApiMode::Stop) {
                acts.push(if s.api[g] == ApiMode::Stop { Act::Cmd(Cmd::SetApi(g, ApiMode::Off)) } else { Act::CatchMessages });
            }
            let logging = s.api.iter().filter(|a| **a == ApiMode::Log).count() >= 3;
            if tool(ui, &k, "Record what it does", "Files, registry, network and more, without stopping. The program runs slower.", logging) {
                acts.push(Act::LogEverything(!logging));
            }
            if tool(ui, &k, "Slow motion", "Step by itself about twice a second, so you can follow along.", self.slow.is_some()) {
                if s.state == State::Paused || self.slow.is_some() {
                    acts.push(Act::SlowMotion);
                } else {
                    self.say("Start the program first. Slow motion begins from where it is paused.", true);
                }
            }
            if tool(ui, &k, "Stay unnoticed", "Hide the usual signs of a debugger, for programs that refuse to run in one.", self.unnoticed) {
                self.unnoticed = !self.unnoticed;
                self.send_options();
                if self.unnoticed {
                    self.say("On from now. This hides the common signs, not all of them.", false);
                }
            }
            title(ui, "My changes", &k);
            if self.project.patches.is_empty() {
                ui.label(RichText::new("None yet. Right-click a line of code to change what it does.").size(12.5).color(k.dim));
            }
            let mut undo = None;
            for p in &self.project.patches {
                ui.horizontal(|ui| {
                    let at = self.names.base + p.rva as u64;
                    let t = format!("{} {}", self.names.place(at), p.what);
                    ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                        if ui.small_button("Undo").clicked() {
                            undo = Some(p.rva);
                        }
                        ui.with_layout(Layout::left_to_right(Align::Center), |ui| {
                            let c = if p.enabled { k.warn } else { k.faint };
                            if ui.add(egui::Label::new(RichText::new(t).color(c)).truncate().sense(Sense::click())).on_hover_text(if p.enabled { "Click to show it" } else { "Not active in this running program" }).clicked() {
                                acts.push(Act::Goto(at));
                            }
                        });
                    });
                });
            }
            if let Some(r) = undo {
                acts.push(Act::Undo(r));
            }
            if self.project.patches.iter().any(|p| p.enabled) && tool(ui, &k, "Save a changed copy…", "Makes a new .exe with these changes. The original stays as it is.", false) {
                acts.push(Act::SaveCopy);
            }
        });
    }

    fn functions(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let Some(a) = self.analysis.clone() else { return };
        ui.add(egui::TextEdit::singleline(&mut self.find_func).hint_text(RichText::new("Search functions").color(k.faint)).desired_width(f32::INFINITY).margin(Margin::symmetric(8, 5)));
        super::theme::tick(ui, &mut self.only_main, "Only what main can reach").on_hover_text("Hides most of the compiler's own helper functions");
        let q = self.find_func.to_lowercase();
        let main = a.main.as_ref().map(|m| m.rva);
        // Big programs have 100,000 functions; only sort again when something changed.
        let key = format!("{:p} {q} {} {:p}", a, self.only_main, self.names.user);
        if self.func_list.0 != key {
            let mut list: Vec<usize> = (0..a.funcs.len())
                .filter(|&i| {
                    let f = &a.funcs[i];
                    (!self.only_main || f.from_main) && !f.thunk && (q.is_empty() || self.names.user.get(&f.start).unwrap_or(&f.name).to_lowercase().contains(&q))
                })
                .collect();
            // Main first, then code we have the source of, then the rest in order.
            list.sort_by_key(|&i| (Some(a.funcs[i].start) != main, !a.funcs[i].has_source, !self.names.user.contains_key(&a.funcs[i].start), i));
            self.func_list = (key, Arc::new(list));
        }
        let list = self.func_list.1.clone();
        ui.label(RichText::new(format!("{} functions", list.len())).size(12.0).color(k.faint));
        let cur = self.names.rva(self.sel).and_then(|r| a.func_index(r));
        ScrollArea::vertical().auto_shrink(false).show_rows(ui, 24.0, list.len(), |ui, range| {
            ui.spacing_mut().item_spacing.y = 0.0;
            for &i in &list[range] {
                let f = &a.funcs[i];
                let name = self.names.user.get(&f.start).unwrap_or(&f.name);
                let (r, resp) = ui.allocate_exact_size(vec2(ui.available_width(), 24.0), Sense::click());
                if cur == Some(i) || resp.hovered() {
                    ui.painter().rect_filled(r, 5.0, if cur == Some(i) { k.raised } else { k.select });
                }
                let color = if Some(f.start) == main { k.accent } else if f.named || self.names.user.contains_key(&f.start) { k.text } else { k.dim };
                let size = f.end - f.start;
                let sr = ui.painter().text(r.right_center() - vec2(6.0, 0.0), Align2::RIGHT_CENTER, format!("{size}"), super::sans(11.5), k.faint);
                ui.painter().with_clip_rect(Rect::from_min_max(r.min, pos2(sr.left() - 6.0, r.bottom())).intersect(ui.clip_rect())).text(r.left_center() + vec2(8.0, 0.0), Align2::LEFT_CENTER, name, super::sans(13.5), color);
                let at = self.names.base + f.start as u64;
                if resp.clicked() {
                    acts.push(Act::Goto(at));
                }
                resp.on_hover_text(format!("{name}\n{size} bytes, called from {} place{}\nRight-click for more", f.callers, if f.callers == 1 { "" } else { "s" })).context_menu(|ui| {
                    for (t, act) in [("Explain this function", Act::FuncInfo(f.start)), ("Stop when it runs", Act::ToggleBp(at)), ("Who calls it?", Act::Refs(at)), ("Rename…", Act::Rename(f.start))] {
                        if ui.add(egui::Button::new(t).frame(false)).clicked() {
                            acts.push(act);
                            ui.close();
                        }
                    }
                });
            }
        });
    }

    fn texts(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let Some(a) = self.analysis.clone() else { return };
        ui.add(egui::TextEdit::singleline(&mut self.find_text).hint_text(RichText::new("Search, e.g. password").color(k.faint)).desired_width(f32::INFINITY).margin(Margin::symmetric(8, 5)));
        let q = self.find_text.to_lowercase();
        let key = format!("{:p} {q}", a);
        if self.text_list.0 != key {
            let list = (0..a.strings.len()).filter(|&i| if q.is_empty() { a.strings[i].uses > 0 } else { a.strings[i].text.to_lowercase().contains(&q) }).collect();
            self.text_list = (key, Arc::new(list));
        }
        let list = self.text_list.1.clone();
        let hint = if q.is_empty() { format!("{} texts used by the code", list.len()) } else { format!("{} match{}", list.len(), if list.len() == 1 { "" } else { "es" }) };
        ui.label(RichText::new(hint).size(12.0).color(k.faint));
        let picked = self.picked_text.and_then(|r| a.string_at(r)).cloned();
        let foot = if picked.is_some() { 190.0 } else { 0.0 };
        ScrollArea::vertical().auto_shrink(false).max_height((ui.available_height() - foot).max(80.0)).show_rows(ui, 23.0, list.len(), |ui, range| {
            ui.spacing_mut().item_spacing.y = 0.0;
            for t in list[range].iter().map(|&i| &a.strings[i]) {
                let (r, resp) = ui.allocate_exact_size(vec2(ui.available_width(), 23.0), Sense::click());
                let on = self.picked_text == Some(t.rva);
                if on || resp.hovered() {
                    ui.painter().rect_filled(r, 5.0, if on { k.raised } else { k.select });
                }
                ui.painter().with_clip_rect(r.intersect(ui.clip_rect())).text(r.left_center() + vec2(8.0, 0.0), Align2::LEFT_CENTER, one_line(&t.text, 120), super::sans(13.5), if t.uses > 0 { k.string } else { k.faint });
                if resp.clicked() {
                    self.picked_text = Some(t.rva);
                }
            }
        });
        if let Some(t) = picked {
            ui.separator();
            ScrollArea::vertical().id_salt("full").max_height(60.0).show(ui, |ui| {
                ui.add(egui::Label::new(RichText::new(one_line(&t.text, 600)).color(k.string)).wrap().selectable(true));
            });
            let n = a.refs(t.rva).len();
            if n == 0 {
                ui.label(RichText::new("No code uses this directly. It may be found through a table.").size(12.5).color(k.dim));
                if ui.button("Show in memory").clicked() {
                    acts.push(Act::Memory(self.names.base + t.rva as u64));
                }
                return;
            }
            ui.horizontal_wrapped(|ui| {
                let label = if n == 1 { "Show the code".to_string() } else { format!("Show the {n} places") };
                if ui.button(label).clicked() {
                    acts.push(if n == 1 { Act::Goto(self.names.base + a.refs(t.rva)[0].from as u64) } else { Act::Refs(self.names.base + t.rva as u64) });
                }
                if ui.button("Find the check before it").on_hover_text("Goes to the jump that decides whether this text is used").clicked() {
                    acts.push(Act::FindCheck(t.rva));
                }
                if ui.button("Stop when it is used").clicked() {
                    acts.push(Act::StopAtUses(t.rva));
                }
            });
        }
    }

    fn stops(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let s = self.names.s.clone();
        ScrollArea::vertical().auto_shrink(false).show(ui, |ui| {
            title(ui, "Lines you chose", &k);
            if s.bps.is_empty() {
                ui.label(RichText::new("None. Click left of a line of code, or press F2.").size(12.5).color(k.dim));
            }
            let main = self.main_name();
            for (i, b) in s.bps.iter().enumerate() {
                let at = if s.alive() { s.bp_addr(b) } else if b.module == main { Some(self.names.base + b.rva) } else { None };
                ui.horizontal(|ui| {
                    let mut on = b.enabled;
                    if super::theme::tick(ui, &mut on, "").on_hover_text("Switch off without removing").changed() {
                        acts.push(Act::Cmd(Cmd::EnableBreakpoint(i, on)));
                    }
                    ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                        if ui.small_button("Remove").clicked() {
                            acts.push(Act::Cmd(Cmd::RemoveBreakpoint(i)));
                        }
                        if b.hits > 0 {
                            ui.label(RichText::new(format!("{}×", b.hits)).color(k.dim)).on_hover_text("Times reached in this run");
                        }
                        ui.with_layout(Layout::left_to_right(Align::Center), |ui| {
                            let t = at.map(|a| self.names.place(a)).unwrap_or_else(|| format!("{} + {:X}", b.module, b.rva));
                            if ui.add(egui::Label::new(t).truncate().sense(Sense::click())).clicked() {
                                if let Some(a) = at {
                                    acts.push(Act::Goto(a));
                                }
                            }
                        });
                    });
                });
            }
            if !s.watches.is_empty() {
                title(ui, "Values you watch", &k);
                for (i, w) in s.watches.iter().enumerate() {
                    ui.horizontal(|ui| {
                        if ui.link(format!("{:X}", w.addr)).clicked() {
                            acts.push(Act::Memory(w.addr));
                        }
                        ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                            if ui.small_button("Remove").clicked() {
                                acts.push(Act::Cmd(Cmd::RemoveWatch(i)));
                            }
                            ui.with_layout(Layout::left_to_right(Align::Center), |ui| {
                                let text = RichText::new(format!("now {}", w.last)).color(k.dim);
                                ui.add(egui::Label::new(text).truncate()).on_hover_text(format!("{} bytes, now {}", w.size, explain::number(w.last as i64)));
                            });
                        });
                    });
                }
            }
            title(ui, "When the program…", &k);
            ui.label(RichText::new("Stop pauses it. Log only writes a line in Activity.").size(12.5).color(k.dim));
            ui.add_space(2.0);
            for (i, g) in apis::GROUPS.iter().enumerate() {
                let m = s.api[i];
                ui.horizontal(|ui| {
                    ui.add(egui::Label::new(g.title).truncate()).on_hover_text(g.tip);
                    ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                        ui.spacing_mut().item_spacing.x = 4.0;
                        ui.spacing_mut().button_padding = vec2(7.0, 2.0);
                        for (t, mode, c) in [("Log", ApiMode::Log, k.accent), ("Stop", ApiMode::Stop, k.stop)] {
                            let on = m == mode;
                            let b = egui::Button::new(RichText::new(t).size(12.5).color(if on { k.bg } else { k.dim })).fill(if on { c } else { k.raised }).min_size(vec2(38.0, 20.0));
                            if ui.add(b).on_hover_text(g.tip).clicked() {
                                acts.push(Act::Cmd(Cmd::SetApi(i, if on { ApiMode::Off } else { mode })));
                            }
                        }
                    });
                });
            }
        });
    }

    fn activity(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        ui.add(egui::TextEdit::singleline(&mut self.log_filter).hint_text(RichText::new("Filter").color(k.faint)).desired_width(f32::INFINITY).margin(Margin::symmetric(8, 5)));
        let q = self.log_filter.to_lowercase();
        let log = self.engine.shared.log.lock().unwrap();
        let list: Vec<&LogEntry> = log.iter().filter(|e| (self.settings.advanced || !matches!(e.kind, LogKind::Thread) && !(e.kind == LogKind::Library && !e.text.contains("(not part"))) && (q.is_empty() || e.text.to_lowercase().contains(&q))).collect();
        if list.is_empty() {
            ui.label(RichText::new("Nothing recorded yet. Turn on \"Record what it does\" in Tools, or a Log button in Stops, then run the program.").size(12.5).color(k.dim));
            return;
        }
        ScrollArea::vertical().auto_shrink(false).stick_to_bottom(true).show_rows(ui, 38.0, list.len(), |ui, range| {
            ui.spacing_mut().item_spacing.y = 0.0;
            for e in &list[range] {
                let (r, resp) = ui.allocate_exact_size(vec2(ui.available_width(), 38.0), Sense::click());
                if resp.hovered() {
                    ui.painter().rect_filled(r, 5.0, k.select);
                }
                let (head, color) = match e.kind {
                    LogKind::Api(g) => (apis::GROUPS[g].title, k.call),
                    LogKind::Library => ("Library", k.dim),
                    LogKind::Thread => ("Thread", k.dim),
                    LogKind::Message => ("Message", k.string),
                    LogKind::Error => ("Error", k.stop),
                    LogKind::Info => ("Program", k.accent),
                };
                let p = ui.painter().with_clip_rect(r.intersect(ui.clip_rect()));
                p.text(r.min + vec2(6.0, 3.0), Align2::LEFT_TOP, head, super::sans(12.0), color);
                p.text(r.right_top() + vec2(-6.0, 3.0), Align2::RIGHT_TOP, format!("{:.2} s", e.ms as f32 / 1000.0), super::sans(11.0), k.faint);
                p.text(r.min + vec2(6.0, 18.0), Align2::LEFT_TOP, &e.text, super::sans(13.0), k.text);
                let from = e.caller.map(|c| format!("\nFrom {}. Click to go there.", self.names.place(c))).unwrap_or_default();
                if resp.clicked() {
                    if let Some(c) = e.caller {
                        acts.push(Act::Goto(self.call_before(c)));
                    }
                }
                resp.on_hover_text(format!("{}{from}", e.text));
            }
        });
    }

    // ── Right side ──

    pub fn right(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let s = self.names.s.clone();
        let Some(p) = s.proc.clone() else { return };
        let adv = self.settings.advanced;
        ScrollArea::vertical().auto_shrink(false).show(ui, |ui| {
            // At the start of a function its inputs are still easy to find.
            let at_start = self.names.code(s.regs.ip).is_some();
            if at_start {
                title(ui, "What this function was given", &k);
                for i in 0..4usize {
                    let v = if p.is32 { p.read_ptr(s.regs.sp() + 4 + 4 * i as u64).unwrap_or(0) } else { s.regs.g[[1, 2, 8, 9][i]] };
                    self.value_row(ui, &format!("input {}", i + 1), v, false, None, acts);
                }
                ui.label(RichText::new("It may use fewer; the rest is left over from earlier.").size(11.5).color(k.faint));
            }
            title(ui, "Values (registers)", &k);
            let names: &[&str] = if p.is32 { &REG32 } else { &REG64 };
            let main: &[usize] = if p.is32 { &[0, 1, 2, 3, 6, 7] } else { &[0, 1, 2, 8, 9] };
            for &i in main {
                self.value_row(ui, names[i], s.regs.g[i], s.regs.g[i] != s.prev.g[i], Some(i), acts);
            }
            // Others only when they just changed, unless asked for.
            let rest: Vec<usize> = (0..names.len()).filter(|i| !main.contains(i)).collect();
            for &i in rest.iter().filter(|&&i| !adv && i != 4 && s.regs.g[i] != s.prev.g[i]) {
                self.value_row(ui, names[i], s.regs.g[i], true, Some(i), acts);
            }
            egui::CollapsingHeader::new(RichText::new("All registers").size(12.5).color(k.dim)).default_open(adv).show(ui, |ui| {
                for &i in &rest {
                    self.value_row(ui, names[i], s.regs.g[i], s.regs.g[i] != s.prev.g[i], Some(i), acts);
                }
                self.value_row(ui, if p.is32 { "eip" } else { "rip" }, s.regs.ip, false, Some(16), acts);
            });
            let used: Vec<usize> = (0..if p.is32 { 8 } else { 16 }).filter(|&i| s.regs.xmm[i] != 0).collect();
            if !used.is_empty() {
                egui::CollapsingHeader::new(RichText::new("Decimal numbers (xmm)").size(12.5).color(k.dim)).show(ui, |ui| {
                    for i in used {
                        let v = s.regs.xmm[i];
                        let c = if v != s.prev.xmm[i] { k.warn } else { k.text };
                        ui.label(RichText::new(format!("xmm{i}  {}  or  {}", f64::from_bits(v as u64), f32::from_bits(v as u32))).font(mono(12.0)).color(c));
                    }
                });
            }
            if adv {
                title(ui, "Flags (click to flip)", &k);
                ui.horizontal_wrapped(|ui| {
                    for (bit, n, tip) in [(6, "Zero", "Set when the last result was 0 or two values were equal"), (0, "Carry", "Set when an unsigned calculation wrapped around, or 'less than'"), (7, "Sign", "Set when the last result was negative"), (11, "Overflow", "Set when a signed result didn't fit"), (2, "Parity", "Rarely useful")] {
                        let on = s.regs.flags >> bit & 1 == 1;
                        if ui.add(egui::Button::new(RichText::new(format!("{n} {}", on as u8)).size(12.0)).fill(if on { k.here } else { k.raised })).on_hover_text(tip).clicked() {
                            acts.push(Act::Cmd(Cmd::SetFlags(s.regs.flags ^ 1 << bit)));
                        }
                    }
                });
            }

            title(ui, "How it got here", &k);
            let mut hidden = 0;
            for (i, &f) in s.frames.iter().enumerate() {
                let user = s.in_user_code(f);
                if !user && !adv && i > 0 {
                    hidden += 1;
                    continue;
                }
                let t = if i == 0 { format!("now in {}", self.names.place(f)) } else { format!("called from {}", self.names.place(f)) };
                let r = ui.add(egui::Label::new(RichText::new(t).color(if user { k.text } else { k.dim })).truncate().sense(Sense::click())).on_hover_text(format!("{f:X}\nClick to show"));
                if r.clicked() {
                    acts.push(Act::Goto(if i == 0 { f } else { self.call_before(f) }));
                }
            }
            if hidden > 0 {
                ui.label(RichText::new(format!("{hidden} step{} inside Windows not shown", if hidden == 1 { "" } else { "s" })).size(11.5).color(k.faint));
            }

            egui::CollapsingHeader::new(RichText::new("Stack").size(12.5).color(k.dim)).default_open(adv).show(ui, |ui| {
                let w = p.ptr_size() as u64;
                for i in 0..20u64 {
                    let a = s.regs.sp() + i * w;
                    let Some(v) = p.read_ptr(a) else { break };
                    self.value_row(ui, &format!("+{:X}", i * w), v, false, None, acts);
                }
            });
            if s.threads.len() > 1 {
                egui::CollapsingHeader::new(RichText::new(format!("Threads ({})", s.threads.len())).size(12.5).color(k.dim)).show(ui, |ui| {
                    for t in &s.threads {
                        if ui.selectable_label(t.tid == s.tid, format!("{}  {}", t.tid, self.names.place(t.ip))).clicked() {
                            acts.push(Act::Cmd(Cmd::SwitchThread(t.tid)));
                        }
                    }
                });
            }
        });
    }

    fn value_row(&self, ui: &mut egui::Ui, name: &str, v: u64, changed: bool, reg: Option<usize>, acts: &mut Vec<Act>) {
        let k = self.k;
        let hint = self.names.hint(v);
        let (r, resp) = ui.allocate_exact_size(vec2(ui.available_width(), 21.0), Sense::click());
        if resp.hovered() {
            ui.painter().rect_filled(r, 5.0, k.select);
        }
        let p = ui.painter().with_clip_rect(r.intersect(ui.clip_rect()));
        p.text(r.left_center() + vec2(4.0, 0.0), Align2::LEFT_CENTER, name, mono(13.0), k.dim);
        let x = if reg.is_some() { 40.0 } else { 62.0 };
        let vr = p.text(r.left_center() + vec2(x, 0.0), Align2::LEFT_CENTER, format!("{v:X}"), mono(13.0), if changed { k.warn } else { k.text });
        let small = if self.names.s.proc.as_ref().is_some_and(|p| p.is32) { v as u32 as i32 as i64 } else { v as i64 };
        let (t, c) = match &hint {
            Some((t, true)) => (t.clone(), k.string),
            Some((t, false)) => (t.clone(), k.call),
            // Decimal is what people count in; huge numbers are rarely meant as numbers.
            None if small.unsigned_abs() < 1 << 32 && !(0..10).contains(&small) => (format!("= {small}"), k.dim),
            None => (String::new(), k.dim),
        };
        p.text(pos2(vr.right() + 10.0, r.center().y), Align2::LEFT_CENTER, &t, super::sans(12.5), c);
        let mut tip = format!("{name} = {v:X}\nas a number: {small}");
        if let Some((t, _)) = &hint {
            tip += &format!("\n{t}");
        }
        if reg.is_some() {
            tip += &format!("\n\n{}", explain::register_help(name));
        }
        tip += if reg.is_some() { "\nClick to change, right-click for more" } else { "\nRight-click for more" };
        if resp.clicked() {
            match reg {
                Some(i) => acts.push(Act::EditReg(i)),
                None => acts.push(Act::Follow(v)),
            }
        }
        resp.on_hover_text(tip).context_menu(|ui| {
            let mut item = |t: &str, a: Act| {
                if ui.add(egui::Button::new(t).frame(false)).clicked() {
                    acts.push(a);
                    ui.close();
                }
            };
            item("Go to this address", Act::Follow(v));
            item("Show as memory", Act::Memory(v));
            item("Stop when the value it points to changes", Act::Cmd(Cmd::AddWatch(v, 4)));
            item("Copy", Act::Copy(format!("{v:X}")));
        });
    }

    // ── Memory ──

    pub fn memory_view(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let Some(mut top) = self.memory else { return };
        let names = self.names.clone();
        let patches = self.project.patches.clone();
        let reader = super::code::Reader { names: &names, patches: &patches };
        let live = names.s.alive();
        let sel = self.memory_sel;
        ui.horizontal(|ui| {
            ui.label(RichText::new("Memory").strong());
            let e = ui.add(egui::TextEdit::singleline(&mut self.memory_box).desired_width(150.0).font(mono(13.0)).vertical_align(Align::Center));
            if e.lost_focus() && ui.input(|i| i.key_pressed(egui::Key::Enter)) {
                if let Some(a) = parse_hex(&self.memory_box) {
                    top = a & !15;
                    self.memory_sel = a;
                }
            }
            let b = reader.read(sel, 8);
            let num = |n: usize| (b.len() >= n).then(|| b[..n].iter().rev().fold(0u64, |v, &x| v << 8 | x as u64));
            if let Some(v) = num(4) {
                ui.label(RichText::new(format!("at {sel:X}: byte {}, number {}", b[0], v as u32 as i32)).color(k.dim));
            }
            ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                if ui.button("Close").clicked() {
                    self.memory = None;
                }
            });
        });
        if live {
            ui.horizontal(|ui| {
                let e = ui.add(egui::TextEdit::singleline(&mut self.memory_edit).hint_text(RichText::new("Put a new number or \"text\" here").color(k.faint)).desired_width(210.0)).on_hover_text("Type a number (stored as 4 bytes), or text in quotes, and press Enter");
                if e.lost_focus() && ui.input(|i| i.key_pressed(egui::Key::Enter)) && !self.memory_edit.trim().is_empty() {
                    let t = self.memory_edit.trim().to_string();
                    let data = if let Some(s) = t.strip_prefix('"') {
                        Some(s.strip_suffix('"').unwrap_or(s).bytes().chain([0]).collect::<Vec<u8>>())
                    } else {
                        parse_value(&t).map(|v| (v as u32).to_le_bytes().to_vec())
                    };
                    match data {
                        Some(d) => {
                            acts.push(Act::Cmd(Cmd::Write(sel, d)));
                            self.memory_edit.clear();
                        }
                        None => self.say("Type a number like 42 or 0x2A, or text in quotes.", true),
                    }
                }
                if ui.button("Stop when this changes").on_hover_text("Pauses the program as soon as the 4 bytes here get a new value").clicked() {
                    acts.push(Act::Cmd(Cmd::AddWatch(sel, 4)));
                }
            });
        }
        if self.memory.is_none() {
            return;
        }
        let rect = ui.available_rect_before_wrap();
        let resp = ui.allocate_rect(rect, Sense::click());
        if resp.hovered() {
            let d = ui.input(|i| i.raw_scroll_delta.y);
            if d != 0.0 {
                top = top.saturating_add_signed((-d / 17.0) as i64 * 16);
            }
        }
        self.memory = Some(top);
        let rows = (rect.height() / 18.0) as usize;
        let data = reader.read(top, rows * 16);
        let p = ui.painter().with_clip_rect(rect);
        if data.is_empty() {
            p.text(rect.center(), Align2::CENTER_CENTER, "Nothing is stored at this address.", super::sans(14.0), k.dim);
            return;
        }
        let cw = 8.0;
        let x_hex = rect.left() + 130.0;
        let x_txt = x_hex + 16.0 * 3.0 * cw + 20.0;
        let mut hit = None;
        let mouse = resp.interact_pointer_pos().filter(|_| resp.clicked());
        for (r, line) in data.chunks(16).enumerate() {
            let y = rect.top() + r as f32 * 18.0 + 9.0;
            let a = top + r as u64 * 16;
            p.text(pos2(rect.left(), y), Align2::LEFT_CENTER, format!("{a:X}"), mono(12.5), k.faint);
            for (i, &b) in line.iter().enumerate() {
                let at = a + i as u64;
                let hx = x_hex + (i as f32 * 3.0 + if i >= 8 { 1.0 } else { 0.0 }) * cw;
                let tx = x_txt + i as f32 * cw;
                let hr = Rect::from_center_size(pos2(hx + cw, y), vec2(cw * 2.6, 18.0));
                let tr = Rect::from_center_size(pos2(tx + cw / 2.0, y), vec2(cw, 18.0));
                if at == sel {
                    p.rect_filled(hr, 3.0, k.here);
                    p.rect_filled(tr, 2.0, k.here);
                }
                if mouse.is_some_and(|m| hr.contains(m) || tr.contains(m)) {
                    hit = Some(at);
                }
                p.text(pos2(hx, y), Align2::LEFT_CENTER, format!("{b:02X}"), mono(13.0), if b == 0 { k.faint } else { k.text });
                let ch = if (0x20..0x7f).contains(&b) { b as char } else { '·' };
                p.text(pos2(tx, y), Align2::LEFT_CENTER, ch, mono(13.0), if ch == '·' { k.faint } else { k.string });
            }
        }
        if let Some(a) = hit {
            self.memory_sel = a;
            self.memory_box = format!("{a:X}");
        }
    }
}
