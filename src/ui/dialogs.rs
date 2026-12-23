//! Windows that open on top: start options, attach, check-up, function summary, help.

use super::{Act, App, Dialog};
use crate::analysis::RefKind;
use crate::apis;
use crate::engine::Cmd;
use crate::util::{one_line, parse_value};
use eframe::egui::{self, vec2, Align, Align2, Key, Layout, Margin, RichText, ScrollArea};
use iced_x86::FlowControl;

impl App {
    pub fn dialogs(&mut self, ctx: &egui::Context, acts: &mut Vec<Act>) {
        let Some(mut d) = self.dialog.take() else { return };
        let title = match &d {
            Dialog::Start { .. } => "Start options".to_string(),
            Dialog::Attach { .. } => "Programs running now".into(),
            Dialog::Checkup => "Program check-up".into(),
            Dialog::Function(r) => format!("About {}", self.names.func(*r).unwrap_or_default()),
            Dialog::Refs { title, .. } => format!("Who uses {title}"),
            Dialog::Rename { .. } => "Rename function".into(),
            Dialog::Note { .. } => "Note for this line".into(),
            Dialog::Reg { index, .. } => {
                let is32 = self.names.s.proc.as_ref().is_some_and(|p| p.is32);
                let n = if *index == 16 { "where it continues" } else if is32 { crate::engine::REG32[*index] } else { crate::engine::REG64[*index] };
                format!("Change {n}")
            }
            Dialog::Help => "Help".into(),
        };
        let mut open = true;
        let mut done = false;
        let focus = std::mem::take(&mut self.focus_dialog);
        let height = ctx.content_rect().height();
        egui::Window::new(title).id("dialog".into()).open(&mut open).collapsible(false).resizable(false).anchor(Align2::CENTER_CENTER, vec2(0.0, -20.0)).show(ctx, |ui| {
            ui.set_width(560.0);
            ui.set_max_height(height * 0.72);
            done = self.dialog_body(ui, &mut d, acts, focus);
        });
        if open && !done && self.dialog.is_none() {
            self.dialog = Some(d);
        }
    }

    /// One text box with OK. Returns the text when confirmed.
    fn ask(ui: &mut egui::Ui, text: &mut String, hint: &str, focus: bool) -> bool {
        let e = ui.add(egui::TextEdit::singleline(text).hint_text(RichText::new(hint).weak()).desired_width(f32::INFINITY).margin(Margin::symmetric(8, 6)));
        if focus {
            e.request_focus();
        }
        let enter = e.lost_focus() && ui.input(|i| i.key_pressed(Key::Enter));
        ui.add_space(4.0);
        ui.button("OK").clicked() || enter
    }

    fn dialog_body(&mut self, ui: &mut egui::Ui, d: &mut Dialog, acts: &mut Vec<Act>, focus: bool) -> bool {
        let k = self.k;
        let dim = |t: &str| RichText::new(t).color(k.dim).size(13.0);
        match d {
            Dialog::Start { args } => {
                ui.label("Arguments (text the program receives when it starts):");
                let ok = Self::ask(ui, args, "for example: -v file.txt", focus);
                super::theme::tick(ui, &mut self.settings.stop_at_main, "Stop at the main function");
                if ok {
                    self.args = args.clone();
                    if let Some(a) = &self.analysis {
                        self.settings.remember(&a.img.path.clone(), &self.args.clone());
                    }
                    self.say("Saved. Press Start to run with these options.", false);
                }
                ok
            }
            Dialog::Attach { list, filter, windows } => {
                ui.label(dim("Choose one to pause it and look inside. Letting go later leaves it running."));
                let e = ui.add(egui::TextEdit::singleline(filter).hint_text(RichText::new("Search").color(k.faint)).desired_width(f32::INFINITY).margin(Margin::symmetric(8, 6)));
                if focus {
                    e.request_focus();
                }
                super::theme::tick(ui, windows, "Also show programs that belong to Windows");
                if *windows {
                    ui.label(RichText::new("Careful: pausing some of these, such as explorer.exe, freezes the desktop.").color(k.warn).size(13.0));
                }
                let q = filter.to_lowercase();
                let mut picked = false;
                ScrollArea::vertical().max_height(400.0).auto_shrink([false, true]).show(ui, |ui| {
                    for p in list.iter().filter(|p| *windows || !p.windows).filter(|p| q.is_empty() || p.name.to_lowercase().contains(&q) || p.title.to_lowercase().contains(&q)) {
                        let t = if p.title.is_empty() { p.name.clone() } else { format!("{}  ({})", p.name, one_line(&p.title, 44)) };
                        ui.horizontal(|ui| {
                            ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                                if ui.button("Look inside").clicked() {
                                    acts.push(Act::Cmd(Cmd::Attach(p.pid)));
                                    picked = true;
                                }
                                ui.label(dim(if p.is32 { "32-bit" } else { "64-bit" }));
                                ui.with_layout(Layout::left_to_right(Align::Center), |ui| ui.add(egui::Label::new(t).truncate()).on_hover_text(format!("{}\nprocess number {}", p.path, p.pid)));
                            });
                        });
                    }
                });
                picked
            }
            Dialog::Checkup => {
                let Some(a) = self.analysis.clone() else { return true };
                ScrollArea::vertical().max_height(560.0).show(ui, |ui| {
                    ui.label(RichText::new(a.img.file_name()).size(17.0).strong());
                    for w in &a.report.warnings {
                        egui::Frame::new().fill(k.warn.gamma_multiply(0.14)).corner_radius(6).inner_margin(Margin::same(10)).show(ui, |ui| ui.label(w));
                    }
                    egui::Grid::new("facts").num_columns(2).spacing(vec2(18.0, 7.0)).show(ui, |ui| {
                        for f in &a.report.facts {
                            ui.label(dim(f.title));
                            ui.label(&f.value).on_hover_text(f.meaning);
                            ui.end_row();
                        }
                        if let Some(m) = &a.main {
                            ui.label(dim("Main function"));
                            if ui.link(self.names.func(m.rva).unwrap_or_default()).on_hover_text(&m.how).clicked() {
                                acts.push(Act::FindMain);
                            }
                            ui.end_row();
                        }
                    });
                    ui.add_space(8.0);
                    ui.label(RichText::new("What it is able to do").strong());
                    if a.report.abilities.is_empty() {
                        ui.label(dim("Nothing special stands out."));
                    }
                    for x in &a.report.abilities {
                        ui.horizontal(|ui| {
                            ui.label(x.title);
                            let t = x.apis.join(", ");
                            ui.add(egui::Label::new(dim(&t)).truncate()).on_hover_text(&t);
                        });
                    }
                    ui.add_space(4.0);
                    ui.label(dim("Based on the Windows functions it lists. Being able to do something is normal and doesn't mean it is harmful. Point at a line for more."));
                });
                false
            }
            Dialog::Function(rva) => {
                let Some(a) = self.analysis.clone() else { return true };
                let Some(f) = a.func_at(*rva).cloned() else {
                    ui.label("This address is not inside a function EasyDbg knows.");
                    return false;
                };
                let base = self.names.base;
                let body = a.body(&f);
                let jumps = body.iter().filter(|i| i.flow_control() == FlowControl::ConditionalBranch);
                let (mut loops, mut checks) = (0, 0);
                for j in jumps {
                    if j.near_branch_target() < j.ip() { loops += 1 } else { checks += 1 }
                }
                let calls_known: Vec<String> = {
                    let mut v: Vec<String> = body.iter().filter(|i| i.flow_control() == FlowControl::IndirectCall)
                        .filter_map(|i| a.img.va_to_rva(i.memory_displacement64()).and_then(|r| a.import_name(r)).map(|s| s.to_string())).collect();
                    v.sort();
                    v.dedup();
                    v
                };
                // References leaving this function, in order of appearance.
                let mut refs: Vec<_> = a.xrefs.iter().filter(|x| x.from >= f.start && x.from < f.end).collect();
                refs.sort_by_key(|x| x.from);
                let mut funcs: Vec<(u32, u32)> = vec![];
                let mut texts: Vec<(u32, String)> = vec![];
                for x in refs {
                    match x.kind {
                        RefKind::Call if !funcs.iter().any(|c| c.1 == x.to) => funcs.push((x.from, x.to)),
                        RefKind::Data => {
                            if let Some(t) = a.string_at(x.to) {
                                if texts.len() < 60 { texts.push((x.from, t.text.clone())) }
                            }
                        }
                        _ => {}
                    }
                }
                let size = match body.len() { 0..=15 => "a tiny", 16..=60 => "a small", 61..=250 => "a medium-sized", _ => "a large" };
                let n = |c: usize, one: &str, many: &str| if c == 1 { format!("1 {one}") } else { format!("{c} {many}") };
                ui.label(format!("It is {size} function: {}, {} and {}. It is called from {}.", n(body.len(), "instruction", "instructions"), n(checks, "decision", "decisions"), n(loops, "loop", "loops"), n(f.callers as usize, "place", "places")));
                ScrollArea::vertical().max_height(420.0).show(ui, |ui| {
                    if !calls_known.is_empty() {
                        ui.add_space(6.0);
                        ui.label(RichText::new("Windows and library functions it uses").strong());
                        for c in &calls_known {
                            ui.horizontal(|ui| {
                                ui.label(RichText::new(c).color(k.call));
                                ui.label(dim(apis::describe(c).unwrap_or("")));
                            });
                        }
                    }
                    if !funcs.is_empty() {
                        ui.add_space(6.0);
                        ui.label(RichText::new("Functions of this program it calls").strong());
                        ui.horizontal_wrapped(|ui| {
                            for (_, to) in funcs.iter().take(60) {
                                if ui.link(self.names.func(*to).unwrap_or_else(|| format!("{to:X}"))).clicked() {
                                    acts.push(Act::Goto(base + *to as u64));
                                }
                            }
                        });
                    }
                    if !texts.is_empty() {
                        ui.add_space(6.0);
                        ui.label(RichText::new("Texts it uses").strong());
                        for (from, t) in &texts {
                            if ui.add(egui::Button::new(RichText::new(one_line(t, 80)).color(k.string)).frame(false)).on_hover_text("Click to show where").clicked() {
                                acts.push(Act::Goto(base + *from as u64));
                            }
                        }
                    }
                    if calls_known.is_empty() && funcs.is_empty() && texts.is_empty() {
                        ui.label(dim("It calls nothing and uses no text, so it is probably pure calculation."));
                    }
                });
                ui.separator();
                ui.horizontal(|ui| {
                    if ui.button("Show the code").clicked() {
                        acts.push(Act::Goto(base + f.start as u64));
                    }
                    if ui.button("Stop when it runs").clicked() {
                        acts.push(Act::ToggleBp(base + f.start as u64));
                    }
                    if ui.button("Who calls it?").clicked() {
                        acts.push(Act::Refs(base + f.start as u64));
                    }
                    if ui.button("Rename…").clicked() {
                        acts.push(Act::Rename(f.start));
                    }
                });
                false
            }
            Dialog::Refs { list, .. } => {
                if list.is_empty() {
                    ui.label("Nothing in the program refers to it directly. It may be reached through a table or from Windows.");
                    return false;
                }
                ui.label(dim(&format!("{} place{}. Click one to go there.", list.len(), if list.len() == 1 { "" } else { "s" })));
                let reader = super::code::Reader { names: &self.names, patches: &self.project.patches };
                let mut go = None;
                ScrollArea::vertical().max_height(420.0).auto_shrink([false, true]).show_rows(ui, 24.0, list.len(), |ui, range| {
                    for &at in &list[range] {
                        let what = reader.decode(at).map(|i| super::code::describe(&i, None, &self.names)).unwrap_or_default();
                        ui.horizontal(|ui| {
                            if ui.link(self.names.place(at)).clicked() {
                                go = Some(at);
                            }
                            ui.add(egui::Label::new(dim(&what)).truncate());
                        });
                    }
                });
                if let Some(a) = go {
                    acts.push(Act::Goto(a));
                }
                go.is_some()
            }
            Dialog::Rename { rva, text } => {
                ui.label(dim("Giving functions names as you understand them is how people work out a program. Leave empty for the original name."));
                let ok = Self::ask(ui, text, "for example: check_password", focus);
                if ok {
                    let t = text.trim().to_string();
                    let original = self.analysis.as_ref().and_then(|a| a.func_at(*rva)).map(|f| f.name.clone());
                    if t.is_empty() || Some(&t) == original.as_ref() {
                        self.project.names.remove(rva);
                    } else {
                        self.project.names.insert(*rva, t);
                    }
                }
                ok
            }
            Dialog::Note { rva, text } => {
                let ok = Self::ask(ui, text, "What have you found out about this line?", focus);
                if ok {
                    if text.trim().is_empty() {
                        self.project.notes.remove(rva);
                    } else {
                        self.project.notes.insert(*rva, text.trim().to_string());
                    }
                }
                ok
            }
            Dialog::Reg { index, text } => {
                ui.label(dim("A normal number like 42, or 0x2A for hexadecimal."));
                if !Self::ask(ui, text, "", focus) {
                    return false;
                }
                match parse_value(text) {
                    Some(v) => {
                        acts.push(Act::Cmd(if *index == 16 { Cmd::SetIp(v) } else { Cmd::SetReg(*index, v) }));
                        true
                    }
                    None => {
                        self.say("That is not a number. Try 42 or 0x2A.", true);
                        self.focus_dialog = true;
                        false
                    }
                }
            }
            Dialog::Help => {
                ScrollArea::vertical().max_height(540.0).show(ui, |ui| {
                    ui.label(RichText::new("First steps").strong());
                    for t in [
                        "1.  Open a program. The code view shows its main function.",
                        "2.  Press Start. The program runs and stops at main.",
                        "3.  Press Step over (F8) again and again. The green line is what runs next; the words beside it say what it does.",
                        "4.  Click left of any line to make the program stop there, then press Continue.",
                    ] {
                        ui.label(t);
                    }
                    ui.add_space(8.0);
                    ui.label(RichText::new("Looking for where a message comes from?").strong());
                    ui.label("Open the Text tab, search for a word from the message, and press \"Find the check before it\".");
                    ui.add_space(8.0);
                    ui.label(RichText::new("Words you will meet").strong());
                    egui::Grid::new("words").num_columns(2).spacing(vec2(16.0, 5.0)).show(ui, |ui| {
                    for (a, b) in [
                        ("Register", "One of a few very fast storage places inside the processor, such as RAX or EAX."),
                        ("Stack", "Memory for a function's own values and for remembering where to return."),
                        ("Address", "A position in memory, written in hexadecimal (0-9 and A-F)."),
                        ("Call / Return", "Run another function / go back to whoever called."),
                        ("Compare and jump", "How programs decide: compare two values, then jump or carry on."),
                        ("Windows code", "Parts that belong to Windows. EasyDbg steps over them for you."),
                    ] {
                        ui.label(RichText::new(a).color(k.accent));
                        ui.scope(|ui| {
                            ui.set_max_width(400.0);
                            ui.add(egui::Label::new(b).wrap());
                        });
                        ui.end_row();
                    }
                    });
                    ui.add_space(8.0);
                    ui.label(RichText::new("Shortcuts").strong());
                    egui::Grid::new("keys").num_columns(4).spacing(vec2(16.0, 5.0)).show(ui, |ui| {
                        for row in [
                            ["F9", "Start / Continue", "F12", "Pause"],
                            ["F8", "Step over", "F7", "Step into"],
                            ["Ctrl+F9", "Finish function", "F4", "Run to selected line"],
                            ["F2", "Stop at this line", "Ctrl+F2", "Restart"],
                            ["Enter", "Follow a call or jump", "Esc", "Back"],
                            ["X", "Who uses this?", "N", "Rename function"],
                            [";", "Write a note", "Ctrl+G", "Go to name or address"],
                            ["Ctrl+O", "Open a program", "Ctrl+F", "Texts in the program"],
                            ["C", "Show or hide C code", "", ""],
                        ] {
                            for (i, t) in row.iter().enumerate() {
                                ui.label(if i % 2 == 0 { RichText::new(*t).color(k.accent) } else { RichText::new(*t) });
                            }
                            ui.end_row();
                        }
                    });
                });
                false
            }
        }
    }
}
