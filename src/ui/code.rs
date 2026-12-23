//! The code view: one instruction per line, with plain-language notes.

use super::names::Names;
use super::theme::{mono, sans, Colors};
use super::{Act, App};
use crate::analysis::{data_ref, Analysis};
use crate::apis;
use crate::engine::{Cmd, Snapshot, State};
use crate::explain;
use crate::patch;
use crate::util::one_line;
use eframe::egui::{self, pos2, text::LayoutJob, vec2, Align2, Color32, Rect, Sense, Stroke, TextFormat};
use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Formatter, FormatterOutput, FormatterTextKind, Instruction, IntelFormatter, MemorySizeOptions, Mnemonic, OpKind,
    SymbolResolver, SymbolResult,
};
use std::sync::Arc;

pub const ROW: f32 = 21.0;
const HEAD: f32 = 40.0;

pub enum Row {
    Head { addr: u64 },
    Source { line: u32, text: String },
    Code { ins: Instruction, prev: Option<Instruction> },
    Data { addr: u64, byte: u8 },
}

/// Reads code either from the live program or, before it starts, from the file.
pub struct Reader<'a> {
    pub names: &'a Names,
    pub patches: &'a [patch::Patch],
}

impl Reader<'_> {
    pub fn is64(&self) -> bool {
        match (&self.names.s.proc, &self.names.a) {
            (Some(p), _) => !p.is32,
            (_, Some(a)) => a.img.is64,
            _ => true,
        }
    }
    pub fn read(&self, addr: u64, len: usize) -> Vec<u8> {
        if let Some(p) = &self.names.s.proc {
            return p.read(addr, len);
        }
        let (Some(a), Some(r)) = (&self.names.a, self.names.rva(addr)) else { return vec![] };
        let mut b = a.img.slice(r, len).to_vec();
        for p in self.patches.iter().filter(|p| p.enabled) {
            for (i, x) in p.new.iter().enumerate() {
                if let Some(s) = (p.rva as usize + i).checked_sub(r as usize).and_then(|o| b.get_mut(o)) {
                    *s = *x;
                }
            }
        }
        b
    }
    pub fn decode(&self, addr: u64) -> Option<Instruction> {
        let b = self.read(addr, 16);
        let mut d = Decoder::with_ip(if self.is64() { 64 } else { 32 }, &b, addr, DecoderOptions::NONE);
        d.can_decode().then(|| d.decode()).filter(|i| !i.is_invalid())
    }

    /// Up to `n` instructions that come before `addr`.
    pub fn before(&self, addr: u64, n: usize) -> Vec<Instruction> {
        let mut start = addr.saturating_sub(16 * n as u64 + 32);
        if let Some((a, r)) = self.names.unit(addr) {
            // Known function starts guarantee we read in step.
            let mut i = a.funcs.partition_point(|f| f.start < r);
            while i > 0 {
                let f = &a.funcs[i - 1];
                let s = addr - r as u64 + f.start as u64;
                if addr - s > 0x4000 {
                    break;
                }
                start = s;
                if addr - s > 16 * n as u64 {
                    break;
                }
                i -= 1;
            }
        }
        for skip in 0..16 {
            let s = start + skip;
            let b = self.read(s, (addr - s) as usize + 15);
            let out: Vec<Instruction> = Decoder::with_ip(if self.is64() { 64 } else { 32 }, &b, s, DecoderOptions::NONE).into_iter().take_while(|i| i.ip() < addr).collect();
            if out.last().is_some_and(|i| i.next_ip() == addr) || skip == 15 {
                let mut out: Vec<Instruction> = out.into_iter().filter(|i| !self.is_padding(i)).collect();
                let k = out.len().saturating_sub(n);
                return out.split_off(k);
            }
        }
        vec![]
    }

    /// Filler between functions; hidden to keep the view calm.
    fn is_padding(&self, i: &Instruction) -> bool {
        let filler = i.is_invalid() || matches!(i.mnemonic(), Mnemonic::Int3 | Mnemonic::Nop) || (i.mnemonic() == Mnemonic::Add && i.len() == 2 && i.op0_kind() == OpKind::Memory);
        filler && self.names.unit(i.ip()).is_some_and(|(a, r)| a.img.is_code(r) && a.func_at(r).is_none())
    }

    pub fn rows(&self, top: u64, height: f32) -> Vec<Row> {
        let mut rows = vec![];
        let mut y = 0.0;
        let bytes = self.read(top, (height / ROW) as usize * 16 + 512);
        let mut d = Decoder::with_ip(if self.is64() { 64 } else { 32 }, &bytes, top, DecoderOptions::NONE);
        let mut prev = self.before(top, 1).pop();
        while y < height && d.can_decode() {
            let addr = d.ip();
            let i = d.decode();
            if self.is_padding(&i) {
                prev = None;
                continue;
            }
            if let Some((a, r)) = self.names.unit(addr) {
                if a.funcs.binary_search_by_key(&r, |f| f.start).is_ok() {
                    rows.push(Row::Head { addr });
                    y += HEAD;
                }
                if let Some((file, line)) = a.line_at(r) {
                    if let Some(t) = a.source_text(file, line).map(str::trim).filter(|t| !t.is_empty()) {
                        rows.push(Row::Source { line, text: t.to_string() });
                        y += ROW;
                    }
                }
            }
            if i.is_invalid() {
                let o = (addr - top) as usize;
                rows.push(Row::Data { addr, byte: bytes[o] });
                let _ = d.set_position(o + 1);
                d.set_ip(addr + 1);
                prev = None;
            } else {
                rows.push(Row::Code { ins: i, prev });
                prev = Some(i);
            }
            y += ROW;
        }
        rows
    }
}

struct Resolver(Names);
impl SymbolResolver for Resolver {
    fn symbol(&mut self, _: &Instruction, _: u32, _: Option<u32>, address: u64, _: u32) -> Option<SymbolResult<'_>> {
        if address < 0x10000 {
            return None;
        }
        let n = self.0.any(address, |t| format!("\"{}\"", one_line(t, 40)))?;
        Some(SymbolResult::with_string(address, n))
    }
}

struct Colored<'a> {
    job: LayoutJob,
    k: &'a Colors,
    base: Option<Color32>,
    size: f32,
}
impl Colored<'_> {
    fn add(&mut self, t: &str, c: Color32) {
        self.job.append(t, 0.0, TextFormat { font_id: mono(self.size), color: c, ..Default::default() });
    }
}
impl FormatterOutput for Colored<'_> {
    fn write(&mut self, t: &str, kind: FormatterTextKind) {
        use FormatterTextKind::*;
        let c = match kind {
            Mnemonic | Prefix => self.base.unwrap_or(self.k.text),
            Number => self.k.number,
            Function | FunctionAddress | LabelAddress | Label | Data => {
                if t.starts_with('"') { self.k.string } else { self.k.call }
            }
            Register => self.k.text,
            Keyword | Punctuation | Operator => self.k.dim,
            _ => self.k.text,
        };
        self.add(t, c);
    }
}

pub fn formatter(names: &Names) -> IntelFormatter {
    let mut f = IntelFormatter::with_options(Some(Box::new(Resolver(names.clone()))), None);
    let o = f.options_mut();
    o.set_space_after_operand_separator(true);
    o.set_uppercase_hex(true);
    o.set_hex_prefix("0x");
    o.set_hex_suffix("");
    o.set_leading_zeros(false);
    o.set_branch_leading_zeros(false);
    o.set_small_hex_numbers_in_decimal(true);
    o.set_memory_size_options(MemorySizeOptions::Minimal);
    o.set_show_branch_size(false);
    o.set_rip_relative_addresses(false);
    o.set_first_operand_char_index(7);
    f
}

fn pretty(f: &mut IntelFormatter, i: &Instruction, n: &Names, k: &Colors) -> LayoutJob {
    let base = match i.flow_control() {
        FlowControl::Call | FlowControl::IndirectCall => Some(k.call),
        FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch | FlowControl::IndirectBranch => Some(k.jump),
        FlowControl::Return => Some(k.stop),
        _ => None,
    };
    let mut out = Colored { job: LayoutJob::default(), k, base, size: 13.5 };
    // "call [MessageBoxW]" reads better as "call MessageBoxW".
    if matches!(i.flow_control(), FlowControl::IndirectCall | FlowControl::IndirectBranch) && i.op0_kind() == OpKind::Memory {
        let import = n.import(i.memory_displacement64());
        if let Some(name) = import {
            out.add(if i.flow_control() == FlowControl::IndirectCall { "call   " } else { "jmp    " }, base.unwrap());
            out.add(&name, k.call);
            return out.job;
        }
    }
    f.format(i, &mut out);
    out.job.wrap.max_rows = 1;
    out.job
}

/// Where an instruction leads: call/jump target or the data it mentions.
pub fn target(i: &Instruction, n: &Names) -> Option<u64> {
    if i.is_call_near() || i.is_jmp_short_or_near() || i.flow_control() == FlowControl::ConditionalBranch {
        return Some(i.near_branch_target());
    }
    let a = n.a.as_ref()?;
    if n.base == a.img.base {
        return data_ref(&a.img, i).map(|r| n.base + r as u64);
    }
    // Same check with live addresses.
    for op in 0..i.op_count() {
        let v = match i.op_kind(op) {
            OpKind::Memory => i.memory_displacement64(),
            OpKind::Immediate32 | OpKind::Immediate64 | OpKind::Immediate32to64 => i.immediate(op),
            _ => continue,
        };
        if n.unit(v).is_some_and(|(_, r)| r >= 0x400) {
            return Some(v);
        }
    }
    None
}

/// What the current values mean for the instruction about to run.
fn live_note(i: &Instruction, s: &Snapshot, n: &Names) -> Option<(String, bool)> {
    let p = s.proc.as_ref()?;
    let read = |a: u64, l: usize| p.read(a, l);
    if let Some(j) = explain::will_jump(i, &s.regs) {
        return Some((if j { "will jump".into() } else { "will not jump".into() }, j));
    }
    let v = |op| explain::operand_value(i, op, &s.regs, &read);
    let show = |v: u64| n.hint(v).map(|h| h.0).unwrap_or_else(|| if v < 10 { format!("{v}") } else { format!("{v} (0x{v:X})") });
    match i.mnemonic() {
        Mnemonic::Cmp => {
            let (a, b) = (v(0)?, v(1)?);
            Some((format!("now: {} and {}{}", show(a), show(b), if a == b { ", equal" } else { ", different" }), a == b))
        }
        Mnemonic::Test => v(0).map(|a| (format!("now: {}", show(a)), a != 0)),
        Mnemonic::Mov | Mnemonic::Movzx | Mnemonic::Movsx | Mnemonic::Movsxd | Mnemonic::Push if !explain::is_imm(i.op_kind(i.op_count().min(2) - 1)) => {
            v(if i.mnemonic() == Mnemonic::Push { 0 } else { 1 }).map(|a| (format!("now: {}", show(a)), true))
        }
        _ => None,
    }
}

impl App {
    /// Scrolls so that `addr` is on screen, with some lines above it.
    pub fn reveal(&mut self, addr: u64) {
        if self.visible.0 <= addr && addr < self.visible.1 && self.visible.1 != 0 {
            return;
        }
        let names = self.names.clone();
        let r = Reader { names: &names, patches: &self.project.patches };
        self.top = r.before(addr, 6).first().map(|i| i.ip()).unwrap_or(addr);
        // Don't start in the previous function when the target is a function start.
        if let Some((r, f)) = names.unit(addr).and_then(|(a, r)| Some((r, a.func_at(r)?))) {
            self.top = self.top.max(addr - r as u64 + f.start as u64);
        }
        self.visible = (0, 0);
    }

    pub fn scroll_code(&mut self, lines: i32) {
        let names = self.names.clone();
        let r = Reader { names: &names, patches: &self.project.patches };
        if lines < 0 {
            if let Some(i) = r.before(self.top, (-lines) as usize).first() {
                self.top = i.ip();
            }
        } else {
            let rows = r.rows(self.top, ROW * (lines as f32 + 6.0) + HEAD * lines as f32);
            let next: Vec<u64> = rows.iter().filter_map(|x| match x { Row::Code { ins, .. } => Some(ins.ip()), Row::Data { addr, .. } => Some(*addr), _ => None }).collect();
            if let Some(a) = next.get(lines as usize) {
                self.top = *a;
            }
        }
    }

    pub fn code_view(&mut self, ui: &mut egui::Ui, acts: &mut Vec<Act>) {
        let k = self.k;
        let rect = ui.available_rect_before_wrap();
        let bg = ui.interact(rect, ui.id().with("code"), Sense::click());
        ui.painter().rect_filled(rect, 0.0, k.bg);

        if bg.hovered() || ui.rect_contains_pointer(rect) {
            let d = ui.input(|i| i.smooth_scroll_delta.y);
            self.scroll_rest -= d / ROW;
            let n = self.scroll_rest.trunc() as i32;
            if n != 0 {
                self.scroll_rest -= n as f32;
                self.scroll_code(n.clamp(-60, 60));
            }
        }
        self.scrollbar(ui, rect);

        let names = self.names.clone();
        let reader = Reader { names: &names, patches: &self.project.patches };
        let rows = reader.rows(self.top, rect.height());
        if rows.is_empty() {
            ui.painter().text(rect.center(), Align2::CENTER_CENTER, "There is nothing stored at this address.", sans(15.0), k.dim);
            return;
        }
        let paused = names.s.state == State::Paused;
        let ip = paused.then_some(names.s.regs.ip);
        let bps: Vec<(u64, bool)> = self.bp_addrs();
        let group: std::collections::HashSet<u64> = if self.settings.c_code { { let b = self.c.base(); self.c.group.iter().map(|r| b + *r as u64).collect() } } else { Default::default() };
        let mut fmt = formatter(&names);
        let advanced = self.settings.advanced;
        let x_dot = rect.left() + 14.0;
        let x_arrow = rect.left() + 26.0;
        let x_addr = rect.left() + 62.0;
        let x_bytes = x_addr + if reader.is64() { 112.0 } else { 76.0 };
        let x_code = if advanced { x_bytes + 150.0 } else { x_bytes };
        let right = rect.right() - 16.0;
        // With little room the explanation moves into a tooltip.
        let tight = right - x_code < 430.0;
        let x_note = if tight { right } else { (x_code + 330.0).min(x_code + (right - x_code) * 0.5) };

        let painter = ui.painter().with_clip_rect(rect);
        let mut y = rect.top() + 4.0;
        let mut place: Vec<(u64, f32)> = vec![];
        let mut arrow = None;
        let mut last = self.top;
        for row in &rows {
            match row {
                Row::Head { addr } => {
                    let (a, r) = names.unit(*addr).unwrap();
                    let f = a.func_at(r).unwrap();
                    let own = names.rva(*addr).is_some();
                    let is_main = own && a.main.as_ref().is_some_and(|m| m.rva == r);
                    let base = y + HEAD - 8.0;
                    painter.line_segment([pos2(rect.left() + 26.0, y + 6.0), pos2(right, y + 6.0)], Stroke::new(1.0, k.line));
                    let t = painter.text(pos2(x_addr, base), Align2::LEFT_BOTTOM, if own { names.func(r).unwrap() } else { f.name.clone() }, sans(16.0), if is_main { k.accent } else { k.text });
                    let mut info = vec![];
                    if is_main {
                        info.push("the program's own code starts here".to_string());
                    }
                    if f.thunk {
                        info.push("only passes the call on".into());
                    }
                    if !own { if let Some(m) = names.s.module_at(*addr) { info.push(format!("in {}", m.name)); } }
                    info.push(match f.callers { 0 => "no direct callers".into(), 1 => "called from 1 place".into(), n => format!("called from {n} places") });
                    let ir = painter.text(pos2(t.right() + 12.0, base - 1.0), Align2::LEFT_BOTTOM, info.join("  ·  "), sans(12.5), k.dim);
                    let resp = ui.interact(t.union(ir), ui.id().with(("head", addr)), Sense::click());
                    let resp = if own { resp.on_hover_text("Click to see what this function does") } else { resp };
                    if resp.clicked() && own {
                        acts.push(Act::FuncInfo(f.start));
                    }
                    y += HEAD;
                    continue;
                }
                Row::Source { line, text } => {
                    painter.text(pos2(x_addr, y + ROW / 2.0), Align2::LEFT_CENTER, format!("line {line}"), sans(12.0), k.faint);
                    painter.text(pos2(x_code, y + ROW / 2.0), Align2::LEFT_CENTER, one_line(text, 110), mono(13.0), k.good);
                    y += ROW;
                    continue;
                }
                _ => {}
            }
            let addr = match row { Row::Code { ins, .. } => ins.ip(), Row::Data { addr, .. } => *addr, _ => unreachable!() };
            let line = Rect::from_min_size(pos2(rect.left(), y), vec2(rect.width() - 12.0, ROW));
            let resp = ui.interact(line, ui.id().with(("row", addr)), Sense::click());
            let here = ip == Some(addr);
            if here {
                painter.rect_filled(line, 0.0, k.here);
                painter.rect_filled(Rect::from_min_size(line.min, vec2(3.0, ROW)), 0.0, k.accent);
            } else if self.sel == addr {
                painter.rect_filled(line, 0.0, k.select);
            } else if resp.hovered() {
                painter.rect_filled(line, 0.0, k.select.gamma_multiply(0.5));
            } else if group.contains(&addr) {
                painter.rect_filled(line, 0.0, k.select.gamma_multiply(0.45));
            }
            // Everything that belongs to the same line of C.
            if group.contains(&addr) && !here { painter.rect_filled(Rect::from_min_size(line.min, vec2(3.0, ROW)), 0.0, k.faint); }
            let mid = y + ROW / 2.0;
            place.push((addr, mid));
            last = addr + 1;

            // Breakpoint dot: click the margin to add or remove.
            let dot = Rect::from_center_size(pos2(x_dot, mid), vec2(22.0, ROW));
            let dr = ui.interact(dot, ui.id().with(("dot", addr)), Sense::click());
            match bps.iter().find(|b| b.0 == addr) {
                Some((_, true)) => _ = painter.circle_filled(pos2(x_dot, mid), 5.0, k.stop),
                Some(_) => _ = painter.circle_stroke(pos2(x_dot, mid), 4.5, Stroke::new(1.5, k.stop)),
                None if dr.hovered() => _ = painter.circle_stroke(pos2(x_dot, mid), 4.5, Stroke::new(1.0, k.faint)),
                _ => {}
            }
            if dr.clicked() {
                acts.push(Act::ToggleBp(addr));
            }
            painter.text(pos2(x_addr, mid), Align2::LEFT_CENTER, format!("{addr:X}"), mono(12.5), if here { k.accent } else { k.faint });

            let Row::Code { ins, prev } = row else {
                if let Row::Data { byte, .. } = row {
                    painter.text(pos2(x_code, mid), Align2::LEFT_CENTER, format!("(data) {byte:02X}"), mono(13.0), k.faint);
                }
                y += ROW;
                continue;
            };
            if advanced {
                let b: Vec<String> = reader.read(addr, ins.len()).iter().map(|b| format!("{b:02X}")).collect();
                let t = if b.len() > 7 { format!("{}…", b[..7].join(" ")) } else { b.join(" ") };
                painter.text(pos2(x_bytes, mid), Align2::LEFT_CENTER, t, mono(12.0), k.faint);
            }
            let job = pretty(&mut fmt, ins, &names, &k);
            let g = painter.layout_job(job);
            let code_w = g.size().x;
            let code_clip = Rect::from_min_max(pos2(x_code, y), pos2(x_note - if tight { 0.0 } else { 8.0 }, y + ROW));
            painter.with_clip_rect(code_clip.intersect(rect)).galley(pos2(x_code, mid - g.size().y / 2.0), g, k.text);

            // Notes, most personal first.
            let rva = names.rva(addr);
            // With little room, what matters most follows right behind the instruction.
            let mut x = if tight { x_code + code_w + 14.0 } else { x_note };
            let pill = |text: &str, c: Color32, x: &mut f32| {
                let g = painter.layout_no_wrap(text.into(), sans(12.0), c);
                let r = Rect::from_min_size(pos2(*x, y + 2.0), vec2(g.size().x + 12.0, ROW - 4.0));
                painter.rect_filled(r, 4.0, c.gamma_multiply(0.16));
                painter.galley(pos2(*x + 6.0, mid - g.size().y / 2.0), g, c);
                *x = r.right() + 8.0;
            };
            if let Some(p) = rva.and_then(|r| self.project.patches.iter().find(|p| p.enabled && p.rva <= r && r < p.rva + p.new.len() as u32)) {
                pill(if p.rva == rva.unwrap() { &p.what } else { "changed" }, k.warn, &mut x);
            }
            if here {
                if let Some((t, yes)) = live_note(ins, &names.s, &names) {
                    pill(&one_line(&t, 80), if yes { k.accent } else { k.warn }, &mut x);
                }
            }
            let clip = Rect::from_min_max(pos2(x, y), pos2(right, y + ROW)).intersect(rect);
            let note = rva.and_then(|r| self.project.notes.get(&r));
            let (text, color) = match note {
                Some(n) => (n.clone(), k.warn),
                None if self.settings.explain => (describe(ins, prev.as_ref(), &names), k.dim),
                None => (auto_comment(ins, &names), k.string),
            };
            let nr = if tight && note.is_none() { Rect::NOTHING } else { painter.with_clip_rect(clip).text(pos2(x, mid - 1.5), Align2::LEFT_CENTER, &text, sans(13.0), color) };
            let resp = if (tight && !text.is_empty() || nr.right() > right) && resp.hovered() { resp.on_hover_text(&text) } else { resp };

            let is_jump = matches!(ins.flow_control(), FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch) && !ins.is_jmp_far();
            if is_jump {
                let up = ins.near_branch_target() < addr;
                painter.text(pos2(x_arrow + 22.0, mid), Align2::CENTER_CENTER, if up { "↑" } else { "↓" }, sans(12.0), k.faint);
                if (here || self.sel == addr) && arrow.is_none_or(|(a, _, _)| a != self.sel) {
                    let on = if here { explain::will_jump(ins, &names.s.regs).unwrap_or(true) } else { true };
                    arrow = Some((addr, ins.near_branch_target(), on));
                }
            }

            if resp.clicked() {
                self.sel = addr;
                ui.memory_mut(|m| if let Some(f) = m.focused() { m.surrender_focus(f) });
            }
            if resp.secondary_clicked() {
                self.sel = addr;
            }
            if resp.double_clicked() {
                if let Some(t) = target(ins, &names) {
                    acts.push(Act::Follow(t));
                }
            }
            resp.context_menu(|ui| self.row_menu(ui, ins, &names, paused, acts));
            y += ROW;
        }
        // Only the jump you are looking at gets an arrow; the rest would be noise.
        if let Some((from, to, on)) = arrow {
            let find = |a: u64| place.iter().find(|p| p.0 == a).map(|p| p.1);
            if let Some(y0) = find(from) {
                let y1 = find(to).unwrap_or(if to < from { rect.top() } else { rect.bottom() });
                let st = Stroke::new(1.5, if on { k.accent } else { k.faint });
                painter.line_segment([pos2(x_arrow + 14.0, y0), pos2(x_arrow + 4.0, y0)], st);
                painter.line_segment([pos2(x_arrow + 4.0, y0), pos2(x_arrow + 4.0, y1)], st);
                if find(to).is_some() {
                    painter.arrow(pos2(x_arrow + 4.0, y1), vec2(26.0, 0.0), st);
                }
            }
        }
        #[cfg(test)]
        { self.rows = place.clone(); }
        let shown = place.iter().rev().find(|p| p.1 + ROW * 1.5 < rect.bottom()).map(|p| p.0 + 1).unwrap_or(last);
        self.visible = (place.first().map(|p| p.0).unwrap_or(self.top), shown);
    }

    fn scrollbar(&mut self, ui: &mut egui::Ui, rect: Rect) {
        let names = &self.names;
        // Covers the code section around the current position, or the whole DLL.
        let (lo, hi) = match (names.rva(self.top), &names.a) {
            (Some(r), Some(a)) => match a.img.section_of(r) {
                Some(s) => (names.base + s.rva as u64, names.base + (s.rva + s.vsize) as u64),
                None => return,
            },
            _ => match names.s.module_at(self.top) {
                Some(m) => (m.base, m.base + m.size),
                None => return,
            },
        };
        let track = Rect::from_min_max(pos2(rect.right() - 11.0, rect.top() + 2.0), pos2(rect.right() - 3.0, rect.bottom() - 2.0));
        let resp = ui.interact(track, ui.id().with("codebar"), Sense::click_and_drag());
        let h = 36.0;
        let room = track.height() - h;
        if resp.dragged() || resp.clicked() {
            if let Some(p) = resp.interact_pointer_pos() {
                let t = ((p.y - track.top() - h / 2.0) / room).clamp(0.0, 1.0);
                let want = lo + ((hi - lo) as f64 * t as f64) as u64;
                let r = Reader { names, patches: &self.project.patches };
                // Snap to an instruction so the text stays readable.
                self.top = r.before(want, 1).first().map(|i| i.next_ip()).unwrap_or(want).min(hi - 1);
            }
        }
        let t = (self.top - lo) as f32 / (hi - lo).max(1) as f32;
        let knob = Rect::from_min_size(pos2(track.left(), track.top() + room * t.clamp(0.0, 1.0)), vec2(track.width(), h));
        ui.painter().rect_filled(knob, 4.0, if resp.hovered() || resp.dragged() { self.k.faint } else { self.k.line });
    }

    fn row_menu(&self, ui: &mut egui::Ui, i: &Instruction, n: &Names, paused: bool, acts: &mut Vec<Act>) {
        let addr = i.ip();
        let rva = n.rva(addr);
        let mut item = |ui: &mut egui::Ui, text: &str, key: &str, act: Act| {
            if ui.add(egui::Button::new(text).shortcut_text(key).frame(false).min_size(vec2(270.0, 24.0))).clicked() {
                acts.push(act);
                ui.close();
            }
        };
        let has_bp = self.bp_addrs().iter().any(|b| b.0 == addr);
        item(ui, if has_bp { "Don't stop here any more" } else { "Stop here" }, "F2", Act::ToggleBp(addr));
        if paused {
            item(ui, "Run to here", "F4", Act::Cmd(Cmd::RunTo(addr)));
            item(ui, "Continue from here instead (skip ahead or back)", "", Act::Cmd(Cmd::SetIp(addr)));
        }
        if let Some(t) = target(i, n) {
            item(ui, &format!("Go to {}", one_line(&n.any(t, |s| format!("\"{s}\"")).unwrap_or_else(|| format!("{t:X}")), 30)), "Enter", Act::Follow(t));
        }
        ui.separator();
        if let Some(r) = rva {
            let a: &Arc<Analysis> = n.a.as_ref().unwrap();
            if i.flow_control() == FlowControl::ConditionalBranch {
                if paused && n.s.regs.ip == addr {
                    if let Some(f) = explain::flip_jump(i, n.s.regs.flags) {
                        item(ui, "Go the other way, just this once", "", Act::Cmd(Cmd::SetFlags(f)));
                    }
                }
                let b = a.img.slice(r, i.len()).to_vec();
                let fresh = !self.project.patches.iter().any(|p| p.enabled && p.rva == r);
                if fresh {
                    if let Some(x) = patch::always_jump(i, &b) {
                        item(ui, "Always jump", "", Act::Patch { rva: r, new: x, what: "always jumps".into() });
                    }
                    if let Some(x) = patch::never_jump(i) {
                        item(ui, "Never jump", "", Act::Patch { rva: r, new: x, what: "never jumps".into() });
                    }
                    if let Some(x) = patch::invert_jump(i, &b) {
                        item(ui, "Jump in the opposite case", "", Act::Patch { rva: r, new: x, what: "opposite jump".into() });
                    }
                }
            } else {
                item(ui, "Remove this instruction", "", Act::Patch { rva: r, new: vec![0x90; i.len()], what: "removed".into() });
            }
            if let Some(f) = a.func_at(r) {
                if f.start == r {
                    for v in [0u32, 1] {
                        if let Some(b) = patch::return_value(a, f, v) {
                            let s = if v == 0 { "Make this function always answer 0 (no)" } else { "Make this function always answer 1 (yes)" };
                            item(ui, s, "", Act::Patch { rva: r, new: b, what: format!("always answers {v}") });
                        }
                    }
                }
            }
            if self.project.patches.iter().any(|p| p.enabled && p.rva <= r && r < p.rva + p.new.len() as u32) {
                item(ui, "Undo the change here", "", Act::Undo(r));
            }
            ui.separator();
            item(ui, "What does this function do?", "", Act::FuncInfo(a.func_at(r).map(|f| f.start).unwrap_or(r)));
            item(ui, "Who uses this?", "X", Act::Refs(addr));
            item(ui, "Write a note…", ";", Act::EditNote(r));
            item(ui, "Rename this function…", "N", Act::Rename(a.func_at(r).map(|f| f.start).unwrap_or(r)));
        }
        item(ui, "Show as memory", "", Act::Memory(addr));
        let text = {
            let mut s = String::new();
            formatter(n).format(i, &mut s);
            format!("{addr:X}  {s}")
        };
        item(ui, "Copy this line", "", Act::Copy(text));
    }
}

pub fn describe(i: &Instruction, prev: Option<&Instruction>, n: &Names) -> String {
    let name = |a: u64| n.any(a, |t| format!("the text \"{}\"", one_line(t, 60)));
    let mut s = explain::explain(i, prev, &name);
    if matches!(i.flow_control(), FlowControl::Call | FlowControl::IndirectCall) {
        if let Some(d) = called_name(i, n).and_then(|c| apis::describe(&c)) {
            s = format!("{s}: {d}");
        }
    }
    s
}

pub fn called_name(i: &Instruction, n: &Names) -> Option<String> {
    let t = if i.is_call_near() { i.near_branch_target() } else { i.memory_displacement64() };
    n.any(t, |_| String::new()).filter(|s| !s.is_empty())
}

/// With explanations off: only text and well-known functions get a comment.
fn auto_comment(i: &Instruction, n: &Names) -> String {
    if let Some(t) = target(i, n).and_then(|t| n.text(t)) {
        return format!("\"{}\"", one_line(&t, 80));
    }
    called_name(i, n).filter(|_| matches!(i.flow_control(), FlowControl::Call | FlowControl::IndirectCall)).and_then(|c| apis::describe(&c)).unwrap_or("").to_string()
}
