use eframe::egui::{self, Color32, CornerRadius, FontData, FontDefinitions, FontFamily, FontId, Stroke, TextStyle};
use std::sync::Arc;

#[derive(Clone, Copy)]
pub struct Colors {
    pub bg: Color32,
    pub panel: Color32,
    pub raised: Color32,
    pub line: Color32,
    pub text: Color32,
    pub dim: Color32,
    pub faint: Color32,
    pub accent: Color32,
    pub on_accent: Color32,
    pub stop: Color32,
    pub warn: Color32,
    pub good: Color32,
    pub call: Color32,
    pub jump: Color32,
    pub string: Color32,
    pub number: Color32,
    pub here: Color32,
    pub select: Color32,
}

const fn c(v: u32) -> Color32 {
    Color32::from_rgb((v >> 16) as u8, (v >> 8) as u8, v as u8)
}

pub const DARK: Colors = Colors {
    bg: c(0x15181E), panel: c(0x1B1F27), raised: c(0x272C37), line: c(0x2E3440), text: c(0xDDE1E8), dim: c(0x99A1B0), faint: c(0x667084),
    accent: c(0x4FC3A1), on_accent: c(0x0B1A15), stop: c(0xF0716A), warn: c(0xF2B45A), good: c(0x6FCF97),
    call: c(0x7DB4FF), jump: c(0xF2B45A), string: c(0x9BD48A), number: c(0xC9A8F5), here: c(0x1F3B35), select: c(0x262D3A),
};

pub const LIGHT: Colors = Colors {
    bg: c(0xFFFFFF), panel: c(0xF4F5F7), raised: c(0xE6E9EE), line: c(0xD6DAE1), text: c(0x1D2330), dim: c(0x566074), faint: c(0x868FA0),
    accent: c(0x0F7F62), on_accent: c(0xFFFFFF), stop: c(0xC93A33), warn: c(0x9A5B00), good: c(0x1F7A45),
    call: c(0x1F5FBF), jump: c(0x9A5B00), string: c(0x2E7D32), number: c(0x6F42C1), here: c(0xD8F3EA), select: c(0xEAF0F8),
};

pub fn mono(size: f32) -> FontId {
    FontId::new(size, FontFamily::Monospace)
}
pub fn sans(size: f32) -> FontId {
    FontId::new(size, FontFamily::Proportional)
}

/// Uses the fonts Windows already has; egui's built-in ones remain as fallback.
pub fn install_fonts(ctx: &egui::Context) {
    let dir = std::path::PathBuf::from(std::env::var_os("SystemRoot").unwrap_or_else(|| r"C:\Windows".into())).join("Fonts");
    let mut f = FontDefinitions::default();
    let mut add = |file: &str, family: FontFamily, first: bool| {
        if let Ok(b) = std::fs::read(dir.join(file)) {
            f.font_data.insert(file.into(), Arc::new(FontData::from_owned(b)));
            let list = f.families.entry(family).or_default();
            if first { list.insert(0, file.into()) } else { list.push(file.into()) }
        }
    };
    add("segoeui.ttf", FontFamily::Proportional, true);
    add("consola.ttf", FontFamily::Monospace, true);
    add("seguisym.ttf", FontFamily::Proportional, false);
    add("seguisym.ttf", FontFamily::Monospace, false);
    ctx.set_fonts(f);
}

pub fn apply(ctx: &egui::Context, dark: bool) -> Colors {
    let k = if dark { DARK } else { LIGHT };
    let mut s = egui::Style::default();
    s.text_styles = [
        (TextStyle::Heading, sans(19.0)),
        (TextStyle::Body, sans(14.0)),
        (TextStyle::Button, sans(14.0)),
        (TextStyle::Small, sans(12.0)),
        (TextStyle::Monospace, mono(13.5)),
    ]
    .into();
    s.spacing.item_spacing = egui::vec2(8.0, 6.0);
    s.spacing.button_padding = egui::vec2(10.0, 5.0);
    s.spacing.interact_size.y = 26.0;
    s.spacing.scroll = egui::style::ScrollStyle::solid();
    s.spacing.scroll.bar_width = 8.0;
    s.interaction.selectable_labels = false;
    s.interaction.tooltip_delay = 0.35;
    let mut v = if dark { egui::Visuals::dark() } else { egui::Visuals::light() };
    v.panel_fill = k.panel;
    v.window_fill = k.panel;
    v.window_stroke = Stroke::new(1.0, k.line);
    v.extreme_bg_color = k.bg;
    v.faint_bg_color = k.select;
    v.override_text_color = Some(k.text);
    v.hyperlink_color = k.call;
    v.selection.bg_fill = k.accent.gamma_multiply(0.35);
    v.selection.stroke = Stroke::new(1.0, k.text);
    v.widgets.noninteractive.bg_stroke = Stroke::new(1.0, k.line);
    v.widgets.noninteractive.fg_stroke = Stroke::new(1.0, k.text);
    for (w, fill) in [(&mut v.widgets.inactive, k.raised), (&mut v.widgets.hovered, k.line), (&mut v.widgets.active, k.line), (&mut v.widgets.open, k.raised)] {
        w.bg_fill = fill;
        w.weak_bg_fill = fill;
        w.bg_stroke = Stroke::NONE;
        w.fg_stroke = Stroke::new(1.0, k.text);
        w.corner_radius = CornerRadius::same(6);
        w.expansion = 0.0;
    }
    v.widgets.inactive.bg_stroke = Stroke::new(1.0, k.line);
    v.widgets.hovered.bg_stroke = Stroke::new(1.0, k.faint);
    v.window_corner_radius = CornerRadius::same(10);
    v.menu_corner_radius = CornerRadius::same(8);
    s.visuals = v;
    ctx.set_theme(if dark { egui::Theme::Dark } else { egui::Theme::Light });
    ctx.set_style_of(egui::Theme::Dark, s.clone());
    ctx.set_style_of(egui::Theme::Light, s);
    k
}

/// A tick box with an outline that can be seen on every background.
pub fn tick(ui: &mut egui::Ui, on: &mut bool, text: &str) -> egui::Response {
    ui.scope(|ui| {
        let w = &mut ui.visuals_mut().widgets;
        w.inactive.bg_stroke = Stroke::new(1.0, w.hovered.bg_stroke.color);
        ui.checkbox(on, text)
    })
    .inner
}
