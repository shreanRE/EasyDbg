//! Finds a human name for any address.

use crate::analysis::Analysis;
use crate::engine::Snapshot;
use crate::util::{one_line, text_at};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Clone)]
pub struct Names {
    pub a: Option<Arc<Analysis>>,
    pub s: Arc<Snapshot>,
    pub user: Arc<BTreeMap<u32, String>>,
    /// Where the program is loaded (or would like to be, while it isn't running).
    pub base: u64,
    /// DLLs that have been studied, and where they are loaded.
    pub libs: Arc<Vec<(u64, Arc<Analysis>)>>,
}

impl Names {
    pub fn rva(&self, addr: u64) -> Option<u32> {
        let a = self.a.as_ref()?;
        let r = addr.checked_sub(self.base)?;
        (r < a.img.mem.len() as u64).then_some(r as u32)
    }

    /// The program or studied DLL an address belongs to, and the position inside it.
    pub fn unit(&self, addr: u64) -> Option<(&Arc<Analysis>, u32)> {
        if let Some(r) = self.rva(addr) { return Some((self.a.as_ref()?, r)); }
        self.libs.iter().find_map(|(b, a)| { let r = addr.checked_sub(*b)?; (r < a.img.mem.len() as u64).then_some((a, r as u32)) })
    }
    /// The imported function whose address is kept here.
    pub fn import(&self, addr: u64) -> Option<String> { let (a, r) = self.unit(addr)?; a.import_name(r).map(|s| s.to_string()) }

    /// Name of code that starts exactly here.
    pub fn code(&self, addr: u64) -> Option<String> {
        if let Some(r) = self.rva(addr) {
            return self.user.get(&r).cloned().or_else(|| self.a.as_ref()?.names.get(&r).cloned()).or_else(|| {
                let f = self.a.as_ref()?.func_at(r)?;
                (f.start == r).then(|| f.name.clone())
            });
        }
        let m = self.s.module_at(addr)?;
        let export = m.export_near(addr).filter(|e| e.1 == 0).map(|e| e.0.to_string());
        export.or_else(|| { let (a, r) = self.unit(addr)?; a.func_at(r).filter(|f| f.start == r).map(|f| f.name.clone()) })
    }

    pub fn func(&self, rva: u32) -> Option<String> {
        let f = self.a.as_ref()?.func_at(rva)?;
        Some(self.user.get(&f.start).cloned().unwrap_or_else(|| f.name.clone()))
    }

    pub fn text(&self, addr: u64) -> Option<String> {
        self.unit(addr).and_then(|(a, r)| a.string_at(r).map(|t| t.text.clone()))
    }

    /// Any name: imported function, code, or text. Used inside instructions.
    pub fn any(&self, addr: u64, quoted: impl Fn(&str) -> String) -> Option<String> {
        if let Some(r) = self.rva(addr) {
            if let Some(n) = self.user.get(&r) {
                return Some(n.clone());
            }
            if let Some(i) = self.a.as_ref()?.import_name(r) {
                return Some(i.to_string());
            }
        }
        if self.rva(addr).is_none() { if let Some(n) = self.import(addr) { return Some(n); } }
        self.code(addr).or_else(|| self.text(addr).map(|t| quoted(&t)))
    }

    /// Describes any code address: "main", "main + 1A", "MessageBoxW in user32.dll".
    pub fn place(&self, addr: u64) -> String {
        if let Some(r) = self.rva(addr) {
            if let (Some(n), Some(f)) = (self.func(r), self.a.as_ref().and_then(|a| a.func_at(r))) {
                return if r == f.start { n } else { format!("{n} + {:X}", r - f.start) };
            }
        }
        // Inside a studied DLL we know which function it is, not only the nearest shared name.
        if let (Some(m), Some((a, r))) = (self.s.module_at(addr), self.unit(addr)) {
            if let Some(f) = a.func_at(r) { return format!("{} in {}", f.name, m.name); }
        }
        match self.s.module_at(addr) {
            Some(m) => match m.export_near(addr).filter(|e| e.1 < 0x2000) {
                Some((n, _)) => format!("{n} in {}", m.name),
                None => m.name.clone(),
            },
            None => format!("{addr:X}"),
        }
    }

    /// A short hint about what a value is: text it points to, function, or a plain number.
    pub fn hint(&self, v: u64) -> Option<(String, bool)> {
        if v < 0x10000 {
            return None;
        }
        if let Some(n) = self.code(v) {
            return Some((n, false));
        }
        let p = self.s.proc.as_ref()?;
        let look = |a: u64| text_at(&p.read(a, 256), 3).map(|t| format!("\"{}\"", one_line(&t.0, 60)));
        if let Some(t) = look(v) {
            return Some((t, true));
        }
        if self.s.module_at(v).is_some() {
            return Some((self.place(v), false));
        }
        // One step further: a pointer to a text.
        let q = p.read_ptr(v).filter(|&q| q > 0x10000)?;
        look(q).map(|t| (format!("→ {t}"), true))
    }
}
