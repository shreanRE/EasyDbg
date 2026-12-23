//! Minimal PE reader. Lays the file out the way Windows would map it, so every
//! other part of the program can think in RVAs (offsets from the load address).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct Section {
    pub name: String,
    pub rva: u32,
    pub vsize: u32,
    pub raw: u32,
    pub raw_size: u32,
    pub exec: bool,
    pub write: bool,
}

#[derive(Clone, Debug)]
pub struct Import {
    pub dll: String,
    pub name: String,
    /// RVA of the import address table slot.
    pub iat: u32,
}

#[derive(Clone, Debug)]
pub struct Export {
    pub name: String,
    pub rva: u32,
    /// `Some("ntdll.RtlExitUserThread")` when the export only points to another DLL.
    pub forward: Option<String>,
}

pub struct Image {
    pub path: PathBuf,
    /// The file as it would look in memory (headers + sections at their RVAs).
    pub mem: Vec<u8>,
    pub is64: bool,
    pub is_dll: bool,
    pub gui: bool,
    pub base: u64,
    pub entry: u32,
    pub timestamp: u32,
    pub dll_chars: u16,
    pub sections: Vec<Section>,
    pub imports: Vec<Import>,
    pub import_at: HashMap<u32, usize>,
    pub exports: Vec<Export>,
    pub dirs: Vec<(u32, u32)>,
    pub coff_symbols: Vec<(u32, String)>,
    pub file_hash: u64,
    pub has_rich: bool,
}

pub const DIR_EXPORT: usize = 0;
pub const DIR_IMPORT: usize = 1;
pub const DIR_EXCEPTION: usize = 3;
pub const DIR_SECURITY: usize = 4;
pub const DIR_RELOC: usize = 5;
pub const DIR_TLS: usize = 9;
pub const DIR_DELAY: usize = 13;
pub const DIR_CLR: usize = 14;

pub fn r16(b: &[u8], o: usize) -> Option<u16> {
    Some(u16::from_le_bytes(b.get(o..o.checked_add(2)?)?.try_into().ok()?))
}
pub fn r32(b: &[u8], o: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(o..o.checked_add(4)?)?.try_into().ok()?))
}
pub fn r64(b: &[u8], o: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(o..o.checked_add(8)?)?.try_into().ok()?))
}
pub fn cstr(b: &[u8], o: usize, max: usize) -> Option<String> {
    let s = b.get(o..)?;
    let s = &s[..s.len().min(max)];
    let n = s.iter().position(|&c| c == 0).unwrap_or(s.len());
    Some(String::from_utf8_lossy(&s[..n]).into_owned())
}

pub fn fnv(data: &[u8]) -> u64 {
    data.iter()
        .fold(0xcbf29ce484222325, |h, &b| (h ^ b as u64).wrapping_mul(0x100000001b3))
}

impl Image {
    pub fn load(path: &Path) -> Result<Image, String> {
        let data = std::fs::read(path).map_err(|e| format!("Could not read the file: {e}"))?;
        Self::parse(path, &data)
    }

    pub fn parse(path: &Path, d: &[u8]) -> Result<Image, String> {
        let bad = || "This file is damaged or is not a Windows program.".to_string();
        if d.get(..2) != Some(b"MZ") {
            return Err("This is not a Windows program (.exe) file.".into());
        }
        let pe = r32(d, 0x3c).ok_or_else(bad)? as usize;
        if d.get(pe..pe.saturating_add(4)) != Some(b"PE\0\0") {
            return Err("This is an old DOS program or a damaged file; only 32-bit and 64-bit Windows programs are supported.".into());
        }
        let machine = r16(d, pe + 4).ok_or_else(bad)?;
        let nsec = r16(d, pe + 6).ok_or_else(bad)? as usize;
        let timestamp = r32(d, pe + 8).ok_or_else(bad)?;
        let sym_ptr = r32(d, pe + 12).ok_or_else(bad)? as usize;
        let nsym = r32(d, pe + 16).ok_or_else(bad)? as usize;
        let opt_size = r16(d, pe + 20).ok_or_else(bad)? as usize;
        let chars = r16(d, pe + 22).ok_or_else(bad)?;
        let opt = pe + 24;
        let is64 = match (machine, r16(d, opt)) {
            (0x8664, Some(0x20b)) => true,
            (0x14c, Some(0x10b)) => false,
            (0xaa64, _) => return Err("This is an ARM64 program. EasyDbg supports 64-bit (x64) and 32-bit (x86) programs.".into()),
            _ => return Err("Unsupported processor type. EasyDbg supports x64 and x86 programs.".into()),
        };
        let entry = r32(d, opt + 16).ok_or_else(bad)?;
        let base = if is64 { r64(d, opt + 24) } else { r32(d, opt + 28).map(u64::from) }.ok_or_else(bad)?;
        let size = r32(d, opt + 56).ok_or_else(bad)? as usize;
        let hdr_size = r32(d, opt + 60).ok_or_else(bad)? as usize;
        let subsystem = r16(d, opt + 68).ok_or_else(bad)?;
        let dll_chars = r16(d, opt + 70).ok_or_else(bad)?;
        if size == 0 || size > 0x6000_0000 {
            return Err(bad());
        }
        let (dirs_off, ndirs_off) = if is64 { (opt + 112, opt + 108) } else { (opt + 96, opt + 92) };
        let ndirs = r32(d, ndirs_off).unwrap_or(0).min(16) as usize;
        let mut dirs: Vec<(u32, u32)> = (0..ndirs)
            .map(|i| (r32(d, dirs_off + i * 8).unwrap_or(0), r32(d, dirs_off + i * 8 + 4).unwrap_or(0)))
            .collect();
        dirs.resize(16, (0, 0));

        let mut mem = vec![0u8; size];
        let h = hdr_size.min(d.len()).min(size);
        mem[..h].copy_from_slice(&d[..h]);

        let mut sections = Vec::new();
        for i in 0..nsec {
            let s = opt + opt_size + i * 40;
            let Some(raw_name) = d.get(s..s + 8) else { break };
            let mut name = cstr(raw_name, 0, 8).unwrap_or_default();
            // MinGW puts long section names in the COFF string table: "/123".
            if let Some(off) = name.strip_prefix('/').and_then(|n| n.parse::<usize>().ok()) {
                if let Some(long) = sym_ptr.checked_add(nsym * 18 + off).and_then(|o| cstr(d, o, 64)) {
                    if !long.is_empty() {
                        name = long;
                    }
                }
            }
            let g = |o| r32(d, s + o).unwrap_or(0);
            let (vsize, rva, raw_size, raw, ch) = (g(8), g(12), g(16), g(20), g(36));
            let vsize = if vsize == 0 { raw_size } else { vsize };
            let n = (raw_size.min(vsize) as usize)
                .min(d.len().saturating_sub(raw as usize))
                .min(size.saturating_sub(rva as usize));
            if n > 0 {
                mem[rva as usize..rva as usize + n].copy_from_slice(&d[raw as usize..raw as usize + n]);
            }
            sections.push(Section {
                name,
                rva,
                vsize: vsize.min((size as u32).saturating_sub(rva)),
                raw,
                raw_size,
                exec: ch & 0x2000_0020 != 0,
                write: ch & 0x8000_0000 != 0,
            });
        }

        let mut img = Image {
            path: path.to_path_buf(),
            mem,
            is64,
            is_dll: chars & 0x2000 != 0,
            gui: subsystem == 2,
            base,
            entry,
            timestamp,
            dll_chars,
            sections,
            imports: vec![],
            import_at: HashMap::new(),
            exports: vec![],
            dirs,
            coff_symbols: vec![],
            file_hash: fnv(d),
            has_rich: d.get(0x40..pe).is_some_and(|s| s.windows(4).any(|w| w == b"Rich")),
        };
        img.read_imports();
        img.read_delay_imports();
        img.import_at = img.imports.iter().enumerate().map(|(i, m)| (m.iat, i)).collect();
        img.exports = read_exports(&img.mem, img.dirs[DIR_EXPORT]);
        if sym_ptr != 0 && nsym != 0 {
            img.read_coff(d, sym_ptr, nsym);
        }
        Ok(img)
    }

    fn read_thunks(&mut self, dll: &str, names: u32, iat: u32) {
        let step = if self.is64 { 8 } else { 4 };
        for i in 0..20_000u32 {
            let o = names as usize + (i * step) as usize;
            let v = if self.is64 { r64(&self.mem, o) } else { r32(&self.mem, o).map(u64::from) };
            let Some(v) = v.filter(|&v| v != 0) else { break };
            let ordinal = v >> (if self.is64 { 63 } else { 31 }) & 1 == 1;
            let name = if ordinal {
                format!("#{}", v & 0xffff)
            } else {
                match cstr(&self.mem, (v as u32 as usize).saturating_add(2), 512) {
                    Some(n) if !n.is_empty() => n,
                    _ => break,
                }
            };
            self.imports.push(Import { dll: dll.to_string(), name, iat: iat + i * step });
        }
    }

    fn read_imports(&mut self) {
        let (rva, _) = self.dirs[DIR_IMPORT];
        if rva == 0 {
            return;
        }
        for i in 0..4096 {
            let o = rva as usize + i * 20;
            let (Some(orig), Some(name), Some(first)) =
                (r32(&self.mem, o), r32(&self.mem, o + 12), r32(&self.mem, o + 16))
            else {
                break;
            };
            if name == 0 || first == 0 {
                break;
            }
            let dll = cstr(&self.mem, name as usize, 260).unwrap_or_default();
            self.read_thunks(&dll, if orig != 0 { orig } else { first }, first);
        }
    }

    fn read_delay_imports(&mut self) {
        let (rva, _) = self.dirs[DIR_DELAY];
        if rva == 0 {
            return;
        }
        for i in 0..1024 {
            let o = rva as usize + i * 32;
            let g = |k| r32(&self.mem, o + k).unwrap_or(0);
            let (attr, name, iat, names) = (g(0), g(4), g(12), g(16));
            // Attribute bit 0 means "values are RVAs"; the ancient VA form is skipped.
            if name == 0 || attr & 1 == 0 {
                break;
            }
            let dll = cstr(&self.mem, name as usize, 260).unwrap_or_default();
            self.read_thunks(&dll, names, iat);
        }
    }

    fn read_coff(&mut self, d: &[u8], ptr: usize, n: usize) {
        let strings = ptr.saturating_add(n.saturating_mul(18));
        let mut i = 0;
        while i < n {
            let o = ptr + i * 18;
            let Some(e) = d.get(o..o + 18) else { break };
            let sec = r16(e, 12).unwrap() as i16;
            let ty = r16(e, 14).unwrap();
            let class = e[16];
            // Type 0x20 = function. Go leaves the type empty but marks symbols external.
            if sec > 0 && (class == 2 || class == 3) && (ty & 0x30 == 0x20 || (ty == 0 && class == 2)) {
                let name = if e[..4] == [0; 4] {
                    cstr(d, strings + r32(e, 4).unwrap() as usize, 1024)
                } else {
                    cstr(e, 0, 8)
                };
                if let (Some(name), Some(s)) = (name, self.sections.get(sec as usize - 1).filter(|s| s.exec)) {
                    self.coff_symbols.push((s.rva.wrapping_add(r32(e, 8).unwrap()), name));
                }
            }
            i += 1 + e[17] as usize;
        }
    }

    pub fn section_of(&self, rva: u32) -> Option<&Section> {
        self.sections.iter().find(|s| rva >= s.rva && rva - s.rva < s.vsize)
    }
    pub fn is_code(&self, rva: u32) -> bool {
        self.section_of(rva).is_some_and(|s| s.exec)
    }
    pub fn slice(&self, rva: u32, len: usize) -> &[u8] {
        let a = (rva as usize).min(self.mem.len());
        &self.mem[a..a.saturating_add(len).min(self.mem.len())]
    }
    pub fn to_file_offset(&self, rva: u32) -> Option<u32> {
        let s = self.section_of(rva)?;
        (rva - s.rva < s.raw_size).then(|| s.raw + rva - s.rva)
    }
    /// Turns an absolute address (as written in the file) into an RVA.
    pub fn va_to_rva(&self, va: u64) -> Option<u32> {
        let r = va.checked_sub(self.base)?;
        (r < self.mem.len() as u64).then_some(r as u32)
    }
    /// Original bytes as they look when the program is loaded at `base`.
    pub fn relocated(&self, rva: u32, len: usize, base: u64) -> Vec<u8> {
        let mut b = self.slice(rva, len).to_vec();
        let delta = base.wrapping_sub(self.base);
        let (dir, size) = self.dirs[DIR_RELOC];
        let mut o = dir;
        while delta != 0 && dir != 0 && o + 8 <= dir + size {
            let (Some(page), Some(n)) = (r32(&self.mem, o as usize), r32(&self.mem, o as usize + 4)) else { break };
            if n < 8 {
                break;
            }
            if page + 0x1008 > rva && page < rva + len as u32 {
                for e in (o + 8..o + n).step_by(2) {
                    let v = r16(&self.mem, e as usize).unwrap_or(0);
                    let w = match v >> 12 { 3 => 4, 10 => 8, _ => continue };
                    let at = page + (v & 0xfff) as u32;
                    let old = if w == 8 { r64(&self.mem, at as usize) } else { r32(&self.mem, at as usize).map(u64::from) };
                    for (k, x) in old.unwrap_or(0).wrapping_add(delta).to_le_bytes()[..w].iter().enumerate() {
                        if let Some(slot) = (at as usize + k).checked_sub(rva as usize).and_then(|i| b.get_mut(i)) {
                            *slot = *x;
                        }
                    }
                }
            }
            o += n;
        }
        b
    }
    pub fn is_dotnet(&self) -> bool {
        self.dirs[DIR_CLR].0 != 0
    }
    pub fn file_name(&self) -> String {
        self.path.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
    }
}

/// Reads only the export table of a DLL; much cheaper than a full `Image`.
pub fn exports_of_file(path: &Path) -> Vec<Export> {
    let Ok(d) = std::fs::read(path) else { return vec![] };
    Image::parse(path, &d).map(|i| i.exports).unwrap_or_default()
}

fn read_exports(mem: &[u8], (rva, size): (u32, u32)) -> Vec<Export> {
    let mut out = Vec::new();
    if rva == 0 {
        return out;
    }
    let o = rva as usize;
    let g = |k: usize| r32(mem, o + k).unwrap_or(0);
    let (nfuncs, nnames, funcs, names, ords) = (g(20), g(24), g(28) as usize, g(32) as usize, g(36) as usize);
    for i in 0..nnames.min(100_000) as usize {
        let (Some(np), Some(ord)) = (r32(mem, names + i * 4), r16(mem, ords + i * 2)) else { break };
        if ord as u32 >= nfuncs {
            continue;
        }
        let (Some(name), Some(f)) = (cstr(mem, np as usize, 1024), r32(mem, funcs + ord as usize * 4)) else { continue };
        if f == 0 {
            continue;
        }
        let forward = (f >= rva && f - rva < size).then(|| cstr(mem, f as usize, 256)).flatten();
        out.push(Export { name, rva: f, forward });
    }
    out.sort_by_key(|e| e.rva);
    out
}
