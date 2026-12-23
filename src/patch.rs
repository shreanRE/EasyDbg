//! One-click changes to the program's code, and saving them to a new file.

use crate::analysis::{Analysis, Func};
use crate::engine::same_file;
use crate::pe::{self, Image};
use iced_x86::{FlowControl, Instruction, Mnemonic};
use std::path::Path;

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Patch {
    pub rva: u32,
    pub old: Vec<u8>,
    pub new: Vec<u8>,
    pub what: String,
    pub enabled: bool,
}

pub fn never_jump(i: &Instruction) -> Option<Vec<u8>> {
    (i.flow_control() == FlowControl::ConditionalBranch).then(|| vec![0x90; i.len()])
}

pub fn always_jump(i: &Instruction, bytes: &[u8]) -> Option<Vec<u8>> {
    if i.flow_control() != FlowControl::ConditionalBranch {
        return None;
    }
    let mut b = bytes.get(..i.len())?.to_vec();
    let n = b.len();
    if n >= 6 && b[n - 6] == 0x0f && b[n - 5] & 0xf0 == 0x80 {
        // Two-byte jump: same distance, because the jump still ends at the same place.
        b[n - 6] = 0x90;
        b[n - 5] = 0xe9;
    } else if n >= 2 {
        b[n - 2] = 0xeb;
        b[..n - 2].fill(0x90);
    }
    Some(b)
}

pub fn invert_jump(i: &Instruction, bytes: &[u8]) -> Option<Vec<u8>> {
    let mut b = bytes.get(..i.len())?.to_vec();
    let n = b.len();
    if n >= 6 && b[n - 6] == 0x0f && b[n - 5] & 0xf0 == 0x80 {
        b[n - 5] ^= 1;
    } else if n >= 2 && b[n - 2] & 0xf0 == 0x70 {
        b[n - 2] ^= 1;
    } else {
        return None;
    }
    Some(b)
}

/// Code that makes a function return `value` at once.
pub fn return_value(a: &Analysis, f: &Func, value: u32) -> Option<Vec<u8>> {
    let mut b = vec![0xb8];
    b.extend(value.to_le_bytes());
    // 32-bit functions may have to clean up their arguments; copy how this one does it.
    let body = if a.img.is64 { vec![] } else { a.body(f) };
    let pops = match body.iter().find(|i| i.mnemonic() == Mnemonic::Ret) {
        Some(r) if r.op_count() > 0 => r.immediate16(),
        Some(_) => 0,
        None if a.img.is64 => 0,
        None => return None,
    };
    if pops > 0 {
        b.push(0xc2);
        b.extend(pops.to_le_bytes());
    } else {
        b.push(0xc3);
    }
    (b.len() as u32 <= f.end - f.start).then_some(b)
}

/// Writes a changed copy. The original file is never touched.
pub fn save_copy(img: &Image, patches: &[Patch], out: &Path) -> Result<(), String> {
    if same_file(&img.path, out) {
        return Err("Choose a different name. The original program is never overwritten.".into());
    }
    let mut d = std::fs::read(&img.path).map_err(|e| format!("Could not read the original: {e}"))?;
    if pe::fnv(&d) != img.file_hash {
        return Err("The program file has changed since it was opened. Open it again first.".into());
    }
    let ranges: Vec<(u32, u32)> = patches.iter().filter(|p| p.enabled).map(|p| (p.rva, p.rva + p.new.len() as u32)).collect();
    for p in patches.iter().filter(|p| p.enabled) {
        for (i, b) in p.new.iter().enumerate() {
            let o = img.to_file_offset(p.rva + i as u32).ok_or("A change lies in memory that is not stored in the file, so it cannot be saved.")?;
            *d.get_mut(o as usize).ok_or("The program file is damaged.")? = *b;
        }
    }
    // When Windows moves a program it rewrites addresses inside the code. Switch that
    // off where we replaced the code, or it would damage the new instructions.
    let (rva, size) = img.dirs[pe::DIR_RELOC];
    let mut o = rva;
    while rva != 0 && o + 8 <= rva + size {
        let (Some(page), Some(len)) = (pe::r32(&img.mem, o as usize), pe::r32(&img.mem, o as usize + 4)) else { break };
        if len < 8 {
            break;
        }
        for e in (o + 8..o + len).step_by(2) {
            let v = pe::r16(&img.mem, e as usize).unwrap_or(0);
            let at = page + (v & 0xfff) as u32;
            let w = if v >> 12 == 10 { 8 } else { 4 };
            if v >> 12 != 0 && ranges.iter().any(|r| at < r.1 && at + w > r.0) {
                if let Some(f) = img.to_file_offset(e) {
                    d[f as usize..f as usize + 2].copy_from_slice(&[0, 0]);
                }
            }
        }
        o += len;
    }
    // The old checksum and signature no longer fit the file.
    let opt = pe::r32(&d, 0x3c).unwrap() as usize + 24;
    d[opt + 64..opt + 68].fill(0);
    let dirs = opt + if img.is64 { 112 } else { 96 };
    if img.dirs[pe::DIR_SECURITY].0 != 0 {
        d[dirs + pe::DIR_SECURITY * 8..dirs + pe::DIR_SECURITY * 8 + 8].fill(0);
    }
    std::fs::write(out, d).map_err(|e| format!("Could not save: {e}"))
}
