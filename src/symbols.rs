//! Function names and source lines from a .pdb file, through Windows' own dbghelp.dll.
//! Only looks next to the program (and where the compiler put it): never downloads anything.

use crate::util::{from_wide, wide};
use std::ffi::c_void;
use std::path::Path;
use std::sync::Mutex;
use windows_sys::Win32::System::Diagnostics::Debug::*;

/// dbghelp is not thread safe; every call in this program holds this lock.
pub static DBGHELP: Mutex<()> = Mutex::new(());

pub struct PdbInfo {
    /// (rva, size, name)
    pub funcs: Vec<(u32, u32, String)>,
    /// (rva, line, index into files), sorted by rva
    pub lines: Vec<(u32, u32, u32)>,
    pub files: Vec<String>,
}

struct Collect {
    base: u64,
    out: PdbInfo,
}

unsafe extern "system" fn on_symbol(info: *const SYMBOL_INFOW, _size: u32, ctx: *const c_void) -> i32 {
    let c = &mut *(ctx as *mut Collect);
    let s = &*info;
    // 5 = function with full debug info, 10 = public symbol (name only)
    let is_func = s.Tag == 5 || (s.Tag == 10 && s.Flags & 0x0040_0800 != 0);
    if is_func && s.Address >= c.base {
        let name = std::slice::from_raw_parts(s.Name.as_ptr(), s.NameLen as usize);
        c.out.funcs.push(((s.Address - c.base) as u32, s.Size, from_wide(name)));
    }
    1
}

unsafe extern "system" fn on_line(info: *const SRCCODEINFOW, ctx: *const c_void) -> i32 {
    let c = &mut *(ctx as *mut Collect);
    let l = &*info;
    // 0xf00f00 and 0xfeefee mark compiler-generated code with no real line.
    if l.LineNumber < 0xf0_0000 && l.Address >= c.base {
        let name = std::ptr::addr_of!(l.FileName).read_unaligned();
        let name = from_wide(&name);
        let idx = match c.out.files.last() {
            Some(f) if *f == name => c.out.files.len() - 1,
            _ => c.out.files.iter().position(|f| *f == name).unwrap_or_else(|| {
                c.out.files.push(name);
                c.out.files.len() - 1
            }),
        };
        c.out.lines.push(((l.Address - c.base) as u32, l.LineNumber, idx as u32));
    }
    1
}

pub fn load_pdb(path: &Path, base: u64, size: u32) -> Option<PdbInfo> {
    let _g = DBGHELP.lock().unwrap_or_else(|e| e.into_inner());
    unsafe {
        // Any unique non-process value works as a session id.
        let session = 0x0EA5_0D86usize as *mut c_void;
        SymSetOptions(SYMOPT_UNDNAME | SYMOPT_FAIL_CRITICAL_ERRORS | SYMOPT_NO_PROMPTS | SYMOPT_LOAD_LINES);
        let dir = wide(&path.parent()?.to_string_lossy());
        if SymInitializeW(session, dir.as_ptr(), 0) == 0 {
            return None;
        }
        let file = wide(&path.to_string_lossy());
        let m = SymLoadModuleExW(session, std::ptr::null_mut(), file.as_ptr(), std::ptr::null(), base, size, std::ptr::null(), 0);
        let mut result = None;
        if m != 0 {
            let mut info: IMAGEHLP_MODULEW64 = std::mem::zeroed();
            info.SizeOfStruct = std::mem::size_of::<IMAGEHLP_MODULEW64>() as u32;
            if SymGetModuleInfoW64(session, base, &mut info) != 0 && info.SymType == SymPdb {
                let mut c = Collect { base, out: PdbInfo { funcs: vec![], lines: vec![], files: vec![] } };
                let mask = wide("*");
                SymEnumSymbolsW(session, base, mask.as_ptr(), Some(on_symbol), &mut c as *mut _ as *const c_void);
                SymEnumLinesW(session, base, std::ptr::null(), std::ptr::null(), Some(on_line), &mut c as *mut _ as *const c_void);
                c.out.lines.sort();
                c.out.lines.dedup_by_key(|l| l.0);
                result = Some(c.out);
            }
        }
        SymCleanup(session);
        result
    }
}
