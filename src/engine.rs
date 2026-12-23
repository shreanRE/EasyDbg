//! The debug engine. One thread owns the debugged program (Windows requires that
//! all debug calls come from the same thread) and talks to the UI through
//! `Cmd` messages in one direction and a published `Snapshot` in the other.

use crate::apis::{self, Arg};
use crate::pe::{self, Export};
use crate::symbols::DBGHELP;
use crate::util::{from_wide, one_line, wide};
use iced_x86::{Code, Decoder, DecoderOptions, FlowControl, Instruction};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::c_void;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::time::Instant;
use windows_sys::Win32::Foundation::*;
use windows_sys::Win32::Storage::FileSystem::GetFinalPathNameByHandleW;
use windows_sys::Win32::System::Diagnostics::Debug::*;
use windows_sys::Win32::System::Memory::{VirtualProtectEx, PAGE_EXECUTE_READWRITE};
use windows_sys::Win32::System::Threading::*;

const EXC_BREAKPOINT: u32 = 0x8000_0003;
const EXC_SINGLE_STEP: u32 = 0x8000_0004;
const WX86_SINGLE_STEP: u32 = 0x4000_001E;
const WX86_BREAKPOINT: u32 = 0x4000_001F;
const CONTINUE: i32 = 0x0001_0002;
const NOT_HANDLED: i32 = 0x8001_0001u32 as i32;
const TRAP_FLAG: u64 = 0x100;

// ───────────────────────────── Data shared with the UI ─────────────────────────────

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Regs {
    /// rax rcx rdx rbx rsp rbp rsi rdi r8 … r15
    pub g: [u64; 16],
    pub ip: u64,
    pub flags: u64,
    pub xmm: [u128; 16],
}

pub const REG64: [&str; 16] = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];
pub const REG32: [&str; 8] = ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"];

impl Regs {
    pub fn sp(&self) -> u64 {
        self.g[4]
    }
}

/// The debugged process, as seen by any thread that wants to read its memory.
pub struct Process {
    handle: usize,
    pub pid: u32,
    pub is32: bool,
    /// Breakpoint addresses and the original byte underneath.
    planted: Mutex<HashMap<u64, u8>>,
}

impl Drop for Process {
    fn drop(&mut self) {
        unsafe { CloseHandle(self.handle as HANDLE) };
    }
}

impl Process {
    fn h(&self) -> HANDLE {
        self.handle as HANDLE
    }
    pub fn ptr_size(&self) -> usize {
        if self.is32 { 4 } else { 8 }
    }

    fn read_raw(&self, addr: u64, buf: &mut [u8]) -> usize {
        let mut done = 0;
        while done < buf.len() {
            let a = addr.wrapping_add(done as u64);
            // First try everything, then page by page so we get as much as exists.
            let want = if done == 0 { buf.len() } else { ((0x1000 - (a & 0xfff)) as usize).min(buf.len() - done) };
            let mut n = 0usize;
            let ok = unsafe { ReadProcessMemory(self.h(), a as *const c_void, buf[done..].as_mut_ptr() as *mut c_void, want, &mut n) };
            if ok != 0 && n > 0 {
                done += n;
                continue;
            }
            if done == 0 {
                let first = ((0x1000 - (a & 0xfff)) as usize).min(buf.len());
                let ok = unsafe { ReadProcessMemory(self.h(), a as *const c_void, buf.as_mut_ptr() as *mut c_void, first, &mut n) };
                if ok != 0 && n > 0 && first < buf.len() {
                    done += n;
                    continue;
                }
            }
            break;
        }
        done
    }

    /// Reads up to `len` bytes, hiding our own breakpoints. Shorter if memory ends.
    pub fn read(&self, addr: u64, len: usize) -> Vec<u8> {
        let mut b = vec![0u8; len];
        let n = self.read_raw(addr, &mut b);
        b.truncate(n);
        let p = self.planted.lock().unwrap();
        for (&a, &orig) in p.iter() {
            if a >= addr && a - addr < n as u64 {
                b[(a - addr) as usize] = orig;
            }
        }
        b
    }
    pub fn read_ptr(&self, addr: u64) -> Option<u64> {
        let b = self.read(addr, self.ptr_size());
        if self.is32 { pe::r32(&b, 0).map(u64::from) } else { pe::r64(&b, 0) }
    }
    pub fn text(&self, addr: u64, wide: bool, max: usize) -> Option<String> {
        if addr < 0x10000 {
            return None;
        }
        let b = self.read(addr, max * if wide { 2 } else { 1 });
        if b.is_empty() {
            return None;
        }
        Some(if wide {
            let w: Vec<u16> = b.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect();
            from_wide(&w)
        } else {
            let n = b.iter().position(|&c| c == 0).unwrap_or(b.len());
            String::from_utf8_lossy(&b[..n]).into_owned()
        })
    }

    fn write_raw(&self, addr: u64, data: &[u8]) -> bool {
        unsafe {
            let mut old = 0;
            let prot = VirtualProtectEx(self.h(), addr as *const c_void, data.len(), PAGE_EXECUTE_READWRITE, &mut old);
            let mut n = 0;
            let ok = WriteProcessMemory(self.h(), addr as *const c_void, data.as_ptr() as *const c_void, data.len(), &mut n);
            if prot != 0 {
                VirtualProtectEx(self.h(), addr as *const c_void, data.len(), old, &mut old);
            }
            FlushInstructionCache(self.h(), addr as *const c_void, data.len());
            ok != 0 && n == data.len()
        }
    }
    /// Writes memory while keeping planted breakpoints in place.
    fn write(&self, addr: u64, data: &[u8]) -> bool {
        let mut d = data.to_vec();
        let mut p = self.planted.lock().unwrap();
        for (&a, orig) in p.iter_mut() {
            if a >= addr && a - addr < d.len() as u64 {
                let i = (a - addr) as usize;
                *orig = d[i];
                d[i] = 0xcc;
            }
        }
        self.write_raw(addr, &d)
    }
    fn is_planted(&self, addr: u64) -> bool {
        self.planted.lock().unwrap().contains_key(&addr)
    }
    fn plant(&self, addr: u64) -> bool {
        let mut p = self.planted.lock().unwrap();
        if p.contains_key(&addr) {
            return true;
        }
        let mut b = [0u8];
        if self.read_raw(addr, &mut b) == 1 && self.write_raw(addr, &[0xcc]) {
            p.insert(addr, b[0]);
            return true;
        }
        false
    }
    fn unplant(&self, addr: u64) {
        let mut p = self.planted.lock().unwrap();
        if let Some(b) = p.remove(&addr) {
            self.write_raw(addr, &[b]);
        }
    }
}

pub struct Module {
    pub name: String,
    pub path: PathBuf,
    pub base: u64,
    pub size: u64,
    pub is_main: bool,
    /// Part of Windows or the C runtime: not the code you are investigating.
    pub system: bool,
    pub crt: bool,
    /// False for the hidden 64-bit helper DLLs inside a 32-bit program.
    pub native: bool,
    pub exports: Arc<Vec<Export>>,
}

impl Module {
    pub fn contains(&self, a: u64) -> bool {
        a >= self.base && a - self.base < self.size
    }
    /// Nearest exported name at or before `addr`, with the distance to it.
    pub fn export_near(&self, addr: u64) -> Option<(&str, u64)> {
        let rva = addr.checked_sub(self.base)? as u32;
        let i = self.exports.partition_point(|e| e.rva <= rva);
        let e = self.exports[..i].iter().rev().find(|e| e.forward.is_none())?;
        Some((&e.name, (rva - e.rva) as u64))
    }
}

#[derive(Clone, Debug)]
pub struct ThreadInfo {
    pub tid: u32,
    pub ip: u64,
}

/// A user breakpoint, remembered by module so that it survives restarts.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Breakpoint {
    /// Lower-case file name; empty means `rva` is an absolute address.
    pub module: String,
    pub rva: u64,
    pub enabled: bool,
    #[serde(skip)]
    pub hits: u32,
}

#[derive(Clone, Debug)]
pub struct Watch {
    pub addr: u64,
    pub size: u8,
    pub last: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum ApiMode {
    #[default]
    Off,
    Log,
    Stop,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum State {
    Idle,
    Starting,
    Running,
    Paused,
    Exited(u32),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Reason {
    None,
    Start,
    Main,
    Step,
    RunTo,
    Returned,
    Breakpoint,
    Api { group: usize, name: &'static str, args: String, caller: u64 },
    Watch { addr: u64, old: u64, new: u64 },
    Crash { code: u32, addr: u64, final_chance: bool, access: Option<(u64, u64)> },
    ProgramBreak,
    Paused,
    Attached,
}

#[derive(Clone)]
pub struct Snapshot {
    pub state: State,
    pub proc: Option<Arc<Process>>,
    pub modules: Vec<Arc<Module>>,
    pub threads: Vec<ThreadInfo>,
    pub tid: u32,
    pub regs: Regs,
    pub prev: Regs,
    pub frames: Vec<u64>,
    pub reason: Reason,
    pub bps: Vec<Breakpoint>,
    pub watches: Vec<Watch>,
    pub api: Vec<ApiMode>,
    /// Goes up every time the program pauses.
    pub stops: u64,
    /// Goes up every time a program is started or attached.
    pub session: u64,
    pub attached: bool,
    pub error: Option<(u64, String)>,
}

impl Snapshot {
    pub fn module_at(&self, a: u64) -> Option<&Arc<Module>> {
        self.modules.iter().find(|m| m.contains(a))
    }
    pub fn main_module(&self) -> Option<&Arc<Module>> {
        self.modules.iter().find(|m| m.is_main)
    }
    pub fn in_user_code(&self, a: u64) -> bool {
        self.module_at(a).is_some_and(|m| !m.system)
    }
    pub fn alive(&self) -> bool {
        matches!(self.state, State::Running | State::Paused | State::Starting)
    }
    pub fn bp_addr(&self, b: &Breakpoint) -> Option<u64> {
        if b.module.is_empty() {
            return Some(b.rva);
        }
        self.modules.iter().find(|m| m.native && m.name.eq_ignore_ascii_case(&b.module)).map(|m| m.base + b.rva)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LogKind {
    Api(usize),
    Library,
    Thread,
    Message,
    Error,
    Info,
}

#[derive(Clone, Debug)]
pub struct LogEntry {
    pub ms: u64,
    pub kind: LogKind,
    pub text: String,
    pub caller: Option<u64>,
}

pub struct Shared {
    snap: Mutex<Arc<Snapshot>>,
    pub log: Mutex<Vec<LogEntry>>,
    wake: Mutex<Option<Box<dyn Fn() + Send>>>,
}

#[derive(Clone, Debug)]
pub struct Launch {
    pub path: PathBuf,
    pub args: String,
    pub dir: Option<PathBuf>,
    /// Where to stop first: RVAs in the program itself.
    pub stop_main: Option<u32>,
    pub entry: u32,
    pub stop_entry: bool,
    pub patches: Vec<(u32, Vec<u8>)>,
    pub no_window: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub enter_windows_code: bool,
    pub stop_on_handled_errors: bool,
    pub stay_unnoticed: bool,
}
impl Default for Options {
    fn default() -> Self {
        Options { enter_windows_code: false, stop_on_handled_errors: false, stay_unnoticed: false }
    }
}

pub enum Cmd {
    Launch(Launch),
    Attach(u32),
    Run,
    Pause,
    StepInto,
    StepOver,
    StepOut,
    RunTo(u64),
    ReturnToProgram,
    /// Replaces the whole breakpoint list.
    SetBreakpoints(Vec<Breakpoint>),
    ToggleBreakpoint(u64),
    ToggleBreakpointIn { module: String, rva: u64 },
    EnableBreakpoint(usize, bool),
    RemoveBreakpoint(usize),
    AddWatch(u64, u8),
    RemoveWatch(usize),
    SetApi(usize, ApiMode),
    SetReg(usize, u64),
    SetIp(u64),
    SetFlags(u64),
    Write(u64, Vec<u8>),
    SwitchThread(u32),
    Options(Options),
    Kill,
    Detach,
    Quit(Sender<()>),
}

pub struct Handle {
    tx: Sender<Cmd>,
    pub shared: Arc<Shared>,
}

impl Handle {
    pub fn send(&self, c: Cmd) {
        let _ = self.tx.send(c);
    }
    pub fn snap(&self) -> Arc<Snapshot> {
        self.shared.snap.lock().unwrap().clone()
    }
    pub fn set_wake(&self, f: impl Fn() + Send + 'static) {
        *self.shared.wake.lock().unwrap() = Some(Box::new(f));
    }
    /// Stops or releases the program and waits until that is done.
    pub fn quit(&self) {
        let (tx, rx) = channel();
        if self.tx.send(Cmd::Quit(tx)).is_ok() {
            let _ = rx.recv_timeout(std::time::Duration::from_secs(3));
        }
    }
}

pub fn spawn() -> Handle {
    let (tx, rx) = channel();
    let shared = Arc::new(Shared {
        snap: Mutex::new(Arc::new(Snapshot {
            state: State::Idle,
            proc: None,
            modules: vec![],
            threads: vec![],
            tid: 0,
            regs: Regs::default(),
            prev: Regs::default(),
            frames: vec![],
            reason: Reason::None,
            bps: vec![],
            watches: vec![],
            api: vec![ApiMode::Off; apis::GROUPS.len()],
            stops: 0,
            session: 0,
            attached: false,
            error: None,
        })),
        log: Mutex::new(vec![]),
        wake: Mutex::new(None),
    });
    let sh = shared.clone();
    std::thread::Builder::new().name("debug-engine".into()).spawn(move || Engine::new(rx, sh).main_loop()).unwrap();
    Handle { tx, shared }
}

// ───────────────────────────── Thread contexts ─────────────────────────────

#[repr(C, align(16))]
struct Aligned(CONTEXT);

enum Ctx {
    X64(Box<Aligned>),
    X86(Box<WOW64_CONTEXT>),
}

const X64_ALL: u32 = 0x0010_0000 | 0x1f;
const X86_ALL: u32 = 0x0001_0000 | 0x3f;

impl Ctx {
    fn get(h: HANDLE, is32: bool) -> Option<Ctx> {
        unsafe {
            if is32 {
                let mut c: Box<WOW64_CONTEXT> = Box::new(std::mem::zeroed());
                c.ContextFlags = X86_ALL;
                (Wow64GetThreadContext(h, &mut *c) != 0).then_some(Ctx::X86(c))
            } else {
                let mut c: Box<Aligned> = Box::new(std::mem::zeroed());
                c.0.ContextFlags = X64_ALL;
                (GetThreadContext(h, &mut c.0) != 0).then_some(Ctx::X64(c))
            }
        }
    }
    fn set(&self, h: HANDLE) -> bool {
        unsafe {
            match self {
                Ctx::X64(c) => SetThreadContext(h, &c.0) != 0,
                Ctx::X86(c) => Wow64SetThreadContext(h, &**c) != 0,
            }
        }
    }
    fn regs(&self) -> Regs {
        let mut r = Regs::default();
        match self {
            Ctx::X64(c) => {
                let c = &c.0;
                r.g = [c.Rax, c.Rcx, c.Rdx, c.Rbx, c.Rsp, c.Rbp, c.Rsi, c.Rdi, c.R8, c.R9, c.R10, c.R11, c.R12, c.R13, c.R14, c.R15];
                r.ip = c.Rip;
                r.flags = c.EFlags as u64;
                let x = unsafe { c.Anonymous.FltSave.XmmRegisters };
                for (i, m) in x.iter().enumerate() {
                    r.xmm[i] = (m.High as u64 as u128) << 64 | m.Low as u128;
                }
            }
            Ctx::X86(c) => {
                for (i, v) in [c.Eax, c.Ecx, c.Edx, c.Ebx, c.Esp, c.Ebp, c.Esi, c.Edi].into_iter().enumerate() {
                    r.g[i] = v as u64;
                }
                r.ip = c.Eip as u64;
                r.flags = c.EFlags as u64;
                // FXSAVE layout: xmm0 starts at byte 160.
                for i in 0..8 {
                    r.xmm[i] = u128::from_le_bytes(c.ExtendedRegisters[160 + i * 16..176 + i * 16].try_into().unwrap());
                }
            }
        }
        r
    }
    fn set_reg(&mut self, i: usize, v: u64) {
        match self {
            Ctx::X64(c) => {
                let c = &mut c.0;
                *[
                    &mut c.Rax, &mut c.Rcx, &mut c.Rdx, &mut c.Rbx, &mut c.Rsp, &mut c.Rbp, &mut c.Rsi, &mut c.Rdi,
                    &mut c.R8, &mut c.R9, &mut c.R10, &mut c.R11, &mut c.R12, &mut c.R13, &mut c.R14, &mut c.R15,
                ][i & 15] = v;
            }
            Ctx::X86(c) => {
                *[&mut c.Eax, &mut c.Ecx, &mut c.Edx, &mut c.Ebx, &mut c.Esp, &mut c.Ebp, &mut c.Esi, &mut c.Edi][i & 7] = v as u32;
            }
        }
    }
    fn set_ip(&mut self, v: u64) {
        match self {
            Ctx::X64(c) => c.0.Rip = v,
            Ctx::X86(c) => c.Eip = v as u32,
        }
    }
    fn flags(&self) -> u64 {
        match self {
            Ctx::X64(c) => c.0.EFlags as u64,
            Ctx::X86(c) => c.EFlags as u64,
        }
    }
    fn set_flags(&mut self, v: u64) {
        match self {
            Ctx::X64(c) => c.0.EFlags = v as u32,
            Ctx::X86(c) => c.EFlags = v as u32,
        }
    }
    fn dr6(&self) -> u64 {
        match self {
            Ctx::X64(c) => c.0.Dr6,
            Ctx::X86(c) => c.Dr6 as u64,
        }
    }
    fn set_debug(&mut self, dr: [u64; 4], dr7: u64) {
        match self {
            Ctx::X64(c) => {
                let c = &mut c.0;
                (c.Dr0, c.Dr1, c.Dr2, c.Dr3, c.Dr6, c.Dr7) = (dr[0], dr[1], dr[2], dr[3], 0, dr7);
            }
            Ctx::X86(c) => {
                (c.Dr0, c.Dr1, c.Dr2, c.Dr3, c.Dr6, c.Dr7) = (dr[0] as u32, dr[1] as u32, dr[2] as u32, dr[3] as u32, 0, dr7 as u32);
            }
        }
    }
    fn clear_dr6(&mut self) {
        match self {
            Ctx::X64(c) => c.0.Dr6 = 0,
            Ctx::X86(c) => c.Dr6 = 0,
        }
    }
}

// ───────────────────────────── The engine ─────────────────────────────

struct Temp {
    addr: u64,
    /// Only this thread…
    tid: Option<u32>,
    /// …and only once the stack is back at (or above) this level, so recursion doesn't fool us.
    min_sp: u64,
    reason: Reason,
}

#[derive(Clone, Copy, PartialEq)]
enum Go {
    Run,
    Trace,
}

/// A breakpoint that is lifted for one instruction so the program can get past it.
struct Rearm {
    addr: u64,
    tid: u32,
    then: Go,
}

#[derive(Clone, Copy, PartialEq)]
enum Plan {
    None,
    Into { from_program: bool },
    /// Walks to the end of a 32-bit function, where stack unwinding is unreliable.
    Out,
}

struct Thread {
    handle: HANDLE,
}

struct Session {
    proc: Arc<Process>,
    threads: BTreeMap<u32, Thread>,
    main_tid: u32,
    modules: Vec<Arc<Module>>,
    pending: Option<(u32, i32)>,
    held: HashSet<u32>,
    cur: u32,
    temps: Vec<Temp>,
    plan: Plan,
    plan_tid: u32,
    rearm: Option<Rearm>,
    last_bp_tid: u32,
    stale_trace: HashSet<u32>,
    api_at: HashMap<u64, (usize, usize)>,
    startup_breaks: u32,
    launch: Option<Launch>,
    attached: bool,
    killed: bool,
    want_pause: Option<Reason>,
    started: Instant,
}

struct Engine {
    rx: Receiver<Cmd>,
    shared: Arc<Shared>,
    s: Option<Session>,
    snap: Snapshot,
    opts: Options,
    export_cache: HashMap<PathBuf, (Arc<Vec<Export>>, bool, u64)>,
    errors: u64,
    /// The user changed something after a fatal crash, so give the program another go.
    crash_edited: bool,
    quit: bool,
}

fn error_text(code: u32) -> String {
    std::io::Error::from_raw_os_error(code as i32).to_string()
}

/// Is the code just before `ret` a call? Used to recognise return addresses.
fn follows_call(b: &[u8]) -> bool {
    let n = b.len();
    let ff = |k: usize| n >= k && b[n - k] == 0xff && (b[n - k + 1] >> 3) & 7 == 2;
    (n >= 5 && b[n - 5] == 0xe8) || ff(2) || ff(3) || ff(4) || ff(6) || ff(7)
}

/// Does this function only pass the call on to another DLL?
/// `jmp [elsewhere]`, or 32-bit `mov edi,edi / push ebp / mov ebp,esp / pop ebp / jmp [elsewhere]`.
fn only_forwards(p: &Process, mut at: u64) -> bool {
    for _ in 0..3 {
        let code = p.read(at, 32);
        let first = Decoder::with_ip(if p.is32 { 32 } else { 64 }, &code, at, DecoderOptions::NONE)
            .into_iter()
            .take(6)
            .find(|i| i.flow_control() != FlowControl::Next);
        match first {
            Some(i) if i.is_jmp_near_indirect() => return true,
            Some(i) if i.is_jmp_short_or_near() => at = i.near_branch_target(),
            _ => return false,
        }
    }
    false
}

impl Engine {
    fn new(rx: Receiver<Cmd>, shared: Arc<Shared>) -> Self {
        // Without this Windows gives debugged programs a slow, different heap.
        std::env::set_var("_NO_DEBUG_HEAP", "1");
        let snap = (**shared.snap.lock().unwrap()).clone();
        Engine { rx, shared, s: None, snap, opts: Options::default(), export_cache: HashMap::new(), errors: 0, crash_edited: false, quit: false }
    }

    fn main_loop(mut self) {
        while !self.quit {
            let running = self.s.is_some() && self.snap.state != State::Paused;
            if running {
                let mut ev: DEBUG_EVENT = unsafe { std::mem::zeroed() };
                if unsafe { WaitForDebugEventEx(&mut ev, 10) } != 0 {
                    self.on_event(&ev);
                }
                self.try_pause();
                while let Ok(c) = self.rx.try_recv() {
                    self.on_cmd(c);
                    if self.snap.state == State::Paused {
                        break;
                    }
                }
            } else {
                match self.rx.recv() {
                    Ok(c) => self.on_cmd(c),
                    Err(_) => {
                        self.end_session();
                        return;
                    }
                }
            }
        }
    }

    // ── Publishing ──

    fn publish(&mut self) {
        *self.shared.snap.lock().unwrap() = Arc::new(self.snap.clone());
        if let Some(w) = &*self.shared.wake.lock().unwrap() {
            w();
        }
    }
    fn error(&mut self, msg: impl Into<String>) {
        self.errors += 1;
        self.snap.error = Some((self.errors, msg.into()));
        self.publish();
    }
    fn log(&self, kind: LogKind, text: String, caller: Option<u64>) {
        let ms = self.s.as_ref().map(|s| s.started.elapsed().as_millis() as u64).unwrap_or(0);
        let mut l = self.shared.log.lock().unwrap();
        if l.len() >= 20_000 {
            l.drain(..5_000);
        }
        l.push(LogEntry { ms, kind, text, caller });
    }

    // ── Commands ──

    fn on_cmd(&mut self, c: Cmd) {
        let paused = self.s.is_some() && self.snap.state == State::Paused;
        match c {
            Cmd::Launch(l) => {
                self.end_session();
                self.launch(l);
            }
            Cmd::Attach(pid) => {
                self.end_session();
                self.attach(pid);
            }
            Cmd::Run if paused => self.start(Go::Run),
            Cmd::Pause => {
                if let Some(s) = &mut self.s {
                    if !paused {
                        s.want_pause = Some(Reason::Paused);
                        self.try_pause();
                    }
                }
            }
            Cmd::StepInto if paused => self.step_into(),
            Cmd::StepOver if paused => self.step_over(),
            Cmd::StepOut if paused => self.step_out(),
            Cmd::RunTo(a) if paused => self.run_to(a, None, 0, Reason::RunTo),
            Cmd::ReturnToProgram if paused => {
                let tid = self.snap.tid;
                match self.snap.frames.iter().skip(1).copied().find(|&f| self.snap.in_user_code(f)) {
                    Some(a) => self.run_to(a, Some(tid), 0, Reason::Returned),
                    None => self.error("None of the program's own code is waiting for this function, so there is nothing to return to."),
                }
            }
            Cmd::SetBreakpoints(v) => {
                self.snap.bps = v;
                self.sync_breakpoints();
                self.publish();
            }
            Cmd::ToggleBreakpoint(addr) => {
                let (module, rva) = match self.snap.module_at(addr) {
                    Some(m) => (m.name.to_lowercase(), addr - m.base),
                    None => (String::new(), addr),
                };
                self.toggle(module, rva);
            }
            Cmd::ToggleBreakpointIn { module, rva } => self.toggle(module.to_lowercase(), rva),
            Cmd::EnableBreakpoint(i, on) => {
                if let Some(b) = self.snap.bps.get_mut(i) {
                    b.enabled = on;
                }
                self.sync_breakpoints();
                self.publish();
            }
            Cmd::RemoveBreakpoint(i) => {
                if i < self.snap.bps.len() {
                    self.snap.bps.remove(i);
                }
                self.sync_breakpoints();
                self.publish();
            }
            Cmd::AddWatch(addr, size) => self.add_watch(addr, size),
            Cmd::RemoveWatch(i) => {
                if i < self.snap.watches.len() {
                    self.snap.watches.remove(i);
                    self.apply_watches();
                    self.publish();
                }
            }
            Cmd::SetApi(i, m) => {
                self.snap.api[i] = m;
                self.resolve_apis();
                self.sync_breakpoints();
                self.publish();
            }
            Cmd::SetReg(i, v) if paused => self.edit_ctx(|c| c.set_reg(i, v)),
            Cmd::SetIp(v) if paused => self.edit_ctx(|c| c.set_ip(v)),
            Cmd::SetFlags(v) if paused => self.edit_ctx(|c| c.set_flags(v & !TRAP_FLAG)),
            Cmd::Write(a, d) => {
                if let Some(s) = &self.s {
                    self.crash_edited = true;
                    if !s.proc.write(a, &d) {
                        self.error(format!("Could not write to memory at {a:X}. Nothing is stored at that address."));
                    }
                }
                self.publish();
            }
            Cmd::SwitchThread(t) if paused => {
                if self.s.as_ref().is_some_and(|s| s.threads.contains_key(&t)) {
                    self.s.as_mut().unwrap().cur = t;
                    self.refresh(true);
                    self.publish();
                }
            }
            Cmd::Options(o) => {
                self.opts = o;
                if o.stay_unnoticed && self.s.is_some() {
                    self.hide();
                }
            }
            Cmd::Kill => self.end_session(),
            Cmd::Detach => self.detach(),
            Cmd::Quit(done) => {
                self.end_session();
                self.quit = true;
                let _ = done.send(());
            }
            _ => {}
        }
    }

    fn toggle(&mut self, module: String, rva: u64) {
        if let Some(i) = self.snap.bps.iter().position(|b| b.module == module && b.rva == rva) {
            self.snap.bps.remove(i);
        } else {
            self.snap.bps.push(Breakpoint { module, rva, enabled: true, hits: 0 });
        }
        self.sync_breakpoints();
        self.publish();
    }

    // ── Starting and ending ──

    fn launch(&mut self, l: Launch) {
        let app = wide(&l.path.to_string_lossy());
        let mut cmd = wide(format!("\"{}\" {}", l.path.display(), l.args).trim_end());
        let dir = l.dir.clone().or_else(|| l.path.parent().map(|p| p.to_path_buf())).unwrap_or_default();
        let dir_w = wide(&dir.to_string_lossy());
        let dir_p = if dir.as_os_str().is_empty() { std::ptr::null() } else { dir_w.as_ptr() };
        unsafe {
            let mut si: STARTUPINFOW = std::mem::zeroed();
            si.cb = std::mem::size_of::<STARTUPINFOW>() as u32;
            let mut pi: PROCESS_INFORMATION = std::mem::zeroed();
            let flags = DEBUG_ONLY_THIS_PROCESS | if l.no_window { CREATE_NO_WINDOW } else { CREATE_NEW_CONSOLE };
            if CreateProcessW(app.as_ptr(), cmd.as_mut_ptr(), std::ptr::null(), std::ptr::null(), 0, flags, std::ptr::null(), dir_p, &si, &mut pi) == 0 {
                let e = GetLastError();
                self.error(match e {
                    740 => "This program needs administrator rights. Close EasyDbg, right-click it and choose \"Run as administrator\", then try again.".to_string(),
                    _ => format!("Windows could not start the program: {}", error_text(e)),
                });
                return;
            }
            CloseHandle(pi.hThread);
            CloseHandle(pi.hProcess);
            self.begin(pi.dwProcessId, Some(l));
        }
    }

    fn attach(&mut self, pid: u32) {
        if pid == std::process::id() {
            return self.error("EasyDbg cannot debug itself.");
        }
        unsafe {
            if DebugActiveProcess(pid) == 0 {
                let e = GetLastError();
                return self.error(match e {
                    5 => "Windows did not allow it. The program may be running as administrator (then run EasyDbg as administrator too) or be protected by Windows.".to_string(),
                    87 => "Could not attach. The program may have closed, or another debugger is already using it.".to_string(),
                    _ => format!("Could not attach: {}", error_text(e)),
                });
            }
            DebugSetProcessKillOnExit(0);
        }
        self.begin(pid, None);
    }

    fn begin(&mut self, pid: u32, launch: Option<Launch>) {
        let (h, is32) = unsafe {
            let h = OpenProcess(PROCESS_ALL_ACCESS, 0, pid);
            let mut wow = 0;
            IsWow64Process(h, &mut wow);
            (h, wow != 0)
        };
        self.shared.log.lock().unwrap().clear();
        let attached = launch.is_none();
        let proc = Arc::new(Process { handle: h as usize, pid, is32, planted: Mutex::new(HashMap::new()) });
        {
            let _g = DBGHELP.lock().unwrap_or_else(|e| e.into_inner());
            unsafe {
                SymSetOptions(SYMOPT_UNDNAME | SYMOPT_DEFERRED_LOADS | SYMOPT_FAIL_CRITICAL_ERRORS | SYMOPT_NO_PROMPTS);
                let path = wide(".");
                SymInitializeW(h, path.as_ptr(), 0);
            }
        }
        self.s = Some(Session {
            proc: proc.clone(),
            threads: BTreeMap::new(),
            main_tid: 0,
            modules: vec![],
            pending: None,
            held: HashSet::new(),
            cur: 0,
            temps: vec![],
            plan: Plan::None,
            plan_tid: 0,
            rearm: None,
            last_bp_tid: 0,
            stale_trace: HashSet::new(),
            api_at: HashMap::new(),
            startup_breaks: if is32 && !attached { 2 } else { 1 },
            launch,
            attached,
            killed: false,
            want_pause: None,
            started: Instant::now(),
        });
        self.snap.proc = Some(proc);
        self.snap.state = State::Starting;
        self.snap.modules.clear();
        self.snap.threads.clear();
        self.snap.frames.clear();
        self.snap.watches.clear();
        self.snap.prev = Regs::default();
        self.snap.regs = Regs::default();
        self.snap.reason = Reason::None;
        self.snap.session += 1;
        self.snap.attached = attached;
        self.snap.bps.iter_mut().for_each(|b| b.hits = 0);
        self.publish();
    }

    /// Ends whatever is going on: closes a launched program, releases an attached one.
    fn end_session(&mut self) {
        let Some(s) = &mut self.s else { return };
        if s.attached {
            return self.detach();
        }
        s.killed = true;
        unsafe { TerminateProcess(s.proc.h(), 1) };
        self.release_threads();
        self.cont();
        let t = Instant::now();
        while self.s.is_some() && t.elapsed().as_secs() < 3 {
            let mut ev: DEBUG_EVENT = unsafe { std::mem::zeroed() };
            if unsafe { WaitForDebugEventEx(&mut ev, 100) } != 0 {
                if ev.dwDebugEventCode == EXIT_PROCESS_DEBUG_EVENT {
                    self.on_event(&ev);
                } else {
                    unsafe { ContinueDebugEvent(ev.dwProcessId, ev.dwThreadId, CONTINUE) };
                }
            }
        }
        self.finish(State::Idle);
    }

    fn finish(&mut self, state: State) {
        if let Some(s) = self.s.take() {
            let _g = DBGHELP.lock().unwrap_or_else(|e| e.into_inner());
            unsafe { SymCleanup(s.proc.h()) };
        }
        self.snap.state = state;
        self.snap.proc = None;
        self.snap.frames.clear();
        self.snap.threads.clear();
        self.snap.watches.clear();
        self.snap.reason = Reason::None;
        self.publish();
    }

    fn detach(&mut self) {
        if self.s.is_none() {
            return;
        }
        if self.snap.state != State::Paused {
            self.s.as_mut().unwrap().want_pause = Some(Reason::Paused);
            let t = Instant::now();
            while self.s.is_some() && self.snap.state != State::Paused && t.elapsed().as_secs() < 2 {
                self.try_pause();
                let mut ev: DEBUG_EVENT = unsafe { std::mem::zeroed() };
                if self.snap.state != State::Paused && unsafe { WaitForDebugEventEx(&mut ev, 10) } != 0 {
                    self.on_event(&ev);
                }
            }
        }
        if self.s.is_none() {
            return;
        }
        self.snap.watches.clear();
        self.apply_watches();
        let s = self.s.as_mut().unwrap();
        let all: Vec<u64> = s.proc.planted.lock().unwrap().keys().copied().collect();
        all.into_iter().for_each(|a| s.proc.unplant(a));
        let pid = s.proc.pid;
        for t in s.threads.values() {
            if let Some(mut c) = Ctx::get(t.handle, s.proc.is32) {
                if c.flags() & TRAP_FLAG != 0 {
                    let f = c.flags() & !TRAP_FLAG;
                    c.set_flags(f);
                    c.set(t.handle);
                }
            }
        }
        self.release_threads();
        self.cont();
        unsafe { DebugActiveProcessStop(pid) };
        self.finish(State::Idle);
    }

    // ── Continuing ──

    fn cont(&mut self) {
        if let Some(s) = &mut self.s {
            if let Some((tid, status)) = s.pending.take() {
                unsafe { ContinueDebugEvent(s.proc.pid, tid, status) };
            }
        }
    }
    fn hold_threads(&mut self, except: Option<u32>) {
        let s = self.s.as_mut().unwrap();
        for (&tid, t) in &s.threads {
            if Some(tid) == except {
                if s.held.remove(&tid) {
                    unsafe { ResumeThread(t.handle) };
                }
            } else if !s.held.contains(&tid) && unsafe { SuspendThread(t.handle) } != u32::MAX {
                s.held.insert(tid);
            }
        }
    }
    fn release_threads(&mut self) {
        if let Some(s) = &mut self.s {
            for tid in std::mem::take(&mut s.held) {
                if let Some(t) = s.threads.get(&tid) {
                    unsafe { ResumeThread(t.handle) };
                }
            }
        }
    }

    fn ctx(&self, tid: u32) -> Option<Ctx> {
        let s = self.s.as_ref()?;
        Ctx::get(s.threads.get(&tid)?.handle, s.proc.is32)
    }
    fn put(&self, tid: u32, c: &Ctx) -> bool {
        self.s.as_ref().and_then(|s| s.threads.get(&tid)).is_some_and(|t| c.set(t.handle))
    }
    fn set_trap(&self, tid: u32, on: bool) {
        if let Some(mut c) = self.ctx(tid) {
            let f = if on { c.flags() | TRAP_FLAG } else { c.flags() & !TRAP_FLAG };
            if f != c.flags() {
                c.set_flags(f);
                self.put(tid, &c);
            }
        }
    }

    /// Lets the program move again, stepping past a breakpoint it is standing on.
    fn start(&mut self, go: Go) {
        if let Reason::Crash { code, addr, final_chance: true, .. } = self.snap.reason {
            if self.snap.state == State::Paused {
                let s = self.s.as_mut().unwrap();
                if self.snap.regs.ip == addr && !self.crash_edited {
                    // Nothing was repaired, so the program is finished. End it here instead of
                    // waiting for Windows Error Reporting, which can take a long time.
                    unsafe { TerminateProcess(s.proc.h(), code) };
                } else if let Some(p) = &mut s.pending {
                    p.1 = CONTINUE;
                }
            }
        }
        self.crash_edited = false;
        let Some(s) = &self.s else { return };
        let (cur, last, proc) = (s.cur, s.last_bp_tid, s.proc.clone());
        for tid in [last, cur] {
            let Some(c) = self.ctx(tid) else { continue };
            let ip = c.regs().ip;
            if proc.is_planted(ip) {
                // Lift the breakpoint, run exactly one instruction with the other
                // threads held (so none slips through), then put it back.
                let ins = self.decode(ip);
                if !ins.is_some_and(|i| matches!(i.code(), Code::Syscall | Code::Sysenter | Code::Int_imm8)) {
                    self.hold_threads(Some(tid));
                } else {
                    self.release_threads();
                }
                let orig = proc.planted.lock().unwrap().get(&ip).copied().unwrap();
                proc.write_raw(ip, &[orig]);
                self.set_trap(tid, true);
                let s = self.s.as_mut().unwrap();
                s.rearm = Some(Rearm { addr: ip, tid, then: go });
                s.last_bp_tid = 0;
                self.set_running();
                self.cont();
                return;
            }
        }
        if go == Go::Trace {
            self.set_trap(cur, true);
        }
        self.s.as_mut().unwrap().last_bp_tid = 0;
        self.set_running();
        self.release_threads();
        self.cont();
    }

    fn set_running(&mut self) {
        if self.snap.state == State::Paused {
            self.snap.state = State::Running;
            self.publish();
        }
    }

    fn decode(&self, addr: u64) -> Option<Instruction> {
        let s = self.s.as_ref()?;
        let b = s.proc.read(addr, 16);
        let mut d = Decoder::with_ip(if s.proc.is32 { 32 } else { 64 }, &b, addr, DecoderOptions::NONE);
        d.can_decode().then(|| d.decode()).filter(|i| !i.is_invalid())
    }

    fn step_into(&mut self) {
        let ip = self.snap.regs.ip;
        let from_program = self.snap.in_user_code(ip) && !self.opts.enter_windows_code;
        // The doorway from 32-bit code to 64-bit Windows can't be single-stepped.
        let far = self.decode(ip).is_some_and(|i| i.is_jmp_far() || i.is_call_far());
        if far && self.s.as_ref().unwrap().proc.is32 {
            if let Some(ret) = self.s.as_ref().unwrap().proc.read_ptr(self.snap.regs.sp()) {
                let tid = self.snap.tid;
                return self.run_to(ret, Some(tid), 0, Reason::Step);
            }
        }
        let s = self.s.as_mut().unwrap();
        s.plan = Plan::Into { from_program };
        s.plan_tid = s.cur;
        self.start(Go::Trace);
    }

    fn step_over(&mut self) {
        let r = self.snap.regs;
        let Some(i) = self.decode(r.ip) else { return self.step_into() };
        let is_call = matches!(i.flow_control(), FlowControl::Call | FlowControl::IndirectCall) && i.code() != Code::Syscall;
        let is_rep = i.has_rep_prefix() || i.has_repne_prefix();
        if is_call || (is_rep && i.is_string_instruction()) {
            let tid = self.snap.tid;
            self.run_to(i.next_ip(), Some(tid), r.sp(), Reason::Step);
        } else {
            self.step_into();
        }
    }

    fn step_out(&mut self) {
        let is32 = self.s.as_ref().unwrap().proc.is32;
        if is32 && self.snap.in_user_code(self.snap.regs.ip) {
            let s = self.s.as_mut().unwrap();
            s.plan = Plan::Out;
            s.plan_tid = s.cur;
            return self.out_next();
        }
        match self.snap.frames.get(1).copied() {
            Some(a) => {
                let (tid, sp) = (self.snap.tid, self.snap.regs.sp());
                self.run_to(a, Some(tid), sp + 1, Reason::Returned);
            }
            None => self.error("This is the outermost function, so there is no caller to return to."),
        }
    }

    /// One move of the 32-bit "finish this function" walk.
    fn out_next(&mut self) {
        let tid = self.s.as_ref().unwrap().plan_tid;
        let Some(r) = self.ctx(tid).map(|c| c.regs()) else { return };
        match self.decode(r.ip) {
            Some(i) if i.flow_control() == FlowControl::Return => {
                self.s.as_mut().unwrap().plan = Plan::Into { from_program: false };
                self.start(Go::Trace);
            }
            Some(i) if matches!(i.flow_control(), FlowControl::Call | FlowControl::IndirectCall) => {
                let s = self.s.as_mut().unwrap();
                s.temps.push(Temp { addr: i.next_ip(), tid: Some(tid), min_sp: r.sp(), reason: Reason::Returned });
                s.proc.plant(i.next_ip());
                self.start(Go::Run);
            }
            _ => self.start(Go::Trace),
        }
    }

    fn run_to(&mut self, addr: u64, tid: Option<u32>, min_sp: u64, reason: Reason) {
        let s = self.s.as_mut().unwrap();
        if !s.proc.plant(addr) {
            return self.error(format!("Could not set a stop at {addr:X}."));
        }
        s.temps.push(Temp { addr, tid, min_sp, reason });
        self.start(Go::Run);
    }

    fn try_pause(&mut self) {
        for _ in 0..50 {
            let Some(s) = &self.s else { return };
            if s.want_pause.is_none() || s.rearm.is_some() || self.snap.state == State::Paused || s.threads.is_empty() || s.startup_breaks > 0 {
                return;
            }
            self.hold_threads(None);
            // Something may have happened just before we froze everything; deal with it first.
            let mut ev: DEBUG_EVENT = unsafe { std::mem::zeroed() };
            if unsafe { WaitForDebugEventEx(&mut ev, 0) } != 0 {
                self.release_threads();
                self.on_event(&ev);
                continue;
            }
            let s = self.s.as_mut().unwrap();
            if s.plan != Plan::None {
                let tid = s.plan_tid;
                s.stale_trace.insert(tid);
                self.set_trap(tid, false);
            }
            let s = self.s.as_mut().unwrap();
            s.cur = if s.threads.contains_key(&s.main_tid) { s.main_tid } else { *s.threads.keys().next().unwrap() };
            let reason = s.want_pause.take().unwrap();
            self.stop(reason);
            return;
        }
    }

    // ── Stopping ──

    fn stop(&mut self, reason: Reason) {
        if let Some(r) = self.finish_rearm() {
            // Another thread was still getting past its breakpoint; expect its step event later.
            self.s.as_mut().unwrap().stale_trace.insert(r.tid);
        }
        let s = self.s.as_mut().unwrap();
        s.plan = Plan::None;
        s.want_pause = None;
        let temps: Vec<u64> = s.temps.drain(..).map(|t| t.addr).collect();
        for a in temps {
            self.unplant_if_unused(a);
        }
        self.snap.reason = reason;
        self.snap.state = State::Paused;
        self.snap.stops += 1;
        self.refresh(false);
        self.publish();
    }

    /// Re-reads registers, threads and call stack.
    fn refresh(&mut self, thread_switch: bool) {
        let s = self.s.as_ref().unwrap();
        self.snap.modules = s.modules.clone();
        self.snap.threads = s
            .threads
            .iter()
            .map(|(&tid, t)| ThreadInfo { tid, ip: Ctx::get(t.handle, s.proc.is32).map(|c| c.regs().ip).unwrap_or(0) })
            .collect();
        let new = self.ctx(s.cur).map(|c| c.regs()).unwrap_or_default();
        self.snap.prev = if thread_switch || self.snap.tid != s.cur || self.snap.prev == Regs::default() { new } else { self.snap.regs };
        self.snap.regs = new;
        self.snap.tid = s.cur;
        self.snap.frames = self.walk_stack();
    }

    fn edit_ctx(&mut self, f: impl FnOnce(&mut Ctx)) {
        let tid = self.snap.tid;
        if let Some(mut c) = self.ctx(tid) {
            f(&mut c);
            if !self.put(tid, &c) {
                return self.error("Windows did not accept that value.");
            }
            self.crash_edited = true;
            self.snap.regs = c.regs();
            self.snap.frames = self.walk_stack();
            self.publish();
        }
    }

    fn walk_stack(&self) -> Vec<u64> {
        let s = self.s.as_ref().unwrap();
        let Some(mut ctx) = self.ctx(s.cur) else { return vec![] };
        let r = ctx.regs();
        let h = s.threads[&s.cur].handle;
        let mut out = vec![r.ip];
        let _g = DBGHELP.lock().unwrap_or_else(|e| e.into_inner());
        unsafe {
            let mut f: STACKFRAME64 = std::mem::zeroed();
            f.AddrPC.Offset = r.ip;
            f.AddrPC.Mode = AddrModeFlat;
            f.AddrStack.Offset = r.sp();
            f.AddrStack.Mode = AddrModeFlat;
            f.AddrFrame.Offset = r.g[5];
            f.AddrFrame.Mode = AddrModeFlat;
            let (machine, cp) = match &mut ctx {
                Ctx::X64(c) => (0x8664, &mut c.0 as *mut _ as *mut c_void),
                Ctx::X86(c) => (0x014c, &mut **c as *mut _ as *mut c_void),
            };
            for n in 0..100 {
                if StackWalk64(machine, s.proc.h(), h, &mut f, cp, None, Some(SymFunctionTableAccess64), Some(SymGetModuleBase64), None) == 0 || f.AddrPC.Offset == 0 {
                    break;
                }
                if n > 0 {
                    let ip = f.AddrPC.Offset;
                    if !s.modules.iter().any(|m| m.contains(ip)) && s.proc.read(ip, 1).is_empty() {
                        break;
                    }
                    out.push(ip);
                }
            }
        }
        // At the first instruction of a 32-bit function the frame is not set up yet and
        // the walk skips the direct caller. Its address is on top of the stack.
        if s.proc.is32 {
            if let Some(ret) = s.proc.read_ptr(r.sp()) {
                let head = s.proc.read(r.ip, 5);
                let at_start = head.starts_with(&[0x55, 0x8b, 0xec]) || head.starts_with(&[0x8b, 0xff, 0x55]);
                let in_stub = s.modules.iter().any(|m| m.contains(r.ip) && matches!(m.name.to_lowercase().as_str(), "ntdll.dll" | "win32u.dll"));
                let exported = s.modules.iter().any(|m| m.contains(r.ip) && m.export_near(r.ip).is_some_and(|e| e.1 == 0));
                if (at_start || in_stub || exported)
                    && out.get(1) != Some(&ret)
                    && s.modules.iter().any(|m| m.contains(ret))
                    && follows_call(&s.proc.read(ret.wrapping_sub(7), 7))
                {
                    out.insert(1, ret);
                }
            }
        }
        out
    }

    // ── Breakpoints ──

    fn wanted(&self) -> HashSet<u64> {
        let Some(s) = &self.s else { return HashSet::new() };
        let mut w: HashSet<u64> = s.temps.iter().map(|t| t.addr).collect();
        w.extend(s.api_at.iter().filter(|(_, (g, _))| self.snap.api[*g] != ApiMode::Off).map(|(a, _)| *a));
        w.extend(self.snap.bps.iter().filter(|b| b.enabled).filter_map(|b| self.snap.bp_addr(b)));
        w
    }
    fn sync_breakpoints(&mut self) {
        let want = self.wanted();
        let Some(s) = &self.s else { return };
        let lifted = s.rearm.as_ref().map(|r| r.addr);
        let have: Vec<u64> = s.proc.planted.lock().unwrap().keys().copied().collect();
        for a in have.iter().filter(|a| !want.contains(a) && Some(**a) != lifted) {
            s.proc.unplant(*a);
        }
        for a in want {
            s.proc.plant(a);
        }
    }
    fn unplant_if_unused(&mut self, a: u64) {
        if !self.wanted().contains(&a) {
            self.s.as_ref().unwrap().proc.unplant(a);
        }
    }

    fn resolve_apis(&mut self) {
        let Some(s) = &mut self.s else { return };
        s.api_at.clear();
        for (gi, g) in apis::GROUPS.iter().enumerate() {
            if self.snap.api[gi] == ApiMode::Off {
                continue;
            }
            for m in s.modules.iter().filter(|m| m.native) {
                let low = m.name.to_lowercase();
                let stem = low.strip_suffix(".dll").unwrap_or(&low);
                for (ai, api) in g.apis.iter().enumerate() {
                    if api.dlls.contains(&stem) {
                        if let Some(e) = m.exports.iter().find(|e| e.name == api.name && e.forward.is_none()) {
                            let at = m.base + e.rva as u64;
                            // A kernel32 entry that only jumps on to kernelbase would be counted twice.
                            if stem == "kernel32" && api.dlls.len() > 1 && only_forwards(&s.proc, at) {
                                continue;
                            }
                            s.api_at.insert(at, (gi, ai));
                        }
                    }
                }
            }
        }
    }

    fn api_args(&self, r: &Regs, args: &[Arg]) -> String {
        let p = &self.s.as_ref().unwrap().proc;
        let get = |i: usize| -> u64 {
            if p.is32 {
                p.read_ptr(r.sp() + 4 + 4 * i as u64).unwrap_or(0)
            } else {
                match i {
                    0 => r.g[1],
                    1 => r.g[2],
                    2 => r.g[8],
                    3 => r.g[9],
                    _ => p.read_ptr(r.sp() + 8 + 8 * i as u64).unwrap_or(0),
                }
            }
        };
        let quote = |t: Option<String>| t.map(|t| format!("\"{}\"", one_line(&t, 120))).unwrap_or_else(|| "(none)".into());
        let mut out = vec![];
        for (i, a) in args.iter().enumerate() {
            let v = get(i);
            out.push(match a {
                Arg::Skip => continue,
                Arg::A(n) => format!("{n}: {}", quote(p.text(v, false, 512))),
                Arg::W(n) => format!("{n}: {}", quote(p.text(v, true, 512))),
                Arg::An(n, l) => format!("{n}: {}", quote(p.text(v, false, (get(*l) as u32 as usize).min(512)))),
                Arg::Wn(n, l) => format!("{n}: {}", quote(p.text(v, true, (get(*l) as u32 as usize).min(512)))),
                Arg::Num(n) => format!("{n}: {}", v as u32 as i32),
                Arg::Hex(n) => format!("{n}: {v:X}"),
            });
        }
        out.join(", ")
    }

    // ── Watches ("stop when this value changes") ──

    fn watch_value(&self, addr: u64, size: u8) -> u64 {
        let b = self.s.as_ref().map(|s| s.proc.read(addr, size as usize)).unwrap_or_default();
        b.iter().rev().fold(0, |v, &x| v << 8 | x as u64)
    }

    fn add_watch(&mut self, addr: u64, size: u8) {
        if self.s.is_none() {
            return self.error("Start the program first. Values only exist while it is running.");
        }
        if self.snap.watches.len() >= 4 {
            return self.error("The processor can only watch 4 values at a time. Remove one first.");
        }
        let max = if self.s.as_ref().unwrap().proc.is32 { 4 } else { 8 };
        let mut size = size.clamp(1, max);
        while addr % size as u64 != 0 {
            size /= 2;
        }
        let last = self.watch_value(addr, size);
        self.snap.watches.push(Watch { addr, size, last });
        self.apply_watches();
        self.publish();
    }

    fn watch_regs(&self) -> ([u64; 4], u64) {
        let (mut dr, mut dr7) = ([0; 4], 0u64);
        for (i, w) in self.snap.watches.iter().take(4).enumerate() {
            dr[i] = w.addr;
            let len = match w.size { 1 => 0, 2 => 1, 8 => 2, _ => 3 };
            dr7 |= 1 << (2 * i) | 1 << (16 + 4 * i) | len << (18 + 4 * i);
        }
        (dr, dr7)
    }
    fn apply_watches(&self) {
        let Some(s) = &self.s else { return };
        for t in s.threads.values() {
            self.watch_thread(t.handle, s.proc.is32);
        }
    }
    fn watch_thread(&self, h: HANDLE, is32: bool) {
        let (dr, dr7) = self.watch_regs();
        unsafe { SuspendThread(h) };
        if let Some(mut c) = Ctx::get(h, is32) {
            // Touch only the debug registers.
            match &mut c {
                Ctx::X64(c) => c.0.ContextFlags = 0x0010_0010,
                Ctx::X86(c) => c.ContextFlags = 0x0001_0010,
            }
            c.set_debug(dr, dr7);
            c.set(h);
        }
        unsafe { ResumeThread(h) };
    }

    // ── Staying unnoticed ──

    /// Clears the two memory flags Windows sets in every debugged program.
    fn hide(&self) {
        use windows_sys::Win32::System::Threading::PROCESS_BASIC_INFORMATION;
        #[link(name = "ntdll")]
        extern "system" {
            fn NtQueryInformationProcess(h: HANDLE, class: i32, out: *mut c_void, len: u32, ret: *mut u32) -> i32;
        }
        let Some(s) = &self.s else { return };
        unsafe {
            let mut b: PROCESS_BASIC_INFORMATION = std::mem::zeroed();
            if NtQueryInformationProcess(s.proc.h(), 0, &mut b as *mut _ as *mut c_void, std::mem::size_of_val(&b) as u32, std::ptr::null_mut()) >= 0 {
                let peb = b.PebBaseAddress as u64;
                s.proc.write_raw(peb + 2, &[0]);
                s.proc.write_raw(peb + 0xbc, &[0; 4]);
            }
            if s.proc.is32 {
                let mut peb = 0usize;
                if NtQueryInformationProcess(s.proc.h(), 26, &mut peb as *mut _ as *mut c_void, 8, std::ptr::null_mut()) >= 0 && peb != 0 {
                    s.proc.write_raw(peb as u64 + 2, &[0]);
                    s.proc.write_raw(peb as u64 + 0x68, &[0; 4]);
                }
            }
        }
    }

    // ── Debug events ──

    fn on_event(&mut self, ev: &DEBUG_EVENT) {
        let tid = ev.dwThreadId;
        if self.s.as_ref().is_none_or(|s| s.proc.pid != ev.dwProcessId) {
            // Left over from a program we already let go of.
            unsafe { ContinueDebugEvent(ev.dwProcessId, tid, CONTINUE) };
            return;
        }
        self.s.as_mut().unwrap().pending = Some((tid, CONTINUE));
        unsafe {
            match ev.dwDebugEventCode {
                CREATE_PROCESS_DEBUG_EVENT => {
                    let i = &ev.u.CreateProcessInfo;
                    let s = self.s.as_mut().unwrap();
                    s.threads.insert(tid, Thread { handle: i.hThread });
                    s.main_tid = tid;
                    s.cur = tid;
                    let base = i.lpBaseOfImage as u64;
                    self.add_module(base, i.hFile, true);
                    self.prepare_start(base);
                }
                CREATE_THREAD_DEBUG_EVENT => {
                    let i = &ev.u.CreateThread;
                    let s = self.s.as_mut().unwrap();
                    s.threads.insert(tid, Thread { handle: i.hThread });
                    let (h, is32) = (i.hThread, s.proc.is32);
                    if !self.snap.watches.is_empty() {
                        self.watch_thread(h, is32);
                    }
                    self.log(LogKind::Thread, format!("Started a new thread ({tid})"), None);
                }
                EXIT_THREAD_DEBUG_EVENT => {
                    let s = self.s.as_mut().unwrap();
                    s.threads.remove(&tid);
                    s.held.remove(&tid);
                    s.stale_trace.remove(&tid);
                    s.temps.retain(|t| t.tid != Some(tid));
                    if s.plan_tid == tid {
                        s.plan = Plan::None;
                    }
                    if s.rearm.as_ref().is_some_and(|r| r.tid == tid) {
                        self.finish_rearm();
                    }
                    self.sync_breakpoints();
                }
                LOAD_DLL_DEBUG_EVENT => {
                    let i = &ev.u.LoadDll;
                    self.add_module(i.lpBaseOfDll as u64, i.hFile, false);
                }
                UNLOAD_DLL_DEBUG_EVENT => {
                    let base = ev.u.UnloadDll.lpBaseOfDll as u64;
                    let s = self.s.as_mut().unwrap();
                    if let Some(k) = s.modules.iter().position(|m| m.base == base) {
                        let m = s.modules.remove(k);
                        s.proc.planted.lock().unwrap().retain(|a, _| !m.contains(*a));
                        s.api_at.retain(|a, _| !m.contains(*a));
                        self.log(LogKind::Library, format!("Unloaded {}", m.name), None);
                    }
                    self.snap.modules = self.s.as_ref().unwrap().modules.clone();
                }
                OUTPUT_DEBUG_STRING_EVENT => {
                    let i = &ev.u.DebugString;
                    let t = self.s.as_ref().unwrap().proc.text(i.lpDebugStringData as u64, i.fUnicode != 0, i.nDebugStringLength as usize);
                    self.log(LogKind::Message, format!("Debug message: {}", one_line(t.unwrap_or_default().trim_end(), 400)), None);
                }
                EXIT_PROCESS_DEBUG_EVENT => {
                    let code = ev.u.ExitProcess.dwExitCode;
                    let killed = self.s.as_ref().unwrap().killed;
                    if !killed {
                        self.log(LogKind::Info, format!("The program ended with exit code {}", code as i32), None);
                    }
                    self.cont();
                    self.finish(if killed { State::Idle } else { State::Exited(code) });
                    return;
                }
                EXCEPTION_DEBUG_EVENT => {
                    let e = &ev.u.Exception;
                    return self.on_exception(tid, &e.ExceptionRecord, e.dwFirstChance != 0);
                }
                _ => {}
            }
        }
        self.cont();
    }

    fn add_module(&mut self, base: u64, file: HANDLE, is_main: bool) {
        let mut buf = [0u16; 1024];
        let n = unsafe { GetFinalPathNameByHandleW(file, buf.as_mut_ptr(), 1024, 0) } as usize;
        unsafe { CloseHandle(file) };
        let mut path = from_wide(&buf[..n.min(1024)]);
        if let Some(p) = path.strip_prefix(r"\\?\UNC\") {
            path = format!(r"\\{p}");
        } else if let Some(p) = path.strip_prefix(r"\\?\") {
            path = p.to_string();
        }
        let path = PathBuf::from(path);
        let name = path.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_else(|| format!("module_{base:X}"));
        let s = self.s.as_ref().unwrap();
        let head = s.proc.read(base, 0x1000);
        let size = pe::r32(&head, 0x3c).and_then(|o| pe::r32(&head, o as usize + 24 + 56)).unwrap_or(0x1000) as u64;
        let is32 = s.proc.is32;
        let (exports, is64, _) = self
            .export_cache
            .entry(path.clone())
            .or_insert_with(|| {
                let e = pe::exports_of_file(&path);
                let magic = pe::r32(&head, 0x3c).and_then(|o| pe::r16(&head, o as usize + 24));
                (Arc::new(e), magic == Some(0x20b), 0)
            })
            .clone();
        let low = name.to_lowercase();
        let crt = ["ucrtbase", "msvcrt", "vcruntime", "msvcp", "msvcr", "concrt"].iter().any(|p| low.starts_with(p));
        let system = !is_main && (crt || in_windows_folder(&path.to_string_lossy()));
        {
            let _g = DBGHELP.lock().unwrap_or_else(|e| e.into_inner());
            let f = wide(&path.to_string_lossy());
            unsafe { SymLoadModuleExW(s.proc.h(), std::ptr::null_mut(), f.as_ptr(), std::ptr::null(), base, size as u32, std::ptr::null(), 0) };
        }
        let native = is64 != is32;
        if !is_main {
            self.log(LogKind::Library, format!("Loaded {name}{}", if system { "" } else { "  (not part of Windows)" }), None);
        }
        let m = Arc::new(Module { name, path, base, size, is_main, system, crt, native, exports });
        let s = self.s.as_mut().unwrap();
        s.modules.push(m);
        self.snap.modules = s.modules.clone();
        self.resolve_apis();
        self.sync_breakpoints();
    }

    fn prepare_start(&mut self, base: u64) {
        let s = self.s.as_mut().unwrap();
        let Some(l) = s.launch.clone() else { return };
        for (rva, b) in &l.patches {
            s.proc.write(base + *rva as u64, b);
        }
        let mut stops = vec![];
        if let Some(m) = l.stop_main {
            stops.push((m, Reason::Main));
        }
        if l.stop_entry {
            stops.push((l.entry, Reason::Start));
        }
        for (rva, reason) in stops {
            let addr = base + rva as u64;
            if s.proc.plant(addr) {
                s.temps.push(Temp { addr, tid: None, min_sp: 0, reason });
            }
        }
        if self.opts.stay_unnoticed {
            self.hide();
        }
    }

    fn finish_rearm(&mut self) -> Option<Rearm> {
        let r = self.s.as_mut().unwrap().rearm.take()?;
        let proc = self.s.as_ref().unwrap().proc.clone();
        if self.wanted().contains(&r.addr) {
            if proc.is_planted(r.addr) {
                proc.write_raw(r.addr, &[0xcc]);
            }
        } else {
            proc.planted.lock().unwrap().remove(&r.addr);
        }
        self.release_threads();
        Some(r)
    }

    fn on_exception(&mut self, tid: u32, rec: &EXCEPTION_RECORD, first: bool) {
        let code = rec.ExceptionCode as u32;
        let addr = rec.ExceptionAddress as u64;
        match code {
            EXC_SINGLE_STEP | WX86_SINGLE_STEP => self.on_single_step(tid),
            EXC_BREAKPOINT | WX86_BREAKPOINT => self.on_break(tid, addr, first),
            _ => self.on_error(tid, rec, first),
        }
    }

    fn on_single_step(&mut self, tid: u32) {
        self.set_trap(tid, false);
        // Did a watched value change?
        if let Some(mut c) = self.ctx(tid) {
            let hit = c.dr6() & 0xf;
            if hit != 0 && !self.snap.watches.is_empty() {
                c.clear_dr6();
                self.put(tid, &c);
                self.finish_rearm();
                let mut changed = None;
                for i in 0..self.snap.watches.len() {
                    if hit >> i & 1 == 1 {
                        let w = self.snap.watches[i].clone();
                        let new = self.watch_value(w.addr, w.size);
                        self.snap.watches[i].last = new;
                        // Being rewritten with the same value is not a change.
                        if new != w.last {
                            changed = Some(Reason::Watch { addr: w.addr, old: w.last, new });
                        }
                    }
                }
                if let Some(r) = changed {
                    self.s.as_mut().unwrap().cur = tid;
                    return self.stop(r);
                }
                if self.s.as_ref().unwrap().plan == Plan::None {
                    return self.cont();
                }
            }
        }
        let s = self.s.as_ref().unwrap();
        if s.rearm.as_ref().is_some_and(|r| r.tid == tid) {
            let r = self.finish_rearm().unwrap();
            if r.then == Go::Run {
                return self.cont();
            }
            if self.s.as_ref().unwrap().cur != tid {
                // That was another thread getting off its breakpoint; now do the real step.
                return self.start(Go::Trace);
            }
            return self.step_done(tid);
        }
        let s = self.s.as_mut().unwrap();
        if s.plan != Plan::None && s.plan_tid == tid {
            return self.step_done(tid);
        }
        if !s.stale_trace.remove(&tid) {
            // Not ours: the program single-steps itself. Let it see the event.
            s.pending = Some((tid, NOT_HANDLED));
        }
        self.cont();
    }

    fn step_done(&mut self, tid: u32) {
        self.s.as_mut().unwrap().cur = tid;
        let plan = self.s.as_ref().unwrap().plan;
        match plan {
            Plan::Out => return self.out_next(),
            Plan::Into { from_program: true } => {
                // Walked into Windows code: go straight back out again.
                if let Some(r) = self.ctx(tid).map(|c| c.regs()) {
                    if !self.snap.in_user_code(r.ip) {
                        let ret = self.s.as_ref().unwrap().proc.read_ptr(r.sp());
                        if let Some(ret) = ret.filter(|&a| self.snap.in_user_code(a)) {
                            self.s.as_mut().unwrap().plan = Plan::None;
                            return self.run_to(ret, Some(tid), r.sp() + 1, Reason::Step);
                        }
                    }
                }
            }
            _ => {}
        }
        self.stop(Reason::Step);
    }

    fn on_break(&mut self, tid: u32, addr: u64, first: bool) {
        let proc = self.s.as_ref().unwrap().proc.clone();
        if !proc.is_planted(addr) {
            let s = self.s.as_mut().unwrap();
            if s.startup_breaks > 0 {
                s.startup_breaks -= 1;
                if s.startup_breaks == 0 {
                    if self.opts.stay_unnoticed {
                        self.hide();
                    }
                    let s = self.s.as_mut().unwrap();
                    if s.attached {
                        s.want_pause = Some(Reason::Attached);
                    }
                    if self.snap.state == State::Starting {
                        self.snap.state = State::Running;
                        self.publish();
                    }
                }
                return self.cont();
            }
            let mut now = [0u8];
            if proc.read_raw(addr, &mut now) == 1 && now[0] != 0xcc && now[0] != 0xcd {
                // We removed this breakpoint a moment ago; run the real instruction.
                if let Some(mut c) = self.ctx(tid) {
                    c.set_ip(addr);
                    self.put(tid, &c);
                }
                return self.cont();
            }
            if self.opts.stay_unnoticed && first {
                self.s.as_mut().unwrap().pending = Some((tid, NOT_HANDLED));
                return self.cont();
            }
            self.s.as_mut().unwrap().cur = tid;
            return self.stop(Reason::ProgramBreak);
        }

        // One of ours: step back onto the instruction the breakpoint covers.
        let Some(mut c) = self.ctx(tid) else { return self.cont() };
        c.set_ip(addr);
        self.put(tid, &c);
        let r = c.regs();
        self.snap.state = if self.snap.state == State::Starting { State::Running } else { self.snap.state };
        let s = self.s.as_mut().unwrap();
        if s.rearm.as_ref().is_some_and(|x| x.tid != tid) {
            // Two threads hit breakpoints at the same moment. This one is held right now
            // and will run into its breakpoint again once the first is out of the way.
            return self.cont();
        }
        s.last_bp_tid = tid;

        let user = self.snap.bps.iter().position(|b| b.enabled && self.snap.bp_addr(b) == Some(addr));
        if let Some(i) = user {
            self.snap.bps[i].hits += 1;
        }
        let temp = s.temps.iter().position(|t| t.addr == addr && t.tid.is_none_or(|x| x == tid) && r.sp() >= t.min_sp);
        if let Some(i) = temp {
            let t = s.temps.remove(i);
            s.cur = tid;
            if s.plan == Plan::Out && s.plan_tid == tid && user.is_none() {
                self.unplant_if_unused(addr);
                return self.out_next();
            }
            return self.stop(t.reason);
        }
        if user.is_some() {
            s.cur = tid;
            return self.stop(Reason::Breakpoint);
        }
        if let Some(&(g, a)) = s.api_at.get(&addr) {
            let caller = s.proc.read_ptr(r.sp()).unwrap_or(0);
            // Windows calls its own functions all the time; only the program's calls count.
            let ours = s.modules.iter().any(|m| m.contains(caller) && (!m.system || m.crt));
            if ours {
                let api = &apis::GROUPS[g].apis[a];
                let args = self.api_args(&r, api.args);
                match self.snap.api[g] {
                    ApiMode::Stop => {
                        self.s.as_mut().unwrap().cur = tid;
                        self.log(LogKind::Api(g), format!("{}({args})", api.name), Some(caller));
                        return self.stop(Reason::Api { group: g, name: api.name, args, caller });
                    }
                    ApiMode::Log => self.log(LogKind::Api(g), format!("{}({args})", api.name), Some(caller)),
                    ApiMode::Off => {}
                }
            }
        }
        // Not for us (other thread, deeper recursion, only logging): carry on quietly.
        let keep = self.s.as_ref().unwrap().cur;
        self.s.as_mut().unwrap().cur = tid;
        self.start(Go::Run);
        if let Some(s) = &mut self.s {
            s.cur = keep;
        }
    }

    fn on_error(&mut self, tid: u32, rec: &EXCEPTION_RECORD, first: bool) {
        let code = rec.ExceptionCode as u32;
        let addr = rec.ExceptionAddress as u64;
        self.set_trap(tid, false);
        if self.s.as_ref().unwrap().rearm.as_ref().is_some_and(|r| r.tid == tid) {
            self.finish_rearm();
        }
        let s = self.s.as_mut().unwrap();
        s.pending = Some((tid, NOT_HANDLED));
        // Thread naming and debug-print are messages dressed up as errors.
        let harmless = matches!(code, 0x406D_1388 | 0x4001_0006 | 0x4001_000A | 0x4001_0005);
        let was_stepping = s.plan != Plan::None && s.plan_tid == tid;
        let access = (code == 0xC000_0005 && rec.NumberParameters >= 2).then(|| (rec.ExceptionInformation[0] as u64, rec.ExceptionInformation[1] as u64));
        if !harmless && (!first || was_stepping || self.opts.stop_on_handled_errors) {
            s.cur = tid;
            self.log(LogKind::Error, format!("{} at {addr:X}", exception_name(code)), Some(addr));
            return self.stop(Reason::Crash { code, addr, final_chance: !first, access });
        }
        if !harmless {
            self.log(LogKind::Error, format!("{} at {addr:X} (passed to the program to handle)", exception_name(code)), Some(addr));
        }
        self.cont();
    }
}

pub fn exception_name(code: u32) -> String {
    match code {
        0xC000_0005 => "Invalid memory access".into(),
        0xC000_0094 => "Division by zero".into(),
        0xC000_0095 => "Number too large (overflow)".into(),
        0xC000_00FD => "Stack overflow".into(),
        0xC000_001D => "Illegal instruction".into(),
        0xC000_0096 => "Privileged instruction".into(),
        0xC000_0374 => "Damaged heap memory".into(),
        0xC000_0409 => "Program detected its own corruption".into(),
        0xC000_0420 => "Assertion failed".into(),
        0xE06D_7363 => "C++ exception".into(),
        0xE043_4352 => ".NET exception".into(),
        0x8000_0002 => "Misaligned data".into(),
        c => format!("Error {c:X}"),
    }
}

// ───────────────────────────── Process list for "Attach" ─────────────────────────────

#[derive(Clone, Debug)]
pub struct ProcInfo {
    pub pid: u32,
    pub name: String,
    pub path: String,
    pub is32: bool,
    pub title: String,
    /// Lives in the Windows folder. Pausing some of these freezes the desktop.
    pub windows: bool,
}

/// Programs we are allowed to look at, ones with a visible window first.
pub fn list_processes() -> Vec<ProcInfo> {
    use windows_sys::Win32::System::Diagnostics::ToolHelp::*;
    use windows_sys::Win32::UI::WindowsAndMessaging::*;
    unsafe extern "system" fn each(h: HWND, l: LPARAM) -> i32 {
        let map = &mut *(l as *mut HashMap<u32, String>);
        if IsWindowVisible(h) != 0 {
            let mut b = [0u16; 256];
            let n = GetWindowTextW(h, b.as_mut_ptr(), 256);
            if n > 0 {
                let mut pid = 0;
                GetWindowThreadProcessId(h, &mut pid);
                map.entry(pid).or_insert_with(|| from_wide(&b));
            }
        }
        1
    }
    let mut out = vec![];
    unsafe {
        let mut titles: HashMap<u32, String> = HashMap::new();
        EnumWindows(Some(each), &mut titles as *mut _ as LPARAM);
        let snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
        let mut e: PROCESSENTRY32W = std::mem::zeroed();
        e.dwSize = std::mem::size_of::<PROCESSENTRY32W>() as u32;
        let mut ok = Process32FirstW(snap, &mut e);
        while ok != 0 {
            let pid = e.th32ProcessID;
            let h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION | PROCESS_VM_READ, 0, pid);
            if !h.is_null() && pid != std::process::id() {
                let mut b = [0u16; 1024];
                let mut n = 1024;
                let got = QueryFullProcessImageNameW(h, 0, b.as_mut_ptr(), &mut n);
                let mut wow = 0;
                IsWow64Process(h, &mut wow);
                if got != 0 {
                    let path = from_wide(&b);
                    out.push(ProcInfo { pid, name: from_wide(&e.szExeFile), windows: in_windows_folder(&path), path, is32: wow != 0, title: titles.get(&pid).cloned().unwrap_or_default() });
                }
            }
            if !h.is_null() {
                CloseHandle(h);
            }
            ok = Process32NextW(snap, &mut e);
        }
        CloseHandle(snap);
    }
    out.sort_by_key(|p| (p.title.is_empty(), p.name.to_lowercase()));
    out
}

fn in_windows_folder(path: &str) -> bool {
    let dir = std::env::var("SystemRoot").unwrap_or_else(|_| r"C:\Windows".into()).to_lowercase() + "\\";
    path.to_lowercase().starts_with(&dir)
}

pub fn same_file(a: &Path, b: &Path) -> bool {
    match (a.canonicalize(), b.canonicalize()) {
        (Ok(a), Ok(b)) => a == b,
        _ => a == b,
    }
}
