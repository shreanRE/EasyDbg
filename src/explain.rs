//! Turns machine instructions into plain sentences, and predicts jumps.

use crate::engine::Regs;
use iced_x86::{ConditionCode, FlowControl, Instruction, MemorySize, Mnemonic, OpKind, Register};

/// Gives a readable name to an address: a function, a text, a variable.
pub type Namer<'a> = &'a dyn Fn(u64) -> Option<String>;

pub fn number(v: i64) -> String {
    if (-9..=9).contains(&v) {
        format!("{v}")
    } else if v < 0 {
        format!("{v} (-0x{:X})", v.unsigned_abs())
    } else {
        format!("{v} (0x{v:X})")
    }
}

fn reg_name(r: Register) -> String {
    format!("{r:?}").to_uppercase()
}

fn operand(i: &Instruction, op: u32, name: Namer) -> String {
    match i.op_kind(op) {
        OpKind::Register => reg_name(i.op_register(op)),
        OpKind::Memory => memory(i, name),
        OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64 => {
            let t = i.near_branch_target();
            name(t).unwrap_or_else(|| format!("{t:X}"))
        }
        k if is_imm(k) => {
            let v = i.immediate(op);
            if v > 0xffff {
                if let Some(n) = name(v) {
                    return n;
                }
            }
            if v >= 0x40_0000 && v <= i64::MAX as u64 && v as u32 as i32 > 0 {
                return format!("0x{v:X}");
            }
            let signed = match i.op0_kind() {
                OpKind::Register if i.op0_register().size() == 4 => v as u32 as i32 as i64,
                OpKind::Memory if i.memory_size().size() == 4 => v as u32 as i32 as i64,
                k if is_imm(k) && i.code_size() == iced_x86::CodeSize::Code32 => v as u32 as i32 as i64,
                _ => v as i64,
            };
            // Bit masks and error codes such as 0xC0000005 are only recognisable in hexadecimal.
            let bits = matches!(i.mnemonic(), Mnemonic::And | Mnemonic::Or | Mnemonic::Xor | Mnemonic::Test);
            if signed < -0x1_0000 || (bits && signed < 0) {
                let wide = match i.op0_kind() {
                    OpKind::Register => i.op0_register().size() == 8,
                    OpKind::Memory => i.memory_size().size() == 8,
                    _ => false,
                };
                return if wide { format!("0x{signed:X}") } else { format!("0x{:X}", signed as u32) };
            }
            number(signed)
        }
        _ => "a value".into(),
    }
}

pub fn is_imm(k: OpKind) -> bool {
    matches!(
        k,
        OpKind::Immediate8 | OpKind::Immediate16 | OpKind::Immediate32 | OpKind::Immediate64 | OpKind::Immediate8to16
            | OpKind::Immediate8to32 | OpKind::Immediate8to64 | OpKind::Immediate32to64 | OpKind::Immediate8_2nd
    )
}

fn memory(i: &Instruction, name: Namer) -> String {
    let (b, x, d) = (i.memory_base(), i.memory_index(), i.memory_displacement64());
    if i.is_ip_rel_memory_operand() || (b == Register::None && x == Register::None) {
        if matches!(i.memory_segment(), Register::FS | Register::GS) {
            return "a Windows thread record".into();
        }
        return name(d).map(|n| format!("{n} in memory")).unwrap_or_else(|| format!("memory at {d:X}"));
    }
    let disp = if b.size() == 4 || x.size() == 4 { d as u32 as i32 as i64 } else { d as i64 };
    if x == Register::None {
        if matches!(b, Register::RBP | Register::EBP | Register::RSP | Register::ESP) {
            let s = if disp < 0 { "-" } else { "+" };
            return format!("the stack slot {}{s}0x{:X}", reg_name(b), disp.unsigned_abs());
        }
        if disp < 0 {
            return format!("the memory {} bytes before where {} points", disp.unsigned_abs(), reg_name(b));
        }
        return if disp == 0 { format!("the memory {} points to", reg_name(b)) } else { format!("the memory {} points to, {} bytes in", reg_name(b), disp) };
    }
    if b == Register::None {
        return format!("entry number {} of a table", reg_name(x));
    }
    format!("item {} of the list at {}", reg_name(x), reg_name(b))
}

/// "equal", "less", … as used after a comparison of A with B.
fn relation(c: ConditionCode) -> Option<&'static str> {
    use ConditionCode::*;
    Some(match c {
        e => "equals",
        ne => "is not equal to",
        l | b => "is less than",
        le | be => "is at most",
        g | a => "is greater than",
        ge | ae => "is at least",
        _ => return Option::None,
    })
}

fn condition(c: ConditionCode) -> &'static str {
    use ConditionCode::*;
    match c {
        e => "the last check was equal (or zero)",
        ne => "the last check was not equal (or not zero)",
        l | b => "the first value was less",
        le | be => "the first value was less or equal",
        g | a => "the first value was greater",
        ge | ae => "the first value was greater or equal",
        s => "the last result was negative",
        ns => "the last result was not negative",
        o => "the last result was too large to fit",
        no => "the last result fit",
        p => "the parity flag is set",
        np => "the parity flag is clear",
        None => "always",
    }
}

/// The condition in terms of the check just before it: "EAX equals 5".
fn condition_after(prev: Option<&Instruction>, c: ConditionCode, name: Namer) -> String {
    if let Some(p) = prev {
        match p.mnemonic() {
            Mnemonic::Cmp => {
                if let Some(r) = relation(c) {
                    return format!("{} {r} {}", operand(p, 0, name), operand(p, 1, name));
                }
            }
            Mnemonic::Test if p.op0_kind() == p.op1_kind() && p.op0_register() == p.op1_register() => {
                let r = reg_name(p.op0_register());
                match c {
                    ConditionCode::e => return format!("{r} is zero"),
                    ConditionCode::ne => return format!("{r} is not zero"),
                    ConditionCode::s => return format!("{r} is negative"),
                    ConditionCode::ns => return format!("{r} is not negative"),
                    ConditionCode::le => return format!("{r} is zero or negative"),
                    ConditionCode::g => return format!("{r} is greater than zero"),
                    _ => {}
                }
            }
            _ => {}
        }
    }
    condition(c).into()
}

/// One plain sentence. `prev` is the instruction just before, if known.
pub fn explain(i: &Instruction, prev: Option<&Instruction>, name: Namer) -> String {
    use Mnemonic::*;
    let o = |n| operand(i, n, name);
    let same = i.op_count() >= 2 && i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Register && i.op0_register() == i.op1_register();
    if i.flow_control() == FlowControl::ConditionalBranch {
        let t = o(0);
        if i.condition_code() != ConditionCode::None {
            return format!("Jump to {t} if {}", condition_after(prev, i.condition_code(), name));
        }
        return match i.mnemonic() {
            Loop | Loope | Loopne => format!("Count down CX and jump back to {t} until it reaches zero"),
            _ => format!("Jump to {t} if CX is zero"),
        };
    }
    let m = i.mnemonic();
    if i.has_rep_prefix() || i.has_repne_prefix() {
        match m {
            Movsb | Movsw | Movsd | Movsq => return "Copy a block of memory from RSI to RDI (RCX items)".into(),
            Stosb | Stosw | Stosd | Stosq => return "Fill memory at RDI with the value in RAX (RCX items)".into(),
            Scasb | Scasw => return "Search memory at RDI for the value in RAX (often: find the end of a text)".into(),
            Cmpsb | Cmpsw | Cmpsd => return "Compare two blocks of memory".into(),
            _ => {}
        }
    }
    match m {
        Mov | Movaps | Movups | Movdqa | Movdqu | Movq | Movd => {
            if i.op0_kind() == OpKind::Memory {
                format!("Store {} in {}", o(1), o(0))
            } else {
                format!("Set {} to {}", o(0), o(1))
            }
        }
        Movss | Movsd if i.op_count() == 2 => format!("Copy the decimal number {} into {}", o(1), o(0)),
        Movzx | Movsx | Movsxd => format!("Copy {} into {} (making it wider)", o(1), o(0)),
        Lea => {
            if i.is_ip_rel_memory_operand() || i.memory_base() == Register::None && i.memory_index() == Register::None {
                let d = i.memory_displacement64();
                format!("Point {} at {}", o(0), name(d).unwrap_or_else(|| format!("{d:X}")))
            } else if matches!(i.memory_base(), Register::RSP | Register::RBP | Register::ESP | Register::EBP) {
                format!("Point {} at {}", o(0), memory(i, name))
            } else {
                format!("Calculate an address or a sum and put it in {}", o(0))
            }
        }
        Push => format!("Put {} on the stack", o(0)),
        Pop => format!("Take the top value off the stack into {}", o(0)),
        Call => {
            if i.is_call_near() {
                format!("Call the function {}", o(0))
            } else if i.op0_kind() == OpKind::Register {
                format!("Call the function whose address is in {}", o(0))
            } else {
                format!("Call {}", o(0).replace(" in memory", ""))
            }
        }
        Ret => "Return to the caller (the result is usually in EAX/RAX)".into(),
        Jmp => {
            if i.is_jmp_short_or_near() {
                format!("Jump to {}", o(0))
            } else {
                format!("Jump to the address in {}", o(0))
            }
        }
        Cmp => format!("Compare {} with {}", o(0), o(1)),
        Test if same => format!("Check whether {} is zero", o(0)),
        Test => format!("Check whether {} and {} share any bits", o(0), o(1)),
        Xor if same => format!("Set {} to 0", o(0)),
        Xorps | Xorpd | Pxor if same => format!("Set {} to 0", o(0)),
        Sub | Add if i.op0_kind() == OpKind::Register && matches!(i.op0_register(), Register::RSP | Register::ESP) => {
            let reserve = i.mnemonic() == Sub;
            if is_imm(i.op1_kind()) {
                // Compilers also reserve space by adding a negative number.
                let v = if i.op0_register() == Register::ESP { i.immediate(1) as u32 as i32 as i64 } else { i.immediate(1) as i64 };
                if reserve == (v >= 0) {
                    format!("Reserve {} bytes on the stack for local variables", v.unsigned_abs())
                } else {
                    format!("Release {} bytes of stack", v.unsigned_abs())
                }
            } else if reserve {
                format!("Reserve space on the stack for local variables, {} bytes", o(1))
            } else {
                format!("Release {} bytes of stack", o(1))
            }
        }
        Add | Addss | Addsd => format!("Add {} to {}", o(1), o(0)),
        Sub | Subss | Subsd => format!("Subtract {} from {}", o(1), o(0)),
        Sbb if same => format!("Set {} to -1 if the last calculation wrapped around, otherwise 0", o(0)),
        Adc => format!("Add {} to {}, plus the carry from the last calculation", o(1), o(0)),
        Sbb => format!("Subtract {} from {}, minus the carry from the last calculation", o(1), o(0)),
        Inc => format!("Add 1 to {}", o(0)),
        Dec => format!("Subtract 1 from {}", o(0)),
        Neg => format!("Flip the sign of {}", o(0)),
        Not => format!("Flip every bit of {}", o(0)),
        Imul if i.op_count() == 3 => format!("Set {} to {} times {}", o(0), o(1), o(2)),
        Imul if i.op_count() == 2 => format!("Multiply {} by {}", o(0), o(1)),
        Imul | Mul => format!("Multiply RAX by {}", o(0)),
        Mulss | Mulsd => format!("Multiply {} by {}", o(0), o(1)),
        Idiv | Div => format!("Divide by {} (result in RAX, remainder in RDX)", o(0)),
        Divss | Divsd => format!("Divide {} by {}", o(0), o(1)),
        Xor => format!("Mix {} with {} (XOR, often used to scramble data)", o(0), o(1)),
        And => format!("Keep only the bits of {} that are also in {}", o(0), o(1)),
        Or => format!("Switch on the bits of {} in {}", o(1), o(0)),
        Shl => format!("Shift {} left by {} (multiplies by a power of 2)", o(0), o(1)),
        Shr | Sar => format!("Shift {} right by {} (divides by a power of 2)", o(0), o(1)),
        Rol | Ror => format!("Rotate the bits of {}", o(0)),
        Nop | Endbr64 | Endbr32 => "Do nothing".into(),
        Int3 => "Stop here if a debugger is attached".into(),
        Leave => "Clean up this function's stack area".into(),
        Cdq | Cqo | Cwde | Cdqe | Cwd | Cbw => "Prepare RAX for a signed calculation".into(),
        Syscall | Sysenter => "Hand over to the Windows kernel".into(),
        Cpuid => "Ask what this processor can do".into(),
        Rdtsc => "Read the processor's clock (sometimes used to notice debuggers)".into(),
        Xchg if same => "Do nothing".into(),
        Xchg => format!("Swap {} and {}", o(0), o(1)),
        Bt => format!("Look at one bit of {}", o(0)),
        Cvtsi2sd | Cvtsi2ss | Cvttsd2si | Cvttss2si | Cvtss2sd | Cvtsd2ss => format!("Convert {} to another number type in {}", o(1), o(0)),
        Comiss | Comisd | Ucomiss | Ucomisd => format!("Compare the decimal numbers {} and {}", o(0), o(1)),
        _ => {
            let c = i.condition_code();
            if c != ConditionCode::None {
                let cond = condition_after(prev, c, name);
                return if i.op_count() == 1 {
                    format!("Set {} to 1 if {cond}, otherwise 0", o(0))
                } else {
                    format!("Copy {} into {} only if {cond}", o(1), o(0))
                };
            }
            String::new()
        }
    }
}

pub fn condition_met(c: ConditionCode, flags: u64) -> bool {
    use ConditionCode::*;
    let f = |bit: u32| flags >> bit & 1 == 1;
    let (cf, pf, zf, sf, of) = (f(0), f(2), f(6), f(7), f(11));
    match c {
        None => true,
        o => of,
        no => !of,
        b => cf,
        ae => !cf,
        e => zf,
        ne => !zf,
        be => cf || zf,
        a => !cf && !zf,
        s => sf,
        ns => !sf,
        p => pf,
        np => !pf,
        l => sf != of,
        ge => sf == of,
        le => zf || sf != of,
        g => !zf && sf == of,
    }
}

/// Will this conditional jump be taken right now?
pub fn will_jump(i: &Instruction, r: &Regs) -> Option<bool> {
    if i.flow_control() != FlowControl::ConditionalBranch {
        return None;
    }
    let zf = r.flags >> 6 & 1 == 1;
    Some(match i.mnemonic() {
        Mnemonic::Jrcxz => r.g[1] == 0,
        Mnemonic::Jecxz => r.g[1] as u32 == 0,
        Mnemonic::Loop => r.g[1] != 1,
        Mnemonic::Loope => r.g[1] != 1 && zf,
        Mnemonic::Loopne => r.g[1] != 1 && !zf,
        _ if i.condition_code() != ConditionCode::None => condition_met(i.condition_code(), r.flags),
        _ => return None,
    })
}

/// Flags changed so that the jump goes the other way.
pub fn flip_jump(i: &Instruction, flags: u64) -> Option<u64> {
    let now = condition_met(i.condition_code(), flags);
    // Try single flags first (zero, carry, sign, overflow, parity), then pairs.
    let bits = [6u32, 0, 7, 11, 2];
    let one = bits.iter().map(|b| flags ^ 1 << b);
    let two = bits.iter().flat_map(|a| bits.iter().map(move |b| flags ^ (1 << a) ^ (1 << b)));
    one.chain(two).find(|&f| condition_met(i.condition_code(), f) != now)
}

pub fn reg_value(r: Register, regs: &Regs) -> Option<u64> {
    let full = r.full_register();
    if full == Register::RIP {
        return Some(regs.ip);
    }
    if !full.is_gpr64() {
        return None;
    }
    let v = regs.g[full.number()];
    Some(match r.size() {
        8 => v,
        4 => v as u32 as u64,
        2 => v as u16 as u64,
        _ if matches!(r, Register::AH | Register::CH | Register::DH | Register::BH) => v >> 8 & 0xff,
        _ => v & 0xff,
    })
}

/// Address of the memory operand with the current register values.
pub fn memory_address(i: &Instruction, regs: &Regs) -> Option<u64> {
    let op = (0..i.op_count()).find(|&o| i.op_kind(o) == OpKind::Memory)?;
    if matches!(i.memory_segment(), Register::FS | Register::GS) {
        return None;
    }
    i.virtual_address(op, 0, |r, _, _| match r {
        Register::CS | Register::DS | Register::ES | Register::SS => Some(0),
        _ => reg_value(r, regs),
    })
}

/// The present value of an operand (integers up to 8 bytes).
pub fn operand_value(i: &Instruction, op: u32, regs: &Regs, read: &dyn Fn(u64, usize) -> Vec<u8>) -> Option<u64> {
    match i.op_kind(op) {
        OpKind::Register => reg_value(i.op_register(op), regs),
        OpKind::Memory => {
            let n = i.memory_size().size();
            if n == 0 || n > 8 || i.memory_size() == MemorySize::Unknown {
                return None;
            }
            let b = read(memory_address(i, regs)?, n);
            (b.len() == n).then(|| b.iter().rev().fold(0, |v, &x| v << 8 | x as u64))
        }
        k if is_imm(k) => {
            let v = i.immediate(op);
            Some(match i.op0_kind() {
                OpKind::Register => match i.op0_register().size() {
                    1 => v & 0xff,
                    2 => v & 0xffff,
                    4 => v & 0xffff_ffff,
                    _ => v,
                },
                OpKind::Memory => match i.memory_size().size() {
                    1 => v & 0xff,
                    2 => v & 0xffff,
                    4 => v & 0xffff_ffff,
                    _ => v,
                },
                _ => v,
            })
        }
        _ => None,
    }
}

/// What each register is usually for; shown when pointing at it.
pub fn register_help(name: &str) -> &'static str {
    match name.trim_start_matches(['r', 'e']) {
        "ax" => "Results. After a function returns, its answer is here.",
        "cx" => "64-bit programs: the 1st argument of a function. Also used for counting.",
        "dx" => "64-bit programs: the 2nd argument of a function. Also holds remainders.",
        "8" => "64-bit programs: the 3rd argument of a function.",
        "9" => "64-bit programs: the 4th argument of a function.",
        "bx" => "General storage. Functions must leave it as they found it.",
        "sp" => "Top of the stack: where local values and return addresses live.",
        "bp" => "Often marks the current function's own stack area.",
        "si" => "General storage, or the source when copying memory.",
        "di" => "General storage, or the destination when copying memory.",
        "ip" => "Where the program is now: the next instruction to run.",
        _ => "General storage.",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use iced_x86::{Decoder, DecoderOptions};

    fn dec(b: &[u8]) -> Instruction {
        Decoder::with_ip(64, b, 0x1000, DecoderOptions::NONE).decode()
    }
    fn none(_: u64) -> Option<String> {
        None
    }

    #[test]
    fn sentences() {
        assert_eq!(explain(&dec(&[0x31, 0xc0]), None, &none), "Set EAX to 0");
        assert_eq!(explain(&dec(&[0x85, 0xc0]), None, &none), "Check whether EAX is zero");
        let cmp = dec(&[0x83, 0xf8, 0x05]);
        assert_eq!(explain(&cmp, None, &none), "Compare EAX with 5");
        assert_eq!(explain(&dec(&[0x74, 0x10]), Some(&cmp), &none), "Jump to 1012 if EAX equals 5");
        assert_eq!(explain(&dec(&[0x74, 0x10]), Some(&dec(&[0x85, 0xc0])), &none), "Jump to 1012 if EAX is zero");
        assert_eq!(explain(&dec(&[0x83, 0xc0, 0xff]), None, &none), "Add -1 to EAX");
        assert_eq!(explain(&dec(&[0x48, 0x83, 0xec, 0x28]), None, &none), "Reserve 40 bytes on the stack for local variables");
        let x86 = |b: &[u8]| explain(&Decoder::with_ip(32, b, 0x1000, DecoderOptions::NONE).decode(), None, &none);
        assert_eq!(x86(&[0x83, 0xc4, 0xec]), "Reserve 20 bytes on the stack for local variables");
        assert_eq!(x86(&[0x83, 0xc4, 0x08]), "Release 8 bytes of stack");
        assert_eq!(x86(&[0x3d, 0x05, 0, 0, 0xc0]), "Compare EAX with 0xC0000005");
        assert_eq!(x86(&[0x6a, 0xfe]), "Put -2 on the stack");
        assert_eq!(x86(&[0x68, 0xfe, 0xff, 0xff, 0xff]), "Put -2 on the stack");
        assert_eq!(explain(&dec(&[0x48, 0x2b, 0xe0]), None, &none), "Reserve space on the stack for local variables, RAX bytes");
    }

    #[test]
    fn every_jump_can_be_flipped() {
        for cc in 0x70..0x80u8 {
            let i = dec(&[cc, 0x10]);
            for flags in 0..0x1000u64 {
                let r = Regs { flags, ..Default::default() };
                let before = will_jump(&i, &r).unwrap();
                let r2 = Regs { flags: flip_jump(&i, flags).unwrap(), ..Default::default() };
                assert_ne!(before, will_jump(&i, &r2).unwrap(), "{cc:x} {flags:x}");
            }
        }
    }

    #[test]
    fn high_byte_registers() {
        let mut r = Regs::default();
        r.g[0] = 0x1234;
        assert_eq!(reg_value(Register::AH, &r), Some(0x12));
        assert_eq!(reg_value(Register::AL, &r), Some(0x34));
    }
}
