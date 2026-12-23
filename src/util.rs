pub fn wide(s: &str) -> Vec<u16> {
    s.encode_utf16().chain([0]).collect()
}

pub fn from_wide(w: &[u16]) -> String {
    let n = w.iter().position(|&c| c == 0).unwrap_or(w.len());
    String::from_utf16_lossy(&w[..n])
}

/// Shortens long text for one-line display and makes control characters visible.
pub fn one_line(s: &str, max: usize) -> String {
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i >= max {
            out.push('…');
            break;
        }
        match c {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push('·'),
            c => out.push(c),
        }
    }
    out
}

/// Parses "401000", "0x401000", "401000h" as a hexadecimal address.
pub fn parse_hex(s: &str) -> Option<u64> {
    let t = s.trim().replace(['`', '_'], "");
    let t = t.strip_prefix("0x").or(t.strip_prefix("0X")).unwrap_or(&t);
    let t = t.strip_suffix(['h', 'H']).unwrap_or(t);
    u64::from_str_radix(t, 16).ok()
}

/// Parses a value the way a beginner types it: decimal, negative, or 0x-hex.
pub fn parse_value(s: &str) -> Option<u64> {
    let t = s.trim();
    if let Some(h) = t.strip_prefix("0x").or(t.strip_prefix("0X")) {
        return u64::from_str_radix(h, 16).ok();
    }
    t.parse::<u64>().ok().or_else(|| t.parse::<i64>().ok().map(|v| v as u64))
}

fn printable(b: u8) -> bool {
    (0x20..0x7f).contains(&b) || matches!(b, b'\n' | b'\r' | b'\t')
}

/// Recognises text at the start of `b`. Returns (text, is_utf16).
pub fn text_at(b: &[u8], min: usize) -> Option<(String, bool)> {
    // ASCII / UTF-8, zero terminated
    if let Some(n) = b.iter().position(|&c| c == 0) {
        if n >= min {
            if let Ok(s) = std::str::from_utf8(&b[..n]) {
                if s.bytes().all(|c| c >= 0x80 || printable(c)) {
                    return Some((s.to_string(), false));
                }
            }
        }
    }
    // UTF-16, zero terminated
    let mut out = String::new();
    for c in b.chunks_exact(2) {
        match u16::from_le_bytes([c[0], c[1]]) {
            0 => return (out.chars().count() >= min).then_some((out, true)),
            u if u < 0x80 && printable(u as u8) => out.push(u as u8 as char),
            // Latin, Greek, Cyrillic…; wider ranges produce too many false hits.
            u @ 0xa0..=0x4ff => out.push(char::from_u32(u as u32)?),
            _ => return None,
        }
    }
    None
}
