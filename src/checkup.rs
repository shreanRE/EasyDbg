//! The "Program check-up": plain-language facts about the file.

use crate::analysis::Text;
use crate::pe::{self, Image};

#[derive(Clone, Debug)]
pub struct Fact {
    pub title: &'static str,
    pub value: String,
    pub meaning: &'static str,
}

#[derive(Clone, Debug)]
pub struct Ability {
    pub title: &'static str,
    pub apis: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    pub language: String,
    pub packed: Option<String>,
    pub facts: Vec<Fact>,
    pub warnings: Vec<String>,
    pub abilities: Vec<Ability>,
}

fn entropy(b: &[u8]) -> f64 {
    let mut n = [0u32; 256];
    b.iter().for_each(|&x| n[x as usize] += 1);
    let len = b.len().max(1) as f64;
    n.iter().filter(|&&c| c > 0).map(|&c| c as f64 / len).map(|p| -p * p.log2()).sum()
}

const ABILITIES: &[(&str, &[&str])] = &[
    ("Shows windows or messages", &["MessageBox", "CreateWindowEx", "DialogBox", "TaskDialog"]),
    ("Reads and writes files", &["CreateFile", "WriteFile", "ReadFile", "DeleteFile", "CopyFile", "MoveFile", "fopen"]),
    ("Uses the registry", &["RegOpenKey", "RegSetValue", "RegQueryValue", "RegCreateKey", "RegDelete"]),
    ("Talks to the network", &["connect", "send", "recv", "socket", "InternetOpen", "WinHttpOpen", "HttpSendRequest", "URLDownloadToFile", "getaddrinfo", "WSAStartup"]),
    ("Starts other programs", &["CreateProcess", "ShellExecute", "WinExec", "system"]),
    ("Reaches into other programs", &["OpenProcess", "WriteProcessMemory", "ReadProcessMemory", "CreateRemoteThread", "VirtualAllocEx", "NtUnmapViewOfSection"]),
    ("Watches the keyboard or screen", &["SetWindowsHookEx", "GetAsyncKeyState", "GetKeyState", "RegisterRawInputDevices", "BitBlt"]),
    ("Uses encryption or hashing", &["CryptEncrypt", "CryptDecrypt", "CryptHashData", "BCryptEncrypt", "BCryptDecrypt", "BCryptHashData", "CryptProtectData"]),
    ("Checks for a debugger", &["IsDebuggerPresent", "CheckRemoteDebuggerPresent", "NtQueryInformationProcess", "OutputDebugString"]),
];

pub fn examine(img: &Image, strings: &[Text], has_pdb: bool) -> Report {
    let mut r = Report::default();
    let has = |needle: &str| strings.iter().any(|s| s.text.contains(needle));
    let imports_dll = |n: &str| img.imports.iter().any(|i| i.dll.to_ascii_lowercase().starts_with(n));
    let code = img.sections.iter().find(|s| s.exec);

    let go = code.is_some_and(|s| img.slice(s.rva, 64).windows(8).any(|w| w == b"Go build"));
    r.language = if img.is_dotnet() {
        ".NET (C# / VB)"
    } else if go {
        "Go"
    } else if has("/rustc/") || has("RUST_BACKTRACE") {
        "Rust"
    } else if has("PyInstaller") || has("_MEIPASS") {
        "Python (packed with PyInstaller)"
    } else if has("AutoIt") {
        "AutoIt script"
    } else if has("Borland") || has("Embarcadero") || img.sections.iter().any(|s| s.name == "CODE") {
        "Delphi / C++Builder"
    } else if imports_dll("msvbvm") {
        "Visual Basic 6"
    } else if imports_dll("cygwin") || imports_dll("msys-") {
        "C / C++ (Cygwin/MSYS)"
    } else if has("Mingw") || has("GCC: (") || has("libgcc") || (!img.has_rich && imports_dll("msvcrt")) {
        "C / C++ (MinGW / GCC)"
    } else if img.has_rich {
        "C / C++ (Microsoft Visual C++)"
    } else {
        "Unknown"
    }
    .to_string();

    // Packing: known names first, then suspicious structure.
    for (prefix, tool) in [
        ("UPX", "UPX"), (".vmp", "VMProtect"), (".themida", "Themida"), (".winlice", "WinLicense"), (".aspack", "ASPack"),
        (".MPRESS", "MPRESS"), (".petite", "Petite"), (".enigma", "Enigma Protector"), ("PEC2", "PECompact"), (".nsp", "NsPack"),
    ] {
        if img.sections.iter().any(|s| s.name.starts_with(prefix)) {
            r.packed = Some(tool.to_string());
            break;
        }
    }
    if r.packed.is_none() && !img.is_dotnet() {
        if let Some(s) = img.section_of(img.entry).filter(|s| s.raw_size > 4096) {
            if entropy(img.slice(s.rva, s.raw_size.min(s.vsize) as usize)) > 7.2 {
                r.packed = Some("an unknown packer".into());
            }
        }
    }

    let mut fact = |title, value: String, meaning| r.facts.push(Fact { title, value, meaning });
    fact("Type", if img.is64 { "64-bit program" } else { "32-bit program" }.into(),
        "64-bit programs use registers like RAX; 32-bit ones use EAX. EasyDbg handles both, so you don't have to choose.");
    fact("Looks like", if img.is_dll { "Library (DLL)" } else if img.gui { "Window program (GUI)" } else { "Console program (text window)" }.into(),
        "Console programs print text in a black window. GUI programs open their own windows.");
    fact("Made with", r.language.clone(), "A guess from traces the compiler leaves behind.");
    fact("Function names", if has_pdb { "Yes, a .pdb file was found".into() } else if !img.coff_symbols.is_empty() { "Yes, stored inside the program".into() } else { "No".to_string() },
        "With names you see main or check_password. Without them you see made-up names like func_1230.");
    fact("Signed by its publisher", if img.dirs[pe::DIR_SECURITY].0 != 0 { "A signature is present (not verified)" } else { "No" }.into(),
        "A signature can show who published a file. Changing even one byte breaks it.");
    fact("Moves in memory (ASLR)", if img.dll_chars & 0x40 != 0 { "Yes" } else { "No" }.into(),
        "If yes, addresses can differ between runs. EasyDbg keeps your breakpoints in the right place.");
    let mut dlls: Vec<_> = img.imports.iter().map(|i| i.dll.to_ascii_lowercase()).collect();
    dlls.sort();
    dlls.dedup();
    let functions = format!("{} from {} {}", img.imports.len(), dlls.len(), if dlls.len() == 1 { "library" } else { "libraries" });
    fact("Windows functions used", functions, "What a program asks Windows to do says a lot about it. See the list below.");

    for (title, apis) in ABILITIES {
        let mut hit: Vec<String> = img
            .imports
            .iter()
            .filter(|i| apis.iter().any(|a| match i.name.strip_prefix(a) {
                // Short names such as "send" must match exactly, apart from the A/W/Ex endings.
                Some(rest) => matches!(rest, "" | "A" | "W" | "Ex" | "ExA" | "ExW" | "ParamA" | "ParamW" | "Indirect" | "KeyA" | "KeyW" | "KeyExA" | "KeyExW" | "ValueA" | "ValueW"),
                None => false,
            }))
            .map(|i| i.name.clone())
            .collect();
        hit.sort();
        hit.dedup();
        if !hit.is_empty() {
            r.abilities.push(Ability { title, apis: hit });
        }
    }

    if img.is_dotnet() {
        r.warnings.push("This is a .NET program. Its real code is not machine code, so a debugger like this one (or x64dbg) shows only the .NET runtime. Use dnSpyEx or ILSpy instead: they show you nearly the original C#.".into());
    }
    if let Some(p) = &r.packed {
        r.warnings.push(format!("The program looks packed with {p}: the real code is compressed or encrypted until it runs. The text, functions and main shown here may be missing or belong to the unpacker."));
    }
    if r.language.starts_with("Python") {
        r.warnings.push("The real program is Python code bundled inside. This debugger will only show the loader.".into());
    }
    if img.is_dll {
        r.warnings.push("This is a DLL. You can look through it, but it cannot be started by itself.".into());
    }
    r
}
