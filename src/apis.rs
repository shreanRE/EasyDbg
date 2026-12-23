//! Windows functions grouped by what a person would call them ("Shows a message box").

#[derive(Clone, Copy, Debug)]
pub enum Arg {
    /// Not worth showing.
    Skip,
    /// Text, 8-bit characters.
    A(&'static str),
    /// Text, 16-bit characters.
    W(&'static str),
    /// Text with a length given by argument number n.
    An(&'static str, usize),
    Wn(&'static str, usize),
    Num(&'static str),
    Hex(&'static str),
}
use Arg::*;

pub struct Api {
    /// DLL names (lower case, no extension) that hold the real code.
    pub dlls: &'static [&'static str],
    pub name: &'static str,
    pub args: &'static [Arg],
}

pub struct Group {
    pub id: &'static str,
    pub title: &'static str,
    /// Finishes the sentence "The program is about to …"
    pub doing: &'static str,
    pub tip: &'static str,
    pub apis: &'static [Api],
}

const USER: &[&str] = &["user32"];
/// Most live in kernelbase; some have their real body in kernel32 (the engine skips plain jumps).
const KB: &[&str] = &["kernelbase", "kernel32"];
const CRT: &[&str] = &["ucrtbase", "ucrtbased", "msvcrt"];

macro_rules! api {
    ($d:expr, $n:expr $(, $a:expr)*) => { Api { dlls: $d, name: $n, args: &[$($a),*] } };
}

pub const GROUPS: &[Group] = &[
    Group {
        id: "message", title: "Shows a message box", doing: "show a message box",
        tip: "Great for finding the code behind an error such as \"Wrong password\".",
        apis: &[
            api!(USER, "MessageBoxA", Skip, A("text"), A("title")),
            api!(USER, "MessageBoxW", Skip, W("text"), W("title")),
            api!(USER, "MessageBoxExA", Skip, A("text"), A("title")),
            api!(USER, "MessageBoxExW", Skip, W("text"), W("title")),
            api!(USER, "MessageBoxIndirectA"), api!(USER, "MessageBoxIndirectW"),
            api!(&["comctl32"], "TaskDialog", Skip, Skip, W("title"), W("heading"), W("text")),
            api!(&["comctl32"], "TaskDialogIndirect"),
        ],
    },
    Group {
        id: "input", title: "Reads what you typed", doing: "read text that you typed",
        tip: "Stops when the program collects text from a text box or the console.",
        apis: &[
            api!(USER, "GetWindowTextA"), api!(USER, "GetWindowTextW"),
            api!(USER, "GetDlgItemTextA", Skip, Num("item")), api!(USER, "GetDlgItemTextW", Skip, Num("item")),
            api!(USER, "GetDlgItemInt", Skip, Num("item")),
            api!(KB, "ReadConsoleA"), api!(KB, "ReadConsoleW"),
            api!(CRT, "fgets"), api!(CRT, "fgetws"), api!(CRT, "gets"), api!(CRT, "gets_s"), api!(CRT, "getchar"),
            api!(&["ucrtbase", "ucrtbased"], "__stdio_common_vfscanf"), api!(&["msvcrt"], "scanf"),
        ],
    },
    Group {
        id: "compare", title: "Compares two texts", doing: "compare two pieces of text",
        tip: "Often shows the expected text right next to yours. Some programs compare text without calling a function, and those are missed.",
        apis: &[
            api!(CRT, "strcmp", A("first"), A("second")), api!(CRT, "_stricmp", A("first"), A("second")),
            api!(CRT, "strncmp", A("first"), A("second"), Num("length")), api!(CRT, "_strnicmp", A("first"), A("second"), Num("length")),
            api!(CRT, "wcscmp", W("first"), W("second")), api!(CRT, "_wcsicmp", W("first"), W("second")),
            api!(CRT, "wcsncmp", W("first"), W("second"), Num("length")), api!(CRT, "_wcsnicmp", W("first"), W("second"), Num("length")),
            api!(KB, "lstrcmpA", A("first"), A("second")), api!(KB, "lstrcmpW", W("first"), W("second")),
            api!(KB, "lstrcmpiA", A("first"), A("second")), api!(KB, "lstrcmpiW", W("first"), W("second")),
            api!(KB, "CompareStringA", Skip, Skip, A("first"), Skip, A("second")), api!(KB, "CompareStringW", Skip, Skip, W("first"), Skip, W("second")),
            api!(KB, "CompareStringEx", Skip, Skip, W("first"), Skip, W("second")),
            api!(KB, "CompareStringOrdinal", W("first"), Skip, W("second")),
            api!(&["vcruntime140", "vcruntime140d", "msvcrt"], "strstr", A("text"), A("looking for")),
        ],
    },
    Group {
        id: "print", title: "Prints or writes data", doing: "write some data",
        tip: "Console output and writing to files both go through here.",
        apis: &[
            api!(KB, "WriteConsoleA", Skip, An("text", 2)), api!(KB, "WriteConsoleW", Skip, Wn("text", 2)),
            api!(KB, "WriteFile", Skip, An("data", 2), Num("size")),
        ],
    },
    Group {
        id: "file", title: "Opens or deletes a file", doing: "open or change a file",
        tip: "Shows which files the program touches.",
        apis: &[
            api!(KB, "CreateFileA", A("file")), api!(KB, "CreateFileW", W("file")),
            api!(KB, "DeleteFileA", A("file")), api!(KB, "DeleteFileW", W("file")),
            api!(KB, "CopyFileExW", W("from"), W("to")), api!(KB, "MoveFileExW", W("from"), W("to")),
            api!(KB, "CreateDirectoryW", W("folder")), api!(KB, "RemoveDirectoryW", W("folder")),
        ],
    },
    Group {
        id: "registry", title: "Uses the registry", doing: "use the Windows registry",
        tip: "The registry is where Windows and many programs keep their settings.",
        apis: &[
            api!(KB, "RegOpenKeyExA", Skip, A("key")), api!(KB, "RegOpenKeyExW", Skip, W("key")),
            api!(KB, "RegCreateKeyExA", Skip, A("key")), api!(KB, "RegCreateKeyExW", Skip, W("key")),
            api!(KB, "RegQueryValueExA", Skip, A("value")), api!(KB, "RegQueryValueExW", Skip, W("value")),
            api!(KB, "RegSetValueExA", Skip, A("value")), api!(KB, "RegSetValueExW", Skip, W("value")),
            api!(KB, "RegGetValueA", Skip, A("key"), A("value")), api!(KB, "RegGetValueW", Skip, W("key"), W("value")),
            api!(KB, "RegDeleteValueW", Skip, W("value")),
        ],
    },
    Group {
        id: "network", title: "Uses the network", doing: "use the network",
        tip: "Shows which servers the program contacts.",
        apis: &[
            api!(&["ws2_32"], "connect"), api!(&["ws2_32"], "WSAConnect"),
            api!(&["ws2_32"], "getaddrinfo", A("server"), A("port")), api!(&["ws2_32"], "GetAddrInfoW", W("server"), W("port")),
            api!(&["ws2_32"], "GetAddrInfoExW", W("server"), W("port")), api!(&["ws2_32"], "gethostbyname", A("server")),
            api!(&["ws2_32"], "send", Skip, An("data", 2), Num("size")), api!(&["ws2_32"], "recv"),
            api!(&["winhttp"], "WinHttpConnect", Skip, W("server"), Num("port")),
            api!(&["winhttp"], "WinHttpOpenRequest", Skip, W("method"), W("path")),
            api!(&["wininet"], "InternetConnectA", Skip, A("server"), Num("port")), api!(&["wininet"], "InternetConnectW", Skip, W("server"), Num("port")),
            api!(&["wininet"], "InternetOpenUrlA", Skip, A("url")), api!(&["wininet"], "InternetOpenUrlW", Skip, W("url")),
            api!(&["urlmon"], "URLDownloadToFileW", Skip, W("url"), W("file")),
        ],
    },
    Group {
        id: "process", title: "Starts another program", doing: "start another program",
        tip: "Stops before the other program runs.",
        apis: &[
            api!(KB, "CreateProcessA", A("program"), A("command")), api!(KB, "CreateProcessW", W("program"), W("command")),
            api!(&["kernel32"], "WinExec", A("command")),
            api!(&["shell32"], "ShellExecuteA", Skip, A("action"), A("file"), A("arguments")),
            api!(&["shell32"], "ShellExecuteW", Skip, W("action"), W("file"), W("arguments")),
            api!(&["shell32"], "ShellExecuteExW"),
        ],
    },
    Group {
        id: "window", title: "Creates a window", doing: "create a window",
        tip: "Every button and text box is a window too, so this can stop many times.",
        apis: &[
            api!(USER, "CreateWindowExA", Skip, A("kind"), A("title")), api!(USER, "CreateWindowExW", Skip, W("kind"), W("title")),
            api!(USER, "DialogBoxParamA"), api!(USER, "DialogBoxParamW"), api!(USER, "CreateDialogParamA"), api!(USER, "CreateDialogParamW"),
        ],
    },
    Group {
        id: "library", title: "Loads a library", doing: "load a library or look up a function in one",
        tip: "Programs often look up functions this way to hide what they use.",
        apis: &[
            api!(KB, "LoadLibraryA", A("library")), api!(KB, "LoadLibraryW", W("library")),
            api!(KB, "LoadLibraryExA", A("library")), api!(KB, "LoadLibraryExW", W("library")),
            api!(&["kernel32"], "GetProcAddress", Skip, A("function")),
        ],
    },
    Group {
        id: "antidebug", title: "Checks for a debugger", doing: "check whether a debugger is watching",
        tip: "If it finds one the program may quit or behave differently. See \"Stay unnoticed\" in Tools.",
        apis: &[
            api!(KB, "IsDebuggerPresent"), api!(KB, "CheckRemoteDebuggerPresent"),
            api!(&["ntdll"], "NtQueryInformationProcess", Skip, Num("question")),
        ],
    },
    Group {
        id: "exit", title: "Is about to close", doing: "close",
        tip: "Stops just before the program ends, so its window stays open and you can read the last output.",
        apis: &[api!(&["kernel32"], "ExitProcess", Num("exit code")), api!(KB, "TerminateProcess", Hex("process"), Num("exit code"))],
    },
];

pub fn group_index(id: &str) -> Option<usize> {
    GROUPS.iter().position(|g| g.id == id)
}

/// A few words on common Windows and C functions, for the notes column.
pub fn describe(name: &str) -> Option<&'static str> {
    let base = name.strip_suffix(['A', 'W']).filter(|b| b.len() > 3).unwrap_or(name);
    Some(match base {
        "MessageBox" | "MessageBoxEx" => "shows a message box",
        "GetWindowText" | "GetDlgItemText" => "reads text from a window or text box",
        "SetWindowText" | "SetDlgItemText" => "changes the text of a window",
        "CreateFile" => "opens or creates a file",
        "ReadFile" | "fread" => "reads from a file",
        "WriteFile" | "fwrite" => "writes to a file",
        "WriteConsole" => "prints to the console",
        "CloseHandle" => "closes something it opened earlier",
        "LoadLibrary" | "LoadLibraryEx" => "loads a DLL",
        "GetProcAddress" => "looks up a function by name",
        "GetModuleHandle" => "finds an already loaded DLL",
        "GetLastError" => "asks why the last Windows call failed",
        "VirtualAlloc" | "HeapAlloc" | "malloc" | "calloc" | "operator new" => "reserves memory",
        "VirtualFree" | "HeapFree" | "free" | "operator delete" => "releases memory",
        "VirtualProtect" => "changes what a piece of memory may be used for",
        "Sleep" => "waits for a while",
        "ExitProcess" | "exit" | "_exit" => "ends the program",
        "CreateThread" => "starts a second line of work (thread)",
        "WaitForSingleObject" => "waits until something finishes",
        "CreateProcess" | "ShellExecute" | "ShellExecuteEx" | "WinExec" | "system" => "starts another program",
        "RegOpenKeyEx" => "opens a registry key",
        "RegQueryValueEx" | "RegGetValue" => "reads a registry value",
        "RegSetValueEx" => "writes a registry value",
        "IsDebuggerPresent" | "CheckRemoteDebuggerPresent" => "checks whether a debugger is watching",
        "QueryPerformanceCounter" | "GetTickCount" | "GetTickCount64" => "reads a clock",
        "strcmp" | "wcscmp" | "lstrcmp" | "lstrcmpi" | "_stricmp" | "_wcsicmp" | "strncmp" | "CompareString" => "compares two texts (0 means equal)",
        "memcmp" => "compares two pieces of memory (0 means equal)",
        "strlen" | "wcslen" | "lstrlen" => "counts the characters of a text",
        "strcpy" | "strcpy_s" | "wcscpy" | "lstrcpy" => "copies a text",
        "strcat" | "strcat_s" | "wcscat" => "joins two texts",
        "strstr" | "wcsstr" => "searches for text inside text",
        "memcpy" | "memmove" => "copies memory",
        "memset" => "fills memory with one value",
        "printf" | "wprintf" | "puts" | "putchar" | "__stdio_common_vfprintf" => "prints text",
        "sprintf" | "wsprintf" | "__stdio_common_vsprintf" | "__stdio_common_vsprintf_s" => "builds a text",
        "scanf" | "fgets" | "gets" | "getchar" | "__stdio_common_vfscanf" => "reads typed text",
        "fopen" | "fopen_s" => "opens a file",
        "fclose" => "closes a file",
        "atoi" | "strtol" => "turns text into a number",
        "rand" => "makes a random-looking number",
        "connect" => "connects to a server",
        "send" => "sends data over the network",
        "recv" => "receives data from the network",
        "__security_check_cookie" => "compiler safety check, safe to ignore",
        "__acrt_iob_func" => "gets the console input/output stream",
        _ => return None,
    })
}
