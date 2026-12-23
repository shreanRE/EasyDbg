//! What is known about common C and Windows functions: what they take and give back.

#[derive(Clone, PartialEq, Debug)]
pub enum Ty {
    Void,
    /// Size in bytes, signed.
    Int(u8, bool),
    /// Plain `char` / `wchar_t`: text.
    Char,
    Wide,
    Bool,
    Flt(u8),
    Ptr(Box<Ty>),
    /// A structure the program uses, by number.
    Struct(usize),
    /// A Windows name for something of this size.
    Named(&'static str, u8),
}

impl Ty {
    pub fn ptr(self) -> Ty { Ty::Ptr(Box::new(self)) }
    pub fn size(&self, ptr: u8) -> u8 {
        match self {
            Ty::Void => 0, Ty::Int(w, _) | Ty::Flt(w) | Ty::Named(_, w) => if *w == 0 { ptr } else { *w },
            Ty::Char | Ty::Bool => 1, Ty::Wide => 2, Ty::Ptr(_) => ptr, Ty::Struct(_) => 0,
        }
    }
    pub fn is_ptr(&self) -> bool { matches!(self, Ty::Ptr(_)) }
}

#[derive(Clone, Debug)]
pub struct Sig {
    pub ret: Ty,
    pub args: Vec<Ty>,
    pub variadic: bool,
    /// A good variable name for the result.
    pub hint: &'static str,
    /// The call never comes back.
    pub noreturn: bool,
}

fn ty(c: char, ptr: u8) -> Ty {
    match c {
        'v' => Ty::Void,
        'i' | 'b' => Ty::Int(4, true),
        'u' => Ty::Int(4, false),
        'c' => Ty::Int(1, true),
        // A character passed as int.
        'a' => Ty::Named("letter", 4),
        'z' => Ty::Int(ptr, false),
        'n' => Ty::Int(ptr, true),
        'l' => Ty::Int(8, true),
        'q' => Ty::Int(8, false),
        'f' => Ty::Flt(4),
        'd' => Ty::Flt(8),
        's' => Ty::Char.ptr(),
        'w' => Ty::Wide.ptr(),
        'p' => Ty::Void.ptr(),
        'x' => Ty::Int(4, false).ptr(),
        'y' => Ty::Int(4, true).ptr(),
        'h' => Ty::Named("HANDLE", 0),
        'W' => Ty::Named("HWND", 0),
        'M' => Ty::Named("HMODULE", 0),
        'K' => Ty::Named("HKEY", 0),
        'S' => Ty::Named("SOCKET", 0),
        'F' => Ty::Named("FILE *", 0),
        _ => Ty::Int(ptr, true),
    }
}

/// name, result and arguments (one letter each, '.' = any number more, '!' = never returns), name for the result
const LIST: &str = "
strlen zs length|strcmp iss result|strncmp issz result|_stricmp iss result|_strnicmp issz result|strcpy sss|strncpy sssz|strcat sss|strncat sssz
strcpy_s iszs|strncpy_s iszsz|strcat_s iszs|strchr ssa found|strrchr ssa found|strstr sss found|strtok sss word|strdup ss copy|_strdup ss copy|strpbrk sss found|strspn zss|strcspn zss
wcslen zw length|wcscmp iww result|wcsncmp iwwz result|_wcsicmp iww result|_wcsnicmp iwwz result|wcscpy www|wcsncpy wwwz|wcscat www|wcscpy_s iwzw|wcscat_s iwzw|wcsncpy_s iwzwz|wcschr wwa found|wcsrchr wwa found|wcsstr www found|_wcsdup ww copy
memcpy pppz|memmove pppz|memset ppiz|memcmp ippz result|memchr ppaz found|malloc pz memory|calloc pzz memory|realloc ppz memory|free vp|_msize zp size|_aligned_malloc pzz memory|_aligned_free vp
printf is.|wprintf iw.|sprintf iss.|swprintf iwzw.|sprintf_s iszs.|swprintf_s iwzw.|snprintf iszs.|_snprintf iszs.|_snwprintf iwzw.|_snprintf_s iszzs.|fprintf iFs.|fwprintf iFw.|puts is|fputs isF|putchar ia|fputc iaF|putc iaF|_putws iw
vprintf isp|vfprintf iFsp|vsprintf issp|vsnprintf iszsp|vsprintf_s iszsp|vswprintf iwzwp|scanf is.|scanf_s is.|sscanf iss.|sscanf_s iss.|fscanf iFs.|fscanf_s iFs.|wscanf iw.|swscanf iww.
gets ss line|gets_s ssz line|fgets ssiF line|fgetws wwiF line|getchar i key|_getch i key|_getche i key|_kbhit i|fgetc iF byte|getc iF byte|ungetc iiF
fopen Fss file|_wfopen Fww file|_fsopen Fssi file|fopen_s ipss|_wfopen_s ipww|fclose iF|fread zpzzF count|fwrite zpzzF count|fseek iFii|_fseeki64 iFli|ftell iF position|_ftelli64 lF position|rewind vF|fflush iF|feof iF|ferror iF|remove is|rename iss|_unlink is|setvbuf iFsiz|setbuf vFs|freopen Fssi|tmpfile F file
atoi is number|atol is number|_atoi64 ls number|atof ds number|strtol ispi number|strtoul uspi number|strtoll lspi number|strtoull qspi number|_strtoi64 lspi number|_strtoui64 qspi number|strtod dsp number|_wtoi iw number|wcstol iwpi number|_itoa sisi|_itoa_s iiszi|_ultoa susi|_ltoa sisi
exit v!i|_exit v!i|_Exit v!i|abort v!|quick_exit v!i|_cexit v|atexit ip|_onexit pp|system is|getenv ss value|_wgetenv ww value|getenv_s ipszs|_putenv is|_dupenv_s ppps
rand i random|srand vu|time lp now|_time64 lp now|_time32 ip now|clock i ticks|_localtime64 pp date|_localtime64_s ipp|_gmtime64 pp date|_mktime64 lp now|strftime zszsp|asctime sp text|_ctime64 sp text|difftime dll
toupper ii|tolower ii|isalpha ii|isdigit ii|isspace ii|isalnum ii|isupper ii|islower ii|isprint ii|ispunct ii|isxdigit ii|towupper ii|towlower ii|iswalpha ii|iswdigit ii|iswspace ii|abs ii|labs ii|qsort vpzzp|bsearch ppppzzp found
sqrt dd|pow ddd|sin dd|cos dd|tan dd|asin dd|acos dd|atan dd|atan2 ddd|exp dd|log dd|log10 dd|log2 dd|floor dd|ceil dd|fabs dd|fmod ddd|round dd|sqrtf ff|powf fff|sinf ff|cosf ff|tanf ff|atan2f fff|expf ff|logf ff|floorf ff|ceilf ff|fabsf ff|fmodf fff|roundf ff|lround id|lroundf if
_byteswap_ulong uu|_byteswap_uint64 qq|_rotl uui|_rotr uui|_rotl64 qqi|_rotr64 qqi|__popcnt uu|_alldiv lll|_allmul lll|_allrem lll|_aulldiv qqq|_aullrem qqq|_ftol2 ld|_ftol2_sse ld|signal pip|raise ii|setlocale sis|_set_app_type vi|__p___argc y|__p___argv p|_errno y|perror vs|strerror si text|_access isi|_open isi. fd|_close ii|_read iipu count|_write iipu count|_lseek iiii|_stat64 isp|_mkdir is|_chdir is|_getcwd ssi|_beginthreadex hpupput thread|_beginthread npup thread
__acrt_iob_func Fu stream|__stdio_common_vfprintf iqFspp|__stdio_common_vfprintf_s iqFspp|__stdio_common_vsprintf iqszspp|__stdio_common_vsprintf_s iqszspp|__stdio_common_vsnprintf_s iqszzspp|__stdio_common_vfscanf iqFspp|__stdio_common_vsscanf iqszspp|__stdio_common_vfwprintf iqFwpp|__stdio_common_vswprintf iqwzwpp|__local_stdio_printf_options p options
??2@YAPAXI@Z pz memory|??2@YAPEAX_K@Z pz memory|??3@YAXPAX@Z vp|??3@YAXPEAX@Z vp|??3@YAXPEAX_K@Z vpz|??3@YAXPAXI@Z vpz|??_U@YAPAXI@Z pz memory|??_U@YAPEAX_K@Z pz memory|??_V@YAXPAX@Z vp|??_V@YAXPEAX@Z vp|operator.new pz memory|operator.new[] pz memory|_CxxThrowException v!pp|_purecall v!|_invalid_parameter_noinfo v|_invalid_parameter_noinfo_noreturn v!|terminate v!|__report_gsfailure v!z|__fastfail v!u|_wassert v!wwu|_amsg_exit v!i
MessageBoxA iWssu answer|MessageBoxW iWwwu answer|MessageBoxExA iWssui answer|MessageBoxExW iWwwui answer|GetWindowTextA iWsi length|GetWindowTextW iWwi length|SetWindowTextA iWs|SetWindowTextW iWw|GetDlgItem WWi control|GetDlgItemTextA uWisi length|GetDlgItemTextW uWiwi length|GetDlgItemInt uWiyi number|SetDlgItemTextA iWis|SetDlgItemTextW iWiw|SetDlgItemInt iWiui
CreateWindowExA WussuiiiiWpMp window|CreateWindowExW WuwwuiiiiWpMp window|ShowWindow iWi|UpdateWindow iW|DestroyWindow iW|DefWindowProcA nWuzn|DefWindowProcW nWuzn|RegisterClassA up|RegisterClassW up|RegisterClassExA up|RegisterClassExW up|GetMessageA ipWuu|GetMessageW ipWuu|PeekMessageA ipWuuu|PeekMessageW ipWuuu|TranslateMessage ip|DispatchMessageA np|DispatchMessageW np|PostQuitMessage vi|SendMessageA nWuzn|SendMessageW nWuzn|PostMessageA iWuzn|PostMessageW iWuzn|SendDlgItemMessageA nWiuzn|SendDlgItemMessageW nWiuzn
DialogBoxParamA nMsWpn|DialogBoxParamW nMwWpn|CreateDialogParamA WMsWpn window|CreateDialogParamW WMwWpn window|EndDialog iWn|FindWindowA Wss window|FindWindowW Www window|GetForegroundWindow W window|SetForegroundWindow iW|EnableWindow iWi|SetFocus WW|GetDesktopWindow W window|GetSystemMetrics ii|LoadIconA hMs icon|LoadIconW hMw icon|LoadCursorA hMs cursor|LoadCursorW hMw cursor|LoadStringA iMusi length|LoadStringW iMuwi length|GetDC hW dc|ReleaseDC iWh|BeginPaint hWp dc|EndPaint iWp|InvalidateRect iWpi|GetClientRect iWp|GetWindowRect iWp|MoveWindow iWiiiii|SetWindowPos iWWiiiiu|SetTimer zWzup|KillTimer iWz|wsprintfA iss.|wsprintfW iww.|GetAsyncKeyState ii|GetKeyState ii|GetCursorPos ip|SetCursorPos iii|OpenClipboard iW|CloseClipboard i|GetClipboardData hu|SetClipboardData huh|EmptyClipboard i|MessageBeep iu
CreateFileA hsuupuuh file|CreateFileW hwuupuuh file|ReadFile ihpuxp|WriteFile ihpuxp|CloseHandle ih|DeleteFileA is|DeleteFileW iw|CopyFileA issi|CopyFileW iwwi|MoveFileA iss|MoveFileW iww|MoveFileExA issu|MoveFileExW iwwu|GetFileSize uhx size|GetFileSizeEx ihp|SetFilePointer uhiyu|SetFilePointerEx ihlpu|SetEndOfFile ih|FlushFileBuffers ih|GetFileAttributesA us attributes|GetFileAttributesW uw attributes|SetFileAttributesA isu|SetFileAttributesW iwu|CreateDirectoryA isp|CreateDirectoryW iwp|RemoveDirectoryA is|RemoveDirectoryW iw|FindFirstFileA hsp search|FindFirstFileW hwp search|FindNextFileA ihp|FindNextFileW ihp|FindClose ih|GetTempPathA uus|GetTempPathW uuw|GetTempFileNameA ussus|GetTempFileNameW uwwuw|GetCurrentDirectoryA uus|GetCurrentDirectoryW uuw|SetCurrentDirectoryA is|SetCurrentDirectoryW iw|GetFullPathNameA usuyp|GetFullPathNameW uwuwp|GetFileType uh|CreateFileMappingA hhpuuus mapping|CreateFileMappingW hhpuuuw mapping|MapViewOfFile phuuuz view|UnmapViewOfFile ip|DeviceIoControl ihupupuxp|CreatePipe ippPu
GetLastError u error|SetLastError vu|FormatMessageA uupuusup length|FormatMessageW uupuuwup length|GetModuleHandleA Ms module|GetModuleHandleW Mw module|GetModuleHandleExA iusp|GetModuleHandleExW iuwp|GetModuleFileNameA uMsu length|GetModuleFileNameW uMwu length|LoadLibraryA Ms module|LoadLibraryW Mw module|LoadLibraryExA Mshu module|LoadLibraryExW Mwhu module|FreeLibrary iM|GetProcAddress pMs function|GetCommandLineA s command_line|GetCommandLineW w command_line|CommandLineToArgvW pwy arguments|GetEnvironmentVariableA ussu length|GetEnvironmentVariableW uwwu length|SetEnvironmentVariableA iss|SetEnvironmentVariableW iww|ExpandEnvironmentStringsA ussu|ExpandEnvironmentStringsW uwwu|GetEnvironmentStringsW w|FreeEnvironmentStringsW iw
Sleep vu|SleepEx uui|ExitProcess v!u|TerminateProcess ihu|ExitThread v!u|GetCurrentProcess h process|GetCurrentProcessId u process_id|GetCurrentThread h thread|GetCurrentThreadId u thread_id|OpenProcess huiu process|CreateProcessA isspppiupspp|CreateProcessW iwwpppiupwpp|GetExitCodeProcess ihx|GetExitCodeThread ihx|CreateThread hpzppux thread|CreateRemoteThread hhpzppux thread|OpenThread huiu thread|SuspendThread uh|ResumeThread uh|TerminateThread ihu|WaitForSingleObject uhu result|WaitForSingleObjectEx uhui result|WaitForMultipleObjects uupiu result|CreateEventA hpiis event|CreateEventW hpiiw event|SetEvent ih|ResetEvent ih|CreateMutexA hpis mutex|CreateMutexW hpiw mutex|ReleaseMutex ih|OpenMutexA huis mutex|OpenMutexW huiw mutex|CreateSemaphoreA hpiis semaphore|CreateSemaphoreW hpiiw semaphore|ReleaseSemaphore ihiy
InitializeCriticalSection vp|InitializeCriticalSectionAndSpinCount ipu|InitializeCriticalSectionEx ipuu|EnterCriticalSection vp|LeaveCriticalSection vp|TryEnterCriticalSection ip|DeleteCriticalSection vp|AcquireSRWLockExclusive vp|ReleaseSRWLockExclusive vp|AcquireSRWLockShared vp|ReleaseSRWLockShared vp|InitializeSListHead vp|TlsAlloc u slot|TlsFree iu|TlsGetValue pu|TlsSetValue iup|FlsAlloc up|FlsFree iu|FlsGetValue pu|FlsSetValue iup
VirtualAlloc ppzuu memory|VirtualAllocEx phpzuu memory|VirtualFree ipzu|VirtualFreeEx ihpzu|VirtualProtect ipzux|VirtualProtectEx ihpzux|VirtualQuery zppz|ReadProcessMemory ihppzp|WriteProcessMemory ihppzp|HeapAlloc phuz memory|HeapReAlloc phupz memory|HeapFree ihup|HeapSize zhup size|HeapCreate huzz heap|HeapDestroy ih|GetProcessHeap h heap|GlobalAlloc huz memory|GlobalFree hh|GlobalLock ph|GlobalUnlock ih|LocalAlloc puz memory|LocalFree pp
GetTickCount u ticks|GetTickCount64 q ticks|QueryPerformanceCounter ip|QueryPerformanceFrequency ip|GetSystemTime vp|GetLocalTime vp|GetSystemTimeAsFileTime vp|FileTimeToSystemTime ipp|SystemTimeToFileTime ipp|FileTimeToLocalFileTime ipp|GetSystemInfo vp|GetNativeSystemInfo vp|GetVersion u version|GetVersionExA ip|GetVersionExW ip|GetComputerNameA isx|GetComputerNameW iwx|GetUserNameA isx|GetUserNameW iwx|GetSystemDirectoryA usu|GetSystemDirectoryW uwu|GetWindowsDirectoryA usu|GetWindowsDirectoryW uwu|GlobalMemoryStatusEx ip|GetDiskFreeSpaceExW iwppp|GetDriveTypeW uw|GetLogicalDrives u|GetVolumeInformationA issuxxxsu|GetVolumeInformationW iwwuxxxwu
IsDebuggerPresent i|CheckRemoteDebuggerPresent ihy|OutputDebugStringA vs|OutputDebugStringW vw|DebugBreak v|RaiseException vuuup|SetUnhandledExceptionFilter pp|UnhandledExceptionFilter ip|IsProcessorFeaturePresent iu|NtQueryInformationProcess ihupux|RtlCaptureContext vp|RtlLookupFunctionEntry pzpp|RtlVirtualUnwind puzzpppp|CreateToolhelp32Snapshot huu snapshot|Process32First ihp|Process32Next ihp|Process32FirstW ihp|Process32NextW ihp|Module32FirstW ihp|Module32NextW ihp
GetStdHandle hu console|SetStdHandle iuh|WriteConsoleA ihpuxp|WriteConsoleW ihpuxp|ReadConsoleA ihpuxp|ReadConsoleW ihpuxp|GetConsoleMode ihx|SetConsoleMode ihu|AllocConsole i|FreeConsole i|SetConsoleTitleA is|SetConsoleTitleW iw|SetConsoleTextAttribute ihu|SetConsoleCursorPosition ihu|GetConsoleScreenBufferInfo ihp|SetConsoleOutputCP iu|SetConsoleCtrlHandler ipi|GetConsoleWindow W window|GetConsoleOutputCP u|GetACP u|GetCPInfo iup|GetStartupInfoA vp|GetStartupInfoW vp
lstrcmpA iss result|lstrcmpW iww result|lstrcmpiA iss result|lstrcmpiW iww result|lstrlenA is length|lstrlenW iw length|lstrcpyA sss|lstrcpyW www|lstrcpynA sssi|lstrcpynW wwwi|lstrcatA sss|lstrcatW www|CompareStringA iuusisi result|CompareStringW iuuwiwi result|CompareStringOrdinal iwiwii result|MultiByteToWideChar iuusiwi length|WideCharToMultiByte iuuwisisy length|CharUpperA ss|CharLowerA ss|CharUpperW ww|CharLowerW ww|IsCharAlphaA ic|EncodePointer pp|DecodePointer pp
RegOpenKeyExA iKsuup error|RegOpenKeyExW iKwuup error|RegOpenKeyA iKsp error|RegCreateKeyExA iKsusuuppx error|RegCreateKeyExW iKwuwuuppx error|RegQueryValueExA iKsxxpx error|RegQueryValueExW iKwxxpx error|RegSetValueExA iKsuupu error|RegSetValueExW iKwuupu error|RegGetValueA iKssuxpx error|RegGetValueW iKwwuxpx error|RegDeleteValueA iKs|RegDeleteValueW iKw|RegDeleteKeyA iKs|RegDeleteKeyW iKw|RegCloseKey iK|RegEnumKeyExA iKusxxsxp error|RegEnumKeyExW iKuwxxwxp error|OpenProcessToken ihup|LookupPrivilegeValueA issp|LookupPrivilegeValueW iwwp|AdjustTokenPrivileges ihipupx|GetTokenInformation ihupux|OpenSCManagerA hssu|OpenSCManagerW hwwu
WSAStartup iup error|WSACleanup i|WSAGetLastError i error|socket Siii socket|connect iSpi result|bind iSpi result|listen iSi result|accept SSpy client|send iSsii count|recv iSsii count|sendto iSsiipi count|recvfrom iSsiipy count|closesocket iS|shutdown iSi|select ipppp|setsockopt iSiisi|ioctlsocket iSix|gethostbyname ps host|getaddrinfo issPp error|freeaddrinfo vp|GetAddrInfoW iwwpp error|inet_addr us|inet_ntoa su|inet_pton iisp|htons uu|htonl uu|ntohs uu|ntohl uu
ShellExecuteA hWssssi result|ShellExecuteW hWwwwwi result|ShellExecuteExA ip|ShellExecuteExW ip|WinExec usu|SHGetFolderPathA iWihus|SHGetFolderPathW iWihuw|URLDownloadToFileA ipssup error|URLDownloadToFileW ipwwup error|InternetOpenA hsussu session|InternetOpenW hwuwwu session|InternetOpenUrlA hhssuuz request|InternetOpenUrlW hhwwuuz request|InternetConnectA hhsussuuz connection|InternetConnectW hhwuwwuuz connection|InternetReadFile ihpux|InternetCloseHandle ih|HttpOpenRequestA hhssssPuz request|HttpSendRequestA ihsupu
WinHttpOpen hwuwwu session|WinHttpConnect hhwuu connection|WinHttpOpenRequest hhwwwwpu request|WinHttpSendRequest ihwupuuz|WinHttpReceiveResponse ihp|WinHttpQueryDataAvailable ihx|WinHttpReadData ihpux|WinHttpCloseHandle ih
CoInitialize ip|CoInitializeEx ipu|CoUninitialize v|CoCreateInstance ippupp|SysAllocString ww|SysFreeString vw|CreateCompatibleDC hh dc|CreateCompatibleBitmap hhii bitmap|SelectObject hhh|DeleteObject ih|DeleteDC ih|BitBlt ihiiiihiiu|TextOutA ihiisi|TextOutW ihiiwi|CreateFontA hiiiiiuuuuuuuus font|CreateSolidBrush hu brush|GetStockObject hi|SetBkMode ihi|SetTextColor uhu|FillRect ihph|GetSystemMenu hWi|CryptAcquireContextA ipssuu|CryptAcquireContextW ipwwuu|BCryptGenRandom ippuu
";

pub fn sig(name: &str, ptr: u8) -> Option<Sig> {
    use std::collections::HashMap;
    use std::sync::OnceLock;
    static MAP: OnceLock<HashMap<String, (&'static str, &'static str)>> = OnceLock::new();
    let map = MAP.get_or_init(|| {
        LIST.split(['|', '\n'])
            .filter_map(|l| {
                let mut p = l.split_whitespace();
                let n = p.next()?.replace("operator.", "operator ");
                Some((n, (p.next()?, p.next().unwrap_or(""))))
            })
            .collect()
    });
    let (code, hint) = *map.get(name)?;
    let mut c = code.chars();
    let ret = ty(c.next()?, ptr);
    let rest: Vec<char> = c.collect();
    Some(Sig {
        ret,
        args: rest.iter().filter(|c| !matches!(c, '.' | '!')).map(|&c| ty(c, ptr)).collect(),
        variadic: rest.contains(&'.'),
        noreturn: rest.contains(&'!'),
        hint,
    })
}

/// How many values a printf or scanf text asks for, and which are floating point.
pub fn format_args(fmt: &str, scan: bool) -> Vec<Ty> {
    let mut out = vec![];
    let mut c = fmt.chars().peekable();
    while let Some(x) = c.next() {
        if x != '%' { continue; }
        if c.peek() == Some(&'%') { c.next(); continue; }
        let mut long = 0;
        let mut skip = false;
        while let Some(&y) = c.peek() {
            c.next();
            match y {
                '*' if scan => skip = true,
                '*' => out.push(Ty::Int(4, true)),
                'l' => long += 1,
                'I' => { if c.peek() == Some(&'6') { long = 2; } }
                'j' | 'z' | 't' => long = 3,
                'h' | 'w' | 'L' | '-' | '+' | ' ' | '#' | '.' | '0'..='9' => {}
                _ => {
                    let w = if long >= 2 { 8 } else { 4 };
                    if skip { break; }
                    out.push(if scan { match y { 's' | 'c' | '[' => Ty::Char.ptr(), 'f' | 'g' | 'e' => Ty::Flt(if long > 0 { 8 } else { 4 }).ptr(), _ => Ty::Int(w, true).ptr() } } else {
                        match y {
                            'f' | 'F' | 'g' | 'G' | 'e' | 'E' | 'a' | 'A' => Ty::Flt(8),
                            's' => if long > 0 { Ty::Wide.ptr() } else { Ty::Char.ptr() },
                            'S' => Ty::Wide.ptr(),
                            'p' => Ty::Void.ptr(),
                            'u' | 'x' | 'X' | 'o' => Ty::Int(if long == 3 { 0 } else { w }, false),
                            _ => Ty::Int(if long == 3 { 0 } else { w }, true),
                        }
                    });
                    break;
                }
            }
        }
    }
    out
}

#[test]
fn list_is_well_formed() {
    for l in LIST.split(['|', '\n']).filter(|l| !l.trim().is_empty()) {
        let n = l.split_whitespace().next().unwrap().replace("operator.", "operator ");
        assert!(sig(&n, 8).is_some(), "{l}");
    }
    let s = sig("fgets", 8).unwrap();
    assert_eq!(s.args.len(), 3);
    assert!(sig("exit", 4).unwrap().noreturn);
    assert_eq!(format_args("%d %s %5.2f %%", false).len(), 3);
}
