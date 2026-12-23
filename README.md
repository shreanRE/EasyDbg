# EasyDbg

A debugger for Windows programs, 64-bit and 32-bit, made for people who are new to it.
One app handles both kinds. Every line of code is explained in plain words.

## Download

**[⬇ Download EasyDbg.exe](https://github.com/shreanRE/EasyDbg/releases/latest/download/EasyDbg.exe)** and open it.
It is one file for 64-bit Windows, and nothing has to be installed. Continue with [First steps](#first-steps).

The app is not signed, so Windows may show a warning the first time. Choose **More info**, then **Run anyway**.
Every version is built by GitHub from the code on this page; see [all versions](https://github.com/shreanRE/EasyDbg/releases).

## Build it yourself

You only need this if you want to change EasyDbg or prefer your own build.
It takes three steps, all typed into PowerShell.

**1. Install the tools** (once; skip what you already have)

```powershell
winget install -e --id Git.Git
```

```powershell
winget install -e --id Rustlang.Rustup
```

```powershell
winget install -e --id Microsoft.VisualStudio.2022.BuildTools --override "--wait --passive --add Microsoft.VisualStudio.Workload.VCTools --includeRecommended"
```

The last one is Microsoft's free C++ Build Tools, which Rust needs (several GB). If you have Visual Studio 2022
with "Desktop development with C++", you don't need it. **Close PowerShell and open it again** when all are done.

**2. Download and build EasyDbg** (a few minutes the first time)

```powershell
git clone https://github.com/shreanRE/EasyDbg.git
```

```powershell
cd EasyDbg
```

```powershell
cargo build --release
```

**3. Open it**

```powershell
.\target\release\easydbg.exe
```

That single file is the whole app, so you can copy it wherever you like.

<details>
<summary><b>Run the tests</b> (only if you want to change the code)</summary>

First build the small programs the tests take apart:

```powershell
& "C:\Program Files\Git\bin\bash.exe" tests/build_fixtures.sh
```

Then run all tests:

```powershell
cargo test
```

</details>

## Why EasyDbg if you are new to this?

[x64dbg](https://x64dbg.com) is a great debugger, but it is built for people who already read assembly.
EasyDbg is built for the time before that. This is what makes it easier to start with:

| When you want to... | EasyDbg | x64dbg |
|---|---|---|
| Understand the code | C code right next to the instructions, highlighted together as you step | Shows the instructions; C code needs a plugin |
| Know what a line does | A plain sentence for each line, such as "Jump if EAX is zero" | General help for each kind of instruction |
| Find where the program really starts | One click finds the main function | You find it yourself |
| Find what decides a message like "Wrong password" | "Find the check before it" goes to the jump that most likely decides it | Finds the text; you trace back yourself |
| Stop when something happens | Pick "Shows a message box" or "Compares two texts" from a list | Set breakpoints on Windows functions you know by name |
| See what kind of program it is | A short report in plain words | You put it together yourself |
| Debug 32-bit and 64-bit programs | The same app for both | A separate program for each |

x64dbg is the better choice once you need more: breakpoints with conditions, writing assembly, scripts, plugins,
a graph view, rebuilding imports of unpacked programs. It also has many years of use behind it, and EasyDbg is new.
Many people will do well to start here and move on to x64dbg later.

The comparison covers what x64dbg includes itself, going by its own feature list in December 2026.

## First steps

Open EasyDbg and drop a program on the window. The code view opens at its main function.
Press **Start** (F9) to run it; it stops at main. Press **Step over** (F8) to go line by line.

## One-click tools

| Tool | What it does |
|---|---|
| Find the main function | Skips the compiler's startup code and goes to the program's own code |
| Find by text | Lists every text in the program, the code that uses it, and "Find the check before it" |
| Explain this function | What it calls, which texts it uses, how it decides |
| Program check-up | 32 or 64-bit, compiler, packed or not, what it is able to do |
| Catch the next message box | Stops right before a message appears and shows what caused it |
| Record what it does | Logs files, registry, network, text comparisons and more, without stopping |
| Slow motion | Steps by itself about twice a second |
| Stay unnoticed | Hides the common signs of a debugger |

The **Stops** tab can pause on, or log, 12 kinds of events (typing, comparing text, opening files, closing and so on).

Right-click a line of code to always or never take a jump, make a function return a value, rename it or write a note.
"Save a copy" writes your changes to a new file. The original is never changed.
Names, notes, stops and changes are remembered for each program, in `%LOCALAPPDATA%\EasyDbg`.

## C code

Next to the instructions you see the same function as C code, like a decompiler shows it.

- The two sides move together: the C line that belongs to the current instruction is highlighted, while you step too.
- Click a line on either side to find its partner. All instructions of one C line get a bar in the margin.
- Click the margin of a C line to stop there. Double-click a function name to open it.
- It works inside DLLs too, Windows' own included: step into one, pause there, or double-click a call such as
  `MessageBoxW` while the program runs. Esc brings you back.
- Right-click to run to a line, rename a function, or copy the code.
- Drag the bar in the middle to change the sizes. **C code** (or the C key) hides it.

The C code is worked out from the machine code. The original names, comments and exact types are not stored in a
program, so variables get names such as `v1`, and functions `func_1030`. It normally does the same as the original, but when in doubt, trust
the instructions.

## Shortcuts

| Key | Action | Key | Action |
|---|---|---|---|
| F9 | Start / Continue | F12 | Pause |
| F8 | Step over | F7 | Step into |
| Ctrl+F9 | Finish function | F4 | Run to selected line |
| F2 | Stop at this line | Ctrl+F2 | Restart |
| Enter | Follow a call or jump | Esc | Back |
| X | Who uses this? | N | Rename function |
| ; | Write a note | Ctrl+G | Go to a name or address |
| Ctrl+O | Open a program | Ctrl+F | Texts in the program |
| C | Show or hide the C code | | |

## What it can't do

- The main finder can miss. When it isn't sure, it says so.
- .NET programs: use a .NET tool such as dnSpyEx instead.
- Packed or encrypted programs show little until they unpack themselves in memory.
- The lists of functions and texts cover the program itself. DLLs get C code, but most functions inside
  Windows have made-up names, because its DLLs only carry the names they share. The Windows kernel stays closed:
  that is where `__syscall(...)` leads.
- To open a Windows function by double-click, the program has to be running.
- C code of heavily optimised functions can contain `goto` and Intel's `_mm_...` functions, and rare
  instructions appear as `__asm`. AVX code is not translated.
- At most 4 watched values. Changes made by Windows itself aren't caught.
- "Compares two texts" sees calls to compare functions, not comparisons built into the program's code.
- "Stay unnoticed" doesn't defeat serious anti-debugging.
- No typing of your own assembly code, no stops with conditions, no ARM64.
- To debug a program that runs as administrator, start EasyDbg as administrator.

A program you open and start really runs. Use a virtual machine for anything you don't trust.
Only work on programs you own or are allowed to study.

## Licence

EasyDbg is open source under the [MIT licence](LICENSE): use it, change it and share it freely, just keep the
copyright notice. It is not connected to x64dbg.
