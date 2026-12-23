#!/bin/bash
# Builds the test programs into tests/bin (needs Visual Studio C++). Runs compilers in parallel.
cd "$(dirname "$0")"; mkdir -p bin; cd bin
# Visual Studio itself, or the free Build Tools (they go to the other folder)
VC=$(ls -d "/c/Program Files/Microsoft Visual Studio/2022/"*/VC/Tools/MSVC/* "/c/Program Files (x86)/Microsoft Visual Studio/2022/"*/VC/Tools/MSVC/* 2>/dev/null | head -1)
[ -n "$VC" ] || { echo "Visual Studio 2022 with C++ was not found."; exit 1; }
KIT="/c/Program Files (x86)/Windows Kits/10"; V=$(ls "$KIT/Lib" | tail -1)
w() { cygpath -w "$1"; }
export INCLUDE="$(w "$VC/include");$(w "$KIT/Include/$V/ucrt");$(w "$KIT/Include/$V/um");$(w "$KIT/Include/$V/shared")"
export MSYS2_ARG_CONV_EXCL='*'
one() { # arch src crt opt
  local n="$(basename "${2%.*}")_$1_$3_$4"; mkdir -p "obj/$n"
  LIB="$(w "$VC/lib/$1");$(w "$KIT/Lib/$V/ucrt/$1");$(w "$KIT/Lib/$V/um/$1")" \
  "$VC/bin/Hostx64/$1/cl.exe" /nologo /W0 /EHsc /D_CRT_SECURE_NO_WARNINGS /$3 /$4 "/Foobj\\$n\\" "/Fe$n.exe" "/Fm$n.map" "..\\fixtures\\$2" $5 >"obj/$n/log" 2>&1 || { echo "FAIL $n"; cat "obj/$n/log"; }
}
export -f one w; export VC KIT V
{ for a in x64 x86; do for s in crackme.c gui.c wide.c noargs.cpp threads.c trap.c; do for c in MD MT MTd MDd; do for o in O2 Od; do echo "$a $s $c $o"; done; done; done; done; } |
  xargs -P 6 -L 1 bash -c 'one "$@"' _
# Link-time optimised builds (hardest for the main finder)
ltcg() { local n="ltcg_${2%.*}_$1"; mkdir -p "obj/${n:?}"
  LIB="$(w "$VC/lib/$1");$(w "$KIT/Lib/$V/ucrt/$1");$(w "$KIT/Lib/$V/um/$1")" \
  "$VC/bin/Hostx64/$1/cl.exe" /nologo /W0 /EHsc /D_CRT_SECURE_NO_WARNINGS /GL /O2 /MT "/Foobj/${n:?}/" "/Fe${n:?}.exe" "/Fm${n:?}.map" "../fixtures/$2" >"obj/${n:?}/log" 2>&1 || echo "FAIL $n"; }
for a in x64 x86; do for s in crackme.c gui.c noargs.cpp trap.c; do ltcg $a $s & done; done; wait
# Programs whose startup code is shaped like MinGW's
mingwlike() { local n="mingwlike_$1_$2"; mkdir -p "obj/${n:?}"
  LIB="$(w "$VC/lib/$1");$(w "$KIT/Lib/$V/ucrt/$1");$(w "$KIT/Lib/$V/um/$1")" \
  "$VC/bin/Hostx64/$1/cl.exe" /nologo /W0 /$2 /GS- /Oi "/Foobj/${n:?}/" "/Fe${n:?}.exe" "/Fm${n:?}.map" ../fixtures/mingwlike.c ../fixtures/mingwlike_main.c /link /NODEFAULTLIB /ENTRY:start_here /SUBSYSTEM:CONSOLE kernel32.lib >"obj/${n:?}/log" 2>&1 || { echo "FAIL $n"; cat "obj/${n:?}/log"; }; }
for a in x64 x86; do for o in O1 O2 Od; do mingwlike $a $o & done; done; wait
# One pair with full debug symbols
for a in x64 x86; do mkdir -p obj/sym_$a; LIB="$(w "$VC/lib/$a");$(w "$KIT/Lib/$V/ucrt/$a");$(w "$KIT/Lib/$V/um/$a")" "$VC/bin/Hostx64/$a/cl.exe" /nologo /D_CRT_SECURE_NO_WARNINGS /Zi /Od /MD "/Foobj\\sym_$a\\" "/Fdobj\\sym_$a\\" "/Fesym_$a.exe" '..\fixtures\crackme.c' >obj/sym_$a/log 2>&1 & done; wait
# A program with a DLL of its own
withdll() { mkdir -p obj/dll_$1; export LIB="$(w "$VC/lib/$1");$(w "$KIT/Lib/$V/ucrt/$1");$(w "$KIT/Lib/$V/um/$1")"
  "$VC/bin/Hostx64/$1/cl.exe" /nologo /O2 /MD /LD "/Foobj/dll_$1/" "/Feplugin_$1.dll" ../fixtures/plugin.c >obj/dll_$1/log 2>&1 &&
  "$VC/bin/Hostx64/$1/cl.exe" /nologo /O2 /MD "/Foobj/dll_$1/" "/Fehost_$1.exe" ../fixtures/host.c plugin_$1.lib >>obj/dll_$1/log 2>&1 || { echo "FAIL dll $1"; cat obj/dll_$1/log; }; }
for a in x64 x86; do withdll $a & done; wait
ls *.exe | wc -l
