#include <stdio.h>
int wmain(int argc, wchar_t **argv) { wprintf(L"args %d %s\n", argc, argv[0]); return argc; }
