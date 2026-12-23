#include <windows.h>
#include <string.h>
#include <stdio.h>
volatile LONG done = 0;
DWORD WINAPI work(void *p) {
    for (int i = 0; i < 300; i++) { char b[16]; sprintf(b, "%d", i); if (lstrcmpA(b, "x") != 0) InterlockedIncrement(&done); }
    return 0;
}
int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "dbg")) return IsDebuggerPresent() ? 1 : 0;
    HANDLE h[4];
    for (int i = 0; i < 4; i++) h[i] = CreateThread(0, 0, work, 0, 0, 0);
    WaitForMultipleObjects(4, h, TRUE, INFINITE);
    return done;
}
