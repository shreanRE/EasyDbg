#include <windows.h>
#include <string.h>
#pragma comment(lib, "user32.lib")
int WINAPI WinMain(HINSTANCE h, HINSTANCE p, LPSTR cmd, int show) {
    if (strstr(cmd, "quiet")) return 5;
    MessageBoxW(0, L"Hello from the test program", L"EasyDbg test", 0);
    return show ? 5 : 6;
}
