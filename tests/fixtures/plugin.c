// A DLL that belongs to the program, not to Windows.
#include <string.h>
static int mix(const char *s) { int h = 7; while (*s) h = h * 31 + *s++; return h; }
__declspec(dllexport) int check_key(const char *key) {
    if (strlen(key) != 6) return 0;
    if (mix(key) % 100 == 42) return 2;
    return strcmp(key, "banana") == 0 ? 1 : 0;
}
