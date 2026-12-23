#include <stdio.h>
#include <string.h>
#include <windows.h>
#pragma comment(lib, "user32.lib")

volatile int counter = 0;

__declspec(noinline) int check_password(const char *text) {
    int sum = 0;
    for (const char *p = text; *p; p++) sum += *p;
    counter++;
    return sum == 'o' + 'p' + 'e' + 'n';
}

__declspec(noinline) int add_up(int n) {
    int total = 0;
    for (int i = 1; i <= n; i++) { total += i; counter = total; }
    return total;
}

int main(int argc, char **argv) {
    const char *given = argc > 1 ? argv[1] : "nothing";
    if (argc > 2 && !strcmp(argv[2], "crash")) { *(volatile int *)0 = 1; }
    if (argc > 2 && !strcmp(argv[2], "sleep")) { for (;;) Sleep(50); }
    if (argc > 2 && !strcmp(argv[2], "file")) { FILE *f = fopen("easydbg_no_such_file.txt", "r"); if (f) fclose(f); }
    if (argc > 2 && !strcmp(argv[2], "raise")) { __try { RaiseException(0xE0001234, 0, 0, 0); } __except (1) { puts("handled"); } }
    printf("sum %d\n", add_up(10));
    if (check_password(given)) {
        puts("Correct password!");
        return 7;
    }
    puts("Wrong password, sorry.");
    return 3;
}
