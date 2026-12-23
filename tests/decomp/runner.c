// Calls every function twice: the original, and what came out of the decompiler.
#include <windows.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
unsigned char *img;
typedef struct { const char *name; void *a, *b; } pair;
extern pair pairs[];
extern int npairs;
static unsigned seed = 12345;
static unsigned rnd(void) { seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5; return seed; }
static int num(int n) { static const int fixed[] = { 0, 1, -1, 2, 5, 7, 10, -10, 100, 'a', 'b', 'e', 0x7fffffff, (int)0x80000000, 1000, -101 }; if (n < 256) return 0; return rnd() % 3 == 0 ? fixed[rnd() % 16] : rnd() % 2 ? (int)(rnd() % 400) - 200 : (int)rnd(); }
static volatile int now = -1, tick;
static DWORD WINAPI watch(void *p) { int last = -1, same = 0; for (;;) { Sleep(100); if (tick == last) { if (++same > 15) { printf("STUCK %d %s\n", now, pairs[now].name); fflush(stdout); ExitProcess(3); } } else same = 0; last = tick; } }
static const char *texts[] = { "", "a", "hello world", "secret", "password", "  -123abc", "987", "abcba", "aaabbbbccd", "The quick brown fox", "xyz", "level", "12e5", "pass", "zz zz  zz", "aeiou" };
static int one(pair *p, int round) {
    int a = round < 16 ? round : num(256), b = round < 16 ? 5 - round : num(256);
    char o1[256] = { 0 }, o2[256] = { 0 };
    if (p->name[0] == 't') { int x = ((int (*)(int, int))p->a)(a, b), y = ((int (*)(int, int))p->b)(a, b); if (x != y) { printf("WRONG %s(%d, %d) = %d, decompiled says %d\n", p->name, a, b, x, y); return 1; } }
    if (p->name[0] == 's') { const char *s = texts[round % 16]; int x = ((int (*)(const char *, char *))p->a)(s, o1), y = ((int (*)(const char *, char *))p->b)(s, o2); if (x != y || memcmp(o1, o2, 256)) { printf("WRONG %s(\"%s\") = %d \"%s\", decompiled says %d \"%s\"\n", p->name, s, x, o1, y, o2); return 1; } }
    if (p->name[0] == 'l') { int v[32], w[32], n = 6 + round % 20; for (int i = 0; i < 32; i++) v[i] = w[i] = i % 5 == 3 ? 'x' : (int)(rnd() % 1000) - 300; int x = ((int (*)(int *, int))p->a)(v, n), y = ((int (*)(int *, int))p->b)(w, n); if (x != y || memcmp(v, w, sizeof v)) { printf("WRONG %s(n=%d) = %d, decompiled says %d%s\n", p->name, n, x, y, memcmp(v, w, sizeof v) ? ", memory differs" : ""); return 1; } }
    if (p->name[0] == 'f') { double c = a / 8.0, d = round % 7 == 0 ? c : (b % 1000) / 4.0; double x = ((double (*)(double, double))p->a)(c, d), y = ((double (*)(double, double))p->b)(c, d); if (x != y) { printf("WRONG %s(%g, %g) = %g, decompiled says %g\n", p->name, c, d, x, y); return 1; } }
    if (p->name[0] == 'q') { __int64 c = (__int64)a * num(256) + b, d = round % 5 ? (__int64)b * a : c; __int64 x = ((__int64 (*)(__int64, __int64))p->a)(c, d), y = ((__int64 (*)(__int64, __int64))p->b)(c, d); if (x != y) { printf("WRONG %s(%lld, %lld) = %lld, decompiled says %lld\n", p->name, c, d, x, y); return 1; } }
    return 0;
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "rb");
    img = VirtualAlloc((void *)(sizeof(void *) == 8 ? 0x200000000 : 0x20000000), 1 << 24, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE);
    if (!img) { printf("NO ROOM\n"); return 1; }
    fread(img, 1, 1 << 24, f);
    fclose(f);
    CreateThread(0, 0, watch, 0, 0, 0);
    int good = 0;
    for (now = argc > 2 ? atoi(argv[2]) : 0; now < npairs; now++) {
        int bad = 0;
        printf("RUN %d %s\n", now, pairs[now].name);
        fflush(stdout);
        seed = 12345 + now;
        for (int r = 0; r < 300 && !bad; r++) {
            tick++;
            __try { bad = one(&pairs[now], r); } __except (1) { printf("CRASH %s\n", pairs[now].name); bad = 1; }
        }
        good += !bad;
    }
    printf("GOOD %d\n", good);
    return 0;
}
