// Small functions of many kinds. The test decompiles them, compiles the result again,
// and checks that both versions give the same answers.
#include <string.h>
#include <stdlib.h>
#include <math.h>
#include <stdio.h>
#define T __declspec(noinline)
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned __int64 u64; typedef __int64 i64;

T int i_dummy(int x) { return x / 2; }
T int t_sum(int a, int b) { return a + b * 3 - (a ^ 5); }
T int t_div10(int a, int b) { return a / 10 + b % 7; }
T u32 t_udiv(u32 a, u32 b) { return a / 10 + b % 7 + a / 3 + b % 1000; }
T int t_pow2(int a, int b) { return a / 8 + b % 16 + a / 2; }
T int t_vardiv(int a, int b) { b = (b & 0xff) + 1; return a / b * 2 + a % b; }
T int t_max3(int a, int b) { int c = a - b; int m = a > b ? a : b; return m > c ? m : c; }
T int t_abs(int a, int b) { return abs(a) - abs(b); }
T int t_loop(int a, int b) { int s = 0; int n = a & 63; for (int i = 0; i < n; i++) { if (i % 3 == 0) continue; s += i * b; if (s > 100000) break; } return s; }
T int t_nested(int a, int b) { int s = 0; for (int i = 0; i < (a & 15); i++) for (int j = i; j < (b & 15); j++) { if (((i ^ j) & 1) == 0) s += i * j; else s -= j; } return s; }
T int t_while(int a, int b) { u32 x = (u32)a; int n = 0; while (x != 0) { n += x & 1; x >>= 1; } return n * 100 + (b < 0 ? -1 : b == 0 ? 0 : 1); }
T int t_switch(int a, int b) { switch (a & 15) { case 0: return b; case 1: return b + 1; case 2: b *= 2; case 3: b += 3; break; case 5: b = -b; break; case 7: return 77; case 8: case 9: b ^= 0x55; break; case 12: b -= 9; break; default: b = 1000; } return b + 1; }
T int t_switch2(int a, int b) { int r = 0; switch (a & 0xff) { case 'a': r = 1; break; case 'b': r = 20; break; case 'c': r = 300; break; case 'd': r = b; break; case 'e': r = b * b; break; case 'f': r = b - 1; break; case 'x': r = 9; break; } return r; }
T int t_gcd(int a, int b) { u32 x = a & 0xffff, y = b & 0xffff; while (y) { u32 t = x % y; x = y; y = t; } return x; }
T int t_logic(int a, int b) { if (a > 0 && b > 0 || a < -100) return 1; if (a == b || (a & 1) && !(b & 2)) return 2; return 3; }
T int t_shift(int a, int b) { return (a << 5) ^ (a >> 3) ^ ((u32)b >> 7) ^ (b << (a & 7)); }
T int t_bytes(int a, int b) { u8 x = (u8)a; signed char y = (signed char)b; u16 z = (u16)(a >> 8); short w = (short)(b >> 4); return x * 3 + y - z + w; }
T int t_early(int a, int b) { if (a < 0) return -1; if (b < 0) return -2; for (int i = 0; i < 50; i++) if ((i * a + b) % 97 == 13) return i; return 999; }
T int t_collatz(int a, int b) { u32 n = (a & 0x3ff) + 1; int c = 0; do { if (n & 1) n = n * 3 + 1; else n /= 2; c++; } while (n != 1 && c < 200); return c + b; }
T int t_minmax(int a, int b) { int lo = a, hi = b; if (lo > hi) { int t = lo; lo = hi; hi = t; } return hi * 2 - lo; }
T int t_bits(int a, int b) { int r = 0; if (a & 0x10) r |= 1; if (b & 0x8000) r |= 2; if ((a & 0x30) == 0x30) r |= 4; if (~a & 3) r |= 8; return r; }
T int t_unsigned(int a, int b) { u32 x = a, y = b; return (x > y) * 4 + (x >= 5u) * 2 + (y < 0x80000000u); }
T int t_ternary(int a, int b) { return a ? (b ? 7 : 9) : (b ? -3 : 0); }
T int t_ptrs(int a, int b) { int v[8]; int i; for (i = 0; i < 8; i++) v[i] = a * i + b; for (i = 7; i > 0; i--) v[i - 1] += v[i] >> 1; return v[0] ^ v[3]; }
T int t_fib(int a, int b) { int x = 0, y = 1; a &= 31; while (a-- > 0) { int t = x + y; x = y; y = t; } return x + b; }
T int t_hash(int a, int b) { u32 h = 2166136261u; for (int i = 0; i < 4; i++) { h ^= (u8)(a >> (i * 8)); h *= 16777619; } return (int)(h ^ (u32)b); }
T int t_clamp(int a, int b) { if (a < -1000) a = -1000; if (a > 1000) a = 1000; return a + (b > 10 ? 10 : b < -10 ? -10 : b); }
T int t_prime(int a, int b) { int n = (a & 0xfff) + 2; for (int d = 2; d * d <= n; d++) if (n % d == 0) return d; return n + (b & 1); }
T int t_recurse(int a, int b) { a &= 15; if (a < 2) return b; return t_recurse(a - 1, b) + t_recurse(a - 2, b ^ a); }
T int t_calls(int a, int b) { return t_sum(t_max3(a, b), t_abs(b, a)) - t_gcd(a, b) * t_bits(b, a); }
T int t_nestsw(int a, int b) { int s = 0; for (int i = 0; i < 6; i++) { switch ((a >> i) & 3) { case 0: continue; case 1: s += b; break; case 2: s ^= i; break; case 3: if (s > 500) goto out; s += 100; break; } s++; } out: return s; }

static const int table[8] = { 3, 1, 4, 1, 5, 9, 2, 6 };
int state[4] = { 1, 2, 3, 4 };
T int t_table(int a, int b) { return table[a & 7] * 10 + table[(u32)b % 8]; }
T int t_global(int a, int b) { state[a & 3] += b; state[1]++; return state[0] ^ state[1] ^ state[2] ^ state[3]; }

// Texts
T int s_len(const char *s, char *out) { int n = 0; while (s[n]) n++; return n; }
T int s_sum(const char *s, char *out) { int v = 0; for (; *s; s++) v = v * 31 + *s; return v; }
T int s_upper(const char *s, char *out) { int n = 0; while (*s) { char c = *s++; if (c >= 'a' && c <= 'z') { c -= 32; n++; } *out++ = c; } *out = 0; return n; }
T int s_reverse(const char *s, char *out) { int n = (int)strlen(s); for (int i = 0; i < n; i++) out[i] = s[n - 1 - i]; out[n] = 0; return n; }
T int s_vowels(const char *s, char *out) { int n = 0; for (; *s; s++) switch (*s) { case 'a': case 'e': case 'i': case 'o': case 'u': n++; } return n; }
T int s_atoi(const char *s, char *out) { int v = 0, neg = 0; while (*s == ' ') s++; if (*s == '-') { neg = 1; s++; } while (*s >= '0' && *s <= '9') v = v * 10 + (*s++ - '0'); return neg ? -v : v; }
T int s_find(const char *s, char *out) { const char *p = strchr(s, 'e'); if (!p) return -1; return (int)(p - s); }
T int s_cmp(const char *s, char *out) { if (strcmp(s, "secret") == 0) return 1; if (!strncmp(s, "pass", 4)) return 2; return strlen(s) > 5 ? 3 : 4; }
T int s_copy(const char *s, char *out) { strcpy(out, s); strcat(out, "!"); return (int)strlen(out); }
T int s_rle(const char *s, char *out) { int o = 0; while (*s) { int n = 1; while (s[n] == *s && n < 9) n++; out[o++] = *s; if (n > 1) out[o++] = (char)('0' + n); s += n; } out[o] = 0; return o; }
T int s_hex(const char *s, char *out) { static const char d[] = "0123456789abcdef"; int o = 0; for (; *s; s++) { out[o++] = d[(u8)*s >> 4]; out[o++] = d[*s & 15]; } out[o] = 0; return o; }
T int s_palin(const char *s, char *out) { size_t i = 0, j = strlen(s); while (i < j) { j--; if (s[i] != s[j]) return 0; i++; } return 1; }
T int s_xor(const char *s, char *out) { char buf[64]; int i; memset(buf, 0, sizeof buf); for (i = 0; s[i] && i < 63; i++) buf[i] = s[i] ^ 0x20; memcpy(out, buf, 64); return i; }
T int s_words(const char *s, char *out) { int in = 0, n = 0; for (; *s; ++s) { if (*s == ' ') in = 0; else if (!in) { in = 1; n++; } } return n; }

// Structures and lists
typedef struct { int id; char tag; short level; int score; double weight; } item;
T int l_total(int *v, int n) { int s = 0; for (int i = 0; i < n; i++) s += v[i]; return s; }
T int l_max(int *v, int n) { int m = v[0]; for (int i = 1; i < n; i++) if (v[i] > m) m = v[i]; return m; }
T int l_sort(int *v, int n) { for (int i = 0; i < n - 1; i++) for (int j = 0; j < n - 1 - i; j++) if (v[j] > v[j + 1]) { int t = v[j]; v[j] = v[j + 1]; v[j + 1] = t; } return v[0]; }
T int l_search(int *v, int n) { int lo = 0, hi = n - 1, want = v[n / 2]; while (lo <= hi) { int mid = (lo + hi) / 2; if (v[mid] == want) return mid; if (v[mid] < want) lo = mid + 1; else hi = mid - 1; } return -1; }
T int l_struct(int *v, int n) { item *p = (item *)v; p->score = p->id * 2 + p->level; if (p->tag == 'x') p->score = -1; p->level++; return p->score + n; }
T int l_items(int *v, int n) { item *p = (item *)v; int s = 0; for (int i = 0; i < 2; i++) { s += p[i].score; p[i].id = i + n; } return s; }
T int l_swap(int *v, int n) { for (int i = 0, j = n - 1; i < j; i++, j--) { int t = v[i]; v[i] = v[j]; v[j] = t; } return v[1]; }
T int l_matrix(int *v, int n) { int s = 0; for (int r = 0; r < 4; r++) for (int c = 0; c < 4; c++) s += v[(r * 4 + c) % n] * (r == c ? 2 : 1); return s; }
T int l_prefix(int *v, int n) { for (int i = 1; i < n; i++) v[i] += v[i - 1]; return v[n - 1]; }

// Numbers with a point
T double f_poly(double a, double b) { return a * a * 3.0 - b / 2.0 + 1.5; }
T double f_max(double a, double b) { return a > b ? a : b; }
T double f_loop(double a, double b) { double s = 0; for (int i = 1; i <= 20; i++) s += a / i - b * i; return s; }
T double f_mix(double a, double b) { int i = (int)a; float f = (float)b; return i * 2 + f * 0.5f; }
T double f_cond(double a, double b) { if (a < 0) return -a; if (b >= 10.0) return b - 10.0; return a == b ? 1.0 : 0.25; }
T double f_sqrt(double a, double b) { return sqrt(fabs(a)) + fabs(b); }

// 64-bit numbers
T i64 q_mul(i64 a, i64 b) { return a * b + (a >> 3) - (b << 2); }
T i64 q_div(i64 a, i64 b) { return a / 1000 + b % 60; }
T i64 q_cmp(i64 a, i64 b) { if (a < b) return a; if ((u64)a > (u64)b) return b; return a - b; }
T i64 q_mix(i64 a, i64 b) { u32 lo = (u32)a; int hi = (int)(b >> 32); return (i64)lo * hi + (int)a; }

// Harder ones
typedef struct node { struct node *next; int value; } node;
typedef int (*op)(int, int);
static const op ops[4] = { t_sum, t_max3, t_minmax, t_shift };
static const char *const words[5] = { "zero", "one", "two", "three", "many" };
T int t_fnptr(int a, int b) { return ops[a & 3](b, a); }
T int t_words(int a, int b) { const char *w = words[(u32)a > 3 ? 4 : a]; return w[0] * 256 + (int)strlen(w) + b; }
T int t_list(int a, int b) { node n[5]; for (int i = 0; i < 5; i++) { n[i].next = i < 4 ? &n[i + 1] : 0; n[i].value = a + i * b; } int s = 0; for (node *p = n; p; p = p->next) if (p->value & 1) s += p->value; else s -= i_dummy(p->value); return s; }
T int t_state(int a, int b) { int st = 0, n = 0; for (int i = 0; i < 40 && st != 4; i++) { switch (st) { case 0: st = (a >> (i & 15)) & 1 ? 1 : 2; break; case 1: n += b; st = 3; break; case 2: n ^= i; st = n & 4 ? 3 : 0; break; case 3: if (n > 1000 || n < -1000) st = 4; else st = 0; break; } } return n * 10 + st; }
T int t_early2(int a, int b) { int r = -1; do { if (a == 0) break; if (b == 0 || b == -1) { r = 5; break; } if (a / b > 3) { r = 6; if (a > 100) break; r = 7; } else r = 8; } while (0); return r; }
T int t_cont(int a, int b) { int n = 0, i = 0; do { i++; if (i == (a & 7)) continue; if (i > 20) break; n += i; } while (i < (b & 31)); return n; }
T int t_twoloops(int a, int b) { int s = 0; for (int i = 0; i < 10; i++) s += (a >> i) & 1; for (int i = 10; i > 0; i -= 3) s = s * 2 + (b & i); return s; }
T int t_args6(int a, int b, int c, int d, int e, int f) { return a - b * 2 + c * 3 - d * 4 + e * 5 - f * 6; }
T int t_many(int a, int b) { return t_args6(a, b, a + 1, b + 1, a ^ b, 7) + t_args6(1, 2, 3, 4, 5, a); }
T void set_two(int *p, int *q, int v) { *p = v + 1; *q = v * 2; }
T int t_out(int a, int b) { int x, y; set_two(&x, &y, a); if (b & 1) set_two(&y, &x, x); return x * 3 + y; }
T int t_u8loop(int a, int b) { u8 c = 0; for (u8 i = 0; i < 200; i += 7) c = (u8)(c * 3 + i + a); return c + (signed char)c * b; }
T int t_crc(int a, int b) { u32 c = ~0u, v = a; for (int k = 0; k < 4; k++) { c ^= v & 0xff; v >>= 8; for (int i = 0; i < 8; i++) c = c & 1 ? (c >> 1) ^ 0xEDB88320u : c >> 1; } return (int)(~c) + b; }
T int t_rot(int a, int b) { u32 x = a; x = (x << 13) | (x >> 19); return (int)(x ^ _byteswap_ulong((u32)b)); }
T int t_cmpchain(int a, int b) { if (a > 1000) return 1; else if (a > 100) return b > 0 ? 2 : 3; else if (a > 10) return 4; else if (a >= 0) return 5; return 6; }
T int t_range(int a, int b) { if (a >= 10 && a <= 20) return b; if ((u32)(b - 5) < 10) return a; return 0; }
T int t_mixsign(int a, int b) { u32 x = (u32)a; if (x > (u32)b) x -= b; short s = (short)x; u16 u = (u16)b; return s < u ? s + u : s - u; }
T int t_div2(int a, int b) { return a / 3 - b / 100 + a % 60 - b / -7 + (int)((u32)a / 12); }
T int t_float1(int a, int b) { float f = a * 0.25f; float g = (float)b; if (f > g) f = g; return (int)(f * 4.0f) + (f == g); }
T int t_static(int a, int b) { static int calls = 0; static int last = 5; calls++; last = last * 3 + a; return calls * 100 + last % 17 + b; }
T int t_bool(int a, int b) { int x = a > b, y = a != 5, z = !(b & 4); return x + y * 2 + z * 4 + (x && z) * 8; }
T int t_goto(int a, int b) { int n = 0; again: n++; if (n < 5) { a += b; if (a & 1) goto again; if (a & 2) goto skip; a++; goto again; } skip: return a * 10 + n; }

T int s_replace(const char *s, char *out) { int n = 0; for (int i = 0; s[i]; i++) { if (s[i] == 'l' && s[i + 1] == 'l') { out[n++] = 'L'; i++; } else out[n++] = s[i]; } out[n] = 0; return n; }
T int s_caesar(const char *s, char *out) { char *o = out; for (; *s; s++) { if (*s >= 'a' && *s <= 'z') *o++ = (char)('a' + (*s - 'a' + 3) % 26); else if (*s >= 'A' && *s <= 'Z') *o++ = (char)('A' + (*s - 'A' + 3) % 26); else *o++ = *s; } *o = 0; return (int)(o - out); }
T int s_itoa(const char *s, char *out) { int v = s_sum(s, out), n = 0; char t[16]; u32 u = v < 0 ? 0u - v : v; do { t[n++] = (char)('0' + u % 10); u /= 10; } while (u); int k = 0; if (v < 0) out[k++] = '-'; while (n > 0) out[k++] = t[--n]; out[k] = 0; return k; }
T int s_printf(const char *s, char *out) { return sprintf(out, "%s has %d chars, first %c, %.2f", s, (int)strlen(s), *s ? *s : '-', strlen(s) / 4.0); }
T int s_count(const char *s, char *out) { int c[26]; memset(c, 0, sizeof c); for (; *s; s++) { int k = (*s | 32) - 'a'; if (k >= 0 && k < 26) c[k]++; } int best = 0; for (int i = 1; i < 26; i++) if (c[i] > c[best]) best = i; out[0] = (char)('a' + best); return c[best]; }
T int s_tok(const char *s, char *out) { const char *p = s; int longest = 0; while (*p) { while (*p && *p == ' ') p++; const char *q = p; while (*q && *q != ' ') q++; if (q - p > longest) { longest = (int)(q - p); memcpy(out, p, longest); out[longest] = 0; } p = q; } return longest; }
T int s_licence(const char *s, char *out) { if (strlen(s) != 11) return 0; u32 h = 0x1505; for (int i = 0; i < 11; i++) h = h * 33 ^ (u8)s[i]; if ((h & 0xff) == 0x4c || s[5] == ' ') { strcpy(out, "Thank you"); return 1; } strcpy(out, "Invalid"); return 2; }

T int l_bubble2(int *v, int n) { int swapped; do { swapped = 0; for (int i = 1; i < n; i++) if (v[i - 1] < v[i]) { int t = v[i]; v[i] = v[i - 1]; v[i - 1] = t; swapped = 1; } } while (swapped); return v[n - 1]; }
T int l_quick(int *v, int n) { if (n < 2) return n; int p = v[n / 2], i = 0, j = n - 1; while (i <= j) { while (v[i] < p) i++; while (v[j] > p) j--; if (i <= j) { int t = v[i]; v[i] = v[j]; v[j] = t; i++; j--; } } l_quick(v, j + 1); l_quick(v + i, n - i); return v[0]; }
T int l_avg(int *v, int n) { double s = 0; for (int i = 0; i < n; i++) s += v[i]; return (int)(s / n * 100.0); }
T int l_hist(int *v, int n) { int h[10] = { 0 }; for (int i = 0; i < n; i++) h[(u32)v[i] % 10]++; int m = 0; for (int i = 0; i < 10; i++) m = m * 3 + h[i]; return m; }
T int l_rotate(int *v, int n) { int first = v[0]; memmove(v, v + 1, (n - 1) * sizeof(int)); v[n - 1] = first; return first; }
T int l_bytes(int *v, int n) { u8 *b = (u8 *)v; u16 *w = (u16 *)v; int s = 0; for (int i = 0; i < n; i++) s += b[i] - w[i]; return s; }
T int l_struct2(int *v, int n) { struct in { short a, b; int c; } *p = (struct in *)v; int s = 0; for (int i = 0; i < n / 2; i++, p++) { s += p->a * p->b; p->c ^= s; if (p->a == p->b) p->b = 0; } return s; }

T double f_float(double a, double b) { float x = (float)a, y = (float)b; return x * y + (x - y) / 3.0f; }
T double f_int(double a, double b) { __int64 q = (__int64)(a * 1000.0); return (double)(q / 7) + (double)(u32)(int)b; }
T double f_newton(double a, double b) { double x = 1.0 + fabs(b), t = fabs(a) + 1.0; for (int i = 0; i < 30; i++) { double n = (x + t / x) * 0.5; if (fabs(n - x) < 1e-9) return n; x = n; } return x; }
T double f_pick(double a, double b) { double m[3]; m[0] = a; m[1] = b; m[2] = a + b; int k = a < b ? 2 : a > b ? 1 : 0; return m[k] * 2.0; }
T double f_minmax(double a, double b) { double lo = a < b ? a : b, hi = a < b ? b : a; return hi - lo + (hi != lo ? 0.5 : 0.0); }

T i64 q_loop(i64 a, i64 b) { i64 s = 0; for (i64 i = a & 0xf; i < 30; i++) s = s * 3 + (b ^ i); return s; }
T i64 q_shift(i64 a, i64 b) { return (a << (b & 63)) ^ (a >> 5) ^ (i64)((u64)b >> 33); }
T i64 q_pow(i64 a, i64 b) { u64 r = 1, x = a; int n = (int)b & 63; while (n) { if (n & 1) r *= x; x *= x; n >>= 1; } return (i64)r; }
T i64 q_neg(i64 a, i64 b) { if (a < 0) a = -a; if (b == 0) return a; return a % 97 + (b > 100 ? b - 100 : -b); }

#define F(n) (void *)n
void *list_t[] = {
    F(t_sum), F(t_div10), F(t_udiv), F(t_pow2), F(t_vardiv), F(t_max3), F(t_abs), F(t_loop), F(t_nested), F(t_while),
    F(t_switch), F(t_switch2), F(t_gcd), F(t_logic), F(t_shift), F(t_bytes), F(t_early), F(t_collatz), F(t_minmax), F(t_bits),
    F(t_unsigned), F(t_ternary), F(t_ptrs), F(t_fib), F(t_hash), F(t_clamp), F(t_prime), F(t_recurse), F(t_calls), F(t_nestsw),
    F(t_table), F(t_global), F(s_len), F(s_sum), F(s_upper), F(s_reverse), F(s_vowels), F(s_atoi), F(s_find), F(s_cmp),
    F(s_copy), F(s_rle), F(s_hex), F(s_palin), F(s_xor), F(s_words), F(l_total), F(l_max), F(l_sort), F(l_search),
    F(l_struct), F(l_items), F(l_swap), F(l_matrix), F(l_prefix), F(f_poly), F(f_max), F(f_loop), F(f_mix), F(f_cond),
    F(f_sqrt), F(q_mul), F(q_div), F(q_cmp), F(q_mix), F(t_fnptr), F(t_words), F(t_list), F(t_state), F(t_early2),
    F(t_cont), F(t_twoloops), F(t_many), F(t_out), F(t_u8loop), F(t_crc), F(t_rot), F(t_cmpchain), F(t_range), F(t_mixsign),
    F(t_div2), F(t_float1), F(t_static), F(t_bool), F(t_goto), F(s_replace), F(s_caesar), F(s_itoa), F(s_printf), F(s_count),
    F(s_tok), F(s_licence), F(l_bubble2), F(l_quick), F(l_avg), F(l_hist), F(l_rotate), F(l_bytes), F(l_struct2), F(f_float),
    F(f_int), F(f_newton), F(f_pick), F(f_minmax), F(q_loop), F(q_shift), F(q_pow), F(q_neg),
};
int main(int argc, char **argv) { return ((int (*)(int, int))list_t[argc])(argc, 5) + state[1]; }
