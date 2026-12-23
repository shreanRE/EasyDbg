// What decompiled code needs to compile again.
#include <windows.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>
#include <stdbool.h>
#include <intrin.h>
extern unsigned char *img;
static __inline float as_float(unsigned v) { float f; memcpy(&f, &v, 4); return f; }
static __inline double as_double(unsigned __int64 v) { double f; memcpy(&f, &v, 8); return f; }
static __inline int as_int(float v) { int f; memcpy(&f, &v, 4); return f; }
static __inline __int64 as_int64(double v) { __int64 f; memcpy(&f, &v, 8); return f; }
static __inline int mul_high(int a, int b) { return (int)(((__int64)a * b) >> 32); }
static __inline unsigned mul_high_unsigned(unsigned a, unsigned b) { return (unsigned)(((unsigned __int64)a * b) >> 32); }
static __inline double _mm_low_double(__m128i v) { double f; memcpy(&f, &v, 8); return f; }
static __inline float _mm_low_float(__m128i v) { float f; memcpy(&f, &v, 4); return f; }
static __inline __m128i _mm_set_sd_bits(double v) { __m128i m = _mm_setzero_si128(); memcpy(&m, &v, 8); return m; }
static __inline __m128i _mm_set_ss_bits(float v) { __m128i m = _mm_setzero_si128(); memcpy(&m, &v, 4); return m; }
#define PS2(f, a, b) _mm_castps_si128((f)(_mm_castsi128_ps(a), _mm_castsi128_ps(b)))
#define PD2(f, a, b) _mm_castpd_si128((f)(_mm_castsi128_pd(a), _mm_castsi128_pd(b)))
#define _mm_add_pd(a, b) PD2(_mm_add_pd, a, b)
#define _mm_sub_pd(a, b) PD2(_mm_sub_pd, a, b)
#define _mm_mul_pd(a, b) PD2(_mm_mul_pd, a, b)
#define _mm_div_pd(a, b) PD2(_mm_div_pd, a, b)
#define _mm_unpacklo_pd(a, b) PD2(_mm_unpacklo_pd, a, b)
#define _mm_unpackhi_pd(a, b) PD2(_mm_unpackhi_pd, a, b)
#define _mm_movelh_ps(a, b) PS2(_mm_movelh_ps, a, b)
#define _mm_movehl_ps(a, b) PS2(_mm_movehl_ps, a, b)
#define _mm_cvtepi32_pd(a) _mm_castpd_si128((_mm_cvtepi32_pd)(a))
#define _mm_cvtepi32_ps(a) _mm_castps_si128((_mm_cvtepi32_ps)(a))
#define _mm_xor_ps(a, b) PS2(_mm_xor_ps, a, b)
#define _mm_and_ps(a, b) PS2(_mm_and_ps, a, b)
static __inline double unsigned_to_double(unsigned __int64 v) { return (double)v; }
#ifndef _WIN64
static __int64 _alldiv(__int64 a, __int64 b) { return a / b; }
static __int64 _allrem(__int64 a, __int64 b) { return a % b; }
static __int64 _allmul(__int64 a, __int64 b) { return a * b; }
#endif
