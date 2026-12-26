/* Times CORE-MATH's functions on the same pseudo-random inputs as `crmath-check bench`, and prints
   `name ns/call checksum` lines in the same format (the checksums match the Lean ones).
   Usage: bench N [NAME...] */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define DECL(g) float cr_##g##f(float); double cr_##g(double);
DECL(expm1) DECL(log1p) DECL(cbrt) DECL(exp) DECL(exp2) DECL(log) DECL(log2) DECL(log10)
DECL(sinh) DECL(cosh) DECL(tanh) DECL(asinh) DECL(acosh) DECL(atanh) DECL(asin) DECL(acos)
DECL(atan) DECL(sin) DECL(cos) DECL(tan)
void cr_sincosf(float, float *, float *); void cr_sincos(double, double *, double *);
float cr_hypotf(float, float); double cr_hypot(double, double);
float cr_atan2f(float, float); double cr_atan2(double, double);
float cr_powf(float, float); double cr_pow(double, double);

static inline uint64_t lcg(uint64_t s) {
  return s * 6364136223846793005ULL + 1442695040888963407ULL;
}
static inline double uniform(uint64_t s, double lo, double hi) {
  return (double)(s >> 11) * 0x1p-53 * (hi - lo) + lo;
}
static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e9 + t.tv_nsec;
}
static float id32(float x) { return x; }
static double id64(double x) { return x; }
/* cr_sincos has two results, which the benchmark adds up. */
static float sincos32(float x) { float s, c; cr_sincosf(x, &s, &c); return s + c; }
static double sincos64(double x) { double s, c; cr_sincos(x, &s, &c); return s + c; }

static long N;
static int nsel;
static char **sel;
static int selected(const char *name) {
  if (nsel == 0) return 1;
  for (int i = 0; i < nsel; i++)
    if (!strcmp(sel[i], name)) return 1;
  return 0;
}

#define T32(name, lo, hi, f) if (selected("f32." name)) { \
  uint64_t st = 0x9e3779b97f4a7c15ULL; float acc = 0; double t0 = now(); \
  for (long i = 0; i < N; i++) { st = lcg(st); acc += f((float)uniform(st, lo, hi)); } \
  printf("f32.%s %f %f\n", name, (now() - t0) / N, (double)acc); }
#define T64(name, lo, hi, f) if (selected("f64." name)) { \
  uint64_t st = 0x9e3779b97f4a7c15ULL; double acc = 0; double t0 = now(); \
  for (long i = 0; i < N; i++) { st = lcg(st); acc += f(uniform(st, lo, hi)); } \
  printf("f64.%s %f %f\n", name, (now() - t0) / N, acc); }
#define T32B(name, lo, hi, lo2, hi2, f) if (selected("f32." name)) { \
  uint64_t st = 0x9e3779b97f4a7c15ULL; float acc = 0; double t0 = now(); \
  for (long i = 0; i < N; i++) { st = lcg(st); uint64_t s2 = lcg(st); \
    acc += f((float)uniform(st, lo, hi), (float)uniform(s2, lo2, hi2)); st = s2; } \
  printf("f32.%s %f %f\n", name, (now() - t0) / N, (double)acc); }
#define T64B(name, lo, hi, lo2, hi2, f) if (selected("f64." name)) { \
  uint64_t st = 0x9e3779b97f4a7c15ULL; double acc = 0; double t0 = now(); \
  for (long i = 0; i < N; i++) { st = lcg(st); uint64_t s2 = lcg(st); \
    acc += f(uniform(st, lo, hi), uniform(s2, lo2, hi2)); st = s2; } \
  printf("f64.%s %f %f\n", name, (now() - t0) / N, acc); }

/* The functions and input ranges of `bench` in tools/Check.lean. */
#define ALL(T, U, S) \
  T("none", -1, 1, id##S) \
  T("expm1", -20, 20, cr_expm1##U) T("log1p", -0.9, 100, cr_log1p##U) \
  T("cbrt", -1000, 1000, cr_cbrt##U) T("exp", -80, 80, cr_exp##U) \
  T("exp2", -120, 120, cr_exp2##U) T("log", 0.001, 1000, cr_log##U) \
  T("log2", 0.001, 1000, cr_log2##U) T("log10", 0.001, 1000, cr_log10##U) \
  T("sinh", -20, 20, cr_sinh##U) T("cosh", -20, 20, cr_cosh##U) T("tanh", -10, 10, cr_tanh##U) \
  T("asinh", -1000, 1000, cr_asinh##U) T("acosh", 1, 1000, cr_acosh##U) \
  T("atanh", -0.99, 0.99, cr_atanh##U) T("asin", -1, 1, cr_asin##U) T("acos", -1, 1, cr_acos##U) \
  T("atan", -100, 100, cr_atan##U) T("sin", -10, 10, cr_sin##U) T("cos", -10, 10, cr_cos##U) \
  T("tan", -10, 10, cr_tan##U) T("sincos", -10, 10, sincos##S)

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: bench N [NAME...]\n"); return 2; }
  N = atol(argv[1]);
  nsel = argc - 2;
  sel = argv + 2;
  ALL(T32, f, 32)
  T32B("hypot", -100, 100, -100, 100, cr_hypotf)
  T32B("atan2", -100, 100, -100, 100, cr_atan2f)
  T32B("pow", 0.1, 10, -20, 20, cr_powf)
  ALL(T64, , 64)
  T64B("hypot", -100, 100, -100, 100, cr_hypot)
  T64B("atan2", -100, 100, -100, 100, cr_atan2)
  T64B("pow", 0.1, 10, -20, 20, cr_pow)
  return 0;
}
