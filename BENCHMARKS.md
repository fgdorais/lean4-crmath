# Benchmarks

Time per call in nanoseconds of each function in this library (Lean) and in CORE-MATH's C code (C),
and their ratio, on the same 10000000 pseudo-random inputs; the fastest of 5 runs. The inputs are
uniform in the ranges listed in `bench` in `tools/Check.lean` (for example `[-20, 20]` for
`expm1` and `[0.1, 10] × [-20, 20]` for `pow`). The loops add up the results, so these are
throughput timings, and "none" is the cost of the loop itself.

Regenerate this file with `scripts/bench.sh` on an idle machine. Timings vary between machines and,
by up to about 30%, between builds on the same machine.

- Measured at commit `5eb24f1`
- Lean: 4.38.0-rc2
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, with `-O2`
- CPU: Intel(R) Xeon(R) Processor @ 2.30GHz
- Date: 2026-12-26

## `Float32`

| Function | Lean (ns) | C (ns) | Lean / C |
|---|---:|---:|---:|
| acos | 15.3 | 8.5 | 1.8 |
| acosh | 10.4 | 6.6 | 1.6 |
| asin | 14.6 | 8.5 | 1.7 |
| asinh | 14.8 | 6.9 | 2.1 |
| atan | 17.4 | 7.3 | 2.4 |
| atan2 | 20.9 | 11.3 | 1.8 |
| atanh | 18.7 | 7.9 | 2.4 |
| cbrt | 10.8 | 6.9 | 1.6 |
| cos | 8.8 | 6.0 | 1.5 |
| cosh | 10.4 | 6.6 | 1.6 |
| exp | 8.0 | 4.9 | 1.6 |
| exp2 | 8.6 | 4.8 | 1.8 |
| expm1 | 8.3 | 5.6 | 1.5 |
| hypot | 12.5 | 5.4 | 2.3 |
| log | 7.3 | 4.8 | 1.5 |
| log10 | 7.6 | 4.9 | 1.5 |
| log1p | 8.6 | 5.8 | 1.5 |
| log2 | 7.1 | 4.8 | 1.5 |
| pow | 30.0 | 16.7 | 1.8 |
| sin | 17.2 | 6.6 | 2.6 |
| sincos | 10.1 | 7.8 | 1.3 |
| sinh | 10.2 | 6.6 | 1.5 |
| tan | 10.6 | 7.2 | 1.5 |
| tanh | 13.8 | 7.0 | 2.0 |
| none | 1.2 | 1.2 | 1.0 |

## `Float`

| Function | Lean (ns) | C (ns) | Lean / C |
|---|---:|---:|---:|
| acos | 29.6 | 13.7 | 2.2 |
| acosh | 21.3 | 11.9 | 1.8 |
| asin | 28.2 | 14.0 | 2.0 |
| asinh | 24.1 | 12.1 | 2.0 |
| atan | 16.6 | 9.1 | 1.8 |
| atan2 | 27.2 | 12.1 | 2.2 |
| atanh | 23.6 | 14.7 | 1.6 |
| cbrt | 25.5 | 10.9 | 2.3 |
| cos | 12.6 | 10.2 | 1.2 |
| cosh | 21.2 | 11.6 | 1.8 |
| exp | 16.7 | 7.0 | 2.4 |
| exp2 | 17.5 | 7.1 | 2.5 |
| expm1 | 18.5 | 7.8 | 2.4 |
| hypot | 15.7 | 14.4 | 1.1 |
| log | 24.5 | 11.1 | 2.2 |
| log10 | 24.7 | 15.7 | 1.6 |
| log1p | 17.5 | 8.1 | 2.2 |
| log2 | 16.7 | 7.9 | 2.1 |
| pow | 77.3 | 49.6 | 1.6 |
| sin | 12.6 | 10.3 | 1.2 |
| sincos | 21.4 | 15.6 | 1.4 |
| sinh | 26.5 | 12.2 | 2.2 |
| tan | 76.8 | 59.5 | 1.3 |
| tanh | 44.5 | 12.7 | 3.5 |
| none | 1.1 | 1.1 | 1.0 |

