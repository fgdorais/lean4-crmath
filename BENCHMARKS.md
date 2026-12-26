# Benchmarks

Time per call in nanoseconds of each function in this library (Lean) and in CORE-MATH's C code (C),
and their ratio, on the same 10000000 pseudo-random inputs; the fastest of 3 runs. The inputs are
uniform in the ranges listed in `bench` in `tools/Check.lean` (for example `[-20, 20]` for
`expm1` and `[0.1, 10] × [-20, 20]` for `pow`). The loops add up the results, so these are
throughput timings, and "none" is the cost of the loop itself.

Regenerate this file with `scripts/bench.sh` on an idle machine. Timings vary between machines and,
by up to about 30%, between builds on the same machine.

- Measured at commit `2d36c18`
- Lean: 4.38.0-rc2
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, with `-O2`
- CPU: Intel(R) Xeon(R) Processor @ 2.10GHz
- Date: 2026-12-26

## `Float32`

| Function | Lean (ns) | C (ns) | Lean / C |
|---|---:|---:|---:|
| acos | 22.4 | 12.2 | 1.8 |
| acosh | 15.2 | 9.8 | 1.5 |
| asin | 21.7 | 12.4 | 1.7 |
| asinh | 24.7 | 10.1 | 2.4 |
| atan | 27.5 | 10.8 | 2.5 |
| atan2 | 30.5 | 16.8 | 1.8 |
| atanh | 27.3 | 11.7 | 2.3 |
| cbrt | 15.6 | 10.0 | 1.6 |
| cos | 13.0 | 8.7 | 1.5 |
| cosh | 15.2 | 9.9 | 1.5 |
| exp | 11.9 | 7.3 | 1.6 |
| exp2 | 12.7 | 7.1 | 1.8 |
| expm1 | 12.1 | 8.2 | 1.5 |
| hypot | 18.5 | 7.9 | 2.3 |
| log | 10.8 | 7.0 | 1.5 |
| log10 | 11.2 | 7.2 | 1.6 |
| log1p | 12.6 | 8.5 | 1.5 |
| log2 | 10.5 | 7.1 | 1.5 |
| pow | 45.0 | 24.5 | 1.8 |
| sin | 25.8 | 9.6 | 2.7 |
| sinh | 15.0 | 9.9 | 1.5 |
| tan | 15.7 | 10.7 | 1.5 |
| tanh | 19.6 | 10.2 | 1.9 |
| none | 1.7 | 1.7 | 1.0 |

## `Float`

| Function | Lean (ns) | C (ns) | Lean / C |
|---|---:|---:|---:|
| acos | 47.0 | 21.1 | 2.2 |
| acosh | 30.7 | 17.7 | 1.7 |
| asin | 43.4 | 22.1 | 2.0 |
| asinh | 39.9 | 17.7 | 2.3 |
| atan | 27.3 | 13.5 | 2.0 |
| atan2 | 42.2 | 17.9 | 2.4 |
| atanh | 37.7 | 22.3 | 1.7 |
| cbrt | 42.8 | 16.3 | 2.6 |
| cos | 20.7 | 15.0 | 1.4 |
| cosh | 32.5 | 17.2 | 1.9 |
| exp | 28.6 | 10.2 | 2.8 |
| exp2 | 28.4 | 10.6 | 2.7 |
| expm1 | 31.0 | 11.5 | 2.7 |
| hypot | 29.1 | 21.8 | 1.3 |
| log | 71.4 | 20.8 | 3.4 |
| log10 | 73.8 | 29.7 | 2.5 |
| log1p | 27.1 | 12.1 | 2.2 |
| log2 | 31.3 | 11.6 | 2.7 |
| pow | 269.7 | 86.8 | 3.1 |
| sin | 19.2 | 15.1 | 1.3 |
| sinh | 41.9 | 18.3 | 2.3 |
| tan | 129.6 | 97.8 | 1.3 |
| tanh | 73.6 | 19.5 | 3.8 |
| none | 1.6 | 1.6 | 1.0 |

