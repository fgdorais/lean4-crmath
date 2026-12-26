# Benchmarks

Time per call in nanoseconds of each function in this library (Lean) and in CORE-MATH's C code (C),
and their ratio, on the same 10000000 pseudo-random inputs; the fastest of 3 runs. The inputs are
uniform in the ranges listed in `bench` in `tools/Check.lean` (for example `[-20, 20]` for
`expm1` and `[0.1, 10] × [-20, 20]` for `pow`). The loops add up the results, so these are
throughput timings, and "none" is the cost of the loop itself.

Regenerate this file with `scripts/bench.sh` on an idle machine. Timings vary between machines and,
by up to about 30%, between builds on the same machine.

- Measured at commit `2d106ee`
- Lean: 4.38.0-rc2
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, with `-O2`
- CPU: Intel(R) Xeon(R) Processor @ 2.10GHz
- Date: 2026-12-26

## `Float32`

| Function | Lean (ns) | C (ns) | Lean / C |
|---|---:|---:|---:|
| acos | 22.4 | 12.2 | 1.8 |
| acosh | 15.3 | 9.8 | 1.6 |
| asin | 21.5 | 12.4 | 1.7 |
| asinh | 21.8 | 10.1 | 2.2 |
| atan | 25.7 | 10.8 | 2.4 |
| atan2 | 30.0 | 16.7 | 1.8 |
| atanh | 27.2 | 11.7 | 2.3 |
| cbrt | 15.7 | 10.0 | 1.6 |
| cos | 13.0 | 8.7 | 1.5 |
| cosh | 15.2 | 9.9 | 1.5 |
| exp | 11.8 | 7.3 | 1.6 |
| exp2 | 12.6 | 7.0 | 1.8 |
| expm1 | 12.0 | 8.2 | 1.5 |
| hypot | 18.5 | 7.8 | 2.4 |
| log | 10.8 | 7.0 | 1.5 |
| log10 | 11.2 | 7.2 | 1.6 |
| log1p | 12.6 | 8.6 | 1.5 |
| log2 | 10.5 | 7.0 | 1.5 |
| pow | 44.6 | 24.7 | 1.8 |
| sin | 25.9 | 9.7 | 2.7 |
| sinh | 14.8 | 9.8 | 1.5 |
| tan | 15.9 | 10.7 | 1.5 |
| tanh | 19.5 | 10.1 | 1.9 |
| none | 1.7 | 1.7 | 1.0 |

## `Float`

| Function | Lean (ns) | C (ns) | Lean / C |
|---|---:|---:|---:|
| acos | 44.4 | 21.2 | 2.1 |
| acosh | 30.4 | 17.8 | 1.7 |
| asin | 41.4 | 22.2 | 1.9 |
| asinh | 37.4 | 17.8 | 2.1 |
| atan | 24.3 | 13.5 | 1.8 |
| atan2 | 41.8 | 17.9 | 2.3 |
| atanh | 35.3 | 22.3 | 1.6 |
| cbrt | 41.9 | 16.3 | 2.6 |
| cos | 19.3 | 14.8 | 1.3 |
| cosh | 31.8 | 17.3 | 1.8 |
| exp | 25.9 | 10.3 | 2.5 |
| exp2 | 25.6 | 10.6 | 2.4 |
| expm1 | 29.0 | 11.6 | 2.5 |
| hypot | 23.6 | 21.5 | 1.1 |
| log | 70.7 | 20.6 | 3.4 |
| log10 | 71.5 | 29.7 | 2.4 |
| log1p | 25.9 | 12.1 | 2.1 |
| log2 | 31.4 | 11.5 | 2.7 |
| pow | 262.6 | 86.7 | 3.0 |
| sin | 17.8 | 15.1 | 1.2 |
| sinh | 38.2 | 18.4 | 2.1 |
| tan | 126.2 | 97.5 | 1.3 |
| tanh | 74.4 | 19.5 | 3.8 |
| none | 1.6 | 1.6 | 1.0 |

