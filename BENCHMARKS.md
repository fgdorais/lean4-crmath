# Benchmarks

Time per call in nanoseconds of each function in this library (Lean) and in CORE-MATH's C code (C),
and their ratio, on the same 10000000 pseudo-random inputs; the fastest of 5 runs. The inputs are
uniform in the ranges listed in `bench` in `tools/Check.lean` (for example `[-20, 20]` for
`expm1` and `[0.1, 10] × [-20, 20]` for `pow`). The loops add up the results, so these are
throughput timings, and "none" is the cost of the loop itself.

Regenerate this file with `scripts/bench.sh` on an idle machine. Timings vary between machines and,
by up to about 30%, between builds on the same machine.

- Measured at commit `347e62a`
- Lean: 4.38.0-rc2
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0, with `-O2`
- CPU: Intel(R) Xeon(R) Processor @ 2.30GHz
- Date: 2026-12-20

## `Float32`

| Function | Lean (ns) | C (ns) | Lean / C |
|---|---:|---:|---:|
| acos | 15.0 | 8.5 | 1.8 |
| acosh | 9.4 | 6.7 | 1.4 |
| asin | 14.3 | 8.8 | 1.6 |
| asinh | 13.5 | 7.0 | 1.9 |
| atan | 15.6 | 7.5 | 2.1 |
| atan2 | 19.9 | 11.7 | 1.7 |
| atanh | 18.3 | 8.0 | 2.3 |
| cbrt | 9.9 | 6.9 | 1.4 |
| cos | 9.1 | 6.0 | 1.5 |
| cosh | 9.9 | 6.8 | 1.5 |
| exp | 7.5 | 5.0 | 1.5 |
| exp2 | 7.5 | 4.9 | 1.5 |
| expm1 | 7.9 | 5.8 | 1.4 |
| hypot | 11.0 | 5.4 | 2.0 |
| log | 6.7 | 5.0 | 1.3 |
| log10 | 7.0 | 5.0 | 1.4 |
| log1p | 7.7 | 5.8 | 1.3 |
| log2 | 6.5 | 4.9 | 1.3 |
| pow | 31.0 | 17.5 | 1.8 |
| sin | 17.6 | 6.6 | 2.7 |
| sinh | 10.5 | 6.9 | 1.5 |
| tan | 10.8 | 7.2 | 1.5 |
| tanh | 13.9 | 7.0 | 2.0 |
| none | 1.3 | 1.2 | 1.0 |

## `Float`

| Function | Lean (ns) | C (ns) | Lean / C |
|---|---:|---:|---:|
| acos | 29.7 | 14.3 | 2.1 |
| acosh | 20.6 | 12.4 | 1.7 |
| asin | 27.0 | 14.8 | 1.8 |
| asinh | 23.5 | 12.7 | 1.9 |
| atan | 16.0 | 9.6 | 1.7 |
| atan2 | 24.9 | 12.6 | 2.0 |
| atanh | 22.1 | 15.1 | 1.5 |
| cbrt | 21.7 | 11.2 | 1.9 |
| cos | 122.9 | 10.5 | 11.7 |
| cosh | 19.8 | 12.1 | 1.6 |
| exp | 15.8 | 7.2 | 2.2 |
| exp2 | 15.4 | 7.3 | 2.1 |
| expm1 | 16.7 | 7.9 | 2.1 |
| hypot | 14.0 | 15.1 | 0.9 |
| log | 45.4 | 12.0 | 3.8 |
| log10 | 44.3 | 17.5 | 2.5 |
| log1p | 17.4 | 8.5 | 2.0 |
| log2 | 15.1 | 8.3 | 1.8 |
| pow | 175.3 | 52.1 | 3.4 |
| sin | 137.0 | 10.8 | 12.7 |
| sinh | 21.8 | 12.4 | 1.8 |
| tan | 385.4 | 60.1 | 6.4 |
| tanh | 38.8 | 13.2 | 2.9 |
| none | 1.1 | 1.1 | 1.0 |

