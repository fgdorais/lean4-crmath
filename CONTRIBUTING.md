# Contributing to CRMath

Each function is a port of one of [CORE-MATH](https://core-math.gitlabpages.inria.fr/)'s C files,
pinned to commit `97a2730`. A port is correct when it agrees with the C code bit for bit (NaN
payloads aside) and with the mpmath test vectors, so most of this guide is about translating the C
faithfully and checking the result.

## Before you start

The functions left to port and other open tasks are listed in
[issue #16](https://github.com/fgdorais/lean4-crmath/issues/16). Check its comments to see what is
already taken. Then, before you start, comment there with what you plan to do (which functions, and
for which types) and the date by which you expect to open a pull request. If your plans or your date
change, post an update. Announce work that is not on the list in the same way.

## Layout

| Path | Contents |
|---|---|
| `CRMath/Float/<Fn>.lean` | binary64 ports (`Float.crFn`) |
| `CRMath/Float32/<Fn>.lean` | binary32 ports (`Float32.crFn`) |
| `CRMath/Float.lean`, `CRMath/Float32.lean` | per-type import modules |
| `CRMath/Util/` | shared helpers: double-double arithmetic, `Float32` ↔ `Float` conversions, bit helpers, 128-bit integers (`U128`), the 128-bit `DInt` and 192-bit `TInt` arithmetic |
| `CRMathTest/` | sampled tests, special values and symmetries (built by CI) |
| `tools/Check.lean` | the `crmath-check` executable used by the scripts |
| `native/` | CORE-MATH's C code (vendored unmodified) and the reference programs built from it |
| `scripts/` | comparison scripts, input and test generators, `c_table.py` |
| `test/vectors/` | mpmath test vectors and their generators |

The workflows in `.github/workflows` come from the Batteries cell template: leave them as they are.

## Writing a port

- **Header.** Copy CORE-MATH's copyright line from the C file (authors and years), add
  "Lean port (c) <year> <your name>", and point to `LICENSE-CORE-MATH`. The module doc names
  the C function, its file and the commit, and says that only round-to-nearest-even is supported and
  that errno and exception flags are not modeled. Mention any table or helper shared with another
  port, and any behavior that differs from C (only signaling NaNs so far).
- **Module system.** Start the file with `module`. Tables and helpers are `@[expose] public def`, so
  that the kernel can unfold them downstream; use `meta import Batteries.Util.HexFloat` for the
  `hexf!` and `hexf32!` literals and `public import` for the utilities.
- **Internal modules.** Only the `Float.cr*` and `Float32.cr*` functions are API (see the README).
  Shared helpers go in `CRMath/Util`, whose modules are internal, and every declaration there stays
  in the `CRMath` namespace. The module doc of a new `CRMath/Util` file ends with the same note as
  the others.
- **Names.** Helpers live in `CRMath.<Fn>` (binary64) or `CRMath.<Fn>f` (binary32). The public
  function `Float.crFn` or `Float32.crFn` comes after `end`, with `open CRMath CRMath.<Fn> in`. Its
  docstring says what it computes, its range where that helps, its notable special values, and which
  C function it ports. Never reuse or override core's names.
- **Translate the C exactly.** Keep the operation order and parenthesization (C's `a + b + c` is
  `(a + b) + c`) and the same `fma`s. Use `UInt64`/`UInt32` for unsigned wraparound, `Int64`/`Int32`
  `>>>` for arithmetic shifts, and `.toInt64` for `(int64_t)` reinterpretations. Where the C code
  branches on the rounding mode, take the round-to-nearest branch.
- **Opaque operations.** Use only operations that core models: `+ - * /`, `sqrt`, `fma`, `abs`,
  bit conversions and integer arithmetic. `floor`, `ceil`, `round`, `frExp`, `scaleB` and the libm
  functions are opaque, so use the replacements in `CRMath/Util` (`roundEvenInt` for `roundeven`,
  `ldexp` for `as_ldexp`, `log2u32` and `log2u64` for `clz`). `u128` is `CRMath.U128`; wider
  integers are `Nat` with explicit reduction, which is much slower. `Float32` ports compute in
  `Float` through `CRMath.widen` and `CRMath.narrow`.
- **Tables.** Write a table as `FloatArray := ⟨#[hexf!"…", …]⟩`, flattened row-major (so `t[i][1]`
  is `t[2*i+1]!`), and integer tables as `Array UInt64`. `scripts/c_table.py` turns a C table into Lean
  entries. Write C's hexadecimal constants with `hexf!`; for a decimal constant, use Python's
  `float.hex()` and keep the decimal in a comment. Decimal literals in compiled code become runtime
  calls, so prefer `hexf!` there too.
- **Loops.** Write C loops as structurally recursive helpers (`loop`, `search`), not `go`.
- **Style.** Lines of at most 100 characters.

Lean pitfalls met so far: numeric literals in bit expressions default to `Nat` (write
`(0x7ff : UInt64)`); `<<<` and `>>>` bind tighter than `*`; `at` is a keyword; `Int64` has no
`toNat` (use `.toUInt64.toNat`); a helper that returns a pair should be `@[inline]`, or compiled
code allocates the pair; `Nat` arithmetic past 63 bits allocates every intermediate result.

## Adding a function

Within a batch, port the `Float32` version first: the files are short and the check is exhaustive.
Then, for each new function `fn`:

1. Add the modules to `CRMath/Float.lean` and `CRMath/Float32.lean`, and a row to the README table.
2. Add `fn` to the function lists and the benchmark list in `tools/Check.lean`.
3. Add `fn` to `UNARY` or `BINARY` in `native/Makefile` (`PAIR` for a function with two results,
   like `sincos`) and to `native/bench.c`.
4. Add `fn` to the function list and to `range_of` in `scripts/check.sh`.
5. Add `fn` to `scripts/gen_tests.py`, with inputs that take the accurate path, run it to generate
   `CRMathTest/<Fn>.lean`, and import that file in `CRMathTest.lean`.
6. Add special values to `CRMathTest/Special.lean`, and the function to
   `CRMathTest/Symmetry.lean` if it is odd or even.
7. Add `fn` to `test/vectors/gen.py` and generate its vectors.
8. Regenerate `BENCHMARKS.md` with `scripts/bench.sh` (on an idle machine).

## Checking

```sh
lake build                  # the library and CRMathTest, as CI does
scripts/check_vectors.sh fn # the mpmath vectors (seconds)
scripts/check.sh fn         # bit-for-bit comparison with the C code (minutes)
```

`scripts/check.sh` needs a C compiler and Python. It compiles the C code at `-O2` without
`-march`, so that the compiler does not contract operations into `fma`s that the Lean code does
not have. A full run, which also checks the `Float32` ↔ `Float` conversions, takes over an hour
on four cores.

The test vectors in `test/vectors` are independent of CORE-MATH's code. To regenerate them, install
`mpmath` and run `python3 gen.py ../../native/core-math fn` inside `test/vectors`; the output is
deterministic.

## Pull requests

Put each batch of functions on its own branch and open one pull request to `main`.
