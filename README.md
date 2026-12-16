# CRMath

Correctly rounded elementary functions for Lean's `Float` and `Float32`, in pure Lean.

Lean core's `Float.exp`, `Float.sin`, and so on call the platform's C math library. Their results
depend on the platform, they are not correctly rounded (glibc misrounds all of them on some
inputs), and they don't reduce in the kernel. The functions in this library are ports of the
[CORE-MATH](https://core-math.gitlabpages.inria.fr/) project's correctly rounded C code. They are
written using only the IEEE operations that core models (`+ - * /`, `sqrt`, `fma`, and bit
conversions), so they

- always return the correctly rounded result (round to nearest, ties to even);
- give the same result on every platform, compiled or in `#eval`;
- reduce in the kernel, so `decide +kernel` can prove facts about specific values.

Each function is named after core's with a `cr` prefix: `x.crExpm1` computes `exp x - 1`.

| Function | `Float` | `Float32` |
|---|---|---|
| `crExpm1` | ✓ | ✓ |

This is a cell of the Batteries Cell Network: it is kept compatible with
[Batteries](https://github.com/leanprover-community/batteries) and the other cells.

## Usage

```toml
[[require]]
name = "crmath"
git = "https://github.com/fgdorais/lean4-crmath"
rev = "main"
```

```lean
import CRMath

#eval (1.0 : Float).crExpm1 -- 1.718282

example : (Float.crExpm1 1.0).toBits = 0x3FFB7E151628AED3 := by decide +kernel
```

## Testing

Each port is checked bit for bit against CORE-MATH's C code, which is vendored unmodified in
`native/core-math` for this purpose only:

- `Float32` functions on all 2^32 inputs;
- `Float` functions on CORE-MATH's list of hard-to-round inputs plus millions of random inputs;
- both on test vectors computed independently with mpmath (`test/vectors`).

The test library `CRMathTest`, built by CI, runs a sample of the vectors and a few kernel
reductions. The full comparison needs a C compiler and Python:

```sh
scripts/check-expm1.sh
```

## License

The Lean ports are derived from CORE-MATH and keep its MIT license and copyright notices; see
`LICENSE-CORE-MATH`. Everything else is under the Apache 2.0 license in `LICENSE`.
