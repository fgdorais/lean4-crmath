/-
Copyright (c) 2023 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `asin` for `Float32`

Port of CORE-MATH's `cr_asinf` (`src/binary32/asin/asinf.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The accurate-path polynomials and `poly12` are shared with `Float32.crAcos` (`cr_acosf` has the
same code and coefficients).
-/

namespace CRMath.Asinf

/-- Odd polynomial for the fast path, `|x| < 0x1.c29p-1`. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.0000000000005p+0", hexf!"0x1.55557aeca105dp-3", hexf!"0x1.3314ec3db7d12p-4",
    hexf!"0x1.775738a5a6f92p-5", hexf!"0x1.5d5f7ce1c8538p-8", hexf!"0x1.605c6d58740fp-2",
    hexf!"-0x1.5728b732d73c6p+1", hexf!"0x1.f152170f151ebp+3", hexf!"-0x1.f962ea3ca992ep+5",
    hexf!"0x1.71971e17375ap+7", hexf!"-0x1.860512b4ba23p+8", hexf!"0x1.26a3b8d4bdb14p+9",
    hexf!"-0x1.36f2ea5698b51p+9", hexf!"0x1.b3d722aebfa2ep+8", hexf!"-0x1.6cf89703b1289p+7",
    hexf!"0x1.1518af6a65e2dp+5"]⟩

/-- Coefficients of the accurate path for `|x| < 0.5`: `asin x ≈ x + x³ * poly12 (x²) c1`. -/
@[expose] public def c1 : FloatArray := ⟨#[
    hexf!"0x1.555555555529cp-3", hexf!"0x1.333333337e0ddp-4", hexf!"0x1.6db6db3b4465ep-5",
    hexf!"0x1.f1c72e13ac306p-6", hexf!"0x1.6e89cebe06bc4p-6", hexf!"0x1.1c6dcf5289094p-6",
    hexf!"0x1.c6dbbcc7c6315p-7", hexf!"0x1.8f8dc2615e996p-7", hexf!"0x1.a5833b7bf15e8p-8",
    hexf!"0x1.43f44ace1665cp-6", hexf!"-0x1.0fb17df881c73p-6", hexf!"0x1.07520c026b2d6p-5"]⟩

/-- Coefficients of the accurate path for `|x| ≥ 0.5`:
`asin |x| ≈ π / 2 - √(1 - |x|) * poly12 (1 - |x|) c2`. -/
@[expose] public def c2 : FloatArray := ⟨#[
    hexf!"0x1.6a09e667f3bcbp+0", hexf!"0x1.e2b7dddff2db9p-4", hexf!"0x1.b27247ab42dbcp-6",
    hexf!"0x1.02995cc4e0744p-7", hexf!"0x1.5ffb0276ec8eap-9", hexf!"0x1.033885a928decp-10",
    hexf!"0x1.911f2be23f8c7p-12", hexf!"0x1.4c3c55d2437fdp-13", hexf!"0x1.af477e1d7b461p-15",
    hexf!"0x1.abd6bdff67dcbp-15", hexf!"-0x1.1717e86d0fa28p-16", hexf!"0x1.6ff526de46023p-16"]⟩

/-- Evaluation of the degree-11 polynomial with coefficients `c` at `z` (`poly12`). -/
@[expose] public def poly12 (z : Float) (c : FloatArray) : Float :=
  let z2 := z * z
  let z4 := z2 * z2
  let c0 := c[0]! + z * c[1]!
  let c2 := c[2]! + z * c[3]!
  let c4 := c[4]! + z * c[5]!
  let c6 := c[6]! + z * c[7]!
  let c8 := c[8]! + z * c[9]!
  let c10 := c[10]! + z * c[11]!
  let c0 := c0 + c2 * z2
  let c4 := c4 + c6 * z2
  let c8 := c8 + z2 * c10
  c0 + z4 * (c4 + z4 * c8)

/-- `π / 2` rounded to binary64. -/
@[expose] public def pi2 : Float := hexf!"0x1.921fb54442d18p+0"

/-- Accurate path of `cr_asinf`, for `|x| ≤ 1`, where `ax` is `x.toBits <<< 1`. -/
@[expose] public def accurate (x : Float32) (ax : UInt32) : Float32 :=
  let xs := Float32.toFloatExact x
  if ax < 0x7e000000 then -- |x| < 0.5
    let z2 := xs * xs
    Float.toFloat32RN (xs + (xs * z2) * poly12 z2 c1)
  else if ax == 0x7e55688a then
    Float32.copySign hexf32!"0x1.75b8a2p-1" x + Float32.copySign hexf32!"0x1p-26" x
  else if ax == 0x7e107434 then
    Float32.copySign hexf32!"0x1.1f4b64p-1" x + Float32.copySign hexf32!"0x1p-26" x
  else
    let z := 1.0 - xs.abs
    let s := z.sqrt
    Float.toFloat32RN (Float.copySign (pi2 - s * poly12 z c2) xs)

end CRMath.Asinf

open CRMath CRMath.Asinf in
/-- `asin x` in radians (in `[-π/2, π/2]` before rounding), correctly rounded to nearest even. Port
of CORE-MATH's `cr_asinf`. -/
@[expose] public def Float32.crAsin (x : Float32) : Float32 :=
  let ax := x.toBits <<< 1
  if ax > 0x7f000000 then -- |x| > 1 or NaN
    if ax > 0xff000000 then x + x else 0.0 / 0.0
  else if ax < 0x7ec29000 then -- |x| < 0x1.c29p-1
    if ax < 0x73000000 then Float32.fma x hexf32!"0x1p-25" x -- |x| < 0x1p-12
    else
      let z := Float32.toFloatExact x
      let z2 := z * z
      let z4 := z2 * z2
      let z8 := z4 * z4
      let z16 := z8 * z8
      let r := z * ((((b[0]! + z2 * b[1]!) + z4 * (b[2]! + z2 * b[3]!)) +
          z8 * ((b[4]! + z2 * b[5]!) + z4 * (b[6]! + z2 * b[7]!))) +
        z16 * (((b[8]! + z2 * b[9]!) + z4 * (b[10]! + z2 * b[11]!)) +
          z8 * ((b[12]! + z2 * b[13]!) + z4 * (b[14]! + z2 * b[15]!))))
      let ub := Float.toFloat32RN r
      let lb := Float.toFloat32RN (r - z * hexf!"0x1.efa8ebp-31")
      if ub == lb then ub else accurate x ax
  else accurate x ax
