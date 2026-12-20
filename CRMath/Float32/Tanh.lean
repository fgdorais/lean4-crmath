/-
Copyright (c) 2022-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `tanh` for `Float32`

Port of CORE-MATH's `cr_tanhf` (`src/binary32/tanh/tanhf.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Tanhf

/-- Numerator coefficients of the rational approximation (in `x ^ 2`). -/
@[expose] public def cn : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.30877b8b72d33p-3", hexf!"0x1.694aa09ae9e5ep-8",
    hexf!"0x1.4101377abb729p-14", hexf!"0x1.e0392b1db0018p-22", hexf!"0x1.2533756e546f7p-30",
    hexf!"0x1.d62e5abe6ae8ap-41", hexf!"0x1.b06be534182dep-54"]⟩

/-- Denominator coefficients of the rational approximation (in `x ^ 2`). -/
@[expose] public def cd : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.ed99131b0ebeap-2", hexf!"0x1.0d27ed6c95a69p-5",
    hexf!"0x1.7cbdaca0e9fccp-11", hexf!"0x1.b4e60b892578ep-18", hexf!"0x1.a6f707c5c71abp-26",
    hexf!"0x1.35a8b6e2cd94cp-35", hexf!"0x1.ca8230677aa01p-47"]⟩

/-- Evaluates the degree 7 polynomial `c` at `z2` in CORE-MATH's order (`z4 = z2 ^ 2`,
`z8 = z4 ^ 2`). -/
@[expose, inline] public def poly (c : FloatArray) (z2 z4 z8 : Float) : Float :=
  let p0 := c[0]! + z2 * c[1]!
  let p2 := c[2]! + z2 * c[3]!
  let p4 := c[4]! + z2 * c[5]!
  let p6 := c[6]! + z2 * c[7]!
  let p0 := p0 + z4 * p2
  let p4 := p4 + z4 * p6
  p0 + z8 * p4

end CRMath.Tanhf

open CRMath CRMath.Tanhf in
/-- `tanh x`, correctly rounded to nearest even. Odd, with `tanh (±∞) = ±1`. Port of CORE-MATH's
`cr_tanhf`. -/
@[expose] public def Float32.crTanh (x : Float32) : Float32 :=
  let ux := x.toBits
  let e := (ux >>> 23) &&& 0xff
  if e == 0xff then
    if ux <<< 9 != 0 then x + x -- NaN
    else if ux >>> 31 == 0 then 1.0 else -1.0
  else if e < 115 then -- |x| < 2^-13
    if e < 102 then -- |x| < 2^-26
      if ux <<< 1 == 0 then x else Float32.fma (-x) x.abs x
    else
      let x2 := x * x
      Float32.fma x (hexf32!"-0x1.555556p-2" * x2) x
  else if ux <<< 1 > (0x41102cb3 : UInt32) <<< 1 then -- |x| > 0x1.205966p+3
    Float32.copySign 1.0 x - Float32.copySign hexf32!"0x1p-25" x
  else
    let z := widen x
    let z2 := z * z
    let z4 := z2 * z2
    let z8 := z4 * z4
    narrow (z * poly cn z2 z4 z8 / poly cd z2 z4 z8)
