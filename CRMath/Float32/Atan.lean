/-
Copyright (c) 2022-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `atan` for `Float32`

Port of CORE-MATH's `cr_atanf` (`src/binary32/atan/atanf.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Atanf

/-- Numerator of the rational approximation `atan z ≈ z * cn(z²) / cd(z²)` for `|z| ≤ 1`. -/
@[expose] public def cn : FloatArray := ⟨#[
    hexf!"0x1.51eccde075d67p-2", hexf!"0x1.a76bb5637f2f2p-1", hexf!"0x1.81e0eed20de88p-1",
    hexf!"0x1.376c8ca67d11dp-2", hexf!"0x1.aec7b69202ac6p-5", hexf!"0x1.9561899acc73ep-9",
    hexf!"0x1.bf9fa5b67e6p-16"]⟩

/-- Denominator of the rational approximation. -/
@[expose] public def cd : FloatArray := ⟨#[
    hexf!"0x1.51eccde075d66p-2", hexf!"0x1.dfbdd7b392d28p-1", hexf!"0x1p+0",
    hexf!"0x1.fd22bf0e89b54p-2", hexf!"0x1.d91ff8b576282p-4", hexf!"0x1.653ea99fc9bbp-7",
    hexf!"0x1.1e7fcc202340ap-12"]⟩

end CRMath.Atanf

open CRMath CRMath.Atanf in
/-- `atan x` in radians (in `[-π/2, π/2]` before rounding), correctly rounded to nearest even. Port
of CORE-MATH's `cr_atanf`. -/
@[expose] public def Float32.crAtan (x : Float32) : Float32 :=
  let ux := x.toBits
  let e := (ux >>> 23) &&& 0xff
  let gt := e ≥ 127
  let ta := ux &&& 0x7fffffff
  if ta ≥ 0x4c700518 then -- |x| ≥ 0x1.e00a3p+25
    if ta > 0x7f800000 then x + x -- NaN
    else Float.toFloat32RN (Float.copySign hexf!"0x1.921fb54442d18p+0" (Float32.toFloatExact x))
  else if e < 127 - 13 then -- |x| < 2^-13
    if e < 127 - 25 then -- |x| < 2^-25
      if ux <<< 1 == 0 then x else Float32.fma (-x) x.abs x
    else Float32.fma (hexf32!"-0x1.555556p-2" * x) (x * x) x
  else
    let z := Float32.toFloatExact x
    let z := if gt then 1.0 / z else z
    let z2 := z * z
    let z4 := z2 * z2
    let z8 := z4 * z4
    let cn0 := cn[0]! + z2 * cn[1]!
    let cn2 := cn[2]! + z2 * cn[3]!
    let cn4 := cn[4]! + z2 * cn[5]!
    let cn6 := cn[6]!
    let cn0 := cn0 + z4 * cn2
    let cn4 := cn4 + z4 * cn6
    let cn0 := cn0 + z8 * cn4
    let cn0 := cn0 * z
    let cd0 := cd[0]! + z2 * cd[1]!
    let cd2 := cd[2]! + z2 * cd[3]!
    let cd4 := cd[4]! + z2 * cd[5]!
    let cd6 := cd[6]!
    let cd0 := cd0 + z4 * cd2
    let cd4 := cd4 + z4 * cd6
    let cd0 := cd0 + z8 * cd4
    let r := cn0 / cd0
    if !gt then Float.toFloat32RN r
    else
      -- `atan x + atan (1 / x) = sign x * π / 2`
      Float.toFloat32RN
        ((Float.copySign hexf!"0x1.0fdaa22168c23p-7" z - r) + Float.copySign hexf!"0x1.9p0" z)
