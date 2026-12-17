/-
Copyright (c) 2023 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Float32.Asin

/-!
# Correctly rounded `acos` for `Float32`

Port of CORE-MATH's `cr_acosf` (`src/binary32/acos/acosf.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The accurate path reuses `poly12` and its coefficients from `Float32.crAsin`.
-/

namespace CRMath.Acosf

/-- Odd polynomial for the fast path, `|x| < 0x1.c2a1dcp-1`. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.fffffffd9ccb8p-1", hexf!"0x1.5555c94838007p-3", hexf!"0x1.32ded4b7c20fap-4",
    hexf!"0x1.8566df703309ep-5", hexf!"-0x1.980c959bec9a3p-6", hexf!"0x1.56fbb04998344p-1",
    hexf!"-0x1.403d8e4c49f52p+2", hexf!"0x1.b06c3e9f311eap+4", hexf!"-0x1.9ea97c4e2c21fp+6",
    hexf!"0x1.200b8261cc61bp+8", hexf!"-0x1.2274c2799a5c7p+9", hexf!"0x1.a558a59cc19d3p+9",
    hexf!"-0x1.aca4b6a529ffp+9", hexf!"0x1.228744703f813p+9", hexf!"-0x1.d7dbb0b322228p+7",
    hexf!"0x1.5c2018c0c0105p+5"]⟩

/-- Accurate path of `cr_acosf`, for `|x| < 1`. -/
@[expose] public def accurate (x : Float32) (ax : UInt32) : Float32 :=
  let ux := x.toBits
  let xs := Float32.toFloatExact x
  if ax < 0x7e000000 then -- |x| < 0.5
    if ux == 0x328885a3 then hexf32!"0x1.921fb6p+0" + hexf32!"0x1p-25"
    else if ux == 0x39826222 then hexf32!"0x1.920f6ap+0" + hexf32!"0x1p-25"
    else
      let x2 := xs * xs
      Float.toFloat32RN ((Asinf.pi2 - xs) - (xs * x2) * Asinf.poly12 x2 Asinf.c1)
  else
    let z := 1.0 - xs.abs
    let s := Float.copySign z.sqrt xs
    let o := if ux >>> 31 == 0 then 0.0 else hexf!"0x1.921fb54442d18p+1"
    Float.toFloat32RN (o + s * Asinf.poly12 z Asinf.c2)

end CRMath.Acosf

open CRMath CRMath.Acosf in
/-- `acos x` in radians (in `[0, π]` before rounding), correctly rounded to nearest even. Port of
CORE-MATH's `cr_acosf`. -/
@[expose] public def Float32.crAcos (x : Float32) : Float32 :=
  let ux := x.toBits
  let ax := ux <<< 1
  if ax ≥ 0x7f000000 then -- |x| ≥ 1 or NaN
    if ux == 0x3f800000 then 0.0
    else if ux == 0xbf800000 then hexf32!"0x1.921fb6p+1" + hexf32!"-0x1p-24"
    else if ax > 0xff000000 then x + x
    else 0.0 / 0.0
  else if ax < 0x7ec2a1dc then -- |x| < 0x1.c2a1dcp-1
    if ax < 0x40000000 then hexf32!"0x1.921fb6p+0" + hexf32!"-0x1.777a5cp-25" -- |x| < 2^-63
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
      let ub := Float.toFloat32RN (hexf!"0x1.921fb54574191p+0" - r)
      let lb := Float.toFloat32RN (hexf!"0x1.921fb543118ap+0" - r)
      if ub == lb then ub else accurate x ax
  else accurate x ax
