/-
Copyright (c) 2023 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `cbrt` for `Float32`

Port of CORE-MATH's `cr_cbrtf` (`src/binary32/cbrt/cbrtf.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and exception flags are not modeled.
-/

namespace CRMath.Cbrtf

/-- `1`, `2 ^ (1/3)` and `2 ^ (2/3)`. -/
@[expose] public def escale : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"0x1.428a2f98d728bp+0", hexf!"0x1.965fea53d6e3dp+0"]⟩

/-- Polynomial coefficients. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.2319d352ea5d5p-1", hexf!"0x1.67ad8ee258d1ap-1", hexf!"-0x1.9342edf9cbad9p-2",
    hexf!"0x1.b6388fc510a75p-3", hexf!"-0x1.6002455599e2fp-4", hexf!"0x1.7b096936192c4p-6",
    hexf!"-0x1.e5577187e8bf8p-9", hexf!"0x1.169ef81d6c34ep-12"]⟩

end CRMath.Cbrtf

open CRMath CRMath.Cbrtf in
/-- `∛x`, correctly rounded to nearest even. Port of CORE-MATH's `cr_cbrtf`. -/
@[expose] public def Float32.crCbrt (x : Float32) : Float32 :=
  let u := x.toBits
  let au := u <<< 1
  let sgn := u >>> 31
  let e := au >>> 24
  if au ≥ 0xff000000 then x + x -- ±∞ or NaN
  else if au == 0 then x -- ±0
  else
  let (au, e) := -- normalize subnormals
    if au < 0x1000000 then
      let nz := 31 - au.log2 - 7
      (au <<< nz, e - (nz - 1))
    else (au, e)
  let mant := au &&& 0xffffff
  let z := Float.ofBits ((mant.toUInt64 <<< 28) ||| 0x3ff0000000000000)
  let e := e + 899
  let et := e / 3
  let it := (e % 3).toNat
  let isc := escale[it]!.toBits + ((et - 342).toUInt64 <<< 52)
  let cvt2 := Float.ofBits (isc ||| (sgn.toUInt64 <<< 63))
  let r0 := hexf!"-0x1.9931c6c2d19d1p-6" / z
  let z2 := z * z
  let z4 := z2 * z2
  let f := ((c[0]! + z * c[1]!) + z2 * (c[2]! + z * c[3]!)) +
    z4 * ((c[4]! + z * c[5]!) + z2 * (c[6]! + z * c[7]!)) + r0
  let r := f * cvt2
  let ub := Float.toFloat32RN r
  let lb := Float.toFloat32RN (r - cvt2 * hexf!"0x1.85d4f3f7556ecp-30") -- 1.4182e-9
  if ub == lb then ub
  else
    let h := f * f * f - z
    let f := f - (f * r0 * hexf!"-0x1.ab16ec65d138fp+3") * h
    let rb := (f * cvt2).toBits
    let m0 := (rb <<< 19).toInt64
    let m1 := m0 >>> 63
    if (m0 ^^^ m1) < 0x80000000 then
      Float.toFloat32RN (Float.ofBits ((rb + 0x80000000) &&& 0xffffffff00000000))
    else Float.toFloat32RN (Float.ofBits rb)
