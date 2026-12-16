/-
Copyright (c) 2022-2023 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Float32.Sinh

/-!
# Correctly rounded `cosh` for `Float32`

Port of CORE-MATH's `cr_coshf` (`src/binary32/cosh/coshf.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The tables `c`, `ch` and `tb` are the same as in `cr_sinhf`, so they are taken from
`CRMath.Sinhf`.
-/

namespace CRMath.Coshf

/-- Even polynomial for `|x| < 0.125`. -/
@[expose] public def cp : FloatArray := ⟨#[
    hexf!"0x1.fffffffffffe3p-2", hexf!"0x1.55555555723cfp-5", hexf!"0x1.6c16bee4a5986p-10",
    hexf!"0x1.a0483fc0328f7p-16"]⟩

end CRMath.Coshf

open CRMath CRMath.Sinhf DoubleDouble in
/-- `cosh x`, correctly rounded to nearest even. Port of CORE-MATH's `cr_coshf`. -/
@[expose] public def Float32.crCosh (x : Float32) : Float32 :=
  let z := Float32.toFloatExact x
  let ax := x.toBits <<< 1
  if ax > 0x8565a9f8 then -- |x| ≳ 89.4
    if ax ≥ 0xff000000 then x * x -- ±∞ or NaN
    else 2.0 * hexf32!"0x1.fffffep127"
  else if ax < 0x7c000000 then -- |x| < 0.125
    if ax < 0x74000000 then -- |x| < 0x1p-11
      if ax < 0x66000000 then Float32.fma x.abs hexf32!"0x1p-25" 1.0 -- |x| < 0x1p-24
      else (0.5 * x) * x + 1.0
    else
      let cp := CRMath.Coshf.cp
      let z2 := z * z
      let z4 := z2 * z2
      Float.toFloat32RN (1.0 + z2 * ((cp[0]! + z2 * cp[1]!) + z4 * (cp[2]! + z2 * cp[3]!)))
  else
    let a := hexf!"0x1.71547652b82fep+5" * z
    let (ia, _) := roundEvenInt a
    let h := a - ia
    let h2 := h * h
    let jp := (ia + roundMagic).toBits.toInt64
    let sp := pow2 jp
    let sm := pow2 (-jp)
    let te := c[0]! + h2 * c[2]!
    let to := c[1]! + h2 * c[3]!
    let r := sp * (te + h * to) + sm * (te - h * to)
    let ub := Float.toFloat32RN r
    let lb := Float.toFloat32RN (r - hexf!"0x1.3edbbe4560327p-33" * r) -- 1.45e-10
    if ub != lb then
      let h := (hexf!"0x1.7154765p+5" * z - ia) + hexf!"0x1.5c17f0bbbe88p-26" * z
      let h2 := h * h
      let te := ch[0]! + h2 * ch[2]! + (h2 * h2) * (ch[4]! + h2 * ch[6]!)
      let to := ch[1]! + h2 * (ch[3]! + h2 * ch[5]!)
      Float.toFloat32RN (sp * (te + h * to) + sm * (te - h * to))
    else ub
