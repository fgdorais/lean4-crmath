/-
Copyright (c) 2022-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble

/-!
# Correctly rounded `sinh` for `Float32`

Port of CORE-MATH's `cr_sinhf` (`src/binary32/sinh/sinhf.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The tables are shared with `Float32.crCosh`.
-/

namespace CRMath.Sinhf

/-- Coefficients of the fast path for `2 ^ (h / 32)`. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"0x1.62e42fef4c4e7p-6", hexf!"0x1.ebfd1b232f475p-13",
    hexf!"0x1.c6b19384ecd93p-20"]⟩

/-- Coefficients of the accurate path for `2 ^ (h / 32)`. -/
@[expose] public def ch : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"0x1.62e42fefa39efp-6", hexf!"0x1.ebfbdff82c58fp-13",
    hexf!"0x1.c6b08d702e0edp-20", hexf!"0x1.3b2ab6fb92e5ep-27", hexf!"0x1.5d886e6d54203p-35",
    hexf!"0x1.430976b8ce6efp-43"]⟩

/-- `tb[i]`: encoding of `2 ^ (i / 32 - 1)`. -/
@[expose] public def tb : Array UInt64 := #[
    0x3fe0000000000000, 0x3fe059b0d3158574, 0x3fe0b5586cf9890f, 0x3fe11301d0125b51,
    0x3fe172b83c7d517b, 0x3fe1d4873168b9aa, 0x3fe2387a6e756238, 0x3fe29e9df51fdee1,
    0x3fe306fe0a31b715, 0x3fe371a7373aa9cb, 0x3fe3dea64c123422, 0x3fe44e086061892d,
    0x3fe4bfdad5362a27, 0x3fe5342b569d4f82, 0x3fe5ab07dd485429, 0x3fe6247eb03a5585,
    0x3fe6a09e667f3bcd, 0x3fe71f75e8ec5f74, 0x3fe7a11473eb0187, 0x3fe82589994cce13,
    0x3fe8ace5422aa0db, 0x3fe93737b0cdc5e5, 0x3fe9c49182a3f090, 0x3fea5503b23e255d,
    0x3feae89f995ad3ad, 0x3feb7f76f2fb5e47, 0x3fec199bdd85529c, 0x3fecb720dcef9069,
    0x3fed5818dcfba487, 0x3fedfc97337b9b5f, 0x3feea4afa2a490da, 0x3fef50765b6e4540]

/-- Odd polynomial for `|x| < 0.125`. -/
@[expose] public def cp : FloatArray := ⟨#[
    hexf!"0x1.5555555555555p-3", hexf!"0x1.11111111146e1p-7", hexf!"0x1.a01a00930dda6p-13",
    hexf!"0x1.71f92198aa6e9p-19"]⟩

/-- `2 ^ (k / 32 - 1)` for the integer `k` encoded as `j = 0x1.8p52 + k` (`tb[j & 31]` with the
exponent shifted by `j >> 5`). -/
@[expose, inline] public def pow2 (j : Int64) : Float :=
  Float.ofBits (tb[(j.toUInt64 &&& 31).toNat]! + ((j >>> 5).toUInt64 <<< 52))

end CRMath.Sinhf

open CRMath CRMath.Sinhf DoubleDouble in
/-- `sinh x`, correctly rounded to nearest even. Port of CORE-MATH's `cr_sinhf`. -/
@[expose] public def Float32.crSinh (x : Float32) : Float32 :=
  let z := Float32.toFloatExact x
  let ux := x.toBits <<< 1
  if ux > 0x8565a9f8 then -- |x| > 0x1.65a9f8p+6
    if ux ≥ 0xff000000 then
      if ux <<< 8 != 0 then x + x else x -- NaN, ±∞
    else Float32.copySign 2.0 x * hexf32!"0x1.fffffep127"
  else if ux < 0x7c000000 then -- |x| < 0.125
    if ux ≤ 0x74250bfe then -- |x| ≤ 0x1.250bfep-11
      if ux < 0x66000000 then Float32.fma x x.abs x -- |x| < 0x1p-24
      else if ux == 0x74250bfe then
        let sgn := Float32.copySign 1.0 x
        sgn * hexf32!"0x1.250bfep-11" + sgn * hexf32!"0x1p-36"
      else (x * hexf32!"0x1.555556p-3") * (x * x) + x
    else
      let z2 := z * z
      let z4 := z2 * z2
      Float.toFloat32RN (z + (z2 * z) * ((cp[0]! + z2 * cp[1]!) + z4 * (cp[2]! + z2 * cp[3]!)))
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
    let r := sp * (te + h * to) - sm * (te - h * to)
    let ub := Float.toFloat32RN r
    let lb := Float.toFloat32RN (r - hexf!"0x1.4e406496685f4p-33" * r) -- 1.52e-10
    if ub != lb then
      let h := (hexf!"0x1.7154765p+5" * z - ia) + hexf!"0x1.5c17f0bbbe88p-26" * z
      let h2 := h * h
      let te := ch[0]! + h2 * ch[2]! + (h2 * h2) * (ch[4]! + h2 * ch[6]!)
      let to := ch[1]! + h2 * (ch[3]! + h2 * ch[5]!)
      Float.toFloat32RN (sp * (te + h * to) - sm * (te - h * to))
    else ub
