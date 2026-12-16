/-
Copyright (c) 2022-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.DoubleDouble
public import CRMath.Util.Convert

/-!
# Correctly rounded `expm1` for `Float32`

Port of CORE-MATH's `cr_expm1f` (`src/binary32/expm1/expm1f.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Expm1f

/-- Coefficients of the fast path. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.62e42fef4c4e7p-6", hexf!"0x1.ebfd1b232f475p-13",
    hexf!"0x1.c6b19384ecd93p-20"]⟩

/-- Coefficients of the accurate path. -/
@[expose] public def ch : FloatArray := ⟨#[
    hexf!"0x1.62e42fefa39efp-6", hexf!"0x1.ebfbdff82c58fp-13", hexf!"0x1.c6b08d702e0edp-20",
    hexf!"0x1.3b2ab6fb92e5ep-27", hexf!"0x1.5d886e6d54203p-35", hexf!"0x1.430976b8ce6efp-43"]⟩

/-- `td[i] = 2 ^ (i / 32)`. -/
@[expose] public def td : Array UInt64 := #[
    (hexf!"0x1p+0").toBits, (hexf!"0x1.059b0d3158574p+0").toBits,
    (hexf!"0x1.0b5586cf9890fp+0").toBits, (hexf!"0x1.11301d0125b51p+0").toBits,
    (hexf!"0x1.172b83c7d517bp+0").toBits, (hexf!"0x1.1d4873168b9aap+0").toBits,
    (hexf!"0x1.2387a6e756238p+0").toBits, (hexf!"0x1.29e9df51fdee1p+0").toBits,
    (hexf!"0x1.306fe0a31b715p+0").toBits, (hexf!"0x1.371a7373aa9cbp+0").toBits,
    (hexf!"0x1.3dea64c123422p+0").toBits, (hexf!"0x1.44e086061892dp+0").toBits,
    (hexf!"0x1.4bfdad5362a27p+0").toBits, (hexf!"0x1.5342b569d4f82p+0").toBits,
    (hexf!"0x1.5ab07dd485429p+0").toBits, (hexf!"0x1.6247eb03a5585p+0").toBits,
    (hexf!"0x1.6a09e667f3bcdp+0").toBits, (hexf!"0x1.71f75e8ec5f74p+0").toBits,
    (hexf!"0x1.7a11473eb0187p+0").toBits, (hexf!"0x1.82589994cce13p+0").toBits,
    (hexf!"0x1.8ace5422aa0dbp+0").toBits, (hexf!"0x1.93737b0cdc5e5p+0").toBits,
    (hexf!"0x1.9c49182a3f09p+0").toBits, (hexf!"0x1.a5503b23e255dp+0").toBits,
    (hexf!"0x1.ae89f995ad3adp+0").toBits, (hexf!"0x1.b7f76f2fb5e47p+0").toBits,
    (hexf!"0x1.c199bdd85529cp+0").toBits, (hexf!"0x1.cb720dcef9069p+0").toBits,
    (hexf!"0x1.d5818dcfba487p+0").toBits, (hexf!"0x1.dfc97337b9b5fp+0").toBits,
    (hexf!"0x1.ea4afa2a490dap+0").toBits, (hexf!"0x1.f50765b6e454p+0").toBits]

/-- Coefficients for `|x| < 0.15625`. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.fffffffffffc2p-2", hexf!"0x1.55555555555fep-3", hexf!"0x1.555555559767fp-5",
    hexf!"0x1.1111111098dc1p-7", hexf!"0x1.6c16bca988aa9p-10", hexf!"0x1.a01a07658483fp-13",
    hexf!"0x1.a05b04d2c3503p-16", hexf!"0x1.71de3a960b5e3p-19"]⟩

end CRMath.Expm1f

open CRMath CRMath.Expm1f DoubleDouble in
/-- `exp x - 1`, correctly rounded to nearest even. Port of CORE-MATH's `cr_expm1f`. -/
@[expose] public def Float32.crExpm1 (x : Float32) : Float32 :=
  let ux := x.toBits
  let ax := ux <<< 1
  let z := Float32.toFloatExact x
  if ax < 0x7c400000 then -- |x| < 0.15625
    if ax < 0x676a09e8 then -- |x| < 0x1.6a09e8p-24
      if ax == 0 then x else Float32.fma x.abs hexf32!"0x1p-25" x
    else
      let z2 := z * z
      let z4 := z2 * z2
      let r := z + z2 * ((b[0]! + z * b[1]!) + z2 * (b[2]! + z * b[3]!) +
        z4 * ((b[4]! + z * b[5]!) + z2 * (b[6]! + z * b[7]!)))
      Float.toFloat32RN r
  else if ax ≥ 0x8562e430 then -- |x| ≥ 0x1.62e43p+6
    if ax > 0xff000000 then x + x -- NaN
    else if ux >>> 31 != 0 then
      if ax == 0xff000000 then -1.0 else -1.0 + hexf32!"0x1p-26"
    else if ax == 0xff000000 then x * x -- +∞
    else hexf32!"0x1.fffffep127" * x
  else
    let a := hexf!"0x1.71547652b82fep+5" * z
    let (ia, _) := roundEvenInt a
    let h := a - ia
    let h2 := h * h
    let u := (ia + roundMagic).toBits
    let c2 := c[2]! + h * c[3]!
    let c0 := c[0]! + h * c[1]!
    let sv := Float.ofBits (td[(u &&& 0x1f).toNat]! + ((u >>> 5) <<< 52))
    let r := (c0 + h2 * c2) * sv - 1.0
    let ub := Float.toFloat32RN r
    let lb := Float.toFloat32RN (r - sv * hexf!"0x1.3b3p-33")
    if ub != lb then
      if ux > 0xc18aa123 then -1.0 + hexf32!"0x1p-26" -- x < -17.32
      else
        let s := sv
        let h := (hexf!"0x1.7154765p+5" * z - ia) + hexf!"0x1.5c17f0bbbe88p-26" * z
        let h2 := h * h
        let w := s * h
        let r := (s - 1.0) + w * ((ch[0]! + h * ch[1]!) +
          h2 * ((ch[2]! + h * ch[3]!) + h2 * (ch[4]! + h * ch[5]!)))
        Float.toFloat32RN r
    else ub
