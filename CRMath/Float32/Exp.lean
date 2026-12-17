/-
Copyright (c) 2022-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `exp` for `Float32`

Port of CORE-MATH's `cr_expf` (`src/binary32/exp/expf.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Expf

/-- Coefficients of the accurate path. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.62e42fefa39efp-1", hexf!"0x1.ebfbdff82c58fp-3", hexf!"0x1.c6b08d702e0edp-5",
    hexf!"0x1.3b2ab6fb92e5ep-7", hexf!"0x1.5d886e6d54203p-10", hexf!"0x1.430976b8ce6efp-13"]⟩

/-- Coefficients of the fast path. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"0x1.62e42fef4c4e7p-1", hexf!"0x1.ebfd1b232f475p-3",
    hexf!"0x1.c6b19384ecd93p-5"]⟩

/-- `tb[i]`: encoding of `2 ^ (i / 64)`. -/
@[expose] public def tb : Array UInt64 := #[
    0x3ff0000000000000, 0x3ff02c9a3e778061, 0x3ff059b0d3158574, 0x3ff0874518759bc8,
    0x3ff0b5586cf9890f, 0x3ff0e3ec32d3d1a2, 0x3ff11301d0125b51, 0x3ff1429aaea92de0,
    0x3ff172b83c7d517b, 0x3ff1a35beb6fcb75, 0x3ff1d4873168b9aa, 0x3ff2063b88628cd6,
    0x3ff2387a6e756238, 0x3ff26b4565e27cdd, 0x3ff29e9df51fdee1, 0x3ff2d285a6e4030b,
    0x3ff306fe0a31b715, 0x3ff33c08b26416ff, 0x3ff371a7373aa9cb, 0x3ff3a7db34e59ff7,
    0x3ff3dea64c123422, 0x3ff4160a21f72e2a, 0x3ff44e086061892d, 0x3ff486a2b5c13cd0,
    0x3ff4bfdad5362a27, 0x3ff4f9b2769d2ca7, 0x3ff5342b569d4f82, 0x3ff56f4736b527da,
    0x3ff5ab07dd485429, 0x3ff5e76f15ad2148, 0x3ff6247eb03a5585, 0x3ff6623882552225,
    0x3ff6a09e667f3bcd, 0x3ff6dfb23c651a2f, 0x3ff71f75e8ec5f74, 0x3ff75feb564267c9,
    0x3ff7a11473eb0187, 0x3ff7e2f336cf4e62, 0x3ff82589994cce13, 0x3ff868d99b4492ed,
    0x3ff8ace5422aa0db, 0x3ff8f1ae99157736, 0x3ff93737b0cdc5e5, 0x3ff97d829fde4e50,
    0x3ff9c49182a3f090, 0x3ffa0c667b5de565, 0x3ffa5503b23e255d, 0x3ffa9e6b5579fdbf,
    0x3ffae89f995ad3ad, 0x3ffb33a2b84f15fb, 0x3ffb7f76f2fb5e47, 0x3ffbcc1e904bc1d2,
    0x3ffc199bdd85529c, 0x3ffc67f12e57d14b, 0x3ffcb720dcef9069, 0x3ffd072d4a07897c,
    0x3ffd5818dcfba487, 0x3ffda9e603db3285, 0x3ffdfc97337b9b5f, 0x3ffe502ee78b3ff6,
    0x3ffea4afa2a490da, 0x3ffefa1bee615a27, 0x3fff50765b6e4540, 0x3fffa7c1819e90d8]

end CRMath.Expf

open CRMath CRMath.Expf in
/-- `exp x`, correctly rounded to nearest even. Port of CORE-MATH's `cr_expf`. -/
@[expose] public def Float32.crExp (x : Float32) : Float32 :=
  let tu := x.toBits
  let z := Float32.toFloatExact x
  let a := hexf!"0x1.71547652b82fep+0" * z
  let big := hexf!"0x1.8p46"
  let u := a + big
  let ux := tu <<< 1
  if ux < 0x6f93813e then -- |x| < 0x1.93813ep-16
    Float.toFloat32RN (1.0 + z * (1 + z * 0.5))
  else if ux ≥ 0xff000000 then -- ±∞ or NaN
    if ux > 0xff000000 then x + x
    else if tu >>> 31 == 0 then x else 0.0
  else if ux > 0x8562e42e && tu > 0xc2ce8ec0 then -- x < -0x1.9d1d8p+6
    let y := hexf!"0x1p-149" + (z + hexf!"0x1.9d1d9fccf477p+6") * hexf!"0x1.71547652b82edp-150"
    let y := if y < hexf!"0x1p-151" then hexf!"0x1p-151" else y
    Float.toFloat32RN y
  else if ux > 0x8562e42e && tu >>> 31 == 0 && tu > 0x42b17217 then -- x > 0x1.62e42ep+6
    hexf32!"0x1p127" * hexf32!"0x1p127"
  else
    let ia := big - u
    let h := a + ia
    let uu := u.toBits
    let sv := Float.ofBits (tb[(uu &&& 0x3f).toNat]! + ((uu >>> 6) <<< 52))
    let h2 := h * h
    let r := ((b[0]! + h * b[1]!) + h2 * (b[2]! + h * b[3]!)) * sv
    let ub := Float.toFloat32RN r
    let lb := Float.toFloat32RN (r - r * hexf!"0x1.3edbbe4560327p-33") -- 1.45e-10
    if ub != lb then
      let h := (hexf!"0x1.7154765p+0" * z + ia) + hexf!"0x1.5c17f0bbbe88p-31" * z
      let h2 := h * h
      let w := sv * h
      Float.toFloat32RN (sv + w * ((c[0]! + h * c[1]!) +
        h2 * ((c[2]! + h * c[3]!) + h2 * (c[4]! + h * c[5]!))))
    else ub
