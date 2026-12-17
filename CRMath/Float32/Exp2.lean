/-
Copyright (c) 2023-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `exp2` for `Float32`

Port of CORE-MATH's `cr_exp2f` (`src/binary32/exp2/exp2f.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Exp2f

/-- `tb[i] = 2 ^ (i / 64)`. -/
@[expose] public def tb : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"0x1.02c9a3e778061p+0", hexf!"0x1.059b0d3158574p+0",
    hexf!"0x1.0874518759bc8p+0", hexf!"0x1.0b5586cf9890fp+0", hexf!"0x1.0e3ec32d3d1a2p+0",
    hexf!"0x1.11301d0125b51p+0", hexf!"0x1.1429aaea92de0p+0", hexf!"0x1.172b83c7d517bp+0",
    hexf!"0x1.1a35beb6fcb75p+0", hexf!"0x1.1d4873168b9aap+0", hexf!"0x1.2063b88628cd6p+0",
    hexf!"0x1.2387a6e756238p+0", hexf!"0x1.26b4565e27cddp+0", hexf!"0x1.29e9df51fdee1p+0",
    hexf!"0x1.2d285a6e4030bp+0", hexf!"0x1.306fe0a31b715p+0", hexf!"0x1.33c08b26416ffp+0",
    hexf!"0x1.371a7373aa9cbp+0", hexf!"0x1.3a7db34e59ff7p+0", hexf!"0x1.3dea64c123422p+0",
    hexf!"0x1.4160a21f72e2ap+0", hexf!"0x1.44e086061892dp+0", hexf!"0x1.486a2b5c13cd0p+0",
    hexf!"0x1.4bfdad5362a27p+0", hexf!"0x1.4f9b2769d2ca7p+0", hexf!"0x1.5342b569d4f82p+0",
    hexf!"0x1.56f4736b527dap+0", hexf!"0x1.5ab07dd485429p+0", hexf!"0x1.5e76f15ad2148p+0",
    hexf!"0x1.6247eb03a5585p+0", hexf!"0x1.6623882552225p+0", hexf!"0x1.6a09e667f3bcdp+0",
    hexf!"0x1.6dfb23c651a2fp+0", hexf!"0x1.71f75e8ec5f74p+0", hexf!"0x1.75feb564267c9p+0",
    hexf!"0x1.7a11473eb0187p+0", hexf!"0x1.7e2f336cf4e62p+0", hexf!"0x1.82589994cce13p+0",
    hexf!"0x1.868d99b4492edp+0", hexf!"0x1.8ace5422aa0dbp+0", hexf!"0x1.8f1ae99157736p+0",
    hexf!"0x1.93737b0cdc5e5p+0", hexf!"0x1.97d829fde4e50p+0", hexf!"0x1.9c49182a3f090p+0",
    hexf!"0x1.a0c667b5de565p+0", hexf!"0x1.a5503b23e255dp+0", hexf!"0x1.a9e6b5579fdbfp+0",
    hexf!"0x1.ae89f995ad3adp+0", hexf!"0x1.b33a2b84f15fbp+0", hexf!"0x1.b7f76f2fb5e47p+0",
    hexf!"0x1.bcc1e904bc1d2p+0", hexf!"0x1.c199bdd85529cp+0", hexf!"0x1.c67f12e57d14bp+0",
    hexf!"0x1.cb720dcef9069p+0", hexf!"0x1.d072d4a07897cp+0", hexf!"0x1.d5818dcfba487p+0",
    hexf!"0x1.da9e603db3285p+0", hexf!"0x1.dfc97337b9b5fp+0", hexf!"0x1.e502ee78b3ff6p+0",
    hexf!"0x1.ea4afa2a490dap+0", hexf!"0x1.efa1bee615a27p+0", hexf!"0x1.f50765b6e4540p+0",
    hexf!"0x1.fa7c1819e90d8p+0"]⟩

/-- Coefficients of the fast path. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"0x1.62e42fef4c4e7p-1", hexf!"0x1.ebfd1b232f475p-3",
    hexf!"0x1.c6b19384ecd93p-5"]⟩

/-- Coefficients of the accurate path. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.62e42fefa39efp-1", hexf!"0x1.ebfbdff82c58fp-3", hexf!"0x1.c6b08d702e0edp-5",
    hexf!"0x1.3b2ab6fb92e5ep-7", hexf!"0x1.5d886e6d54203p-10", hexf!"0x1.430976b8ce6efp-13"]⟩

/-- Exact results for integer `x` (`none` if `x` is not such an integer). -/
@[expose] public def exact (tu : UInt32) : Option Float32 :=
  let k : Int := ((tu >>> 23) &&& 0xff).toNat - 127
  if 0 ≤ k && k < 9 && tu <<< (9 + k.toNat.toUInt32) == 0 then
    let m : Int := (((tu &&& 0x7fffff) ||| 0x800000) >>> (23 - k.toNat.toUInt32)).toNat
    let m := (if tu >>> 31 != 0 then -m else m) + 127
    if 0 < m && m < 255 then some (Float32.ofBits (m.toNat.toUInt32 <<< 23))
    else if m ≤ 0 && m > -23 then some (Float32.ofBits ((1 : UInt32) <<< (22 + m).toNat.toUInt32))
    else none
  else none

end CRMath.Exp2f

open CRMath CRMath.Exp2f in
/-- `2 ^ x`, correctly rounded to nearest even. Port of CORE-MATH's `cr_exp2f`. -/
@[expose] public def Float32.crExp2 (x : Float32) : Float32 :=
  let tu := x.toBits
  match (if tu &&& 0xffff == 0 then exact tu else none) with
  | some r => r
  | none =>
  let ux := tu <<< 1
  if ux < 0x65000000 then 1.0 + x -- |x| < 0x1p-26
  else if ux ≥ 0x86000000 && !(tu ≥ 0xc3000000 && tu < 0xc3150000) then -- `as_special`
    if ux ≥ 0xff000000 then
      if ux > 0xff000000 then x + x
      else if tu >>> 31 == 0 then x else 0.0
    else if tu ≥ 0xc3150000 then -- x < -149
      let y := hexf!"0x1p-149" + (Float32.toFloatExact x + 149) * hexf!"0x1p-150"
      Float.toFloat32RN (if y < hexf!"0x1p-151" then hexf!"0x1p-151" else y)
    else hexf32!"0x1p127" * hexf32!"0x1p127" -- x ≥ 128
  else
    let offd := hexf!"0x1.8p46"
    let xd := Float32.toFloatExact x
    let h := xd - ((xd + offd) - offd)
    let h2 := h * h
    let u := (x + hexf32!"0x1.8p17").toBits
    let sv := Float.ofBits (tb[(u &&& 0x3f).toNat]!.toBits + ((u >>> 6).toUInt64 <<< 52))
    let r := sv * ((b[0]! + h * b[1]!) + h2 * (b[2]! + h * b[3]!))
    let ub := Float.toFloat32RN r
    let lb := Float.toFloat32RN (r - r * hexf!"0x1.3d8p-33")
    if ub != lb then
      if ux ≤ 0x79e7526e && tu == 0x3b429d37 then hexf32!"0x1.00870ap+0" - hexf32!"0x1p-25"
      else if ux ≤ 0x79e7526e && tu == 0xbcf3a937 then hexf32!"0x1.f58d62p-1" - hexf32!"0x1p-26"
      else if ux ≤ 0x79e7526e && tu == 0xb8d3d026 then hexf32!"0x1.fff6d2p-1" + hexf32!"0x1p-26"
      else
        Float.toFloat32RN (sv + (sv * h) * ((c[0]! + h * c[1]!) +
          h2 * ((c[2]! + h * c[3]!) + h2 * (c[4]! + h * c[5]!))))
    else ub
