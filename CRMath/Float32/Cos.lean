/-
Copyright (c) 2022-2023 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Float32.Sin

/-!
# Correctly rounded `cos` for `Float32`

Port of CORE-MATH's `cr_cosf` (`src/binary32/cos/cosf.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The argument reductions and the polynomials `a` and `b` are those of `Float32.crSin`.
-/

namespace CRMath.Cosf

/-- `cos (π i / 16)` for `0 ≤ i < 32` (`tb`). -/
@[expose] public def tb : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.f6297cff75cbp-1", hexf!"0x1.d906bcf328d46p-1",
    hexf!"0x1.a9b66290ea1a3p-1", hexf!"0x1.6a09e667f3bcdp-1", hexf!"0x1.1c73b39ae68c8p-1",
    hexf!"0x1.87de2a6aea963p-2", hexf!"0x1.8f8b83c69a60bp-3", hexf!"0x0p+0",
    hexf!"-0x1.8f8b83c69a60bp-3", hexf!"-0x1.87de2a6aea963p-2", hexf!"-0x1.1c73b39ae68c8p-1",
    hexf!"-0x1.6a09e667f3bcdp-1", hexf!"-0x1.a9b66290ea1a3p-1", hexf!"-0x1.d906bcf328d46p-1",
    hexf!"-0x1.f6297cff75cbp-1", hexf!"-0x1p+0", hexf!"-0x1.f6297cff75cbp-1",
    hexf!"-0x1.d906bcf328d46p-1", hexf!"-0x1.a9b66290ea1a3p-1", hexf!"-0x1.6a09e667f3bcdp-1",
    hexf!"-0x1.1c73b39ae68c8p-1", hexf!"-0x1.87de2a6aea963p-2", hexf!"-0x1.8f8b83c69a60bp-3",
    hexf!"0x0p+0", hexf!"0x1.8f8b83c69a60bp-3", hexf!"0x1.87de2a6aea963p-2",
    hexf!"0x1.1c73b39ae68c8p-1", hexf!"0x1.6a09e667f3bcdp-1", hexf!"0x1.a9b66290ea1a3p-1",
    hexf!"0x1.d906bcf328d46p-1", hexf!"0x1.f6297cff75cbp-1"]⟩

/-- Exceptional cases `{|x|, rh, rl}` of `cr_cosf` (`st` of `as_cosf_database`). -/
@[expose] public def st : Array (UInt32 × Float32 × Float32) := #[
    (0x4096cbe4, hexf32!"0x1.99bc5cp-27", hexf32!"-0x1p-52"),
    (0x5922aa80, hexf32!"0x1.115d7ep-1", hexf32!"-0x1p-26"),
    (0x5aa4542c, hexf32!"0x1.f48148p-2", hexf32!"0x1p-27"),
    (0x5f18b878, hexf32!"0x1.fe2976p-1", hexf32!"0x1p-26"),
    (0x6115cb11, hexf32!"0x1.f0285ep-1", hexf32!"-0x1p-26")]

/-- Correctly rounded results for the exceptional cases, else `r` rounded to binary32
(`as_cosf_database`). -/
@[expose] public def database (x : Float32) (r : Float) : Float32 :=
  let ax := x.toBits &&& 0x7fffffff
  match st.find? (·.1 == ax) with
  | some (_, rh, rl) => rh + rl
  | none => Float.toFloat32RN r

/-- `cr_cosf` for `|x| > 2 ^ 26`, NaN and infinities (`as_cosf_big`). -/
@[expose] public def big (x : Float32) : Float32 :=
  let u := x.toBits
  let ax := u <<< 1
  if ax ≥ 0xff000000 then -- NaN or ±∞
    if ax <<< 8 != 0 then x + x else 0.0 / 0.0
  else
    let (z, ia) := Sinf.rbig u 124
    let z2 := z * z
    let (aa, bb) := Sinf.ab z2
    let s0 := tb[((ia + 8) &&& 31).toNat]!
    let c0 := tb[(ia &&& 31).toNat]!
    let r := c0 + z * (aa * s0 - bb * (z * c0))
    let tail := (r.toBits + 6) &&& 0xfffffff
    if tail ≤ 12 then database x r else Float.toFloat32RN r

end CRMath.Cosf

open CRMath CRMath.Cosf in
/-- `cos x` (`x` in radians), correctly rounded to nearest even. Port of CORE-MATH's `cr_cosf`. -/
@[expose] public def Float32.crCos (x : Float32) : Float32 :=
  let ax := x.toBits <<< 1
  if ax > 0x99000000 || ax < 0x74000000 then -- |x| > 0x1p+26 or |x| < 0x1p-11
    if ax < 0x74000000 then 0.5 * Float32.fma x (-x) 2.0
    else big x
  else
    let z0 := Float32.toFloatExact x
    let r : Option (Float × UInt32) :=
      if ax < 0x82a41896 then
        if ax == 0x812d97c8 then none else some (Sinf.rltl0 z0)
      else some (Sinf.rltl z0)
    match r with
    | none => database x 0.0
    | some (z, ia) =>
      let z2 := z * z
      let (aa, bb) := Sinf.ab z2
      let c0 := tb[(ia &&& 31).toNat]!
      let s0 := tb[((ia + 8) &&& 31).toNat]!
      Float.toFloat32RN ((c0 + aa * (z * s0)) - bb * (z2 * c0))
