/-
Copyright (c) 2022-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Float32.Sin

/-!
# Correctly rounded `tan` for `Float32`

Port of CORE-MATH's `cr_tanf` (`src/binary32/tan/tanf.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The Payne–Hanek reduction `rbig` is that of `Float32.crSin`.
-/

namespace CRMath.Tanf

/-- Reduction modulo `π / 2` for `|x| < 2 ^ 28` (`rltl`). -/
@[expose, inline] public def rltl (x : Float) : Float × UInt32 :=
  let idl := hexf!"-0x1.b1bbead603d8bp-32" * x
  let idh := hexf!"0x1.45f306ep-1" * x
  let (id, q) := DoubleDouble.roundEvenInt idh
  ((idh - id) + idl, q.toUInt64.toUInt32)

/-- Numerator of the rational approximation of `tan (π z / 2)` (`cn`). -/
@[expose] public def cn : FloatArray := ⟨#[
    hexf!"0x1.921fb54442d18p+0", hexf!"-0x1.fd226e573289fp-2", hexf!"0x1.b7a60c8dac9f6p-6",
    hexf!"-0x1.725beb40f33e5p-13"]⟩

/-- Denominator of the rational approximation (`cd`). -/
@[expose] public def cd : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"-0x1.2395347fb829dp+0", hexf!"0x1.2313660f29c36p-3",
    hexf!"-0x1.9a707ab98d1c1p-9"]⟩

/-- Exceptional cases `{|x|, rh, rl}` (`st`). -/
@[expose] public def st : Array (UInt32 × Float32 × Float32) := #[
    (0x3f8a1f62, hexf32!"0x1.ddf9f6p+0", hexf32!"-0x1.891d24p-52"),
    (0x4d56d355, hexf32!"0x1.e80304p-3", hexf32!"0x1.419f46p-58"),
    (0x57d7b0ed, hexf32!"0x1.60d1c8p-2", hexf32!"-0x1.2d6c3ap-55"),
    (0x5980445e, hexf32!"0x1.ca1edp+0", hexf32!"0x1.f6053p-53"),
    (0x63fc86fe, hexf32!"0x1.597f9cp-1", hexf32!"0x1.925978p-53"),
    (0x6a662711, hexf32!"-0x1.f33584p+1", hexf32!"0x1.d7254ap-51"),
    (0x6ad36709, hexf32!"-0x1.c5612ep-1", hexf32!"-0x1.26c33ep-53"),
    (0x72b505bb, hexf32!"-0x1.e42a1ep+0", hexf32!"-0x1.1dc906p-52")]

/-- The rational approximation after reduction: `z` is the reduced argument and `i` the quadrant
(the tail of `cr_tanf` after `rltl` or `rbig`). -/
@[expose, inline] public def finish (u : UInt32) (z : Float) (i : UInt32) : Float32 :=
  let z2 := z * z
  let z4 := z2 * z2
  let n := (cn[0]! + z2 * cn[1]!) + z4 * (cn[2]! + z2 * cn[3]!)
  let d := (cd[0]! + z2 * cd[1]!) + z4 * (cd[2]! + z2 * cd[3]!)
  let n := n * z
  -- `(s0, s1)` is `(0, 1)` for even `i` and `(1, 0)` for odd `i`
  let s0 := (i &&& 1).toFloat
  let s1 := hexf!"0x1p0" - s0
  let r1 := (n * s1 - d * s0) / (n * s0 + d * s1)
  let tail := (r1.toBits + 7) &&& 0x1fffffff
  let ax := u &&& 0x7fffffff
  match if tail ≤ 14 then st.find? (·.1 == ax) else none with
  | some (_, rh, rl) => if u >>> 31 != 0 then -rh - rl else rh + rl
  | none => narrow r1

end CRMath.Tanf

open CRMath CRMath.Tanf in
/-- `tan x` (`x` in radians), correctly rounded to nearest even. Odd; `tan (±∞)` is NaN. Port of
CORE-MATH's `cr_tanf`. -/
@[expose] public def Float32.crTan (x : Float32) : Float32 :=
  let u := x.toBits
  let e := (u >>> 23) &&& 0xff
  if e < 127 + 28 then -- |x| < 2^28
    if e < 115 then -- |x| < 2^-13
      if e < 102 then Float32.fma x x.abs x -- |x| < 2^-26
      else Float32.fma x (hexf32!"0x1.555556p-2" * (x * x)) x
    else
      let (z, i) := rltl (widen x)
      finish u z i
  else if e < 0xff then
    let (z, i) := Sinf.rbig u 127
    finish u z i
  else if u <<< 9 != 0 then x + x else 0.0 / 0.0
