/-
Copyright (c) 2026 Paul Zimmermann. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Float.Sin

/-!
# Correctly rounded `cos` for `Float`

Port of CORE-MATH's `cr_cos` (`src/binary64/cos/cos.c`, commit 97a2730) by Paul Zimmermann.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled. The tables
and the argument reductions are those of `Float.crSin` (`cos.c` takes them from `sin.c`).
-/

namespace CRMath.Cos

open Sin

/-- Exceptional cases of the accurate path (`exceptions`). -/
@[expose] public def exceptions (x ret : Float) : Float :=
  let ax := x.abs
  if ax == hexf!"0x1.8000000000009p-23" then
    hexf!"0x1.fffffffffff7p-1" + hexf!"0x1.b56666666666cp-143"
  else if ax == hexf!"0x1.8000000000024p-22" then
    hexf!"0x1.ffffffffffdcp-1" + hexf!"0x1.b56666666667ep-137"
  else if ax == hexf!"0x1.800000000009p-21" then
    hexf!"0x1.ffffffffff7p-1" + hexf!"0x1.b5666666666c4p-131"
  else if ax == hexf!"0x1.20000000000f3p-20" then
    hexf!"0x1.fffffffffebcp-1" + hexf!"0x1.37642666666fdp-127"
  else ret

/-- Accurate path for `2 ^ -27 ≤ x` (`cos_large_accurate`). -/
@[expose] public def largeAccurate (x : Float) : Float :=
  let (k, r, neg) := reduceLargeAcc x
  let r := (r <<< 3) % M
  let u2 := mhUU r r
  let u4 := mhUU u2 u2
  let u2h := u2 >>> 64
  let sbit := (k >>> 12) &&& 1 != 0
  let i1 := ((k >>> 6) &&& 0x3f).toNat
  let i2 := (k &&& 0x3f).toNat
  let (s1u, c1u) := sinCosK i1 i2
  let Sr := evalPS r u2 u2h u4
  let Cr := evalPC u2 u2h u4
  let c1u := mhUU c1u Cr
  let s1u := mhUU s1u Sr
  let (c1u, sbit) :=
    if (i1 ≥ 32) != neg then ((c1u + s1u) % M, sbit)
    else if c1u ≤ s1u then (s1u - c1u, !sbit)
    else (c1u - s1u, sbit)
  let ret := u128ToFloat c1u (sbit != (i1 ≥ 32))
  let d : UInt64 := (c1u % 2 ^ 64).toUInt64 + 5
  if d ≤ 3 then exceptions x ret else ret

/-- `cos (π j / 2 ^ 14)` as a double-double and `sin (π j / 2 ^ 14)` as a double, for
`j = 2 ^ 7 i1 + i2` (`Ch + Cl` and `Sh` of the fast paths). -/
@[expose] public def cosSinJ (i1 i2 : Nat) : Float × Float × Float :=
  let (c1h, c1l) :=
    DoubleDouble.mulDD U1[4 * i1 + 2]! U1[4 * i1 + 3]! U2[4 * i2 + 2]! U2[4 * i2 + 3]!
  let (c2h, c2l) := DoubleDouble.mulDD U2[4 * i2]! U2[4 * i2 + 1]! U1[4 * i1]! U1[4 * i1 + 1]!
  let (Ch, Cl) := DoubleDouble.fastSum c1h c1l (-c2h) (-c2l)
  let Sh := U1[4 * i1]! * U2[4 * i2 + 2]! + U1[4 * i1 + 2]! * U2[4 * i2]!
  (Ch, Cl, Sh)

/-- Fast path for `2 ^ -27 ≤ x < 2 ^ 31` (`cr_cos_moderate`). -/
@[expose] public def moderate (x : Float) : Float :=
  let (k, j) := DoubleDouble.roundEvenInt (hexf!"0x1.45f306dc9c883p+12" * x)
  let rh := Float.fma k pih x
  let rl := k * pil
  let r := rh + rl
  let r2 := r * r
  let j := j.toUInt64
  let sbit := (j >>> 14) &&& 1 != 0
  let i1 := ((j >>> 7) &&& 0x7f).toNat
  let i2 := (j &&& 0x7f).toNat
  let (Ch, Cl, Sh) := cosSinJ i1 i2
  let sh := r * (1.0 - hexf!"0x1.55555553068fp-3" * r2)
  let ch := r2 * (-0.5 + hexf!"0x1.55555553bfd3p-5" * r2)
  let s := if sbit then -1.0 else 1.0
  let fh := s * Ch
  let fl := s * ((Cl + Ch * ch) - Sh * sh)
  let eps := hexf!"0x1.dep-64"
  let lb := fh + (fl - eps)
  let ub := fh + (fl + eps)
  if ub == lb then lb else largeAccurate x

/-- Fast path for `2 ^ 31 ≤ x` (`cr_cos_large`). -/
@[expose] public def large (x : Float) : Float :=
  let (r, j) := reduceLarge x
  let r2 := r * r
  let sbit := j >>> 14 != 0
  let i1 := ((j >>> 7) &&& 0x7f).toNat
  let i2 := (j &&& 0x7f).toNat
  let (Ch, Cl, Sh) := cosSinJ i1 i2
  let sh := r * (hexf!"0x1.921fb54442d18p2" - hexf!"0x1.4abbcdb6b26d1p5" * r2)
  let ch := r2 * (hexf!"-0x1.3bd3cc9be45dep4" + hexf!"0x1.03c1eee483083p6" * r2)
  let s := if sbit then -1.0 else 1.0
  let fh := s * Ch
  let fl := s * ((Cl + Ch * ch) - Sh * sh)
  let eps := hexf!"0x1.01p-63"
  let lb := fh + (fl - eps)
  let ub := fh + (fl + eps)
  if lb == ub then lb else largeAccurate x

end CRMath.Cos

open CRMath CRMath.Cos in
/-- `cos x` (`x` in radians), correctly rounded to nearest even. Even; `cos (±∞)` is NaN. Port of
CORE-MATH's `cr_cos`. -/
@[expose] public def Float.crCos (x : Float) : Float :=
  let z := x.abs
  let e := z.toBits >>> 52
  if e < 0x3ff - 27 then Float.fma x (-x) 1.0 -- |x| < 2^-27
  else if e < 0x3ff + 31 then moderate z -- |x| < 2^31
  else if e == 0x7ff then 0.0 / 0.0 -- NaN or ±∞
  else large z
