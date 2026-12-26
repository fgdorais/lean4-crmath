/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Double-double helpers

Error-free transformations and double-double arithmetic used by the CORE-MATH ports, written with
modeled `Float` operations only. Names follow the C helpers they replace (`fasttwosum`,
`fastsum`, `muldd`, `mulddd`, `opolydd`, `opolyddd`, `roundeven_finite`, `as_ldexp`). Results are
returned as `(high, low)` pairs; the helpers are `@[inline]` so that compiled code doesn't
allocate the pairs.

This module is internal to CRMath and not part of its API. Its declarations are public only so that
the kernel can unfold the `cr*` functions, and they may change in any release.
-/

namespace CRMath.DoubleDouble

/-- Fast two-sum: `s + e = x + y` exactly when `|x| ≥ |y|` (or `x = 0`). -/
@[expose, inline] public def fastTwoSum (x y : Float) : Float × Float :=
  let s := x + y
  let z := s - x
  (s, y - z)

/-- Two-sum: `s + e = x + y` exactly, with no condition on `x` and `y` (Knuth). -/
@[expose, inline] public def twoSum (x y : Float) : Float × Float :=
  let s := x + y
  let y' := s - x
  let x' := s - y'
  (s, (x - x') + (y - y'))

/-- Sum of two double-doubles using `twoSum` on the high parts (`sum`). -/
@[expose, inline] public def sumDD (xh xl yh yl : Float) : Float × Float :=
  let (sh, sl) := DoubleDouble.twoSum xh yh
  (sh, (xl + yl) + sl)

/-- Sum of two double-doubles. -/
@[expose, inline] public def fastSum (xh xl yh yl : Float) : Float × Float :=
  let (sh, sl) := fastTwoSum xh yh
  (sh, (xl + yl) + sl)

/-- Product of two double-doubles (`muldd`). -/
@[expose, inline] public def mulDD (xh xl ch cl : Float) : Float × Float :=
  let h := ch * xh
  (h, (ch * xl + cl * xh) + Float.fma ch xh (-h))

/-- Product of a double-double and a double (`mulddd`). -/
@[expose, inline] public def mulDDD (xh xl c : Float) : Float × Float :=
  let h := c * xh
  (h, c * xl + Float.fma c xh (-h))

/-- Horner evaluation of a polynomial with `n ≥ 1` double-double coefficients `(c[2i], c[2i+1])`
at a double-double point (`opolydd`). -/
@[expose, inline] public def polyDD (xh xl : Float) (c : FloatArray) (n : Nat) : Float × Float :=
  loop (n - 1) c[2 * (n - 1)]! c[2 * (n - 1) + 1]!
where
  /-- Horner loop over coefficients `i - 1, …, 0`. -/
  loop : Nat → Float → Float → Float × Float
  | 0, ch, cl => (ch, cl)
  | i + 1, ch, cl =>
    let (ch, cl) := mulDD xh xl ch cl
    let (ch, cl) := fastSum c[2 * i]! c[2 * i + 1]! ch cl
    loop i ch cl

/-- Horner evaluation as in `polyDD` at a double point, with an extra low part `l` added to the
leading coefficient (`opolyddd`). -/
@[expose, inline] public def polyDDD (x : Float) (c : FloatArray) (n : Nat) (l : Float) :
    Float × Float :=
  let (ch, l) := fastTwoSum c[2 * (n - 1)]! l
  loop (n - 1) ch (c[2 * (n - 1) + 1]! + l)
where
  /-- Horner loop over coefficients `i - 1, …, 0`. -/
  loop : Nat → Float → Float → Float × Float
  | 0, ch, cl => (ch, cl)
  | i + 1, ch, cl =>
    let (ch, cl) := mulDDD ch cl x
    let (ch, cl) := fastSum c[2 * i]! c[2 * i + 1]! ch cl
    loop i ch cl

/-- Horner evaluation as in `polyDD`, with an extra low part `l` added to the leading coefficient
(`polydd` in some CORE-MATH files). -/
@[expose, inline] public def polyDDL (xh xl : Float) (c : FloatArray) (n : Nat) (l : Float) :
    Float × Float :=
  let (ch, l) := fastTwoSum c[2 * (n - 1)]! l
  polyDD.loop xh xl c (n - 1) ch (c[2 * (n - 1) + 1]! + l)

/-- `0x1.8p52`, used to round to an integer with an addition. -/
@[expose, inline] public def roundMagic : Float := Float.ofBits 0x4338000000000000

/-- Rounds `y` to the nearest integer, ties to even, returning it as a `Float` and as an
`Int64`. Requires `|y| < 2 ^ 51`. -/
@[expose, inline] public def roundEvenInt (y : Float) : Float × Int64 :=
  let s := y + roundMagic
  (s - roundMagic, (s.toBits - 0x4338000000000000).toInt64)

/-- `x * 2 ^ i` by adding `i` to the exponent field; requires the result to be normal
(`as_ldexp`). -/
@[expose, inline] public def ldexp (x : Float) (i : Int64) : Float :=
  Float.ofBits (x.toBits + (i.toUInt64 <<< 52))

end CRMath.DoubleDouble
