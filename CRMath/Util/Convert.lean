/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Conversion helpers

The `Float32` ↔ `Float` conversions are `widen` and `narrow`. Their logical models are `widenModel`
and `narrowModel`, which use only `toBits`, `ofBits` and unsigned integer arithmetic. They unfold in
the kernel, unlike core's casts up to Lean v4.38. They work bit by bit, which makes them several
times slower than a C cast, so the compiled code uses core's `Float32.toFloat` and `Float.toFloat32`
(the C casts) instead.

The two agree on every input: both are the IEEE 754 `convertFormat` operations with rounding to
nearest, ties to even, and they differ only in the payload of a NaN result, which `toBits` does not
expose because it maps every NaN to the canonical one.

This module is internal to CRMath and not part of its API. Its declarations are public only so that
the kernel can unfold the `cr*` functions, and they may change in any release.
-/

namespace CRMath

/-- The logical model of `widen`: the exact conversion from `Float32` to `Float`. NaN is mapped to
the canonical NaN. -/
@[expose] public def widenModel (x : Float32) : Float :=
  let b := x.toBits.toUInt64
  let s := (b >>> 31) <<< 63
  let e := (b >>> 23) &&& 0xff
  let m := b &&& 0x7fffff
  if e == 0xff then
    Float.ofBits (if m == 0 then s ||| 0x7ff0000000000000 else 0x7ff8000000000000)
  else if e == 0 then
    -- zero or subnormal: `m * 2 ^ -149` is exact in binary64, and so is the product
    let r := m.toFloat * Float.ofBits 0x36a0000000000000 -- 2 ^ -149
    Float.ofBits (s ||| r.toBits)
  else
    Float.ofBits (s ||| ((e + 896) <<< 52) ||| (m <<< 29))

/-- The logical model of `narrow`: the conversion from `Float` to `Float32`, rounding to nearest
with ties to even. Values of magnitude at least `2 ^ 128 - 2 ^ 103` overflow to infinity, and results
below the normal range are rounded once to a subnormal or zero. NaN is mapped to the canonical
NaN. -/
@[expose] public def narrowModel (x : Float) : Float32 :=
  let b := x.toBits
  let s := ((b >>> 63) <<< 31).toUInt32
  let e := (b >>> 52) &&& 0x7ff
  let m := b &&& 0xfffffffffffff
  if e == 0x7ff then
    Float32.ofBits (if m == 0 then s ||| 0x7f800000 else 0x7fc00000)
  else if e < 873 then -- `|x| < 2 ^ -150`: rounds to zero
    Float32.ofBits s
  else if e > 1150 then -- `|x| ≥ 2 ^ 128`: overflows
    Float32.ofBits (s ||| 0x7f800000)
  else
    let M := m ||| 0x10000000000000 -- 53-bit significand
    -- `shift` bits are dropped: 29 for normal results, more for subnormal ones
    let (shift, base) : UInt64 × UInt64 :=
      if e ≥ 897 then (29, (e - 897) <<< 23) else (29 + (897 - e), 0)
    let q := M >>> shift
    let r := M &&& ((1 <<< shift) - 1)
    let half := 1 <<< (shift - 1)
    let q := if r > half || (r == half && q &&& 1 == 1) then q + 1 else q
    -- a carry out of the significand correctly bumps the exponent, possibly to infinity
    Float32.ofBits (s ||| (base + q).toUInt32)

/-- Exact conversion from `Float32` to `Float`. Its logical model is `widenModel`, and it compiles to
the C cast `(double)x`. -/
@[expose, implemented_by Float32.toFloat]
public def widen (x : Float32) : Float := widenModel x

/-- Conversion from `Float` to `Float32`, rounding to nearest with ties to even. Its logical model
is `narrowModel`, and it compiles to the C cast `(float)x`. -/
@[expose, implemented_by Float.toFloat32]
public def narrow (x : Float) : Float32 := narrowModel x

/-- The magnitude of `x` with the sign of `y`. A NaN `y` counts as positive, since Lean has a single
NaN value. The same as `Float.copySign` of Lean v4.39. -/
@[expose, inline] public def copySign (x y : Float) : Float :=
  if y.toBits ≥ 0x8000000000000000 then -x.abs else x.abs

/-- The magnitude of `x` with the sign of `y`. A NaN `y` counts as positive, since Lean has a single
NaN value. The same as `Float32.copySign` of Lean v4.39. -/
@[expose, inline] public def copySign32 (x y : Float32) : Float32 :=
  if y.toBits ≥ 0x80000000 then -x.abs else x.abs

/-- Special values of the logarithms on `Float32`: `±0 ↦ -∞`, `+∞ ↦ +∞`, NaN ↦ NaN, and
negative ↦ NaN (`as_special` in CORE-MATH's `logf`, `log2f` and `log10f`). -/
@[expose] public def logSpecial32 (x : Float32) : Float32 :=
  let ux := x.toBits
  let ax := ux <<< 1
  if ax == 0 then -1.0 / 0.0
  else if ux == 0x7f800000 then x
  else if ax > 0xff000000 then x + x
  else 0.0 / 0.0

end CRMath
