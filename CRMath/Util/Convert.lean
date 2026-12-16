/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `Float32` ↔ `Float` conversions

Core's `Float32.toFloat` and `Float.toFloat32` are opaque, so they don't reduce in the kernel.
These versions work on the bits, using only modeled operations. `Float32.toFloatExact` is exact,
and `Float.toFloat32RN` rounds to nearest even. Both agree with IEEE 754 conversions, except
that NaN payloads are not preserved.
-/

namespace CRMath

/-- Exact conversion from `Float32` to `Float`. -/
@[expose, inline] public def Float32.toFloatExact (x : Float32) : Float :=
  let b := x.toBits.toUInt64
  let s := (b >>> 31) <<< 63
  let e := (b >>> 23) &&& 0xff
  let m := b &&& 0x7fffff
  if e == 0xff then
    Float.ofBits (if m == 0 then s ||| 0x7ff0000000000000 else 0x7ff8000000000000)
  else if e == 0 then
    -- zero or subnormal: `m * 2 ^ -149` is exact in binary64, as is the product
    let r := m.toFloat * Float.ofBits 0x36a0000000000000 -- 2 ^ -149
    Float.ofBits (s ||| r.toBits)
  else
    Float.ofBits (s ||| ((e + 896) <<< 52) ||| (m <<< 29))

/-- Conversion from `Float` to `Float32`, rounding to nearest even. -/
@[expose, inline] public def Float.toFloat32RN (x : Float) : Float32 :=
  let b := x.toBits
  let s := ((b >>> 63) <<< 31).toUInt32
  let e := (b >>> 52) &&& 0x7ff
  let m := b &&& 0xfffffffffffff
  if e == 0x7ff then
    Float32.ofBits (if m == 0 then s ||| 0x7f800000 else 0x7fc00000)
  else if e < 873 then -- |x| < 2 ^ -150: rounds to zero
    Float32.ofBits s
  else if e > 1150 then -- |x| ≥ 2 ^ 128: overflows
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
    -- a carry out of the significand correctly bumps the exponent (possibly to infinity)
    Float32.ofBits (s ||| (base + q).toUInt32)

/-- `copysignf`: the magnitude of `x` with the sign of `y`. -/
@[expose, inline] public def copySign32 (x y : Float32) : Float32 :=
  Float32.ofBits ((x.toBits &&& 0x7fffffff) ||| (y.toBits &&& 0x80000000))

/-- `copysign`: the magnitude of `x` with the sign of `y`. -/
@[expose, inline] public def copySign (x y : Float) : Float :=
  Float.ofBits ((x.toBits &&& 0x7fffffffffffffff) ||| (y.toBits &&& 0x8000000000000000))

/-- Number of leading zero bits of a nonzero `UInt32`. -/
@[expose, inline] public def clz32 (x : UInt32) : UInt32 := 31 - x.toNat.log2.toUInt32

/-- Exact conversion of an `Int32` to `Float`. -/
@[expose, inline] public def ofInt32 (i : Int32) : Float :=
  if i < 0 then -(0 - i.toInt64).toUInt64.toFloat else i.toUInt32.toFloat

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
