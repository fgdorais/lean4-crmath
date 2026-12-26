/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# 128-bit unsigned integers

`U128` is C's `u128`, as a pair of `UInt64`s. All operations wrap around modulo `2 ^ 128`. They are
`@[inline]` and compile to a few machine instructions each, while the same computations on `Nat`
allocate every intermediate result and reduce modulo `2 ^ 128` with a division.
`CRMathTest/U128.lean` compares each operation with `Nat`.

A `U128` that is built and used within one compiled function is just two `UInt64` variables. It is
allocated when it is returned from (or passed to) a function that isn't inlined, stored in a data
structure, or, in some cases, produced by the branches of an `if`. So helpers that take or return a
`U128` should be `@[inline]`, and fast paths should be checked for `lean_alloc_ctor` in the
generated C.

This module is internal to CRMath and not part of its API. Its declarations are public only so that
the kernel can unfold the `cr*` functions, and they may change in any release.
-/

namespace CRMath

/-- The 128-bit unsigned integer `hi * 2 ^ 64 + lo` (`u128`). -/
public structure U128 where
  /-- High 64 bits. -/
  hi : UInt64
  /-- Low 64 bits. -/
  lo : UInt64
deriving Inhabited

namespace U128

/-- The value as a natural number. -/
@[expose] public def toNat (a : U128) : Nat := a.hi.toNat <<< 64 ||| a.lo.toNat

/-- `n` modulo `2 ^ 128`. -/
@[expose] public def ofNat (n : Nat) : U128 := ⟨(n >>> 64).toUInt64, n.toUInt64⟩

/-- `a < b`. -/
@[expose, inline] public def lt (a b : U128) : Bool :=
  a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)

/-- `a + b`. -/
@[expose, inline] public def add (a b : U128) : U128 :=
  let lo := a.lo + b.lo
  ⟨a.hi + b.hi + (lo < a.lo : Bool).toUInt64, lo⟩

/-- `a + b` for a 64-bit `b`. -/
@[expose, inline] public def add64 (a : U128) (b : UInt64) : U128 :=
  let lo := a.lo + b
  ⟨a.hi + (lo < b : Bool).toUInt64, lo⟩

/-- `a - b`. -/
@[expose, inline] public def sub (a b : U128) : U128 :=
  ⟨a.hi - b.hi - (a.lo < b.lo : Bool).toUInt64, a.lo - b.lo⟩

/-- `a <<< n`, for `n < 128`. -/
@[expose, inline] public def shiftLeft (a : U128) (n : UInt64) : U128 :=
  if n < 64 then ⟨(a.hi <<< n) ||| ((a.lo >>> 1) >>> (63 - n)), a.lo <<< n⟩
  else ⟨a.lo <<< (n - 64), 0⟩

/-- `a >>> n`, for `n < 128`. -/
@[expose, inline] public def shiftRight (a : U128) (n : UInt64) : U128 :=
  if n < 64 then ⟨a.hi >>> n, (a.lo >>> n) ||| ((a.hi <<< 1) <<< (63 - n))⟩
  else ⟨0, a.hi >>> (n - 64)⟩

public instance : Add U128 := ⟨add⟩
public instance : Sub U128 := ⟨sub⟩
public instance : HShiftLeft U128 UInt64 U128 := ⟨shiftLeft⟩
public instance : HShiftRight U128 UInt64 U128 := ⟨shiftRight⟩

/-- The product of two `UInt64`s, which is exact. -/
@[expose, inline] public def mul64 (a b : UInt64) : U128 := ⟨UInt64.mulHi a b, a * b⟩

/-- `a * b + c`, which doesn't overflow. -/
@[expose, inline] public def mulAdd64 (a b c : UInt64) : U128 := add64 (mul64 a b) c

/-- `a * b` for a 64-bit `b`. -/
@[expose, inline] public def mulLow (a : U128) (b : UInt64) : U128 :=
  ⟨UInt64.mulHi a.lo b + a.hi * b, a.lo * b⟩

/-- `⌊a * b / 2 ^ 128⌋`, up to the dropped `a.lo * b.lo` (`mhUU`): `a.hi * b.hi` plus the high
halves of the products `a.hi * b.lo` and `a.lo * b.hi`. -/
@[expose, inline] public def mulHigh (a b : U128) : U128 :=
  add64 (add64 (mul64 a.hi b.hi) (UInt64.mulHi a.hi b.lo)) (UInt64.mulHi a.lo b.hi)

end U128

end CRMath
