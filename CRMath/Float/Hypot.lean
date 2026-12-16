/-
Copyright (c) 2022-2026 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Util.DoubleDouble

/-!
# Correctly rounded `hypot` for `Float`

Port of CORE-MATH's `cr_hypot` (`src/binary64/hypot/hypot.c`, commit 97a2730) by Alexei Sibidanov
and Paul Zimmermann. Only round-to-nearest-even is supported, and errno/exception flags are not
modeled. Lean has no signaling NaNs, so `hypot ±∞ sNaN` is `+∞` here (C returns NaN).
-/

namespace CRMath.Hypot
open DoubleDouble

/-- Number of leading zero bits of a nonzero `UInt64`. -/
@[expose, inline] public def clz (x : UInt64) : UInt64 := 63 - x.toNat.log2.toUInt64

/-- Both inputs subnormal (`as_hypot_denorm`): `a ≥ b > 0` are the encodings of `x ≥ y`. -/
@[expose] public def denorm (a b : UInt64) : Float :=
  let af := a.toFloat
  let bf := b.toFloat
  let a := a <<< 1
  let b := b <<< 1
  let rm := (af * af + bf * bf).sqrt.toUInt64
  let tm := (rm <<< 1).toInt64
  let d := (a * a + b * b - tm.toUInt64 * tm.toUInt64).toInt64
  -- adjust `tm` to the integer square root of `a ^ 2 + b ^ 2` (a few steps at most)
  let (tm, d) := up 64 tm d
  let (tm, d) := down 64 tm d
  let rm := tm.toUInt64 >>> 1
  Float.ofBits (if d != 0 then rm + (tm.toUInt64 &&& 1) else rm)
where
  /-- While `tm` is too small. -/
  up : Nat → Int64 → Int64 → Int64 × Int64
  | 0, tm, d => (tm, d)
  | n + 1, tm, d => if d > 2 * tm then up n (tm + 1) (d - (2 * tm + 1)) else (tm, d)
  /-- While `tm` is too large. -/
  down : Nat → Int64 → Int64 → Int64 × Int64
  | 0, tm, d => (tm, d)
  | n + 1, tm, d => if d < 0 then down n (tm - 1) (d + (2 * tm - 1)) else (tm, d)

/-- Hard cases, refined with exact integer arithmetic (`as_hypot_hard`); `x ≥ y > 0`. -/
@[expose] public def hard (x y : Float) : Float :=
  let xu := x.toBits
  let yu := y.toBits
  let bm := (xu &&& 0x000fffffffffffff) ||| 0x0010000000000000
  let lm := (yu &&& 0x000fffffffffffff) ||| 0x0010000000000000
  let be := (xu >>> 52).toInt64
  let le := (yu >>> 52).toInt64
  let ri := (x * x + y * y).sqrt.toBits
  let rm := (ri &&& 0x000fffffffffffff) ||| 0x0010000000000000
  let re := (ri >>> 52).toInt64 - 0x3ff
  let dec (p : UInt64 × Int64) : UInt64 × Int64 :=
    if p.1 == 0x0010000000000000 then (0x001fffffffffffff, p.2 - 1) else (p.1 - 1, p.2)
  let (rm, re) := dec (dec (dec (rm, re)))
  let bm := bm <<< 2
  let m2 := bm * bm
  let ls := 2 - (be - le)
  let m2 :=
    if ls ≥ 0 then
      let lm := lm <<< ls.toUInt64
      m2 + lm * lm
    else
      let lm2 := lm.toNat * lm.toNat -- 128-bit product
      let s := (-2 * ls).toInt.toNat
      let m2 := m2 + (lm2 >>> s).toUInt64
      if lm2 % 2 ^ s != 0 then m2 ||| 1 else m2
  let k := (2 + re).toUInt64
  let (rm, d) := search 64 k m2 rm
  let rm :=
    if d == 0 then rm
    else
      let t := (rm <<< k) - ((1 : UInt64) <<< (k - (if rm ≤ 0x0020000000000000 then 1 else 0)))
      let d := (m2 - t * t).toInt64
      if d != 0 then rm + (d >>> 63).toUInt64
      else rm - (rm &&& ((1 : UInt64) <<< (1 - (if rm ≤ 0x0020000000000000 then 1 else 0))))
  let (rm, re) := if rm ≥ 0x0020000000000000 then (rm >>> 1, re + 1) else (rm, re)
  let e := be - 1 + re
  Float.ofBits ((e.toUInt64 <<< 52) + rm)
where
  /-- Increments `rm` until its square is at least `m2`; returns `rm` and `m2 - rm ^ 2`. -/
  search : Nat → UInt64 → UInt64 → UInt64 → UInt64 × Int64
  | 0, _, _, rm => (rm, 0)
  | n + 1, k, m2, rm =>
    let rm := rm + 1 + (if rm ≥ 0x0020000000000000 then 1 else 0)
    let t := rm <<< k
    let d := (m2 - t * t).toInt64
    if d > 0 then search n k m2 rm else (rm, d)

end CRMath.Hypot

open CRMath CRMath.Hypot DoubleDouble in
/-- `√(x ^ 2 + y ^ 2)`, correctly rounded to nearest even, without undue overflow or underflow.
Port of CORE-MATH's `cr_hypot`. -/
@[expose] public def Float.crHypot (x y : Float) : Float :=
  let emsk : UInt64 := 0x7ff0000000000000
  let xb := x.toBits
  let yb := y.toBits
  let ex := xb &&& emsk
  let ey := yb &&& emsk
  let x := x.abs
  let y := y.abs
  if ex == emsk || ey == emsk then -- NaN or ∞
    let wx := xb <<< 1
    let wy := yb <<< 1
    let wm := emsk <<< 1
    let ninf := (wx == wm) != (wy == wm)
    let nqnn := (wx >>> 52 == 0xfff) != (wy >>> 52 == 0xfff)
    if ninf && nqnn then (if wx == wm then x * x else y * y) else x + y
  else
  let (u, v) := if x > y then (x, y) else (y, x)
  let xu := u.toBits
  let yu := v.toBits
  if yu >>> 52 == 0 && yu == 0 then u
  else if yu >>> 52 == 0 && xu >>> 52 == 0 then denorm xu yu
  else
  let yu :=
    if yu >>> 52 == 0 then -- `v` subnormal: normalize its encoding
      let nz := clz yu
      ((yu <<< (nz - 11)) &&& (0x000fffffffffffff : UInt64)) - ((nz - 12) <<< 52)
    else yu
  if xu - yu > (0x01b0000000000000 : UInt64) then Float.fma hexf!"0x1p-27" v u -- 27 <<< 52
  else
  let off := 0x3ff0000000000000 - (xu &&& emsk)
  let x := Float.ofBits (xu + off)
  let y := Float.ofBits (yu + off)
  let x2 := x * x
  let dx2 := Float.fma x x (-x2)
  let y2 := y * y
  let dy2 := Float.fma y y (-y2)
  let r2 := x2 + y2
  let ir2 := 0.5 / r2
  let dr2 := ((x2 - r2) + y2) + (dx2 + dy2)
  let th := r2.sqrt
  let rsqrt := th * ir2
  let dz := dr2 - Float.fma th th (-r2)
  let (th, tl) := fastTwoSum th (rsqrt * dz)
  let aidr := tl.abs.toBits + 0x3fe0000000000000 - (th.toBits &&& emsk)
  let mid := (aidr - 0x3c90000000000000 + 16) >>> 5
  let midm := (aidr - 0x3c80000000000000 + 16) >>> 5
  let th :=
    if mid == 0 || midm == 0 || aidr < 0x39b0000000000000 || aidr > 0x3c9fffffffffff80 then
      hard x y
    else th
  let r := th.toBits - off
  if r ≥ emsk then hexf!"0x1.fffffffffffffp1023" + hexf!"0x1.fffffffffffffp1023"
  else Float.ofBits r
