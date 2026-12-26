/-
Copyright (c) 2023-2024 Paul Zimmermann and Alexei Sibidanov. Lean port (c) 2026 François G.
Dorais. Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.DoubleDouble

/-!
# 192-bit floating-point numbers for accurate paths

Port of CORE-MATH's `tint.h` (`src/binary64/atan2/tint.h`, commit 97a2730) by Paul Zimmermann
and Alexei Sibidanov. A `TInt` with fields `(h, m, l, ex, sgn)` stands for
`(-1) ^ sgn * (h / 2 ^ 64 + m / 2 ^ 128 + l / 2 ^ 192) * 2 ^ ex`; either `h = m = l = 0` or the
top bit of `h` is set. The C type `u128` and the 192-bit significand are modeled by `Nat` with
explicit reduction modulo `2 ^ 192`.

This module is internal to CRMath and not part of its API. Its declarations are public only so that
the kernel can unfold the `cr*` functions, and they may change in any release.
-/

namespace CRMath

/-- A 192-bit significand with a 64-bit exponent and a sign (`tint_t`). -/
public structure TInt where
  /-- High 64 bits of the significand. -/
  h : UInt64
  /-- Middle 64 bits of the significand. -/
  m : UInt64
  /-- Low 64 bits of the significand. -/
  l : UInt64
  /-- Exponent. -/
  ex : Int64
  /-- Sign: `0` or `1`. -/
  sgn : UInt64
deriving Inhabited

namespace TInt

/-- The significand as a 192-bit integer. -/
@[expose, inline] public def mant (a : TInt) : Nat :=
  a.h.toNat <<< 128 ||| a.m.toNat <<< 64 ||| a.l.toNat

/-- A `TInt` from a 192-bit significand `r < 2 ^ 192`. -/
@[expose, inline] public def ofMant (r : Nat) (ex : Int64) (sgn : UInt64) : TInt :=
  ⟨(r >>> 128).toUInt64, (r >>> 64).toUInt64, r.toUInt64, ex, sgn⟩

/-- Number of leading zeros of a nonzero 192-bit integer. -/
@[expose, inline] public def clz192 (t : Nat) : Nat := 191 - t.log2

/-- `0` (`ZERO`). -/
@[expose] public def zero : TInt := ⟨0, 0, 0, -1076, 0⟩

/-- `1` (`ONE`). -/
@[expose] public def one : TInt := ⟨0x8000000000000000, 0, 0, 1, 0⟩

/-- `π`, with error less than `2 ^ -196.96` (`PI`). -/
@[expose] public def pi : TInt :=
  ⟨0xc90fdaa22168c234, 0xc4c6628b80dc1cd1, 0x29024e088a67cc74, 2, 0⟩

/-- `π / 2`, with error less than `2 ^ -197.96` (`PI2`). -/
@[expose] public def pi2 : TInt :=
  ⟨0xc90fdaa22168c234, 0xc4c6628b80dc1cd1, 0x29024e088a67cc74, 1, 0⟩

/-- `-a`. -/
@[expose, inline] public def neg (a : TInt) : TInt := { a with sgn := 1 - a.sgn }

/-- Product of two `TInt`s, with error less than 10 ulps (`mul_tint`). -/
@[expose] public def mul (a b : TInt) : TInt :=
  let ah := a.h.toNat
  let am := a.m.toNat
  let al := a.l.toNat
  let bh := b.h.toNat
  let bm := b.m.toNat
  let bl := b.l.toNat
  let rh := ah * bh
  let rm1 := ah * bm
  let rm2 := am * bh
  let rl1 := ah * bl
  let rl2 := am * bm
  let rl3 := al * bh
  let h := (rh >>> 64).toUInt64
  let m := rh.toUInt64
  -- accumulate `rm1`
  let l := rm1.toUInt64
  let t := (rm1 >>> 64).toUInt64
  let m := m + t
  let h := h + (if m < t then 1 else 0)
  -- accumulate `rm2`
  let u := rm2.toUInt64
  let t := (rm2 >>> 64).toUInt64
  let l := l + u
  let cm : UInt64 := if l < u then 1 else 0
  let m := m + t
  let h := h + (if m < t then 1 else 0)
  -- accumulate `rl1 + rl2 + rl3`
  let s := (rl1 >>> 64) + (rl2 >>> 64) + (rl3 >>> 64)
  let u := s.toUInt64
  let cm := cm + (s >>> 64).toUInt64
  let l := l + u
  let cm := cm + (if l < u then 1 else 0)
  -- accumulate `cm`
  let m := m + cm
  let h := h + (if m < cm then 1 else 0)
  if h >>> 63 == 0 then -- normalize
    ⟨(h <<< 1) ||| (m >>> 63), (m <<< 1) ||| (l >>> 63), l <<< 1, a.ex + b.ex - 1,
      a.sgn ^^^ b.sgn⟩
  else ⟨h, m, l, a.ex + b.ex, a.sgn ^^^ b.sgn⟩

/-- Compares the absolute values of `a` and `b` (`cmp_tint_abs`). -/
@[expose] public def cmpAbs (a b : TInt) : Ordering :=
  if a.h == 0 then (if b.h == 0 then .eq else .lt)
  else if b.h == 0 then .gt
  else if a.ex < b.ex then .lt else if a.ex > b.ex then .gt
  else compare a.mant b.mant

/-- `a + b` when `|a| > |b|` (the main part of `add_tint`). -/
@[expose] public def addAux (a b : TInt) : TInt :=
  let sh := (a.ex - b.ex).toUInt64.toNat
  let A := a.mant
  let t := b.mant >>> sh
  if a.sgn ^^^ b.sgn != 0 then -- opposite signs, it's a subtraction
    let t := (A + 2 ^ 192 - t) % 2 ^ 192
    let ex := clz192 t
    if ex ≤ 1 || sh == 0 then ofMant ((t <<< ex) % 2 ^ 192) (a.ex - ex.toUInt64.toInt64) a.sgn
    else
      let t := (b.mant <<< (ex - sh)) % 2 ^ 192
      let r := (A <<< ex) % 2 ^ 192
      let t := (r + 2 ^ 192 - t) % 2 ^ 192
      let ex1 := clz192 t
      ofMant ((t <<< ex1) % 2 ^ 192) (a.ex - (ex + ex1).toUInt64.toInt64) a.sgn
  else -- same signs, it's an addition
    let s := A + t
    if s ≥ 2 ^ 192 then ofMant (s >>> 1) (a.ex + 1) a.sgn else ofMant s a.ex a.sgn

/-- Sum of two `TInt`s, with error less than 2 ulps (`add_tint`). -/
@[expose] public def add (a b : TInt) : TInt :=
  match cmpAbs a b with
  | .eq => if a.sgn ^^^ b.sgn != 0 then zero else { a with ex := a.ex + 1 }
  | .lt => addAux b a
  | .gt => addAux a b

/-- Exact conversion of a nonzero finite `Float` (`tint_fromd`). -/
@[expose] public def ofFloat (x : Float) : TInt :=
  let u := x.toBits
  let ax := u &&& 0x7fffffffffffffff
  let e := ax >>> 52
  if e != 0 then -- normal
    ⟨((1 : UInt64) <<< 63) ||| (ax <<< 11), 0, 0, e.toInt64 - 0x3fe, u >>> 63⟩
  else -- subnormal
    let e := 63 - ax.log2
    ⟨ax <<< e, 0, 0, -0x3f2 - e.toInt64, u >>> 63⟩

/-- Inputs `{y, x}` of `atan2` whose correctly rounded value is `y / x` but which the 192-bit
accurate path cannot round (`T` in `exceptions`). -/
@[expose] public def excT : FloatArray := ⟨#[
    hexf!"0x1.8000000000003p-51", hexf!"0x1.0000000000003p+0",
    hexf!"0x1.7fffffffffffdp-51", hexf!"0x1.ffffffffffffap-1",
    hexf!"0x1.dffffffffffe2p-49", hexf!"0x1.3ffffffffffe2p-1",
    hexf!"0x1.4ffffffffffebp-48", hexf!"0x1.bffffffffffd6p-1",
    hexf!"0x1.e00000000000fp-50", hexf!"0x1.400000000000fp-1",
    hexf!"0x1.dffffffffffb5p-47", hexf!"0x1.fffffffffff88p-1",
    hexf!"0x1.b00000000001bp-49", hexf!"0x1.200000000001bp-1",
    hexf!"0x1.800000000000cp-50", hexf!"0x1.000000000000cp-1",
    hexf!"0x1.2000000000012p-48", hexf!"0x1.8000000000024p-1",
    hexf!"0x1.8000000000006p-51", hexf!"0x1.0000000000006p-1",
    hexf!"0x1.7fffffffffff4p-49", hexf!"0x1.fffffffffffe8p-1",
    hexf!"0x1.2000000000009p-49", hexf!"0x1.8000000000012p-1",
    hexf!"0x1.e00000000001ep-49", hexf!"0x1.400000000001ep-1",
    hexf!"0x1.1fffffffffff7p-49", hexf!"0x1.7ffffffffffeep-1",
    hexf!"0x1.affffffffffe5p-49", hexf!"0x1.1ffffffffffe5p-1",
    hexf!"0x1.7fffffffffffap-50", hexf!"0x1.ffffffffffff4p-1",
    hexf!"0x1.1ffffffffffeep-48", hexf!"0x1.7ffffffffffdcp-1",
    hexf!"0x1.7ffffffffffe8p-48", hexf!"0x1.fffffffffffdp-1",
    hexf!"0x1.1ffffffffffe5p-47", hexf!"0x1.fffffffffffb8p-1",
    hexf!"0x1.dfffffffffff1p-50", hexf!"0x1.3fffffffffff1p-1",
    hexf!"0x1.5000000000015p-48", hexf!"0x1.c00000000002ap-1",
    hexf!"0x1.200000000001bp-48", hexf!"0x1.0000000000024p-1",
    hexf!"0x1.8000000000018p-49", hexf!"0x1.0000000000018p-1",
    hexf!"0x1.e00000000004bp-48", hexf!"0x1.000000000003cp-1",
    hexf!"0x1.1ffffffffff94p-45", hexf!"0x1.ffffffffffeep-1",
    hexf!"0x1.7ffffffffffap-46", hexf!"0x1.fffffffffff4p-1",
    hexf!"0x1.dffffffffff88p-47", hexf!"0x1.3ffffffffff88p-1",
    hexf!"0x1.07fffffffffbep-46", hexf!"0x1.5ffffffffff7cp-1",
    hexf!"0x1.07fffffffffdfp-47", hexf!"0x1.5ffffffffffbep-1",
    hexf!"0x1.0800000000021p-47", hexf!"0x1.6000000000042p-1",
    hexf!"0x1.0800000000042p-46", hexf!"0x1.6000000000084p-1",
    hexf!"0x1.1ffffffffffb8p-46", hexf!"0x1.7ffffffffff7p-1",
    hexf!"0x1.1ffffffffffcap-46", hexf!"0x1.fffffffffff7p-1",
    hexf!"0x1.1ffffffffffdcp-47", hexf!"0x1.7ffffffffffb8p-1",
    hexf!"0x1.2000000000024p-47", hexf!"0x1.8000000000048p-1",
    hexf!"0x1.2000000000036p-47", hexf!"0x1.0000000000048p-1",
    hexf!"0x1.2000000000048p-46", hexf!"0x1.800000000009p-1",
    hexf!"0x1.200000000006cp-46", hexf!"0x1.000000000009p-1",
    hexf!"0x1.37fffffffffb2p-46", hexf!"0x1.9ffffffffff64p-1",
    hexf!"0x1.37fffffffffd9p-47", hexf!"0x1.9ffffffffffb2p-1",
    hexf!"0x1.3800000000027p-47", hexf!"0x1.a00000000004ep-1",
    hexf!"0x1.380000000004ep-46", hexf!"0x1.a00000000009cp-1",
    hexf!"0x1.4ffffffffffacp-46", hexf!"0x1.bffffffffff58p-1",
    hexf!"0x1.4ffffffffffd6p-47", hexf!"0x1.bffffffffffacp-1",
    hexf!"0x1.500000000002ap-47", hexf!"0x1.c000000000054p-1",
    hexf!"0x1.5000000000054p-46", hexf!"0x1.c0000000000a8p-1",
    hexf!"0x1.67fffffffff79p-46", hexf!"0x1.3ffffffffff4cp-1",
    hexf!"0x1.67fffffffffa6p-46", hexf!"0x1.dffffffffff4cp-1",
    hexf!"0x1.67fffffffffd3p-47", hexf!"0x1.dffffffffffa6p-1",
    hexf!"0x1.680000000002dp-47", hexf!"0x1.e00000000005ap-1",
    hexf!"0x1.680000000005ap-46", hexf!"0x1.e0000000000b4p-1",
    hexf!"0x1.6800000000087p-46", hexf!"0x1.40000000000b4p-1",
    hexf!"0x1.7ffffffffffdp-47", hexf!"0x1.fffffffffffap-1",
    hexf!"0x1.800000000003p-48", hexf!"0x1.000000000003p-1",
    hexf!"0x1.800000000006p-47", hexf!"0x1.000000000006p-1",
    hexf!"0x1.97fffffffffcdp-48", hexf!"0x1.0ffffffffffcdp-1",
    hexf!"0x1.9800000000033p-48", hexf!"0x1.1000000000033p-1",
    hexf!"0x1.affffffffff5ep-46", hexf!"0x1.7ffffffffff28p-1",
    hexf!"0x1.affffffffff94p-47", hexf!"0x1.1ffffffffff94p-1",
    hexf!"0x1.affffffffffafp-47", hexf!"0x1.7ffffffffff94p-1",
    hexf!"0x1.affffffffffcap-48", hexf!"0x1.1ffffffffffcap-1",
    hexf!"0x1.b000000000036p-48", hexf!"0x1.2000000000036p-1",
    hexf!"0x1.b000000000051p-47", hexf!"0x1.800000000006cp-1",
    hexf!"0x1.b00000000006cp-47", hexf!"0x1.200000000006cp-1",
    hexf!"0x1.b0000000000a2p-46", hexf!"0x1.80000000000d8p-1",
    hexf!"0x1.c7fffffffffc7p-48", hexf!"0x1.2ffffffffffc7p-1",
    hexf!"0x1.c800000000039p-48", hexf!"0x1.3000000000039p-1",
    hexf!"0x1.dffffffffff6ap-46", hexf!"0x1.fffffffffff1p-1",
    hexf!"0x1.dffffffffffc4p-48", hexf!"0x1.3ffffffffffc4p-1",
    hexf!"0x1.e00000000003cp-48", hexf!"0x1.400000000003cp-1",
    hexf!"0x1.e000000000078p-47", hexf!"0x1.4000000000078p-1",
    hexf!"0x1.e000000000096p-47", hexf!"0x1.0000000000078p-1",
    hexf!"0x1.f7fffffffff43p-46", hexf!"0x1.bffffffffff04p-1",
    hexf!"0x1.f7fffffffffc1p-48", hexf!"0x1.4ffffffffffc1p-1",
    hexf!"0x1.f80000000003fp-48", hexf!"0x1.500000000003fp-1",
    hexf!"0x1.f8000000000bdp-46", hexf!"0x1.c0000000000fcp-1"]⟩

/-- `y / x` if `(y, x)` is one of the exceptional cases `excT` up to scaling by a power of 2,
else `0` (`exceptions`). -/
@[expose] public def exceptions (y x : Float) : Float :=
  let scale := if y.abs < hexf!"0x1p-1022" then hexf!"0x1p+64" else 1.0
  let vy := (y * scale).toBits
  let vx := (x * scale).toBits
  loop vy vx (excT.size / 2)
where
  /-- Search of the table. -/
  loop (vy vx : UInt64) : Nat → Float
  | 0 => 0.0
  | i + 1 =>
    let k := excT.size / 2 - (i + 1)
    let dy := vy - excT[2 * k]!.toBits
    let dx := vx - excT[2 * k + 1]!.toBits
    if x > 0.0 && dy <<< 12 == 0 && dx <<< 12 == 0 && dy <<< 1 == dx <<< 1 then y / x
    else loop vy vx i

/-- Conversion to `Float` with correct rounding (`tint_tod`); `err` bounds the error on `a.l` in
ulps (`0` for an exact value). In the C code, an input `(y, x)` of `atan2` whose rounding cannot
be decided and is not in `excT` aborts the program; none is known, and this port rounds as if
the error were zero. -/
@[expose] public def toFloat (a : TInt) (err : UInt64) (y x : Float) : Float :=
  if a.ex ≥ 1025 then -- overflow
    if a.sgn != 0 then hexf!"-0x1p1023" - hexf!"0x1p1023" else hexf!"0x1p1023" + hexf!"0x1p1023"
  else if a.ex ≤ -1074 then -- underflow: |a| < 2 ^ -1074
    let s := if a.sgn != 0 then hexf!"-0x1p-1074" else hexf!"0x1p-1074"
    if a.ex < -1074 then s * 0.5
    else s * (if a.h == (1 : UInt64) <<< 63 && a.m == 0 && a.l == 0 then 0.5 else 0.75)
  else
    let hh := a.h
    let mm := a.m
    let ll := a.l
    let low := hh &&& 0x7ff
    let exc :=
      if (mm == 0 && (low == 0 || low == 0x400) && ll < err) ||
          (~~~mm == 0 && (low == 0x3ff || low == 0x7ff) && ~~~ll < err) then
        exceptions y x
      else 0.0
    if exc != 0.0 then exc else
    let (hh, mm, ll, low, ex) :=
      if a.ex ≤ -1022 then -- subnormal case
        let sh := (-1021 - a.ex).toUInt64 -- `1 ≤ sh ≤ 52`
        let ll := (mm <<< (64 - sh)) ||| (ll >>> sh) ||| (if ll > 0 then 1 else 0)
        let mm := (hh <<< (64 - sh)) ||| (mm >>> sh)
        let hh := hh >>> sh
        (hh, mm, ll, hh &&& 0x7ff, a.ex + sh.toInt64)
      else (hh, mm, ll, low, a.ex)
    let h := (hh >>> 11).toFloat
    let l :=
      if err == 0 then 0.0
      else if low < 0x400 then 0.25
      else if low > 0x400 then 0.75
      else if mm == 0 && ll == 0 then 0.5
      else 0.75
    let s := if a.sgn != 0 then -1.0 else 1.0
    let h := Float.fma l s (s * h)
    let h := h * hexf!"0x1p-52"
    h * DoubleDouble.ldexp 1.0 (ex - 1)

/-- An approximation of `1 / a`, for `a ≠ 0` (`inv_tint`). -/
@[expose] public def inv (a : TInt) : TInt :=
  let x := a.toFloat 0 0.0 0.0 -- exact
  let subnormal := x.abs < hexf!"0x1p-1022"
  let x := if subnormal then x * hexf!"0x1p53" else x
  let r := ofFloat (1.0 / x)
  let r := if subnormal then { r with ex := r.ex + 53 } else r
  -- Newton's iteration `r + r * (1 - a * r)`
  let q := mul a r
  let q := add one q.neg
  let q := mul r q
  add r q

/-- An approximation of `b / a`, for `a ≠ 0`, with relative error less than `2 ^ -185.53`
(`div_tint`). -/
@[expose] public def div (b a : TInt) : TInt :=
  let y := inv a
  let r := mul y b
  -- Karp–Markstein's trick: `r + y * (b - a * r)`
  let z := mul a r
  let z := add b z.neg
  let z := mul y z
  add r z

/-- `b / a` for nonzero finite `Float`s, as in `div` (`div_tint_d`). -/
@[expose] public def divFloat (b a : Float) : TInt := div (ofFloat b) (ofFloat a)

end TInt

end CRMath
