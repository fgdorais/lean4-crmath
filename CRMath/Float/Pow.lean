/-
Copyright (c) 2022-2026 CERN and Inria. Authors: Tom Hubrecht and Paul Zimmermann. Lean port (c)
2026 François G. Dorais. Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Util.DInt
public import CRMath.Float.Tan

/-!
# Correctly rounded `pow` for `Float`

Port of CORE-MATH's `cr_pow` (`src/binary64/pow/pow.c`, `pow.h`, `dint.h` and `qint.h`, commit
97a2730) by Tom Hubrecht and Paul Zimmermann. Only round-to-nearest-even is supported, and
errno/exception flags are not modeled. Lean has no signaling NaNs, so `pow 1 sNaN` and
`pow sNaN 0` are `1` here (C returns NaN).

The result is computed in up to three steps: double-double arithmetic, then 128-bit arithmetic
(`dint64_t`, see `DInt` below) together with a test for exact results, then 256-bit arithmetic
(`qint64_t`, see `QInt`).

`pow.c`'s `dint64_t` stands for `(-1) ^ sgn * (hi + lo / 2 ^ 64) * 2 ^ (ex - 63)`, as in
`CRMath.Util.DInt`, but its operations are those of `pow`'s `dint.h`: products are truncated and
sums are exact in the Sterbenz case. `add_dint` and `cmp_dint_abs` are those that `tan.c` copies,
so `CRMath.Tan.add` and `CRMath.Tan.cmpAbs` are reused.
-/

namespace CRMath.Pow

/-- `2 ^ 128`. -/
@[expose, inline] public def M : Nat := 2 ^ 128

/-! ### 128-bit arithmetic (`dint.h`) -/

/-- `0` (`ZERO`). -/
@[expose] public def zeroD : DInt := ⟨0, 0, -1076, 0⟩

/-- `-1` (`M_ONE`). -/
@[expose] public def mOneD : DInt := ⟨0x8000000000000000, 0, 0, 1⟩

/-- `log 2` (`LOG2`). -/
@[expose] public def log2D : DInt := ⟨0xb17217f7d1cf79ab, 0xc9e3b39803f2f6af, -1, 0⟩

/-- `2 ^ 12 / log 2` (`LOG2_INV`). -/
@[expose] public def log2InvD : DInt := ⟨0xb8aa3b295c17f0bc, 0, 12, 0⟩

/-- `a + b` (`add_dint`). -/
@[expose, inline] public def addD (a b : DInt) : DInt := Tan.add a b

/-- `a + b` using only the high words; the low word of the result is `lo`, which is that of the
output variable, `b` in all uses (`add_dint_11`). -/
@[expose] public def add11D (a b : DInt) : DInt :=
  let lo := b.lo
  if a.hi == 0 then b
  else if b.hi == 0 then a
  else
    let c := if a.ex < b.ex then Ordering.lt else if a.ex > b.ex then .gt else compare a.hi b.hi
    match c with
    | .eq => if a.sgn ^^^ b.sgn != 0 then zeroD else { a with ex := a.ex + 1 }
    | .lt => aux b a lo
    | .gt => aux a b lo
where
  /-- The main part, for `|a| > |b|`. -/
  aux (a b : DInt) (lo : UInt64) : DInt :=
    let A := a.hi
    let B :=
      if a.ex > b.ex then
        let k := (a.ex - b.ex).toUInt64
        if k < 64 then b.hi >>> k else 0
      else b.hi
    if a.sgn ^^^ b.sgn != 0 then
      let C := A - B
      let ex := 63 - C.log2
      let (C, rex, ex) :=
        if ex > 0 then
          let C := (A <<< ex) - (B <<< ex)
          (C, a.ex - ex.toInt64, 63 - C.log2)
        else (C, a.ex, ex)
      ⟨C <<< ex, lo, rex - ex.toInt64, a.sgn⟩
    else
      let C := A + B
      if C < A then ⟨(0x8000000000000000 : UInt64) ||| (C >>> 1), lo, a.ex + 1, a.sgn⟩
      else ⟨C, lo, a.ex, a.sgn⟩

/-- Truncated product (`mul_dint`). -/
@[expose] public def mulD (a b : DInt) : DInt :=
  let m1 := a.hi.toNat * b.lo.toNat
  let m2 := a.lo.toNat * b.hi.toNat
  let r := (a.hi.toNat * b.hi.toNat + (m1 >>> 64) + (m2 >>> 64)) % M
  let ex := r >>> 127
  DInt.ofMant ((r <<< (1 - ex)) % M) (a.ex + b.ex + Int64.ofNat ex) (a.sgn ^^^ b.sgn)

/-- Truncated product, ignoring the low word of `b` (`mul_dint_21`). -/
@[expose] public def mul21D (a b : DInt) : DInt :=
  let r := (a.hi.toNat * b.hi.toNat + ((a.lo.toNat * b.hi.toNat) >>> 64)) % M
  let ex := r >>> 127
  DInt.ofMant ((r <<< (1 - ex)) % M) (a.ex + b.ex + Int64.ofNat ex) (a.sgn ^^^ b.sgn)

/-- Product of the high words (`mul_dint_11`). -/
@[expose] public def mul11D (a b : DInt) : DInt :=
  let r := a.hi.toNat * b.hi.toNat
  let ex := r >>> 127
  DInt.ofMant ((r <<< (1 - ex)) % M) (a.ex + b.ex + Int64.ofNat ex) (a.sgn ^^^ b.sgn)

/-- Product with an integer (`mul_dint_int64`). -/
@[expose] public def mulIntD (a : DInt) (b : Int64) : DInt :=
  if b == 0 then zeroD else
  let c := (if b < 0 then 0 - b else b).toUInt64.toNat
  let sgn : UInt64 := if b < 0 then (if a.sgn == 0 then 1 else 0) else a.sgn
  let r := a.hi.toNat * c
  let m := if r >>> 64 != 0 then ((63 : UInt64) - (r >>> 64).toUInt64.log2).toNat else 64
  let r := (r <<< m) % M
  let ex := a.ex + 64 - Int64.ofNat m
  let l := (((a.lo.toNat * c) <<< (m - 1)) % M) >>> 63
  let r' := (r + l) % M
  if r' < l then DInt.ofMant (2 ^ 127 ||| (r' >>> 1)) (ex + 1) sgn
  else DInt.ofMant r' ex sgn

/-- A nonzero `Float` as a `DInt` (`dint_fromd`). -/
@[expose] public def ofFloatD (b : Float) : DInt :=
  let u := b.toBits
  let e := (u >>> 52) &&& 0x7ff
  let m := (u &&& 0xfffffffffffff) + (if e != 0 then 0x10000000000000 else 0)
  let t := 63 - m.log2
  ⟨m <<< t, 0, e.toInt64 - 0x3ff - (if t > 11 then (t - 12).toInt64 else 0),
    if b < 0.0 then 1 else 0⟩

/-- The integer part, for `|a| < 2 ^ 63` (`dint_toi`). -/
@[expose] public def toiD (a : DInt) : Int64 :=
  if a.ex < 0 then 0 else
  let r := (a.hi >>> (63 - a.ex).toUInt64).toInt64
  if a.sgn != 0 then -r else r

/-- The normal case of `dint_tod` and `qint_tod`: `(-1) ^ sgn * hi * 2 ^ (ex - 63)` rounded to the
nearest `Float`, where `sticky` says whether lower bits are nonzero. -/
@[expose] public def todNormal (hi : UInt64) (sticky : Bool) (ex : Int64) (sgn : UInt64) : Float :=
  let r := Float.ofBits ((hi >>> 11) ||| ((0x3ff : UInt64) <<< 52))
  let rd := if (hi >>> 10) &&& 1 != 0 then hexf!"0x1p-53" else 0.0
  let rd := if hi &&& 0x3ff != 0 || sticky then rd + hexf!"0x1p-54" else rd
  let rd := if sgn != 0 then -rd else rd
  let r := Float.ofBits (r.toBits ||| (sgn <<< 63)) + rd
  let (r, e) :=
    if ex > -1023 then
      if ex > 1023 then
        if ex == 1024 then (r * 2.0, hexf!"0x1p+1023")
        else (hexf!"0x1.fffffffffffffp+1023", hexf!"0x1.fffffffffffffp+1023")
      else (r, Float.ofBits (((ex + 1023).toUInt64 &&& 0x7ff) <<< 52))
    else if ex < -1074 then
      if ex == -1075 then (r * 0.5, hexf!"0x1p-1074")
      else (hexf!"0x1p-1074", hexf!"0x1p-1074")
    else (r, Float.ofBits ((1 : UInt64) <<< (ex + 1074).toUInt64))
  r * e

/-- `a` rounded to the nearest `Float` (`dint_tod`). -/
@[expose] public def toFloatD (a : DInt) : Float :=
  if a.ex < -1022 then
    -- `dint_tod_subnormal`
    let ex := (0 - (1011 + a.ex)).toUInt64
    if ex ≥ 64 then
      let rb := a.hi >>> 63
      let sb := (a.hi <<< 1) ||| a.lo
      let ret := if ex > 64 || rb == 0 || sb == 0 then 0.0 else hexf!"0x1p-1074"
      if a.sgn != 0 then -ret else ret
    else
      let hi := a.hi >>> ex
      let rb := (a.hi >>> (ex - 1)) &&& 1
      let sb := a.hi <<< (65 - ex) != 0 || a.lo != 0
      let hi := hi + (if sb then rb else hi &&& rb)
      Float.ofBits (hi ||| (a.sgn <<< 63))
  else todNormal a.hi (a.lo != 0) a.ex a.sgn

/-! ### 256-bit arithmetic (`qint.h`) -/

/-- A 256-bit significand `rh * 2 ^ 128 + rl` with a 64-bit exponent and a sign (`qint64_t`),
standing for `(-1) ^ sgn * (rh + rl / 2 ^ 128) * 2 ^ (ex - 127)`. -/
public structure QInt where
  /-- High 128 bits of the significand (`hh`, `hl`). -/
  rh : Nat
  /-- Low 128 bits of the significand (`lh`, `ll`). -/
  rl : Nat
  /-- Exponent. -/
  ex : Int64
  /-- Sign: `0` or `1`. -/
  sgn : UInt64
deriving Inhabited

namespace QInt

/-- The 64-bit words `hh`, `hl`, `lh`, `ll`. -/
@[expose, inline] public def hh (a : QInt) : Nat := a.rh >>> 64
@[expose, inline, inherit_doc hh] public def hl (a : QInt) : Nat := a.rh % 2 ^ 64
@[expose, inline, inherit_doc hh] public def lh (a : QInt) : Nat := a.rl >>> 64
@[expose, inline, inherit_doc hh] public def ll (a : QInt) : Nat := a.rl % 2 ^ 64

/-- The significand as a 256-bit integer. -/
@[expose, inline] public def mant (a : QInt) : Nat := (a.rh <<< 128) + a.rl

end QInt

/-- `0` (`ZERO_Q`). -/
@[expose] public def zeroQ : QInt := ⟨0, 0, 0, 0⟩

/-- `-1` (`M_ONE_Q`). -/
@[expose] public def mOneQ : QInt := ⟨2 ^ 127, 0, 0, 1⟩

/-- `log 2` (`LOG2_Q`). -/
@[expose] public def log2Q : QInt :=
  ⟨0xb17217f7d1cf79abc9e3b39803f2f6af, 0x40f343267298b62d8a0d175b8baafa2b, -1, 0⟩

/-- `2 ^ 12 / log 2` (`LOG2_INV_Q`). -/
@[expose] public def log2InvQ : QInt := ⟨0xb8aa3b295c17f0bc <<< 64, 0, 12, 0⟩

/-- Number of leading zeros of a nonzero 256-bit integer. -/
@[expose, inline] public def clz256 (C : Nat) : Nat := 255 - C.log2

/-- `a + b` (`add_qint`). -/
@[expose] public def addQ (a b : QInt) : QInt :=
  if a.rh == 0 && a.rl == 0 then b
  else if b.rh == 0 && b.rl == 0 then a
  else
    let c :=
      if a.ex < b.ex then Ordering.lt else if a.ex > b.ex then .gt
      else (compare a.rh b.rh).then (compare a.rl b.rl)
    match c with
    | .eq => if a.sgn ^^^ b.sgn != 0 then zeroQ else { a with ex := a.ex + 1 }
    | .lt => aux b a
    | .gt => aux a b
where
  /-- The main part, for `a > b` in `cmp_qint`'s order. -/
  aux (a b : QInt) : QInt :=
    let A := a.mant
    let k := a.ex - b.ex
    let B := if k > 0 then b.mant >>> k.toNatClampNeg else b.mant
    let N := 2 ^ 256
    if a.sgn ^^^ b.sgn != 0 then
      let C := (A + N - B) % N
      let ex := clz256 C
      let (C, rex, ex) :=
        if ex > 0 then
          let A := (A <<< ex) % N
          let sh : Int := ex - k.toInt
          let B := if sh ≥ 0 then (b.mant <<< sh.toNat) % N else b.mant >>> (-sh).toNat
          let C := (A + N - B) % N
          (C, a.ex - Int64.ofNat ex, clz256 C)
        else (C, a.ex, ex)
      let C := (C <<< ex) % N
      ⟨C >>> 128, C % M, rex - Int64.ofNat ex, a.sgn⟩
    else
      let C := A + B
      if C ≥ N then
        let C := 2 ^ 255 ||| ((C % N) >>> 1)
        ⟨C >>> 128, C % M, a.ex + 1, a.sgn⟩
      else ⟨C >>> 128, C % M, a.ex, a.sgn⟩

/-- `a + b` using only the high halves (`add_qint_22`). -/
@[expose] public def add22Q (a b : QInt) : QInt :=
  if a.rh == 0 then b
  else if b.rh == 0 then a
  else
    let c := if a.ex < b.ex then Ordering.lt else if a.ex > b.ex then .gt else compare a.rh b.rh
    match c with
    | .eq => if a.sgn ^^^ b.sgn != 0 then zeroQ else { a with ex := a.ex + 1 }
    | .lt => aux b a
    | .gt => aux a b
where
  /-- The main part, for `a > b` in `cmp_qint_22`'s order. -/
  aux (a b : QInt) : QInt :=
    let k := (a.ex - b.ex).toUInt64.toNat
    let A := a.rh
    let B := if k > 0 then (if k ≥ 128 then 0 else b.rh >>> k) else b.rh
    if a.sgn ^^^ b.sgn != 0 then
      let C := (A + M - B) % M
      let ex := 127 - C.log2
      let (C, rex, ex) :=
        if ex > 0 then
          let A := (A <<< ex) % M
          let B := if ex ≥ k then (b.rh <<< (ex - k)) % M else b.rh >>> (k - ex)
          let C := (A + M - B) % M
          (C, a.ex - Int64.ofNat ex, 127 - C.log2)
        else (C, a.ex, ex)
      ⟨(C <<< ex) % M, 0, rex - Int64.ofNat ex, a.sgn⟩
    else
      let C := A + B
      if C ≥ M then ⟨2 ^ 127 ||| ((C % M) >>> 1), 0, a.ex + 1, a.sgn⟩
      else ⟨C, 0, a.ex, a.sgn⟩

/-- `a + b` modulo `2 ^ 128` with its carry. -/
@[expose, inline] public def addc (a b : Nat) : Nat × Nat :=
  let s := a + b
  if s ≥ M then (s - M, 1) else (s, 0)

/-- Normalizes the result `t6 * 2 ^ 128 + t5` of a product of `a` and `b` (end of `mul_qint`). -/
@[expose, inline] public def mulFin (t6 t5 : Nat) (a b : QInt) : QInt :=
  if t6 >>> 127 == 0 then
    ⟨((t6 <<< 1) ||| (t5 >>> 127)) % M, (t5 <<< 1) % M, a.ex + b.ex, a.sgn ^^^ b.sgn⟩
  else ⟨t6, t5, a.ex + b.ex + 1, a.sgn ^^^ b.sgn⟩

/-- Truncated product (`mul_qint`). -/
@[expose] public def mulQ (a b : QInt) : QInt :=
  let r33 := a.hh * b.hh
  let r32 := a.hh * b.hl
  let r23 := a.hl * b.hh
  let r31 := a.hh * b.lh
  let r13 := a.lh * b.hh
  let r22 := a.hl * b.hl
  let r30 := a.hh * b.ll
  let r03 := a.ll * b.hh
  let r21 := a.hl * b.lh
  let r12 := a.lh * b.hl
  let t3 := (r12 >>> 64) + (r21 >>> 64) + (r03 >>> 64) + (r30 >>> 64)
  let (t4, c1) := addc r22 t3
  let (t4, c2) := addc r13 t4
  let (t4, c3) := addc r31 t4
  let (t5, d1) := addc r23 (t4 >>> 64)
  let (t5, d2) := addc r32 t5
  let t6 := (r33 + (((d1 + d2) <<< 64) ||| (t5 >>> 64)) + (c1 + c2 + c3)) % M
  mulFin t6 (((t5 <<< 64) ||| (t4 % 2 ^ 64)) % M) a b

/-- Truncated product, ignoring the lowest words (`mul_qint_33`). -/
@[expose] public def mul33Q (a b : QInt) : QInt :=
  let r33 := a.hh * b.hh
  let r32 := a.hh * b.hl
  let r23 := a.hl * b.hh
  let r31 := a.hh * b.lh
  let r13 := a.lh * b.hh
  let r22 := a.hl * b.hl
  let r21 := a.hl * b.lh
  let r12 := a.lh * b.hl
  let t3 := (r12 >>> 64) + (r21 >>> 64)
  let (t4, c1) := addc r22 t3
  let (t4, c2) := addc r13 t4
  let (t4, c3) := addc r31 t4
  let (t5, d1) := addc r23 (t4 >>> 64)
  let (t5, d2) := addc r32 t5
  let t6 := (r33 + (((d1 + d2) <<< 64) ||| (t5 >>> 64)) + (c1 + c2 + c3)) % M
  mulFin t6 (((t5 <<< 64) ||| (t4 % 2 ^ 64)) % M) a b

/-- Truncated product by the high word of `b` (`mul_qint_41`). -/
@[expose] public def mul41Q (a b : QInt) : QInt :=
  let r33 := a.hh * b.hh
  let r23 := a.hl * b.hh
  let r13 := a.lh * b.hh
  let r03 := a.ll * b.hh
  let (t4, c4) := addc r13 (r03 >>> 64)
  let (t5, c5) := addc r23 (t4 >>> 64)
  let t6 := (r33 + ((c5 <<< 64) ||| (t5 >>> 64)) + c4) % M
  mulFin t6 (((t5 <<< 64) ||| (t4 % 2 ^ 64)) % M) a b

/-- Truncated product of the three high words of `a` by the high word of `b` (`mul_qint_31`). -/
@[expose] public def mul31Q (a b : QInt) : QInt :=
  let r33 := a.hh * b.hh
  let r23 := a.hl * b.hh
  let t4 := a.lh * b.hh
  let (t5, c5) := addc r23 (t4 >>> 64)
  let t6 := (r33 + ((c5 <<< 64) ||| (t5 >>> 64))) % M
  mulFin t6 (((t5 <<< 64) ||| (t4 % 2 ^ 64)) % M) a b

/-- Truncated product of the high halves (`mul_qint_22`). -/
@[expose] public def mul22Q (a b : QInt) : QInt :=
  let r33 := a.hh * b.hh
  let r32 := a.hh * b.hl
  let r23 := a.hl * b.hh
  let t4 := a.hl * b.hl
  let (t5, c1) := addc r23 (t4 >>> 64)
  let (t5, c2) := addc r32 t5
  let t6 := (r33 + (((c1 + c2) <<< 64) ||| (t5 >>> 64))) % M
  mulFin t6 (((t5 <<< 64) ||| (t4 % 2 ^ 64)) % M) a b

/-- Product of the high half of `a` by the high word of `b` (`mul_qint_21`). -/
@[expose] public def mul21Q (a b : QInt) : QInt :=
  let r23 := a.hl * b.hh
  let t6 := (a.hh * b.hh + (r23 >>> 64)) % M
  mulFin t6 ((r23 <<< 64) % M) a b

/-- Product of the high words (`mul_qint_11`). -/
@[expose] public def mul11Q (a b : QInt) : QInt :=
  let t6 := a.hh * b.hh
  if t6 >>> 127 == 0 then ⟨(t6 <<< 1) % M, 0, a.ex + b.ex, a.sgn ^^^ b.sgn⟩
  else ⟨t6, 0, a.ex + b.ex + 1, a.sgn ^^^ b.sgn⟩

/-- Product with an integer (`mul_qint_2`). -/
@[expose] public def mulIntQ (b : Int64) (a : QInt) : QInt :=
  if b == 0 then zeroQ else
  let c := (if b < 0 then 0 - b else b).toUInt64
  let sgn := (if b < 0 then 1 else 0) ^^^ a.sgn
  if c == 1 then { a with sgn := sgn } else
  let k := 63 - c.log2
  let c := (c <<< k).toNat
  let ex := a.ex + 64 - k.toInt64
  let t3 := a.hh * c
  let t2 := a.hl * c
  let t1 := a.lh * c
  let t0 := a.ll * c
  let (t1, cy) := addc (t0 >>> 64) t1
  let (t2, cy) := addc ((cy <<< 64) ||| (t1 >>> 64)) t2
  let t3 := (t3 + ((cy <<< 64) ||| (t2 >>> 64))) % M
  let t2 := ((t2 <<< 64) ||| (t1 % 2 ^ 64)) % M
  if t3 >>> 127 == 0 then
    ⟨((t3 <<< 1) ||| (t2 >>> 127)) % M, (t2 <<< 1) % M, ex - 1, sgn⟩
  else ⟨t3, t2, ex, sgn⟩

/-- A nonzero `Float` as a `QInt` (`qint_fromd`). -/
@[expose] public def ofFloatQ (b : Float) : QInt :=
  let a := ofFloatD b
  ⟨a.hi.toNat <<< 64, 0, a.ex, a.sgn⟩

/-- The integer part, for `|a| < 2 ^ 63` (`qint_toi`). -/
@[expose] public def toiQ (a : QInt) : Int64 :=
  if a.ex < 0 then 0 else
  let r := (a.hh.toUInt64 >>> (63 - a.ex).toUInt64).toInt64
  if a.sgn != 0 then -r else r

/-- `a` rounded to the nearest `Float` (`qint_tod`). -/
@[expose] public def toFloatQ (a : QInt) : Float :=
  if a.ex == -1075 then
    let rb := a.hh >>> 63
    let sb := (a.hh.toUInt64 <<< 1) != 0 || a.hl != 0 || a.rl != 0
    let ret := if rb == 0 || !sb then 0.0 else hexf!"0x1p-1074"
    if a.sgn != 0 then -ret else ret
  else if a.ex > -1023 then todNormal a.hh.toUInt64 (a.hl != 0 || a.rl != 0) a.ex a.sgn
  else
    -- `subnormalize_qint`
    let ex := (0 - (1011 + a.ex)).toUInt64
    let h := a.hh.toUInt64
    let hi := h >>> ex
    let md := (h >>> (ex - 1)) &&& 1
    let lo := h &&& ((0xffffffffffffffff : UInt64) >>> ex) != 0 || a.hl != 0 || a.rl != 0
    let hi := hi + (if lo then md else hi &&& md)
    let hh := hi <<< ex
    if hh == 0 then todNormal 0x8000000000000000 false (a.ex + 1) a.sgn
    else todNormal hh false a.ex a.sgn

/-! ### Tables -/

/-- `_INVERSE[i - 181] ≈ 1 / (i / 2 ^ 8)` for `181 ≤ i ≤ 362` (`_INVERSE`). -/
@[expose] public def inverse : FloatArray := ⟨#[
    hexf!"0x1.69p+0", hexf!"0x1.67p+0", hexf!"0x1.65p+0", hexf!"0x1.63p+0", hexf!"0x1.61p+0",
    hexf!"0x1.5fp+0", hexf!"0x1.5ep+0", hexf!"0x1.5cp+0", hexf!"0x1.5ap+0", hexf!"0x1.58p+0",
    hexf!"0x1.56p+0", hexf!"0x1.54p+0", hexf!"0x1.53p+0", hexf!"0x1.51p+0", hexf!"0x1.4fp+0",
    hexf!"0x1.4ep+0", hexf!"0x1.4cp+0", hexf!"0x1.4ap+0", hexf!"0x1.48p+0", hexf!"0x1.47p+0",
    hexf!"0x1.45p+0", hexf!"0x1.44p+0", hexf!"0x1.42p+0", hexf!"0x1.4p+0", hexf!"0x1.3fp+0",
    hexf!"0x1.3dp+0", hexf!"0x1.3cp+0", hexf!"0x1.3ap+0", hexf!"0x1.39p+0", hexf!"0x1.37p+0",
    hexf!"0x1.36p+0", hexf!"0x1.34p+0", hexf!"0x1.33p+0", hexf!"0x1.32p+0", hexf!"0x1.3p+0",
    hexf!"0x1.2fp+0", hexf!"0x1.2dp+0", hexf!"0x1.2cp+0", hexf!"0x1.2bp+0", hexf!"0x1.29p+0",
    hexf!"0x1.28p+0", hexf!"0x1.27p+0", hexf!"0x1.25p+0", hexf!"0x1.24p+0", hexf!"0x1.23p+0",
    hexf!"0x1.21p+0", hexf!"0x1.2p+0", hexf!"0x1.1fp+0", hexf!"0x1.1ep+0", hexf!"0x1.1cp+0",
    hexf!"0x1.1bp+0", hexf!"0x1.1ap+0", hexf!"0x1.19p+0", hexf!"0x1.17p+0", hexf!"0x1.16p+0",
    hexf!"0x1.15p+0", hexf!"0x1.14p+0", hexf!"0x1.13p+0", hexf!"0x1.12p+0", hexf!"0x1.1p+0",
    hexf!"0x1.0fp+0", hexf!"0x1.0ep+0", hexf!"0x1.0dp+0", hexf!"0x1.0cp+0", hexf!"0x1.0bp+0",
    hexf!"0x1.0ap+0", hexf!"0x1.09p+0", hexf!"0x1.08p+0", hexf!"0x1.07p+0", hexf!"0x1.06p+0",
    hexf!"0x1.05p+0", hexf!"0x1.04p+0", hexf!"0x1.03p+0", hexf!"0x1.02p+0", hexf!"0x1.00p+0",
    hexf!"0x1.00p+0", hexf!"0x1.fdp-1", hexf!"0x1.fbp-1", hexf!"0x1.f9p-1", hexf!"0x1.f7p-1",
    hexf!"0x1.f5p-1", hexf!"0x1.f3p-1", hexf!"0x1.f1p-1", hexf!"0x1.fp-1", hexf!"0x1.eep-1",
    hexf!"0x1.ecp-1", hexf!"0x1.eap-1", hexf!"0x1.e8p-1", hexf!"0x1.e6p-1", hexf!"0x1.e5p-1",
    hexf!"0x1.e3p-1", hexf!"0x1.e1p-1", hexf!"0x1.dfp-1", hexf!"0x1.ddp-1", hexf!"0x1.dcp-1",
    hexf!"0x1.dap-1", hexf!"0x1.d8p-1", hexf!"0x1.d7p-1", hexf!"0x1.d5p-1", hexf!"0x1.d3p-1",
    hexf!"0x1.d2p-1", hexf!"0x1.dp-1", hexf!"0x1.cep-1", hexf!"0x1.cdp-1", hexf!"0x1.cbp-1",
    hexf!"0x1.c9p-1", hexf!"0x1.c8p-1", hexf!"0x1.c6p-1", hexf!"0x1.c5p-1", hexf!"0x1.c3p-1",
    hexf!"0x1.c2p-1", hexf!"0x1.cp-1", hexf!"0x1.bfp-1", hexf!"0x1.bdp-1", hexf!"0x1.bcp-1",
    hexf!"0x1.bap-1", hexf!"0x1.b9p-1", hexf!"0x1.b7p-1", hexf!"0x1.b6p-1", hexf!"0x1.b4p-1",
    hexf!"0x1.b3p-1", hexf!"0x1.b1p-1", hexf!"0x1.bp-1", hexf!"0x1.aep-1", hexf!"0x1.adp-1",
    hexf!"0x1.acp-1", hexf!"0x1.aap-1", hexf!"0x1.a9p-1", hexf!"0x1.a7p-1", hexf!"0x1.a6p-1",
    hexf!"0x1.a5p-1", hexf!"0x1.a3p-1", hexf!"0x1.a2p-1", hexf!"0x1.a1p-1", hexf!"0x1.9fp-1",
    hexf!"0x1.9ep-1", hexf!"0x1.9dp-1", hexf!"0x1.9cp-1", hexf!"0x1.9ap-1", hexf!"0x1.99p-1",
    hexf!"0x1.98p-1", hexf!"0x1.96p-1", hexf!"0x1.95p-1", hexf!"0x1.94p-1", hexf!"0x1.93p-1",
    hexf!"0x1.91p-1", hexf!"0x1.9p-1", hexf!"0x1.8fp-1", hexf!"0x1.8ep-1", hexf!"0x1.8dp-1",
    hexf!"0x1.8bp-1", hexf!"0x1.8ap-1", hexf!"0x1.89p-1", hexf!"0x1.88p-1", hexf!"0x1.87p-1",
    hexf!"0x1.86p-1", hexf!"0x1.84p-1", hexf!"0x1.83p-1", hexf!"0x1.82p-1", hexf!"0x1.81p-1",
    hexf!"0x1.8p-1", hexf!"0x1.7fp-1", hexf!"0x1.7ep-1", hexf!"0x1.7cp-1", hexf!"0x1.7bp-1",
    hexf!"0x1.7ap-1", hexf!"0x1.79p-1", hexf!"0x1.78p-1", hexf!"0x1.77p-1", hexf!"0x1.76p-1",
    hexf!"0x1.75p-1", hexf!"0x1.74p-1", hexf!"0x1.73p-1", hexf!"0x1.72p-1", hexf!"0x1.71p-1",
    hexf!"0x1.7p-1", hexf!"0x1.6fp-1", hexf!"0x1.6ep-1", hexf!"0x1.6dp-1", hexf!"0x1.6cp-1",
    hexf!"0x1.6bp-1", hexf!"0x1.6ap-1"]⟩

/-- `{h, l}` with `h + l ≈ -log _INVERSE[i]` (`_LOG_INV`). -/
@[expose] public def logInv : FloatArray := ⟨#[
    hexf!"-0x1.5ff3070a79p-2", hexf!"-0x1.e9e439f105039p-45", hexf!"-0x1.5a42ab0f4dp-2",
    hexf!"0x1.e63af2df7ba69p-50", hexf!"-0x1.548a2c3addp-2", hexf!"-0x1.3167e63081cf7p-45",
    hexf!"-0x1.4ec97326p-2", hexf!"-0x1.34d7aaf04d104p-45", hexf!"-0x1.4900680401p-2",
    hexf!"0x1.8bccffe1a0f8cp-44", hexf!"-0x1.432ef2a04fp-2", hexf!"0x1.fb129931715adp-44",
    hexf!"-0x1.404308686ap-2", hexf!"-0x1.f8ef43049f7d3p-44", hexf!"-0x1.3a64c55694p-2",
    hexf!"-0x1.7a71cbcd735dp-44", hexf!"-0x1.347dd9a988p-2", hexf!"0x1.5594dd4c58092p-45",
    hexf!"-0x1.2e8e2bae12p-2", hexf!"0x1.67b1e99b72bd8p-45", hexf!"-0x1.2895a13de8p-2",
    hexf!"-0x1.a8d7ad24c13fp-44", hexf!"-0x1.22941fbcf8p-2", hexf!"0x1.a6976f5eb0963p-44",
    hexf!"-0x1.1f8ff9e48ap-2", hexf!"-0x1.7946c040cbe77p-45", hexf!"-0x1.1980d2dd42p-2",
    hexf!"-0x1.b7b3a7a361c9ap-45", hexf!"-0x1.136870293bp-2", hexf!"0x1.d3e8499d67123p-44",
    hexf!"-0x1.1058bf9ae5p-2", hexf!"0x1.4ab9d817d52cdp-44", hexf!"-0x1.0a324e2739p-2",
    hexf!"-0x1.c6bee7ef4030ep-47", hexf!"-0x1.0402594b4dp-2", hexf!"-0x1.036b89ef42d7fp-48",
    hexf!"-0x1.fb9186d5e4p-3", hexf!"0x1.d572aab993c87p-47", hexf!"-0x1.f550a564b8p-3",
    hexf!"0x1.323e3a09202fep-45", hexf!"-0x1.e8c0252aa6p-3", hexf!"0x1.6805b80e8e6ffp-45",
    hexf!"-0x1.e27076e2bp-3", hexf!"0x1.a342c2af0003cp-44", hexf!"-0x1.d5c216b4fcp-3",
    hexf!"0x1.1ba91bbca681bp-45", hexf!"-0x1.c8ff7c79aap-3", hexf!"0x1.7794f689f8434p-45",
    hexf!"-0x1.c2968558c2p-3", hexf!"0x1.cfd73dee38a4p-45", hexf!"-0x1.b5b519e8fcp-3",
    hexf!"0x1.4b722ec011f31p-44", hexf!"-0x1.af3c94e80cp-3", hexf!"0x1.a4e633fcd9066p-52",
    hexf!"-0x1.a23bc1fe2cp-3", hexf!"0x1.539cd91dc9f0bp-44", hexf!"-0x1.9bb362e7ep-3",
    hexf!"0x1.1f2a8a1ce0ffcp-45", hexf!"-0x1.8e928de886p-3", hexf!"-0x1.a8154b13d72d5p-44",
    hexf!"-0x1.87fa06520cp-3", hexf!"-0x1.22120401202fcp-44", hexf!"-0x1.7ab890210ep-3",
    hexf!"0x1.bdb9072534a58p-45", hexf!"-0x1.740f8f5404p-3", hexf!"0x1.0b66c99018aa1p-44",
    hexf!"-0x1.6d60fe719ep-3", hexf!"0x1.bc6e557134767p-44", hexf!"-0x1.5ff3070a7ap-3",
    hexf!"0x1.8586f183bebf2p-44", hexf!"-0x1.59338d9982p-3", hexf!"-0x1.0ba68b7555d4ap-48",
    hexf!"-0x1.4ba36f39a6p-3", hexf!"0x1.4354bb3f219e5p-44", hexf!"-0x1.44d2b6ccb8p-3",
    hexf!"0x1.70cc16135783cp-46", hexf!"-0x1.3dfc2b0eccp-3", hexf!"-0x1.8a72a62b8c13fp-45",
    hexf!"-0x1.303d718e48p-3", hexf!"0x1.680b5ce3ecb05p-50", hexf!"-0x1.29552f82p-3",
    hexf!"0x1.5b967f4471dfcp-44", hexf!"-0x1.2266f190a6p-3", hexf!"0x1.4d20ab840e7f6p-45",
    hexf!"-0x1.1478584674p-3", hexf!"-0x1.563451027c75p-46", hexf!"-0x1.0d77e7cd08p-3",
    hexf!"-0x1.cb2cd2ee2f482p-44", hexf!"-0x1.0671512ca6p-3", hexf!"0x1.a47579cdc0a3dp-45",
    hexf!"-0x1.f0a30c0118p-4", hexf!"0x1.d599e83368e91p-44", hexf!"-0x1.e27076e2bp-4",
    hexf!"0x1.a342c2af0003cp-45", hexf!"-0x1.d4313d66ccp-4", hexf!"0x1.9454379135713p-45",
    hexf!"-0x1.c5e548f5bcp-4", hexf!"-0x1.d0c57585fbe06p-46", hexf!"-0x1.a926d3a4acp-4",
    hexf!"-0x1.563650bd22a9cp-44", hexf!"-0x1.9ab4246204p-4", hexf!"0x1.8a64826787061p-45",
    hexf!"-0x1.8c345d6318p-4", hexf!"-0x1.b20f5acb42a66p-44", hexf!"-0x1.7da766d7bp-4",
    hexf!"-0x1.2cc844480c89bp-44", hexf!"-0x1.60658a9374p-4", hexf!"-0x1.0c3b1dee9c4f8p-44",
    hexf!"-0x1.51b073f06p-4", hexf!"-0x1.83f69278e686ap-44", hexf!"-0x1.42edcbea64p-4",
    hexf!"-0x1.bc0eeea7c9acdp-46", hexf!"-0x1.341d7961bcp-4", hexf!"-0x1.1d0929983761p-44",
    hexf!"-0x1.253f62f0ap-4", hexf!"-0x1.416f8fb69a701p-44", hexf!"-0x1.16536eea38p-4",
    hexf!"0x1.47c5e768fa309p-46", hexf!"-0x1.f0a30c0118p-5", hexf!"0x1.d599e83368e91p-45",
    hexf!"-0x1.d276b8adbp-5", hexf!"-0x1.6a423c78a64bp-46", hexf!"-0x1.b42dd71198p-5",
    hexf!"0x1.c827ae5d6704cp-46", hexf!"-0x1.95c830ec9p-5", hexf!"0x1.c148297c5feb8p-45",
    hexf!"-0x1.77458f633p-5", hexf!"0x1.181dce586af09p-44", hexf!"-0x1.58a5bafc9p-5",
    hexf!"0x1.b2b739570ad39p-45", hexf!"-0x1.39e87b9fe8p-5", hexf!"-0x1.eafd480ad9015p-44",
    hexf!"-0x1.1b0d98924p-5", hexf!"0x1.3401e9ae889bbp-44", hexf!"-0x1.f829b0e78p-6",
    hexf!"-0x1.980267c7e09e4p-45", hexf!"-0x1.b9fc027bp-6", hexf!"0x1.b9a010ae6922ap-44",
    hexf!"-0x1.7b91b07d6p-6", hexf!"0x1.3b955b602ace4p-44", hexf!"-0x1.3cea44347p-6",
    hexf!"0x1.6a2c432d6a40bp-44", hexf!"-0x1.fc0a8b0fcp-7", hexf!"-0x1.f1e7cf6d3a69cp-50",
    hexf!"-0x1.7dc475f82p-7", hexf!"0x1.eb1245b5da1f5p-44", hexf!"-0x1.fe02a6b1p-8",
    hexf!"-0x1.9e23f0dda40e4p-46", hexf!"0x0.0p+0", hexf!"0x0.0p+0",
    hexf!"0x0.0p+0", hexf!"0x0.0p+0", hexf!"0x1.812121458p-8",
    hexf!"0x1.ad50382973f27p-46", hexf!"0x1.41929f968p-7", hexf!"0x1.977c755d01368p-46",
    hexf!"0x1.c317384c8p-7", hexf!"-0x1.41f33fcefb9fep-44", hexf!"0x1.228fb1feap-6",
    hexf!"0x1.713e3284991fep-45", hexf!"0x1.63d617869p-6", hexf!"0x1.7abf389596542p-47",
    hexf!"0x1.a55f548c6p-6", hexf!"-0x1.de0709f2d03c9p-45", hexf!"0x1.e72bf2814p-6",
    hexf!"-0x1.8d75149774d47p-45", hexf!"0x1.0415d89e78p-5", hexf!"-0x1.dddc7f461c516p-44",
    hexf!"0x1.252f32f8dp-5", hexf!"0x1.83e9ae021b67bp-45", hexf!"0x1.466aed42ep-5",
    hexf!"-0x1.c167375bdfd28p-45", hexf!"0x1.67c94f2d48p-5", hexf!"0x1.dac20827cca0cp-44",
    hexf!"0x1.894aa149f8p-5", hexf!"0x1.9a19a8be97661p-44", hexf!"0x1.aaef2d0fbp-5",
    hexf!"0x1.0fc1a353bb42ep-45", hexf!"0x1.bbcebfc69p-5", hexf!"-0x1.7bf868c317c2ap-46",
    hexf!"0x1.dda8adc68p-5", hexf!"-0x1.1b1ac64d9e42fp-45", hexf!"0x1.ffa6911ab8p-5",
    hexf!"0x1.3008c98381a8fp-45", hexf!"0x1.10e45b3cbp-4", hexf!"-0x1.7cf69284a3465p-44",
    hexf!"0x1.2207b5c784p-4", hexf!"0x1.49d8cfc10c7bfp-44", hexf!"0x1.2aa04a447p-4",
    hexf!"0x1.7a48ba8b1cb41p-44", hexf!"0x1.3bdf5a7d2p-4", hexf!"-0x1.19bd0ad125895p-44",
    hexf!"0x1.4d3115d208p-4", hexf!"-0x1.53a2582f4e1efp-48", hexf!"0x1.55e10050ep-4",
    hexf!"0x1.c1d740c53c72ep-47", hexf!"0x1.674f089364p-4", hexf!"0x1.a79994c9d3302p-44",
    hexf!"0x1.78d02263d8p-4", hexf!"0x1.69b5794b69fb7p-47", hexf!"0x1.8197e2f41p-4",
    hexf!"-0x1.c0fe460d20041p-44", hexf!"0x1.9335e5d594p-4", hexf!"0x1.3115c3abd47dap-45",
    hexf!"0x1.a4e7640b1cp-4", hexf!"-0x1.e42b6b94407c8p-47", hexf!"0x1.adc77ee5bp-4",
    hexf!"-0x1.573b209c31904p-44", hexf!"0x1.bf968769fcp-4", hexf!"0x1.4218c8d824283p-45",
    hexf!"0x1.d179788218p-4", hexf!"0x1.36433b5efbeedp-44", hexf!"0x1.da72763844p-4",
    hexf!"0x1.a89401fa71733p-46", hexf!"0x1.ec739830ap-4", hexf!"0x1.11fcba80cdd1p-44",
    hexf!"0x1.f57bc7d9p-4", hexf!"0x1.76a6c9ea8b04ep-46", hexf!"0x1.03cdc0a51ep-3",
    hexf!"0x1.81a9cf169fc5cp-44", hexf!"0x1.08598b59e4p-3", hexf!"-0x1.7e5dd7009902cp-45",
    hexf!"0x1.1178e8227ep-3", hexf!"0x1.1ef78ce2d07f2p-45", hexf!"0x1.160c8024b2p-3",
    hexf!"0x1.ec2d2a9009e3dp-45", hexf!"0x1.1f3b925f26p-3", hexf!"-0x1.5f74e9b083633p-46",
    hexf!"0x1.23d712a49cp-3", hexf!"0x1.00d238fd3df5cp-46", hexf!"0x1.2d1610c868p-3",
    hexf!"0x1.39d6ccb81b4a1p-47", hexf!"0x1.31b994d3a4p-3", hexf!"0x1.f098ee3a5081p-44",
    hexf!"0x1.3b08b6758p-3", hexf!"-0x1.aade8f29320fbp-44", hexf!"0x1.3fb45a5992p-3",
    hexf!"0x1.19713c0cae559p-44", hexf!"0x1.4913d8333cp-3", hexf!"-0x1.53e43558124c4p-44",
    hexf!"0x1.4dc7b897bcp-3", hexf!"0x1.c79b60ae1ff0fp-47", hexf!"0x1.5737cc9018p-3",
    hexf!"0x1.9baa7a6b887f6p-44", hexf!"0x1.5bf406b544p-3", hexf!"-0x1.27023eb68981cp-46",
    hexf!"0x1.6574ebe8c2p-3", hexf!"-0x1.98c1d34f0f462p-44", hexf!"0x1.6a399dabbep-3",
    hexf!"-0x1.8f934e66a15a6p-44", hexf!"0x1.6f0128b756p-3", hexf!"0x1.577390d31ef0fp-44",
    hexf!"0x1.7898d85444p-3", hexf!"0x1.8e67be3dbaf3fp-44", hexf!"0x1.7d6903caf6p-3",
    hexf!"-0x1.4c06b17c301d7p-45", hexf!"0x1.871213750ep-3", hexf!"0x1.328eb42f9af75p-44",
    hexf!"0x1.8beafeb39p-3", hexf!"-0x1.73d54aae92cd1p-47", hexf!"0x1.90c6db9fccp-3",
    hexf!"-0x1.935f57718d7cap-46", hexf!"0x1.9a8778debap-3", hexf!"0x1.470fa3efec39p-44",
    hexf!"0x1.9f6c40708ap-3", hexf!"-0x1.337d94bcd3f43p-44", hexf!"0x1.a454082e6ap-3",
    hexf!"0x1.60a77c81f7171p-44", hexf!"0x1.ae2ca6f672p-3", hexf!"0x1.7a8d5ae54f55p-44",
    hexf!"0x1.b31d8575bcp-3", hexf!"0x1.c794e562a63cbp-44", hexf!"0x1.b811730b82p-3",
    hexf!"0x1.e90683b9cd768p-46", hexf!"0x1.bd087383bep-3", hexf!"-0x1.d4bc4595412b6p-45",
    hexf!"0x1.c6ffbc6fp-3", hexf!"0x1.ee138d3a69d43p-44", hexf!"0x1.cc000c9db4p-3",
    hexf!"-0x1.d6d585d57aff9p-46", hexf!"0x1.d1037f2656p-3", hexf!"-0x1.84a7e75b6f6e4p-47",
    hexf!"0x1.db13db0d48p-3", hexf!"0x1.2806a847527e6p-44", hexf!"0x1.e020cc6236p-3",
    hexf!"-0x1.52b00adb91424p-45", hexf!"0x1.e530effe72p-3", hexf!"-0x1.fdbdbb13f7c18p-44",
    hexf!"0x1.ea4449f04ap-3", hexf!"0x1.5e91663732a36p-44", hexf!"0x1.f474b134ep-3",
    hexf!"-0x1.bae49f1df7b5ep-44", hexf!"0x1.f991c6cb3cp-3", hexf!"-0x1.90d04cd7cc834p-44",
    hexf!"0x1.feb2233eap-3", hexf!"0x1.f3418de00938bp-45", hexf!"0x1.01eae5626cp-2",
    hexf!"0x1.a43dcfade85aep-44", hexf!"0x1.047e60cde8p-2", hexf!"0x1.dbdf10d397f3cp-45",
    hexf!"0x1.09aa572e6cp-2", hexf!"0x1.b50a1e1734342p-44", hexf!"0x1.0c42d67616p-2",
    hexf!"0x1.7188b163ceae9p-45", hexf!"0x1.0edd060b78p-2", hexf!"0x1.019b52d8435f5p-47",
    hexf!"0x1.1178e8227ep-2", hexf!"0x1.1ef78ce2d07f2p-44", hexf!"0x1.14167ef367p-2",
    hexf!"0x1.e0c07824daaf5p-44", hexf!"0x1.16b5ccbadp-2", hexf!"-0x1.23299042d74bfp-44",
    hexf!"0x1.1bf99635a7p-2", hexf!"-0x1.1ac89575c2125p-44", hexf!"0x1.1e9e16788ap-2",
    hexf!"-0x1.82eaed3c8b65ep-44", hexf!"0x1.214456d0ecp-2", hexf!"-0x1.caf0428b728a3p-44",
    hexf!"0x1.23ec5991ecp-2", hexf!"-0x1.6dbe448a2e522p-44", hexf!"0x1.269621134ep-2",
    hexf!"-0x1.1b61f10522625p-44", hexf!"0x1.2941afb187p-2", hexf!"-0x1.210c2b730e28bp-44",
    hexf!"0x1.2bef07cdc9p-2", hexf!"0x1.a9cfa4a5004f4p-45", hexf!"0x1.314f1e1d36p-2",
    hexf!"-0x1.8e27ad3213cb8p-45", hexf!"0x1.3401e12aedp-2", hexf!"-0x1.17c73556e291dp-44",
    hexf!"0x1.36b6776be1p-2", hexf!"0x1.16ecdb0f177c8p-46", hexf!"0x1.396ce359bcp-2",
    hexf!"-0x1.5839c5663663dp-47", hexf!"0x1.3c25277333p-2", hexf!"0x1.83b54b606bd5cp-46",
    hexf!"0x1.3edf463c17p-2", hexf!"-0x1.f067c297f2c3fp-44", hexf!"0x1.419b423d5fp-2",
    hexf!"-0x1.ce379226de3ecp-44", hexf!"0x1.44591e053ap-2", hexf!"-0x1.6e95892923d88p-47",
    hexf!"0x1.4718dc271cp-2", hexf!"0x1.06c18fb4c14c5p-44", hexf!"0x1.49da7f3bccp-2",
    hexf!"0x1.07b334daf4b9ap-44", hexf!"0x1.4c9e09e173p-2", hexf!"-0x1.e20891b0ad8a4p-45",
    hexf!"0x1.4f637ebbaap-2", hexf!"-0x1.fc158cb3124b9p-44", hexf!"0x1.522ae0738ap-2",
    hexf!"0x1.ebe708164c759p-45", hexf!"0x1.54f431b7bep-2", hexf!"0x1.a8954c0910952p-46",
    hexf!"0x1.57bf753c8dp-2", hexf!"0x1.fadedee5d40efp-46", hexf!"0x1.5a8cadbbeep-2",
    hexf!"-0x1.7c79b0af7ecf8p-48", hexf!"0x1.5d5bddf596p-2", hexf!"-0x1.a0b2a08a465dcp-47",
    hexf!"0x1.602d08af09p-2", hexf!"0x1.ebe9176df3f65p-46", hexf!"0x1.630030b3abp-2",
    hexf!"-0x1.db623e731aep-45"]⟩

/-- `2 ^ (i / 2 ^ 6)` as double-doubles, `0 ≤ i < 64` (`T1`). -/
@[expose] public def T1 : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x0p+0", hexf!"0x1.02c9a3e778061p+0",
    hexf!"-0x1.19083535b085dp-56", hexf!"0x1.059b0d3158574p+0", hexf!"0x1.d73e2a475b465p-55",
    hexf!"0x1.0874518759bc8p+0", hexf!"0x1.186be4bb284ffp-57", hexf!"0x1.0b5586cf9890fp+0",
    hexf!"0x1.8a62e4adc610bp-54", hexf!"0x1.0e3ec32d3d1a2p+0", hexf!"0x1.03a1727c57b53p-59",
    hexf!"0x1.11301d0125b51p+0", hexf!"-0x1.6c51039449b3ap-54", hexf!"0x1.1429aaea92dep+0",
    hexf!"-0x1.32fbf9af1369ep-54", hexf!"0x1.172b83c7d517bp+0", hexf!"-0x1.19041b9d78a76p-55",
    hexf!"0x1.1a35beb6fcb75p+0", hexf!"0x1.e5b4c7b4968e4p-55", hexf!"0x1.1d4873168b9aap+0",
    hexf!"0x1.e016e00a2643cp-54", hexf!"0x1.2063b88628cd6p+0", hexf!"0x1.dc775814a8495p-55",
    hexf!"0x1.2387a6e756238p+0", hexf!"0x1.9b07eb6c70573p-54", hexf!"0x1.26b4565e27cddp+0",
    hexf!"0x1.2bd339940e9d9p-55", hexf!"0x1.29e9df51fdee1p+0", hexf!"0x1.612e8afad1255p-55",
    hexf!"0x1.2d285a6e4030bp+0", hexf!"0x1.0024754db41d5p-54", hexf!"0x1.306fe0a31b715p+0",
    hexf!"0x1.6f46ad23182e4p-55", hexf!"0x1.33c08b26416ffp+0", hexf!"0x1.32721843659a6p-54",
    hexf!"0x1.371a7373aa9cbp+0", hexf!"-0x1.63aeabf42eae2p-54", hexf!"0x1.3a7db34e59ff7p+0",
    hexf!"-0x1.5e436d661f5e3p-56", hexf!"0x1.3dea64c123422p+0", hexf!"0x1.ada0911f09ebcp-55",
    hexf!"0x1.4160a21f72e2ap+0", hexf!"-0x1.ef3691c309278p-58", hexf!"0x1.44e086061892dp+0",
    hexf!"0x1.89b7a04ef80dp-59", hexf!"0x1.486a2b5c13cdp+0", hexf!"0x1.3c1a3b69062fp-56",
    hexf!"0x1.4bfdad5362a27p+0", hexf!"0x1.d4397afec42e2p-56", hexf!"0x1.4f9b2769d2ca7p+0",
    hexf!"-0x1.4b309d25957e3p-54", hexf!"0x1.5342b569d4f82p+0", hexf!"-0x1.07abe1db13cadp-55",
    hexf!"0x1.56f4736b527dap+0", hexf!"0x1.9bb2c011d93adp-54", hexf!"0x1.5ab07dd485429p+0",
    hexf!"0x1.6324c054647adp-54", hexf!"0x1.5e76f15ad2148p+0", hexf!"0x1.ba6f93080e65ep-54",
    hexf!"0x1.6247eb03a5585p+0", hexf!"-0x1.383c17e40b497p-54", hexf!"0x1.6623882552225p+0",
    hexf!"-0x1.bb60987591c34p-54", hexf!"0x1.6a09e667f3bcdp+0", hexf!"-0x1.bdd3413b26456p-54",
    hexf!"0x1.6dfb23c651a2fp+0", hexf!"-0x1.bbe3a683c88abp-57", hexf!"0x1.71f75e8ec5f74p+0",
    hexf!"-0x1.16e4786887a99p-55", hexf!"0x1.75feb564267c9p+0", hexf!"-0x1.0245957316dd3p-54",
    hexf!"0x1.7a11473eb0187p+0", hexf!"-0x1.41577ee04992fp-55", hexf!"0x1.7e2f336cf4e62p+0",
    hexf!"0x1.05d02ba15797ep-56", hexf!"0x1.82589994cce13p+0", hexf!"-0x1.d4c1dd41532d8p-54",
    hexf!"0x1.868d99b4492edp+0", hexf!"-0x1.fc6f89bd4f6bap-54", hexf!"0x1.8ace5422aa0dbp+0",
    hexf!"0x1.6e9f156864b27p-54", hexf!"0x1.8f1ae99157736p+0", hexf!"0x1.5cc13a2e3976cp-55",
    hexf!"0x1.93737b0cdc5e5p+0", hexf!"-0x1.75fc781b57ebcp-57", hexf!"0x1.97d829fde4e5p+0",
    hexf!"-0x1.d185b7c1b85d1p-54", hexf!"0x1.9c49182a3f09p+0", hexf!"0x1.c7c46b071f2bep-56",
    hexf!"0x1.a0c667b5de565p+0", hexf!"-0x1.359495d1cd533p-54", hexf!"0x1.a5503b23e255dp+0",
    hexf!"-0x1.d2f6edb8d41e1p-54", hexf!"0x1.a9e6b5579fdbfp+0", hexf!"0x1.0fac90ef7fd31p-54",
    hexf!"0x1.ae89f995ad3adp+0", hexf!"0x1.7a1cd345dcc81p-54", hexf!"0x1.b33a2b84f15fbp+0",
    hexf!"-0x1.2805e3084d708p-57", hexf!"0x1.b7f76f2fb5e47p+0", hexf!"-0x1.5584f7e54ac3bp-56",
    hexf!"0x1.bcc1e904bc1d2p+0", hexf!"0x1.23dd07a2d9e84p-55", hexf!"0x1.c199bdd85529cp+0",
    hexf!"0x1.11065895048ddp-55", hexf!"0x1.c67f12e57d14bp+0", hexf!"0x1.2884dff483cadp-54",
    hexf!"0x1.cb720dcef9069p+0", hexf!"0x1.503cbd1e949dbp-56", hexf!"0x1.d072d4a07897cp+0",
    hexf!"-0x1.cbc3743797a9cp-54", hexf!"0x1.d5818dcfba487p+0", hexf!"0x1.2ed02d75b3707p-55",
    hexf!"0x1.da9e603db3285p+0", hexf!"0x1.c2300696db532p-54", hexf!"0x1.dfc97337b9b5fp+0",
    hexf!"-0x1.1a5cd4f184b5cp-54", hexf!"0x1.e502ee78b3ff6p+0", hexf!"0x1.39e8980a9cc8fp-55",
    hexf!"0x1.ea4afa2a490dap+0", hexf!"-0x1.e9c23179c2893p-54", hexf!"0x1.efa1bee615a27p+0",
    hexf!"0x1.dc7f486a4b6bp-54", hexf!"0x1.f50765b6e454p+0", hexf!"0x1.9d3e12dd8a18bp-54",
    hexf!"0x1.fa7c1819e90d8p+0", hexf!"0x1.74853f3a5931ep-55"]⟩

/-- `2 ^ (i / 2 ^ 12)` as double-doubles, `0 ≤ i < 64` (`T2`). -/
@[expose] public def T2 : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x0p+0", hexf!"0x1.000b175effdc7p+0",
    hexf!"0x1.ae8e38c59c72ap-54", hexf!"0x1.00162f3904052p+0", hexf!"-0x1.7b5d0d58ea8f4p-58",
    hexf!"0x1.0021478e11ce6p+0", hexf!"0x1.4115cb6b16a8ep-54", hexf!"0x1.002c605e2e8cfp+0",
    hexf!"-0x1.d7c96f201bb2fp-55", hexf!"0x1.003779a95f959p+0", hexf!"0x1.84711d4c35e9fp-54",
    hexf!"0x1.0042936faa3d8p+0", hexf!"-0x1.0484245243777p-55", hexf!"0x1.004dadb113dap+0",
    hexf!"-0x1.4b237da2025f9p-54", hexf!"0x1.0058c86da1c0ap+0", hexf!"-0x1.5e00e62d6b30dp-56",
    hexf!"0x1.0063e3a559473p+0", hexf!"0x1.a1d6cedbb9481p-54", hexf!"0x1.006eff583fc3dp+0",
    hexf!"-0x1.4acf197a00142p-54", hexf!"0x1.007a1b865a8cap+0", hexf!"-0x1.eaf2ea42391a5p-57",
    hexf!"0x1.0085382faef83p+0", hexf!"0x1.da93f90835f75p-56", hexf!"0x1.00905554425d4p+0",
    hexf!"-0x1.6a79084ab093cp-55", hexf!"0x1.009b72f41a12bp+0", hexf!"0x1.86364f8fbe8f8p-54",
    hexf!"0x1.00a6910f3b6fdp+0", hexf!"-0x1.82e8e14e3110ep-55", hexf!"0x1.00b1afa5abcbfp+0",
    hexf!"-0x1.4f6b2a7609f71p-55", hexf!"0x1.00bcceb7707ecp+0", hexf!"-0x1.e1a258ea8f71bp-56",
    hexf!"0x1.00c7ee448ee02p+0", hexf!"0x1.4362ca5bc26f1p-56", hexf!"0x1.00d30e4d0c483p+0",
    hexf!"0x1.095a56c919d02p-54", hexf!"0x1.00de2ed0ee0f5p+0", hexf!"-0x1.406ac4e81a645p-57",
    hexf!"0x1.00e94fd0398ep+0", hexf!"0x1.b5a6902767e09p-54", hexf!"0x1.00f4714af41d3p+0",
    hexf!"-0x1.91b2060859321p-54", hexf!"0x1.00ff93412315cp+0", hexf!"0x1.427068ab22306p-55",
    hexf!"0x1.010ab5b2cbd11p+0", hexf!"0x1.c1d0660524e08p-54", hexf!"0x1.0115d89ff3a8bp+0",
    hexf!"-0x1.e7bdfb3204be8p-54", hexf!"0x1.0120fc089ff63p+0", hexf!"0x1.843aa8b9cbbc6p-55",
    hexf!"0x1.012c1fecd613bp+0", hexf!"-0x1.34104ee7edae9p-56", hexf!"0x1.0137444c9b5b5p+0",
    hexf!"-0x1.2b6aeb6176892p-56", hexf!"0x1.01426927f5278p+0", hexf!"0x1.a8cd33b8a1bb3p-56",
    hexf!"0x1.014d8e7ee8d2fp+0", hexf!"0x1.2edc08e5da99ap-56", hexf!"0x1.0158b4517bb88p+0",
    hexf!"0x1.57ba2dc7e0c73p-55", hexf!"0x1.0163da9fb3335p+0", hexf!"0x1.b61299ab8cdb7p-54",
    hexf!"0x1.016f0169949edp+0", hexf!"-0x1.90565902c5f44p-54", hexf!"0x1.017a28af25567p+0",
    hexf!"0x1.70fc41c5c2d53p-55", hexf!"0x1.018550706ab62p+0", hexf!"0x1.4b9a6e145d76cp-54",
    hexf!"0x1.019078ad6a19fp+0", hexf!"-0x1.008eff5142bf9p-56", hexf!"0x1.019ba16628de2p+0",
    hexf!"-0x1.77669f033c7dep-54", hexf!"0x1.01a6ca9aac5f3p+0", hexf!"-0x1.09bb78eeead0ap-54",
    hexf!"0x1.01b1f44af9f9ep+0", hexf!"0x1.371231477ece5p-54", hexf!"0x1.01bd1e77170b4p+0",
    hexf!"0x1.5e7626621eb5bp-56", hexf!"0x1.01c8491f08f08p+0", hexf!"-0x1.bc72b100828a5p-54",
    hexf!"0x1.01d37442d507p+0", hexf!"-0x1.ce39cbbab8bbep-57", hexf!"0x1.01de9fe280ac8p+0",
    hexf!"0x1.16996709da2e2p-55", hexf!"0x1.01e9cbfe113efp+0", hexf!"-0x1.c11f5239bf535p-55",
    hexf!"0x1.01f4f8958c1c6p+0", hexf!"0x1.e1d4eb5edc6b3p-55", hexf!"0x1.020025a8f6a35p+0",
    hexf!"-0x1.afb99946ee3fp-54", hexf!"0x1.020b533856324p+0", hexf!"-0x1.8f06d8a148a32p-54",
    hexf!"0x1.02168143b0281p+0", hexf!"-0x1.2bf310fc54eb6p-55", hexf!"0x1.0221afcb09e3ep+0",
    hexf!"-0x1.c95a035eb4175p-54", hexf!"0x1.022cdece68c4fp+0", hexf!"-0x1.491793e46834dp-54",
    hexf!"0x1.02380e4dd22adp+0", hexf!"-0x1.3e8d0d9c49091p-56", hexf!"0x1.02433e494b755p+0",
    hexf!"-0x1.314aa16278aa3p-54", hexf!"0x1.024e6ec0da046p+0", hexf!"0x1.48daf888e9651p-55",
    hexf!"0x1.02599fb483385p+0", hexf!"0x1.56dc8046821f4p-55", hexf!"0x1.0264d1244c719p+0",
    hexf!"0x1.45b42356b9d47p-54", hexf!"0x1.027003103b10ep+0", hexf!"-0x1.082ef51b61d7ep-56",
    hexf!"0x1.027b357854772p+0", hexf!"0x1.2106ed0920a34p-56", hexf!"0x1.0286685c9e059p+0",
    hexf!"-0x1.fd4cf26ea5d0fp-54", hexf!"0x1.02919bbd1d1d8p+0", hexf!"-0x1.09f8775e78084p-54",
    hexf!"0x1.029ccf99d720ap+0", hexf!"0x1.64cbba902ca27p-58", hexf!"0x1.02a803f2d170dp+0",
    hexf!"0x1.4383ef231d207p-54", hexf!"0x1.02b338c811703p+0", hexf!"0x1.4a47a505b3a47p-54",
    hexf!"0x1.02be6e199c811p+0", hexf!"0x1.e47120223467fp-54"]⟩

/-- Polynomial for `log (1 + z) - z + z ^ 2 / 2` (`P_1`). -/
@[expose] public def P1 : FloatArray := ⟨#[
    hexf!"0x1.5555555555558p-2", hexf!"-0x1.0000000000003p-2", hexf!"0x1.999999981f535p-3",
    hexf!"-0x1.55555553d1eb4p-3", hexf!"0x1.2494526fd4a06p-3", hexf!"-0x1.0001f0c80e8cep-3"]⟩

/-- Polynomial for `exp z` (`Q_1`). -/
@[expose] public def Q1 : FloatArray := ⟨#[
    hexf!"0x1p0", hexf!"0x1p0", hexf!"0x1p-1",
    hexf!"0x1.5555555997996p-3", hexf!"0x1.5555555849d8dp-5"]⟩

/-- First-level inverses (`_INVERSE_2_1`). -/
@[expose] public def inverse21 : Array DInt := #[
    ⟨0xb500000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xb300000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xb100000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xaf00000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xad80000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xab80000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xaa00000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xa800000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xa680000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xa480000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xa300000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xa180000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xa000000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9e80000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9d00000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9b80000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9a00000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9880000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9700000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9580000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9480000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9300000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9180000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x9080000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8f00000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8e00000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8c80000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8b80000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8a80000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8900000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8800000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8700000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8580000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8480000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8380000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8280000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8180000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8000000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8000000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xfd00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfb00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xf900000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xf780000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xf580000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xf380000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xf200000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xf000000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xee80000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xec80000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xeb00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xe900000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xe780000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xe600000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xe480000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xe300000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xe100000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xdf80000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xde00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xdc80000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xdb00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xd980000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xd880000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xd700000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xd580000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xd400000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xd280000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xd180000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xd000000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xce80000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xcd80000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xcc00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xcb00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc980000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc880000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc700000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc600000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc500000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc380000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc280000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc180000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xc000000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xbf00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xbe00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xbd00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xbc00000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xba80000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xb980000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xb880000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xb780000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xb680000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xb580000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xb480000000000000, 0x0000000000000000, -1, 0⟩]

/-- Second-level inverses (`_INVERSE_2_2`). -/
@[expose] public def inverse22 : Array DInt := #[
    ⟨0x8100000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80fc000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80f8000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80f4000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80f0000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80ec000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80e8000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80e4000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80e0000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80dc000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80d8000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80d4000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80d0000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80cc000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80c8000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80c4000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80c0000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80bc000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80b8000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80b4000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80b0000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80ac000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80a8000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80a4000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80a0000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x809c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8098000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8094000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8090000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x808c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8088000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8084000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8080000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x807c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8078000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8074000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8070000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x806c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8068000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8064000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8060000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x805c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8058000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8054000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8050000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x804c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8048000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8044000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8040000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x803c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8038000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8034000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8030000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x802c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8028000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8024000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8020000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x801c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8018000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8014000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8010000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x800c000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8008000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8000000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8000000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0xfff4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffec000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffe4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffdc000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffd4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffcc000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffc4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffbc000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffb4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffac000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xffa4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff9c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff94000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff8c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff84000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff7c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff74000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff6c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff64000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff5c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff54000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff4c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff44000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff3c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff34000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff2c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff24000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff1c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff14000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff0c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xff04000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfefc000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfef4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfeec000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfee4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfedc000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfed4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfecc000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfec4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfebc000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfeb4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfeac000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfea4000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe9c000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe98000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe90000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe88000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe80000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe78000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe70000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe68000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe60000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe58000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe50000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe48000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe40000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe38000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe30000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe28000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe20000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe18000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe10000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe08000000000000, 0x0000000000000000, -1, 0⟩,
    ⟨0xfe00000000000000, 0x0000000000000000, -1, 0⟩]

/-- `-log inverse21[i]` (`_LOG_INV_2_1`). -/
@[expose] public def logInv21 : Array DInt := #[
    ⟨0xb1641795ce3ca97b, 0x7af915300e517391, -2, 1⟩,
    ⟨0xabb3b8ba2ad362a4, 0xd5b6506cc17a01f1, -2, 1⟩,
    ⟨0xa5f2fcabbbc506da, 0x64ca4fb7ec323d73, -2, 1⟩,
    ⟨0xa0218434353f1de8, 0x6093efa632530ac8, -2, 1⟩,
    ⟨0x9bb93315fec2d792, 0xa7589fba0865790e, -2, 1⟩,
    ⟨0x95c981d5c4e924ed, 0x29404f5aa577d6b2, -2, 1⟩,
    ⟨0x914a0fde7bcb2d12, 0x1429ed3aea197a5d, -2, 1⟩,
    ⟨0x8b3ae55d5d30701c, 0xe63eab883717047e, -2, 1⟩,
    ⟨0x86a35abcd5ba5903, 0xec81c3cbd925cccf, -2, 1⟩,
    ⟨0x8073622d6a80e634, 0x6a97009015316071, -2, 1⟩,
    ⟨0xf7856e5ee2c9b290, 0xc6f2a1b84190a7d7, -3, 1⟩,
    ⟨0xee0de5055f63eb06, 0x98a33316df83ba57, -3, 1⟩,
    ⟨0xe47fbe3cd4d10d61, 0x2ec0f797fdcd1257, -3, 1⟩,
    ⟨0xdada8cf47dad2374, 0x4ffb833c3409ee78, -3, 1⟩,
    ⟨0xd11de0ff15ab18c9, 0xb88d83d4cc613f20, -3, 1⟩,
    ⟨0xc74946f4436a0552, 0xc4f5cb531201c0d1, -3, 1⟩,
    ⟨0xbd5c481086c848df, 0x1b596b5030403240, -3, 1⟩,
    ⟨0xb3566a13956a86f6, 0xff1b1e1574d9fd54, -3, 1⟩,
    ⟨0xa9372f1d0da1bd17, 0x200eb71e58cd36de, -3, 1⟩,
    ⟨0x9efe158766314e54, 0xc571827efe892fc4, -3, 1⟩,
    ⟨0x981eb8c723fe97f4, 0xa31c134fb702d432, -3, 1⟩,
    ⟨0x8db956a97b3d0148, 0x3023472cd739f9de, -3, 1⟩,
    ⟨0x8338a89652cb7150, 0xc647eb86498c2ce1, -3, 1⟩,
    ⟨0xf85186008b15330b, 0xe64b8b775997898d, -4, 1⟩,
    ⟨0xe2f2a47ade3a18ae, 0xb0bf7c0b0d8bb4ed, -4, 1⟩,
    ⟨0xd49369d256ab1b28, 0x5e9154e1d5263cd5, -4, 1⟩,
    ⟨0xbed3b36bd8966422, 0x240644d7d9ed08af, -4, 1⟩,
    ⟨0xb032c549ba861d8e, 0xf74e27bc92ce336a, -4, 1⟩,
    ⟨0xa176e5f5323781dd, 0xd4f935996c92e8cc, -4, 1⟩,
    ⟨0x8b29b7751bd70743, 0x12e0b9ee992f236d, -4, 1⟩,
    ⟨0xf85186008b15330b, 0xe64b8b775997898d, -5, 1⟩,
    ⟨0xda16eb88cb8df614, 0x68a63ecfb66e94ac, -5, 1⟩,
    ⟨0xac52dd7e4726a463, 0x547a963a91bb3012, -5, 1⟩,
    ⟨0x8d86cc491ecbfe16, 0x51776453b7e8254d, -5, 1⟩,
    ⟨0xdcfe013d7c8cbfde, 0xa32dbac46f30cfff, -6, 1⟩,
    ⟨0x9e75221a352ba779, 0xa52b7ea62f2198d0, -6, 1⟩,
    ⟨0xbee23afc0853b6e9, 0x289782c20df350a1, -7, 1⟩,
    ⟨0x0000000000000000, 0x0000000000000000, 127, 1⟩,
    ⟨0x0000000000000000, 0x0000000000000000, 127, 1⟩,
    ⟨0xc122451c45155104, 0xb16137f09a002b3c, -7, 0⟩,
    ⟨0xa195492cc06604e6, 0x4a18dff7cdb4ae5c, -6, 0⟩,
    ⟨0xe31e9760a5578c63, 0xf9eb2f284f31c35c, -6, 0⟩,
    ⟨0x8a4f1f2002d46756, 0x5be970314148c645, -5, 0⟩,
    ⟨0xab8ae2601e777722, 0x03b89d7f254f8d4d, -5, 0⟩,
    ⟨0xcd0c3dab9ef3dd1b, 0x13b26f298aa357c8, -5, 0⟩,
    ⟨0xe65b9e6eed965c36, 0xe09f5fe2058d6006, -5, 0⟩,
    ⟨0x842cc5acf1d03445, 0x1fecdfa819b96098, -4, 0⟩,
    ⟨0x9103dae3c2a4ec67, 0xe0863df62ab5671a, -4, 0⟩,
    ⟨0xa242f01edefd6a37, 0x469355b78dc796e3, -4, 0⟩,
    ⟨0xaf4ad26cbc8e5be7, 0x0e8b8b88a14ff0ce, -4, 0⟩,
    ⟨0xc0cbf17a071f80dc, 0xf96ffdf76a147ccc, -4, 0⟩,
    ⟨0xce06196a692a41fb, 0x0be3ccc15326765f, -4, 0⟩,
    ⟨0xdb56446d6ad8deff, 0xa8112e35a60e6375, -4, 0⟩,
    ⟨0xe8bcbc410c9b219d, 0xaf7df76ad29e5b60, -4, 0⟩,
    ⟨0xf639cc185088fe5d, 0x4066e87f2c0f7340, -4, 0⟩,
    ⟨0x842cc5acf1d03445, 0x1fecdfa819b96098, -3, 0⟩,
    ⟨0x8b064012593d85a5, 0x52013c7a80ad089b, -3, 0⟩,
    ⟨0x91eb89524e100d23, 0x8fd3df5c52d67e7b, -3, 0⟩,
    ⟨0x98dcca69d27c263b, 0x8e94203f336fc8c5, -3, 0⟩,
    ⟨0x9fda2d2cc9465c4f, 0x032b9565f5355182, -3, 0⟩,
    ⟨0xa6e3dc4bde0e3cdb, 0x0570ff874170d2a9, -3, 0⟩,
    ⟨0xab9be6480c66ea9e, 0x9ae21fd871b8d27c, -3, 0⟩,
    ⟨0xb2ba75f46099cf8b, 0x2c3c2e77904afa78, -3, 0⟩,
    ⟨0xb9e5c83a7e8a655b, 0xcbffe9661fe72421, -3, 0⟩,
    ⟨0xc11e0b2a8d1e0ddb, 0x9a631e830fd30904, -3, 0⟩,
    ⟨0xc8636dcfe5e6ca0a, 0x88e72835b3292d50, -3, 0⟩,
    ⟨0xcd43bc6f5d51c3e8, 0xfbfb0e3f0fd23074, -3, 0⟩,
    ⟨0xd49f69e456cf1b79, 0x5f53bd2e406e66e7, -3, 0⟩,
    ⟨0xdc08b985c11e9068, 0x3b9cd767c3b1ac53, -3, 0⟩,
    ⟨0xe1014558bfcda3e2, 0x35470a74be1230ec, -3, 0⟩,
    ⟨0xe881bf932af3dac0, 0xc524848e3443e040, -3, 0⟩,
    ⟨0xed89ed86a44a01aa, 0x11d49f96cb88317b, -3, 0⟩,
    ⟨0xf52224f82557a459, 0x8dcca8d7f17fa2a9, -3, 0⟩,
    ⟨0xfa3a589a6f9146d8, 0x388212895529a6fb, -3, 0⟩,
    ⟨0x80f572b1363487b9, 0xf5bd0b5b3479d5f4, -2, 0⟩,
    ⟨0x8389c3026ac3139b, 0x62dda9d2270fa1f4, -2, 0⟩,
    ⟨0x86216b3b0b17188b, 0x163ceae88f720f1e, -2, 0⟩,
    ⟨0x8a0b3f79b3bc180f, 0x049b55ea7d3730d7, -2, 0⟩,
    ⟨0x8cab69dcde17d2f7, 0x3ad1aa142b94f16a, -2, 0⟩,
    ⟨0x8f4f0b3c44cfa2a2, 0x586e9343c9cfdbac, -2, 0⟩,
    ⟨0x934b1089a6dc93c1, 0xdf5bb3b60554e152, -2, 0⟩,
    ⟨0x95f783e6e49a9cfa, 0x4a5004f3ef063313, -2, 0⟩,
    ⟨0x98a78f0e9ae71d85, 0x2cdec34784707839, -2, 0⟩,
    ⟨0x9b5b3bb5f088b766, 0xd878bbe3d392be25, -2, 0⟩,
    ⟨0x9e1293b9998c1daa, 0x5b035eae273a855f, -2, 0⟩,
    ⟨0xa22c8f029cfa45a9, 0xdb5b709e0b69e773, -2, 0⟩,
    ⟨0xa4ed3f9de620f666, 0x9b5e973353638c11, -2, 0⟩,
    ⟨0xa7b1bf5dd4c07d4e, 0x699db68db75e9a7f, -2, 0⟩,
    ⟨0xaa7a18dbdf0d44aa, 0x604884a8dd76d08a, -2, 0⟩,
    ⟨0xad4656ddf6fd070c, 0x9ea10260fe452ba2, -2, 0⟩,
    ⟨0xb0168457848f5f48, 0xbb6f9fb246068d52, -2, 0⟩,
    ⟨0xb2eaac6a67005513, 0xf4b716f6fec8156b, -2, 0⟩]

/-- `-log inverse22[i]` (`_LOG_INV_2_2`). -/
@[expose] public def logInv22 : Array DInt := #[
    ⟨0xff015358833c47e1, 0xbb481c8ee141695a, -8, 1⟩,
    ⟨0xfb0933b732572a6d, 0x214cca3dd1d4796a, -8, 1⟩,
    ⟨0xf710f492711d9d26, 0x0fbc7b38b17b2019, -8, 1⟩,
    ⟨0xf31895e84b1a6be6, 0xb76782b9e88c84cb, -8, 1⟩,
    ⟨0xef2017b6cba9cf9a, 0x2dc85881664025b5, -8, 1⟩,
    ⟨0xeb2779fbfdf96874, 0xce4ab4e678d0ed03, -8, 1⟩,
    ⟨0xe72ebcb5ed08382b, 0xb60585f4c4bb6062, -8, 1⟩,
    ⟨0xe335dfe2a3a69c2b, 0x59bcffe9d5650564, -8, 1⟩,
    ⟨0xdf3ce3802c7647cd, 0x3602021fa93b1e18, -8, 1⟩,
    ⟨0xdb43c78c91ea3e8c, 0x9944002534d09b3d, -8, 1⟩,
    ⟨0xd74a8c05de46ce3a, 0x87aa95782311a277, -8, 1⟩,
    ⟨0xd35130ea1ba18930, 0xb88be10313a1303d, -8, 1⟩,
    ⟨0xcf57b63753e14083, 0xad54bc31433dddba, -8, 1⟩,
    ⟨0xcb5e1beb90bdfe33, 0xe1b7d813e3f825e1, -8, 1⟩,
    ⟨0xc7646204dbc0ff5e, 0x14f8c1be7370f219, -8, 1⟩,
    ⟨0xc36a88813e44ae6a, 0xac27c5a6139cd30c, -8, 1⟩,
    ⟨0xbf708f5ec1749d3c, 0x2d23a0744e00f594, -8, 1⟩,
    ⟨0xbb76769b6e4d7f5c, 0xd235e25fb9644c31, -8, 1⟩,
    ⟨0xb77c3e354d9d242b, 0x361ee0bcb5db0449, -8, 1⟩,
    ⟨0xb381e62a68027106, 0x18660815da3d7963, -8, 1⟩,
    ⟨0xaf876e78c5ed5b77, 0x39c357b6bfdf81b5, -8, 1⟩,
    ⟨0xab8cd71e6f9ee35d, 0x5076c62c951204f6, -8, 1⟩,
    ⟨0xa79220196d290d15, 0x146244d643f7fa2b, -8, 1⟩,
    ⟨0xa3974967c66edba1, 0x62bb0f3208d9a1bb, -8, 1⟩,
    ⟨0x9f9c530783244ad2, 0x7926e92808bd580d, -8, 1⟩,
    ⟨0x9ba13cf6aace496c, 0x4819e620d5fcc068, -8, 1⟩,
    ⟨0x97a6073344c2b34b, 0xdc494943d427214e, -8, 1⟩,
    ⟨0x93aab1bb58284b8b, 0xdf0805c4161e404c, -8, 1⟩,
    ⟨0x8faf3c8cebf6b6a8, 0x2d615caaa0514c3c, -8, 1⟩,
    ⟨0x8bb3a7a606f674a0, 0x85c60c12eca0aedc, -8, 1⟩,
    ⟨0x87b7f304afc0db1a, 0x4c207a522524f8de, -8, 1⟩,
    ⟨0x83bc1ea6ecc00f81, 0x64243e02c6215a4f, -8, 1⟩,
    ⟨0xff805515885e0250, 0x435ab4da6a5bb48d, -9, 1⟩,
    ⟨0xf7882d5c7832c6cc, 0x9e06fc84b6ea5e24, -9, 1⟩,
    ⟨0xef8fc61eb4b74f6e, 0x91ab122ee427cfb5, -9, 1⟩,
    ⟨0xe7971f584945efae, 0x5f832513e3211643, -9, 1⟩,
    ⟨0xdf9e390540da5fbe, 0x5e7b48cfeeb85aa8, -9, 1⟩,
    ⟨0xd7a51321a611b0c1, 0xb36a9f58eb4ccd08, -9, 1⟩,
    ⟨0xcfabada9832a4101, 0x3360751e43c7af35, -9, 1⟩,
    ⟨0xc7b20898e203b01e, 0x6fab78aca91193cb, -9, 1⟩,
    ⟨0xbfb823ebcc1ed344, 0xeb432409cffdad8d, -9, 1⟩,
    ⟨0xb7bdff9e4a9da959, 0x793b5acf3a336462, -9, 1⟩,
    ⟨0xafc39bac66434f27, 0xc3ea2cd93f316b34, -9, 1⟩,
    ⟨0xa7c8f8122773f38d, 0xfc679a28e9d9f212, -9, 1⟩,
    ⟨0x9fce14cb9634cba6, 0xb20f215bd3b58c61, -9, 1⟩,
    ⟨0x97d2f1d4ba2c06f0, 0xd1aacedcefe9d377, -9, 1⟩,
    ⟨0x8fd78f299aa0c375, 0xcbef6fac33691e95, -9, 1⟩,
    ⟨0x87dbecc63e7b01ed, 0xe2f1775134c8da75, -9, 1⟩,
    ⟨0xffc0154d588733c5, 0x3c742a7c76356396, -10, 1⟩,
    ⟨0xefc7d18dd4485b9e, 0xca47c52b7d7ffce2, -10, 1⟩,
    ⟨0xdfcf0e45fbce3e80, 0x7e4cfbd830393b88, -10, 1⟩,
    ⟨0xcfd5cb6dd9ef05dd, 0x7370ae83f9e72748, -10, 1⟩,
    ⟨0xbfdc08fd78c229b9, 0xe6dbb624f9739782, -10, 1⟩,
    ⟨0xafe1c6ece1a058dd, 0x97fa2fd0c9dc723e, -10, 1⟩,
    ⟨0x9fe705341d236102, 0x7199cd06ae5d39b3, -10, 1⟩,
    ⟨0x8febc3cb332616ff, 0x7b6d1248c3e1fd40, -10, 1⟩,
    ⟨0xffe0055455887de0, 0x26828c92649a3a39, -11, 1⟩,
    ⟨0xdfe7839214b4e8ae, 0xda6959f7f0e01bf0, -11, 1⟩,
    ⟨0xbfee023faf0c2480, 0xb47505bfa5a03b06, -11, 1⟩,
    ⟨0x9ff3814d2e4a36b2, 0xa8740b91c95df537, -11, 1⟩,
    ⟨0xfff0015535588833, 0x3c56c598c659c2a3, -12, 1⟩,
    ⟨0xbff7008ff5e0c257, 0x379eba7e6465ff63, -12, 1⟩,
    ⟨0xfff8005551558885, 0xde026e271ee0549d, -13, 1⟩,
    ⟨0x0000000000000000, 0x0000000000000000, 127, 1⟩,
    ⟨0x0000000000000000, 0x0000000000000000, 127, 1⟩,
    ⟨0xc004802401440c26, 0xdfeb485085f6f454, -13, 0⟩,
    ⟨0xa00640535a37a37a, 0x6bc1e20eac8448b4, -12, 0⟩,
    ⟨0xe00c40e4bd6e4efd, 0xc72446cc1bf728bd, -12, 0⟩,
    ⟨0x900a20f319a3e273, 0x569b26aaa485ea5c, -11, 0⟩,
    ⟨0xb00f21bbe3e388ee, 0x5f69768284463b9b, -11, 0⟩,
    ⟨0xd01522dcc4f87991, 0x14d9d76196d8043a, -11, 0⟩,
    ⟨0xf01c2465c5e61b6f, 0x661e135f49a47c40, -11, 0⟩,
    ⟨0x881213337898871e, 0x9a31ba0cbc030353, -10, 0⟩,
    ⟨0x98169478296fad41, 0x7ad1e9c315328f7e, -10, 0⟩,
    ⟨0xa81b9608fc3c50ec, 0xf105b66ec4703ede, -10, 0⟩,
    ⟨0xb82117edf8832797, 0xd6aef30cd312169a, -10, 0⟩,
    ⟨0xc8271a2f2689e388, 0xe6e2acf8f4d4c24a, -10, 0⟩,
    ⟨0xd82d9cd48f574c00, 0x28bb3cd9f2a65fb5, -10, 0⟩,
    ⟨0xe8349fe63cb35564, 0x224a96f5a7471c46, -10, 0⟩,
    ⟨0xf83c236c39273972, 0xd462b63756c87e80, -10, 0⟩,
    ⟨0x842213b747fec7bb, 0x3ff51287882500ed, -9, 0⟩,
    ⟨0x8c2655faa6a1323f, 0x1ab9679b55f78a6b, -9, 0⟩,
    ⟨0x942ad8843ee1a9cd, 0x17e4b7ac6c600cb4, -9, 0⟩,
    ⟨0x9c2f9b581787cf0d, 0xfd1a09c848e3950e, -9, 0⟩,
    ⟨0xa4349e7a37bc21ed, 0x318b2ddd9d0a33b4, -9, 0⟩,
    ⟨0xac39e1eea7080dbc, 0x9dd91e52c79fd070, -9, 0⟩,
    ⟨0xb43f65b96d55f55a, 0x72de1d99ce252efd, -9, 0⟩,
    ⟨0xbc4529de92f13f58, 0xd7bd1d62ef25480d, -9, 0⟩,
    ⟨0xc44b2e6220866227, 0x7f921124f1ecb59e, -9, 0⟩,
    ⟨0xcc5173481f22f03f, 0x271ee1cd6d5cdf9e, -9, 0⟩,
    ⟨0xd457f8949835a44e, 0xfad0cc8b5faea8cc, -9, 0⟩,
    ⟨0xdc5ebe4b958e6d6b, 0xe57a0acb9d5cd4df, -9, 0⟩,
    ⟨0xe465c471215e7b41, 0xc81bb5a8d789f444, -9, 0⟩,
    ⟨0xec6d0b0946384a46, 0x9b1beb40437575f5, -9, 0⟩,
    ⟨0xf47492180f0fafef, 0x7944509046652d99, -9, 0⟩,
    ⟨0xfc7c59a18739e6e7, 0x94e51ebff53a2f15, -9, 0⟩,
    ⟨0x824230d4dd36cda4, 0x8bbc7f765b13ebbe, -8, 0⟩,
    ⟨0x8646551a5a617b6b, 0xf61305ef7390939c, -8, 0⟩,
    ⟨0x8a4a99a34159d69f, 0x3abc32a78afd4b7b, -8, 0⟩,
    ⟨0x8e4efe71988d8426, 0x17596a598cb29436, -8, 0⟩,
    ⟨0x92538387669afa1b, 0x1c890bee9a9d743c, -8, 0⟩,
    ⟨0x965828e6b25185ec, 0xeaafbd07b543145d, -8, 0⟩,
    ⟨0x9a5cee9182b15280, 0x6517bc4112d64b17, -8, 0⟩,
    ⟨0x9e61d489deeb6e53, 0xdb94a1dfd653d3a5, -8, 0⟩,
    ⟨0xa266dad1ce61d1a3, 0x2ada01ce7ed36080, -8, 0⟩,
    ⟨0xa66c016b58a7648c, 0xd3b36c029ea7bb5d, -8, 0⟩,
    ⟨0xaa71485885800538, 0x094c529f32403828, -8, 0⟩,
    ⟨0xae76af9b5ce08dfb, 0xb6b6676248bba139, -8, 0⟩,
    ⟨0xb27c3735e6eedb86, 0x7bdd0c2a9c7a679a, -8, 0⟩,
    ⟨0xb47f0724b1906935, 0x23deb274e953a259, -8, 0⟩,
    ⟨0xb884bf4697559ffa, 0xdae7e343fa859415, -8, 0⟩,
    ⟨0xbc8a97c544fdd5eb, 0x17759bff5c717993, -8, 0⟩,
    ⟨0xc09090a2c35aa070, 0x52e7e4dde874dace, -8, 0⟩,
    ⟨0xc496a9e11b6eb30c, 0xa88971f8277a4d11, -8, 0⟩,
    ⟨0xc89ce382566de587, 0x269de85f0df92588, -8, 0⟩,
    ⟨0xcca33d887dbd3a1a, 0x180d255422c3377c, -8, 0⟩,
    ⟨0xd0a9b7f59af2e3a2, 0x46da70925ee85c05, -8, 0⟩,
    ⟨0xd4b052cbb7d64bcf, 0x37968ceafaf7b453, -8, 0⟩,
    ⟨0xd8b70e0cde601954, 0x5dfba4cfdd38a059, -8, 0⟩,
    ⟨0xdcbde9bb18ba361b, 0x4ae21abe75d5a19b, -8, 0⟩,
    ⟨0xe0c4e5d8713fd576, 0xd3bd4fd98a1e6fe5, -8, 0⟩,
    ⟨0xe4cc0266f27d7a57, 0x33cf7d5ebfb93ad3, -8, 0⟩,
    ⟨0xe8d33f68a730fd7f, 0x2743c805a4928087, -8, 0⟩,
    ⟨0xecda9cdf9a4993ba, 0x005dbeb9795455a5, -8, 0⟩,
    ⟨0xf0e21acdd6e7d412, 0xb6ed80852ae6fd63, -8, 0⟩,
    ⟨0xf4e9b935685dbe0b, 0xf237cff1acb306b3, -8, 0⟩,
    ⟨0xf8f178185a2ebfd9, 0x0d81648249cece4c, -8, 0⟩,
    ⟨0xfcf95778b80fbc98, 0x176cd56887ac7fe9, -8, 0⟩,
    ⟨0x8080abac46f38946, 0x662d417ced007a46, -7, 0⟩]

/-- `2 ^ (i / 2 ^ 6)`, `0 ≤ i < 64` (`T1_2`). -/
@[expose] public def T12 : Array DInt := #[
    ⟨0x8000000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x8164d1f3bc030773, 0x7be56527bd14def5, 0, 0⟩,
    ⟨0x82cd8698ac2ba1d7, 0x3e2a475b46520bff, 0, 0⟩,
    ⟨0x843a28c3acde4046, 0x1af92eca13fd1582, 0, 0⟩,
    ⟨0x85aac367cc487b14, 0xc5c95b8c2154c1b2, 0, 0⟩,
    ⟨0x871f61969e8d1010, 0x3a1727c57b52a956, 0, 0⟩,
    ⟨0x88980e8092da8527, 0x5df8d76c98c67563, 0, 0⟩,
    ⟨0x8a14d575496efd9a, 0x080ca1d92c3680c2, 0, 0⟩,
    ⟨0x8b95c1e3ea8bd6e6, 0xfbe4628758a53c90, 0, 0⟩,
    ⟨0x8d1adf5b7e5ba9e5, 0xb4c7b4968e41ad36, 0, 0⟩,
    ⟨0x8ea4398b45cd53c0, 0x2dc0144c8783d4c6, 0, 0⟩,
    ⟨0x9031dc431466b1dc, 0x775814a8494e87e2, 0, 0⟩,
    ⟨0x91c3d373ab11c336, 0x0fd6d8e0ae5ac9d8, 0, 0⟩,
    ⟨0x935a2b2f13e6e92b, 0xd339940e9d924ee7, 0, 0⟩,
    ⟨0x94f4efa8fef70961, 0x2e8afad12551de54, 0, 0⟩,
    ⟨0x96942d3720185a00, 0x48ea9b683a9c22c5, 0, 0⟩,
    ⟨0x9837f0518db8a96f, 0x46ad23182e42f6f6, 0, 0⟩,
    ⟨0x99e0459320b7fa64, 0xe43086cb34b5fcaf, 0, 0⟩,
    ⟨0x9b8d39b9d54e5538, 0xa2a817a2a3cc3f1f, 0, 0⟩,
    ⟨0x9d3ed9a72cffb750, 0xde494cf050e99b0b, 0, 0⟩,
    ⟨0x9ef5326091a111ad, 0xa0911f09ebb9fdd1, 0, 0⟩,
    ⟨0xa0b0510fb9714fc2, 0x192dc79edb0fd9a9, 0, 0⟩,
    ⟨0xa27043030c496818, 0x9b7a04ef80cfdea8, 0, 0⟩,
    ⟨0xa43515ae09e6809e, 0x0d1db4831781e1ef, 0, 0⟩,
    ⟨0xa5fed6a9b15138ea, 0x1cbd7f621710701b, 0, 0⟩,
    ⟨0xa7cd93b4e9653569, 0x9ec5b4d5039f72af, 0, 0⟩,
    ⟨0xa9a15ab4ea7c0ef8, 0x541e24ec3531fa73, 0, 0⟩,
    ⟨0xab7a39b5a93ed337, 0x658023b2759e0079, 0, 0⟩,
    ⟨0xad583eea42a14ac6, 0x4980a8c8f59a2ec4, 0, 0⟩,
    ⟨0xaf3b78ad690a4374, 0xdf26101ccbb35033, 0, 0⟩,
    ⟨0xb123f581d2ac258f, 0x87d037e96d215d8e, 0, 0⟩,
    ⟨0xb311c412a9112489, 0x3ecf14dc798a519c, 0, 0⟩,
    ⟨0xb504f333f9de6484, 0x597d89b3754abe9f, 0, 0⟩,
    ⟨0xb6fd91e328d17791, 0x07165f0ddd541a5a, 0, 0⟩,
    ⟨0xb8fbaf4762fb9ee9, 0x1b879778566b65a2, 0, 0⟩,
    ⟨0xbaff5ab2133e45fb, 0x74d519d24593838c, 0, 0⟩,
    ⟨0xbd08a39f580c36be, 0xa8811fb66d0faf7a, 0, 0⟩,
    ⟨0xbf1799b67a731082, 0xe815d0abcbf0b851, 0, 0⟩,
    ⟨0xc12c4cca66709456, 0x7c457d59a50087b5, 0, 0⟩,
    ⟨0xc346ccda24976407, 0x20ec856128b83a42, 0, 0⟩,
    ⟨0xc5672a115506dadd, 0x3e2ad0c964dd9f37, 0, 0⟩,
    ⟨0xc78d74c8abb9b15c, 0xc13a2e3976c0277e, 0, 0⟩,
    ⟨0xc9b9bd866e2f27a2, 0x80e1f92a0511697e, 0, 0⟩,
    ⟨0xcbec14fef2727c5c, 0xf4907c8f45ebf6dd, 0, 0⟩,
    ⟨0xce248c151f8480e3, 0xe235838f95f2c6ed, 0, 0⟩,
    ⟨0xd06333daef2b2594, 0xd6d45c6559a4d502, 0, 0⟩,
    ⟨0xd2a81d91f12ae45a, 0x12248e57c3de4028, 0, 0⟩,
    ⟨0xd4f35aabcfedfa1f, 0x5921deffa6262c5b, 0, 0⟩,
    ⟨0xd744fccad69d6af4, 0x39a68bb9902d3fde, 0, 0⟩,
    ⟨0xd99d15c278afd7b5, 0xfe873deca3e12bac, 0, 0⟩,
    ⟨0xdbfbb797daf23755, 0x3d840d5a9e29aa64, 0, 0⟩,
    ⟨0xde60f4825e0e9123, 0xdd07a2d9e8466859, 0, 0⟩,
    ⟨0xe0ccdeec2a94e111, 0x065895048dd333ca, 0, 0⟩,
    ⟨0xe33f8972be8a5a51, 0x09bfe90795980eed, 0, 0⟩,
    ⟨0xe5b906e77c8348a8, 0x1e5e8f4a4edbb0ed, 0, 0⟩,
    ⟨0xe8396a503c4bdc68, 0x791790d0ac70c7de, 0, 0⟩,
    ⟨0xeac0c6e7dd24392e, 0xd02d75b3706e54fb, 0, 0⟩,
    ⟨0xed4f301ed9942b84, 0x600d2db6a64bfb12, 0, 0⟩,
    ⟨0xefe4b99bdcdaf5cb, 0x46561cf6948db913, 0, 0⟩,
    ⟨0xf281773c59ffb139, 0xe8980a9cc8f47a4b, 0, 0⟩,
    ⟨0xf5257d152486cc2c, 0x7b9d0c7aed980fc3, 0, 0⟩,
    ⟨0xf7d0df730ad13bb8, 0xfe90d496d60fb6eb, 0, 0⟩,
    ⟨0xfa83b2db722a033a, 0x7c25bb14315d7fcd, 0, 0⟩,
    ⟨0xfd3e0c0cf486c174, 0x853f3a5931e0ee03, 0, 0⟩]

/-- `2 ^ (i / 2 ^ 12)`, `0 ≤ i < 64` (`T2_2`). -/
@[expose] public def T22 : Array DInt := #[
    ⟨0x8000000000000000, 0x0000000000000000, 0, 0⟩,
    ⟨0x80058baf7fee3b5d, 0x1c718b38e549cb93, 0, 0⟩,
    ⟨0x800b179c82028fd0, 0x945e54e2ae18f2f0, 0, 0⟩,
    ⟨0x8010a3c708e73282, 0x2b96d62d51c15a07, 0, 0⟩,
    ⟨0x8016302f17467628, 0x3690dfe44d11d008, 0, 0⟩,
    ⟨0x801bbcd4afcacb08, 0xe23a986bd3e626f0, 0, 0⟩,
    ⟨0x802149b7d51ebefb, 0x7bdbadbc888aeb29, 0, 0⟩,
    ⟨0x8026d6d889ecfd69, 0xb904bbfb40d3a2b7, 0, 0⟩,
    ⟨0x802c6436d0e04f50, 0xff8ce94a6797b3ce, 0, 0⟩,
    ⟨0x8031f1d2aca39b43, 0xad9db772901d96b6, 0, 0⟩,
    ⟨0x80377fac1fe1e56a, 0x61cd0bffd7cfc683, 0, 0⟩,
    ⟨0x803d0dc32d464f85, 0x43456f71b96affd4, 0, 0⟩,
    ⟨0x80429c17d77c18ed, 0x49fc841afba9c3c6, 0, 0⟩,
    ⟨0x80482aaa212e9e95, 0x86f7b54f6c45c85e, 0, 0⟩,
    ⟨0x804db97a0d095b0c, 0x6c9f1f7d1efcfe68, 0, 0⟩,
    ⟨0x805348879db7e67d, 0x171eb1ceef1d1f28, 0, 0⟩,
    ⟨0x8058d7d2d5e5f6b0, 0x94d589f608ee4aa2, 0, 0⟩,
    ⟨0x805e675bb83f5f0f, 0x2ed38ab8472b2144, 0, 0⟩,
    ⟨0x8063f722477010a1, 0xb1652de1378af1a1, 0, 0⟩,
    ⟨0x8069872686241a12, 0xb4ad9233a0390cad, 0, 0⟩,
    ⟨0x806f17687707a7af, 0xe54ec5f966eb1872, 0, 0⟩,
    ⟨0x8074a7e81cc7036b, 0x4d204ecfc11f4aab, 0, 0⟩,
    ⟨0x807a38a57a0e94dc, 0x9bf3ef4d9be2d1e4, 0, 0⟩,
    ⟨0x807fc9a0918ae142, 0x7068ab2230585d13, 0, 0⟩,
    ⟨0x80855ad965e88b83, 0xa0cc0a49c10ea66b, 0, 0⟩,
    ⟨0x808aec4ff9d45430, 0x84099bf6830f2768, 0, 0⟩,
    ⟨0x80907e044ffb1984, 0x3aa8b9cbbc65a8ab, 0, 0⟩,
    ⟨0x80960ff66b09d765, 0xf7d88c0928ba3947, 0, 0⟩,
    ⟨0x809ba2264dada76a, 0x4a8a4f44bb703db6, 0, 0⟩,
    ⟨0x80a13493fa93c0d4, 0x6699dc50dd96b774, 0, 0⟩,
    ⟨0x80a6c73f74697897, 0x6e0472ed4ccfa2e0, 0, 0⟩,
    ⟨0x80ac5a28bddc4157, 0xba2dc7e0c72e51ba, 0, 0⟩,
    ⟨0x80b1ed4fd999ab6c, 0x25335719b6e6fd20, 0, 0⟩,
    ⟨0x80b780b4ca4f64df, 0x534dfa7417846aa4, 0, 0⟩,
    ⟨0x80bd145792ab3970, 0xfc41c5c2d5336ccc, 0, 0⟩,
    ⟨0x80c2a838355b1297, 0x34dc28baed8f3fde, 0, 0⟩,
    ⟨0x80c83c56b50cf77f, 0xb880575ea03548c1, 0, 0⟩,
    ⟨0x80cdd0b3146f0d11, 0x32c1f98704428c71, 0, 0⟩,
    ⟨0x80d3654d562f95ec, 0x890e222a5eb95372, 0, 0⟩,
    ⟨0x80d8fa257cfcf26e, 0x24628efd9ca9d59b, 0, 0⟩,
    ⟨0x80de8f3b8b85a0af, 0x3b13310f5ad57fb1, 0, 0⟩,
    ⟨0x80e4248f84783c87, 0x1a9dfefaeb616564, 0, 0⟩,
    ⟨0x80e9ba216a837f8c, 0x718d1151d109bf98, 0, 0⟩,
    ⟨0x80ef4ff140564116, 0x996709da2e25f04c, 0, 0⟩,
    ⟨0x80f4e5ff089f763e, 0xe0adc640acaa6b0b, 0, 0⟩,
    ⟨0x80fa7c4ac60e31e1, 0xd4eb5edc6b341283, 0, 0⟩,
    ⟨0x810012d47b51a4a0, 0x8ccd7223820719e3, 0, 0⟩,
    ⟨0x8105a99c2b191ce1, 0xf24ebd6eb9ca4292, 0, 0⟩,
    ⟨0x810b40a1d81406d4, 0x0cef03ab14a66550, 0, 0⟩,
    ⟨0x8110d7e584f1ec6d, 0x4bf94297d1519822, 0, 0⟩,
    ⟨0x81166f673462756d, 0xd0d8372f966cf15e, 0, 0⟩,
    ⟨0x811c0726e9156760, 0xb97931db7b7be2ec, 0, 0⟩,
    ⟨0x81219f24a5baa59d, 0x6abd3b0eab9c7048, 0, 0⟩,
    ⟨0x812737606d023148, 0xdaf888e96508151a, 0, 0⟩,
    ⟨0x812ccfda419c2956, 0xdc8046821f46122e, 0, 0⟩,
    ⟨0x813268922638ca8b, 0x6846ad73a8d9027f, 0, 0⟩,
    ⟨0x813801881d886f7b, 0xe885724f14131287, 0, 0⟩,
    ⟨0x813d9abc2a3b9090, 0x83768490519df895, 0, 0⟩,
    ⟨0x8143342e4f02c405, 0x661b22b45e25de18, 0, 0⟩,
    ⟨0x8148cdde8e8ebdec, 0x0f11430fef78c6ee, 0, 0⟩,
    ⟨0x814e67cceb90502c, 0x99775205944eadc4, 0, 0⟩,
    ⟨0x815401f968b86a87, 0x07de463a40d18261, 0, 0⟩,
    ⟨0x81599c6408b81a94, 0x8f4a0b6748df7960, 0, 0⟩,
    ⟨0x815f370cce408bc8, 0xe2404468cfe5ab9f, 0, 0⟩]

/-- Polynomial for `log (1 + z)` (`P_2`). -/
@[expose] public def P2 : Array DInt := #[
    ⟨0xe38e3954a09e560e, 0x0000000000000000, -4, 0⟩,
    ⟨0x800000399d09d767, 0x0000000000000000, -3, 1⟩,
    ⟨0x9249249249248676, 0x0000000000000000, -3, 0⟩,
    ⟨0xaaaaaaaaaaaa9fdd, 0x0000000000000000, -3, 1⟩,
    ⟨0xcccccccccccccccc, 0xcccdc5fe0ef93b8d, -3, 0⟩,
    ⟨0x8000000000000000, 0x0000600135b960d8, -2, 1⟩,
    ⟨0xaaaaaaaaaaaaaaaa, 0xaaaaaaaaaaa77b5e, -2, 0⟩,
    ⟨0xffffffffffffffff, 0xfffffffffffe33ca, -2, 1⟩,
    ⟨0x8000000000000000, 0x0000000000000000, 0, 0⟩]

/-- Polynomial for `exp z` (`Q_2`). -/
@[expose] public def Q2 : Array DInt := #[
    ⟨0xd00d00cd98416862, 0x0000000000000000, -13, 0⟩,
    ⟨0xb60b60b932146a54, 0x0000000000000000, -10, 0⟩,
    ⟨0x8888888888888897, 0x0000000000000000, -7, 0⟩,
    ⟨0xaaaaaaaaaaaaaaa3, 0x0000000000000000, -5, 0⟩,
    ⟨0xaaaaaaaaaaaaaaaa, 0xaaaaaa6a1e0776ae, -3, 0⟩,
    ⟨0x8000000000000000, 0x0000000c06f3cd29, -1, 0⟩,
    ⟨0x8000000000000000, 0x0000000000000088, 0, 0⟩,
    ⟨0xffffffffffffffff, 0xffffffffffffffd0, -1, 0⟩]

/-- First-level inverses (`_INVERSE_3_1`). -/
@[expose] public def inverse31 : Array QInt := #[
    ⟨0xb5000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xb3000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xb1000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xaf000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xad800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xab800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xaa000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xa8000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xa6800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xa4800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xa3000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xa1800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xa0000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x9e800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x9d000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x9b800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x9a000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x98800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x97000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x95800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x94800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x93000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x91800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x90800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x8f000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x8e000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x8c800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x8b800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x8a800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x89000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x88000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x87000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x85800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x84800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x83800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x82800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x81800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xfd000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfb000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xf9000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xf7800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xf5800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xf3800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xf2000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xf0000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xee800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xec800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xeb000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xe9000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xe7800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xe6000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xe4800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xe3000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xe1000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xdf800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xde000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xdc800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xdb000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xd9800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xd8800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xd7000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xd5800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xd4000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xd2800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xd1800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xd0000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xce800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xcd800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xcc000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xcb000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc9800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc8800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc7000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc6000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc5000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc3800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc2800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc1800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xc0000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xbf000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xbe000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xbd000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xbc000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xba800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xb9800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xb8800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xb7800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xb6800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xb5800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xb4800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩]

/-- Second-level inverses (`_INVERSE_3_2`). -/
@[expose] public def inverse32 : Array QInt := #[
    ⟨0x81000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80fc0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80f80000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80f40000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80f00000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80ec0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80e80000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80e40000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80e00000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80dc0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80d80000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80d40000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80d00000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80cc0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80c80000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80c40000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80c00000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80bc0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80b80000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80b40000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80b00000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80ac0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80a80000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80a40000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80a00000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x809c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80980000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80940000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80900000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x808c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80880000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80840000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80800000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x807c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80780000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80740000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80700000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x806c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80680000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80640000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80600000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x805c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80580000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80540000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80500000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x804c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80480000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80440000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80400000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x803c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80380000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80340000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80300000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x802c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80280000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80240000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80200000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x801c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80180000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80140000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80100000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x800c0000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80080000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0xfff40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffec0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffe40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffdc0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffd40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffcc0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffc40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffbc0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffb40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffac0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xffa40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff9c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff940000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff8c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff840000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff7c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff740000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff6c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff640000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff5c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff540000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff4c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff440000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff3c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff340000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff2c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff240000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff1c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff140000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff0c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xff040000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfefc0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfef40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfeec0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfee40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfedc0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfed40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfecc0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfec40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfebc0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfeb40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfeac0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfea40000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe9c0000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe980000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe900000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe880000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe800000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe780000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe700000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe680000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe600000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe580000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe500000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe480000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe400000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe380000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe300000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe280000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe200000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe180000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe100000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe080000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩,
    ⟨0xfe000000000000000000000000000000,
      0x00000000000000000000000000000000, -1, 0⟩]

/-- `-log inverse31[i]` (`_LOG_INV_3_1`). -/
@[expose] public def logInv31 : Array QInt := #[
    ⟨0xb1641795ce3ca97b7af915300e517391,
      0x362aee92bfa25a801646679ea2568305, -2, 1⟩,
    ⟨0xabb3b8ba2ad362a4d5b6506cc17a01f1,
      0x706866327ef7c050628f2d55f109eac9, -2, 1⟩,
    ⟨0xa5f2fcabbbc506da64ca4fb7ec323d72,
      0xa68b0ce7a5e0a7ead6cad0f0b6c847ef, -2, 1⟩,
    ⟨0xa0218434353f1de86093efa632530ac8,
      0x304fb3b2345b41a9e440d92b32eac488, -2, 1⟩,
    ⟨0x9bb93315fec2d792a7589fba0865790d,
      0x82b75e91fcdfa14e98d12c3138e33333, -2, 1⟩,
    ⟨0x95c981d5c4e924ed29404f5aa577d6b1,
      0xba0ea3f2ae1e1d07758e4ab7f718ea9f, -2, 1⟩,
    ⟨0x914a0fde7bcb2d121429ed3aea197a5d,
      0x355a6f4f0ec5ce8fc4eca5fff76cbf20, -2, 1⟩,
    ⟨0x8b3ae55d5d30701ce63eab883717047e,
      0x0cfa09487833ea698791b8732b281e2f, -2, 1⟩,
    ⟨0x86a35abcd5ba5903ec81c3cbd925cccf,
      0x6a2f869f2c41ea0a261913d1bbc49faf, -2, 1⟩,
    ⟨0x8073622d6a80e6346a97009015316070,
      0x9f1d0d49f7cf8122c0baf08f2dd617cf, -2, 1⟩,
    ⟨0xf7856e5ee2c9b290c6f2a1b84190a7d6,
      0x94261a0e91f0e8f2960d286867d7da8d, -3, 1⟩,
    ⟨0xee0de5055f63eb0698a33316df83ba56,
      0xa28f0225cea42f20c8c87785c07b059d, -3, 1⟩,
    ⟨0xe47fbe3cd4d10d612ec0f797fdcd1257,
      0x1d97a9d046b706c5c3c4cfd592ff1d1b, -3, 1⟩,
    ⟨0xdada8cf47dad23744ffb833c3409ee78,
      0x3713df786be7d79fdfdccbdb9cc5e4fc, -3, 1⟩,
    ⟨0xd11de0ff15ab18c9b88d83d4cc613f1f,
      0x8db36c5996f30e0267caaac70b1e203f, -3, 1⟩,
    ⟨0xc74946f4436a0552c4f5cb531201c0d0,
      0xe377c62941756ddabf31ff26e7952aa7, -3, 1⟩,
    ⟨0xbd5c481086c848df1b596b503040323f,
      0xf0a4a6c408595abb18b2e81de5a7413d, -3, 1⟩,
    ⟨0xb3566a13956a86f6ff1b1e1574d9fd53,
      0xd790e4993973cb210b570c1978023c83, -3, 1⟩,
    ⟨0xa9372f1d0da1bd17200eb71e58cd36de,
      0x631daa222aa1cc5ec53df36a99bd161e, -3, 1⟩,
    ⟨0x9efe158766314e54c571827efe892fc4,
      0x05fb87ab4717a50073890974d65b5cfd, -3, 1⟩,
    ⟨0x981eb8c723fe97f4a31c134fb702d431,
      0xa1267633d7a950a6f1d435478be2e98d, -3, 1⟩,
    ⟨0x8db956a97b3d01483023472cd739f9de,
      0x3f642654cbb04a9b501b839196278b37, -3, 1⟩,
    ⟨0x8338a89652cb7150c647eb86498c2ce1,
      0x6fdaaacd24ed99fc73619b3ac0a2580e, -3, 1⟩,
    ⟨0xf85186008b15330be64b8b775997898d,
      0x3474d3375b5259671851f0a96f698496, -4, 1⟩,
    ⟨0xe2f2a47ade3a18aeb0bf7c0b0d8bb4ec,
      0xb357c6e1bb965608b1f3fb65de3326ac, -4, 1⟩,
    ⟨0xd49369d256ab1b285e9154e1d5263cd4,
      0xfb3f11769cc680ef5588fd21488d3117, -4, 1⟩,
    ⟨0xbed3b36bd8966422240644d7d9ed08ae,
      0x8bd331e0f0163a57ad0c8b665d0ba662, -4, 1⟩,
    ⟨0xb032c549ba861d8ef74e27bc92ce336a,
      0x476c441f8cbfb247b421b4cceddb6dec, -4, 1⟩,
    ⟨0xa176e5f5323781ddd4f935996c92e8cb,
      0xb1ed0cd9e5eb16c4d070037b7a65dbb6, -4, 1⟩,
    ⟨0x8b29b7751bd7074312e0b9ee992f236d,
      0x21482d3342d35569bf365c4132567724, -4, 1⟩,
    ⟨0xf85186008b15330be64b8b775997898d,
      0x3474d3375b5259671851f0a96f698496, -5, 1⟩,
    ⟨0xda16eb88cb8df61468a63ecfb66e94ab,
      0xce26340fc53dc9e77778bea9e4485112, -5, 1⟩,
    ⟨0xac52dd7e4726a463547a963a91bb3012,
      0x6146c24c8704d7749181c8e24fdd9bf3, -5, 1⟩,
    ⟨0x8d86cc491ecbfe1651776453b7e8254d,
      0x1fe3399d400c4228939ae69b03a586bc, -5, 1⟩,
    ⟨0xdcfe013d7c8cbfdea32dbac46f30cffe,
      0xda998fa29b9bb98b121d35ae45b4e2e1, -6, 1⟩,
    ⟨0x9e75221a352ba779a52b7ea62f2198d0,
      0x797189a4ceffb77267b1205aea8ed5f1, -6, 1⟩,
    ⟨0xbee23afc0853b6e9289782c20df350a1,
      0x4943001d3f0647d1907db46b91a9be11, -7, 1⟩,
    ⟨0x00000000000000000000000000000000,
      0x00000000000000000000000000000000, 255, 1⟩,
    ⟨0x00000000000000000000000000000000,
      0x00000000000000000000000000000000, 255, 1⟩,
    ⟨0xc122451c45155104b16137f09a002b3c,
      0x114425f06f494d45e2fa6c6fbca3a43a, -7, 0⟩,
    ⟨0xa195492cc06604e64a18dff7cdb4ae5c,
      0x1b120e15ca3dceb762148cc46c40db43, -6, 0⟩,
    ⟨0xe31e9760a5578c63f9eb2f284f31c35c,
      0x739276a47bc0067f13d3be097b445a02, -6, 0⟩,
    ⟨0x8a4f1f2002d467565be970314148c644,
      0xd7177b23dafc1e7862496477de5b9b70, -5, 0⟩,
    ⟨0xab8ae2601e77772203b89d7f254f8d4d,
      0x7fea49aded4406bdbd68cbc383b2b959, -5, 0⟩,
    ⟨0xcd0c3dab9ef3dd1b13b26f298aa357c8,
      0x307b8ee396d79ef6801ddc72263552e3, -5, 0⟩,
    ⟨0xe65b9e6eed965c36e09f5fe2058d6005,
      0xb58f9a65c1043b41e2faca238c300fa9, -5, 0⟩,
    ⟨0x842cc5acf1d034451fecdfa819b96097,
      0xe362c7f8dd18e5cb2c885ebb0a67bc24, -4, 0⟩,
    ⟨0x9103dae3c2a4ec67e0863df62ab56719,
      0xe0c7d4d12db021b855776e4da79f922a, -4, 0⟩,
    ⟨0xa242f01edefd6a37469355b78dc796e2,
      0xb3c575a2031956ec395fd54d8695b022, -4, 0⟩,
    ⟨0xaf4ad26cbc8e5be70e8b8b88a14ff0cd,
      0x9ad6b7f2deaa8ae647e37e4affafd5a1, -4, 0⟩,
    ⟨0xc0cbf17a071f80dcf96ffdf76a147ccc,
      0x3700761ca4fb5278f6961709acabf991, -4, 0⟩,
    ⟨0xce06196a692a41fb0be3ccc15326765f,
      0x733187c6d6f39bb8e3f54edc6e2e0350, -4, 0⟩,
    ⟨0xdb56446d6ad8deffa8112e35a60e6374,
      0xdd62571dda9ce602e44b58c81d361f18, -4, 0⟩,
    ⟨0xe8bcbc410c9b219daf7df76ad29e5b5f,
      0xe6a09f89133893347de7a2535752b786, -4, 0⟩,
    ⟨0xf639cc185088fe5d4066e87f2c0f733f,
      0x8296a39b875199245a18333a98b0adbc, -4, 0⟩,
    ⟨0x842cc5acf1d034451fecdfa819b96097,
      0xe362c7f8dd18e5cb2c885ebb0a67bc24, -3, 0⟩,
    ⟨0x8b064012593d85a552013c7a80ad089b,
      0x42ada32f6b02af2d88cfab3b8ffc09bc, -3, 0⟩,
    ⟨0x91eb89524e100d238fd3df5c52d67e7b,
      0x2024f18ebc9b8af681f936979eefae26, -3, 0⟩,
    ⟨0x98dcca69d27c263b8e94203f336fc8c4,
      0xcfe4e777e9932f1009ed7ba1820b6ff5, -3, 0⟩,
    ⟨0x9fda2d2cc9465c4f032b9565f5355181,
      0xdc751798a72b3dc956eca518e7d2fe44, -3, 0⟩,
    ⟨0xa6e3dc4bde0e3cdb0570ff874170d2a8,
      0xc7be23c834886156bd706a5a2627f5aa, -3, 0⟩,
    ⟨0xab9be6480c66ea9e9ae21fd871b8d27c,
      0x7851f4e516e5c9bfc1c5a79f56e96b76, -3, 0⟩,
    ⟨0xb2ba75f46099cf8b2c3c2e77904afa78,
      0x077fa400e7e689a330a5f043d61bad59, -3, 0⟩,
    ⟨0xb9e5c83a7e8a655bcbffe9661fe72421,
      0x2096b17331fac5dc7775b110db2591bd, -3, 0⟩,
    ⟨0xc11e0b2a8d1e0ddb9a631e830fd30903,
      0xd59edb68f6b3f63b9ede162ed215bb6b, -3, 0⟩,
    ⟨0xc8636dcfe5e6ca0a88e72835b3292d4f,
      0xd07fb98b088395ee10b2726db3c15971, -3, 0⟩,
    ⟨0xcd43bc6f5d51c3e8fbfb0e3f0fd23074,
      0x435c6598be364fab938d2827ce902e72, -3, 0⟩,
    ⟨0xd49f69e456cf1b795f53bd2e406e66e7,
      0x7188af8f4f45b9ee7ec0d7bfb6b65f0d, -3, 0⟩,
    ⟨0xdc08b985c11e90683b9cd767c3b1ac52,
      0x81fdd139ee15996cdf9da9ae69110ecb, -3, 0⟩,
    ⟨0xe1014558bfcda3e235470a74be1230ec,
      0x7ea4f73313d9cef67a6dd1127f07bf9a, -3, 0⟩,
    ⟨0xe881bf932af3dac0c524848e3443e03f,
      0xc22bd8fede6ee35193f48308bc589a07, -3, 0⟩,
    ⟨0xed89ed86a44a01aa11d49f96cb88317a,
      0xb09cac07eab378a8e6342851611cc8be, -3, 0⟩,
    ⟨0xf52224f82557a4598dcca8d7f17fa2a9,
      0x330d7e7fe8c1c62a18d25c613e0e9a6d, -3, 0⟩,
    ⟨0xfa3a589a6f9146d8388212895529a6fa,
      0x937d820ed16d615e6bf1e0ae92585a10, -3, 0⟩,
    ⟨0x80f572b1363487b9f5bd0b5b3479d5f4,
      0x501b8b4a63fd6f676e9f54a7361289b3, -2, 0⟩,
    ⟨0x8389c3026ac3139b62dda9d2270fa1f4,
      0x29aec44c9ebb0731ee2b9479c54b01fb, -2, 0⟩,
    ⟨0x86216b3b0b17188b163ceae88f720f1d,
      0x9a8ffa0ca490b651815baea454ee87ca, -2, 0⟩,
    ⟨0x8a0b3f79b3bc180f049b55ea7d3730d7,
      0x1f95d048ae9871b6b7eb0007a2dfe5c0, -2, 0⟩,
    ⟨0x8cab69dcde17d2f73ad1aa142b94f169,
      0x82d7e38d0ce7657c800bbe6769b633e0, -2, 0⟩,
    ⟨0x8f4f0b3c44cfa2a2586e9343c9cfdbac,
      0x1fee2e686760d584c0243088b56a6c0f, -2, 0⟩,
    ⟨0x934b1089a6dc93c1df5bb3b60554e151,
      0x87a486e65aa1bcd5ad047f998c197d96, -2, 0⟩,
    ⟨0x95f783e6e49a9cfa4a5004f3ef063312,
      0xcac9f0589aff46a53b2136f4975a446e, -2, 0⟩,
    ⟨0x98a78f0e9ae71d852cdec34784707839,
      0x4861cab8c5ee1c94b0ddc91e9b86138f, -2, 0⟩,
    ⟨0x9b5b3bb5f088b766d878bbe3d392be25,
      0x024f04843d0f8f41d27746bfed0adcfe, -2, 0⟩,
    ⟨0x9e1293b9998c1daa5b035eae273a855e,
      0xf58182e4db06261c73db477d896b83f5, -2, 0⟩,
    ⟨0xa22c8f029cfa45a9db5b709e0b69e773,
      0x5e171935b5381c36930e7dec83978f45, -2, 0⟩,
    ⟨0xa4ed3f9de620f6669b5e973353638c10,
      0xd81763d28db5c039aef301c1c91f3649, -2, 0⟩,
    ⟨0xa7b1bf5dd4c07d4e699db68db75e9a7e,
      0x8e98852150ea76b52d4a158846053fd7, -2, 0⟩,
    ⟨0xaa7a18dbdf0d44aa604884a8dd76d08a,
      0x6c40e044972eeeb28d4e70541a83bec5, -2, 0⟩,
    ⟨0xad4656ddf6fd070c9ea10260fe452ba2,
      0x59b0b64abac9cb0730a999bf35a66756, -2, 0⟩,
    ⟨0xb0168457848f5f48bb6f9fb246068d52,
      0x3e567a3312c2443de963d8ddfd9f7f8b, -2, 0⟩,
    ⟨0xb2eaac6a67005513f4b716f6fec8156b,
      0x2c74b8f4ed61d3941166335bb2b54fe0, -2, 0⟩]

/-- `-log inverse32[i]` (`_LOG_INV_3_2`). -/
@[expose] public def logInv32 : Array QInt := #[
    ⟨0xff015358833c47e1bb481c8ee1416959,
      0xed961f7cd039d43b3813c435abc461e9, -8, 1⟩,
    ⟨0xfb0933b732572a6d214cca3dd1d4796a,
      0x0063275973180916ce33d61e9d12b379, -8, 1⟩,
    ⟨0xf710f492711d9d260fbc7b38b17b2019,
      0x53eb4b80e74f4d9f0ec0f1ece69a0881, -8, 1⟩,
    ⟨0xf31895e84b1a6be6b76782b9e88c84cb,
      0x3765e2cb07bc78421b2970050550b17b, -8, 1⟩,
    ⟨0xef2017b6cba9cf9a2dc85881664025b4,
      0xce96efdd54fdcc41c953aa9864a2c806, -8, 1⟩,
    ⟨0xeb2779fbfdf96874ce4ab4e678d0ed03,
      0x7c9ecdfd8f89db96a637f86e778c350c, -8, 1⟩,
    ⟨0xe72ebcb5ed08382bb60585f4c4bb6062,
      0x1caec15031f4dc54197d0a42fdccbac4, -8, 1⟩,
    ⟨0xe335dfe2a3a69c2b59bcffe9d5650564,
      0x50c342f5fce295a8ac842dc0defcda11, -8, 1⟩,
    ⟨0xdf3ce3802c7647cd3602021fa93b1e18,
      0x4f178f6a8fbb9ca54f07c79076670299, -8, 1⟩,
    ⟨0xdb43c78c91ea3e8c9944002534d09b3d,
      0x2354c6de776e85ab7bfb018bb7288d07, -8, 1⟩,
    ⟨0xd74a8c05de46ce3a87aa95782311a277,
      0x2ba2456733804a7533512ca3a3f6fe2b, -8, 1⟩,
    ⟨0xd35130ea1ba18930b88be10313a1303c,
      0xc17153c5ab3b0225e1f11ff3205d196e, -8, 1⟩,
    ⟨0xcf57b63753e14083ad54bc31433dddba,
      0x3d675807b776c8c350075ac879e03385, -8, 1⟩,
    ⟨0xcb5e1beb90bdfe33e1b7d813e3f825e0,
      0xd24faf76303783f055ff6c2398186fbe, -8, 1⟩,
    ⟨0xc7646204dbc0ff5e14f8c1be7370f218,
      0xb165fd239443b62c237e837cc1f0bdfb, -8, 1⟩,
    ⟨0xc36a88813e44ae6aac27c5a6139cd30c,
      0x3e814a96bc97e05ea2417a23566b2cd7, -8, 1⟩,
    ⟨0xbf708f5ec1749d3c2d23a0744e00f594,
      0x0068f9c68b2e52481d701478d6f6c2b6, -8, 1⟩,
    ⟨0xbb76769b6e4d7f5cd235e25fb9644c30,
      0x869c4dd8468b27de605b72cc1d8025bc, -8, 1⟩,
    ⟨0xb77c3e354d9d242b361ee0bcb5db0449,
      0x0567cab7f031b369d9bec487ee14afeb, -8, 1⟩,
    ⟨0xb381e62a6802710618660815da3d7962,
      0xd14621e31d9f0de18fbb93f3b4e5b10e, -8, 1⟩,
    ⟨0xaf876e78c5ed5b7739c357b6bfdf81b4,
      0xf2591df10cea40d0730872806a501e6e, -8, 1⟩,
    ⟨0xab8cd71e6f9ee35d5076c62c951204f5,
      0xb058f99c8186daa4ae0d7dcbc2a675ab, -8, 1⟩,
    ⟨0xa79220196d290d15146244d643f7fa2a,
      0x90fee0b93d40db31e67bce480f351d7b, -8, 1⟩,
    ⟨0xa3974967c66edba162bb0f3208d9a1ba,
      0xcdd5aab43dfdb4639338ef1dac85e113, -8, 1⟩,
    ⟨0x9f9c530783244ad27926e92808bd580c,
      0x9a874314df180c722272c79abfdb422c, -8, 1⟩,
    ⟨0x9ba13cf6aace496c4819e620d5fcc067,
      0x9066b677760637d4308f6e39ffa6ca4c, -8, 1⟩,
    ⟨0x97a6073344c2b34bdc494943d427214e,
      0x423f0610339ed04b185c41879a1a0e44, -8, 1⟩,
    ⟨0x93aab1bb58284b8bdf0805c4161e404b,
      0xb467a7c6839cc262831c3f31eb48d551, -8, 1⟩,
    ⟨0x8faf3c8cebf6b6a82d615caaa0514c3b,
      0xf729c68cd270f129aab9342f19cba76c, -8, 1⟩,
    ⟨0x8bb3a7a606f674a085c60c12eca0aedb,
      0xa3fb0e5c1d39e0e81dca7781b6e7202f, -8, 1⟩,
    ⟨0x87b7f304afc0db1a4c207a522524f8de,
      0x3d54277ac7f378a6a5d1bbca5392d277, -8, 1⟩,
    ⟨0x83bc1ea6ecc00f8164243e02c6215a4e,
      0xb38c33565546e35c19646b6a5fd02489, -8, 1⟩,
    ⟨0xff805515885e0250435ab4da6a5bb48c,
      0xcd29dd6d72582491ba6e335a1a33227f, -9, 1⟩,
    ⟨0xf7882d5c7832c6cc9e06fc84b6ea5e24,
      0x699801dab452e32896dc3d1e75ba8032, -9, 1⟩,
    ⟨0xef8fc61eb4b74f6e91ab122ee427cfb4,
      0x8862e24ccd48f67895fa76270a5d0366, -9, 1⟩,
    ⟨0xe7971f584945efae5f832513e3211642,
      0xa65998dde4dd76e000bbb102dc658c60, -9, 1⟩,
    ⟨0xdf9e390540da5fbe5e7b48cfeeb85aa7,
      0xbcaca74cb74df3d255bfb0c4fdd76008, -9, 1⟩,
    ⟨0xd7a51321a611b0c1b36a9f58eb4ccd07,
      0x8770a2e82b32cf54c9fdca283fb5d971, -9, 1⟩,
    ⟨0xcfabada9832a41013360751e43c7af35,
      0x5d10db5217ec2ab8c60248447782dce7, -9, 1⟩,
    ⟨0xc7b20898e203b01e6fab78aca91193cb,
      0x5e4d97ba155a9de6cdd79f978d1afd7b, -9, 1⟩,
    ⟨0xbfb823ebcc1ed344eb432409cffdad8d,
      0x568dc2013b32ced672b53615be59209e, -9, 1⟩,
    ⟨0xb7bdff9e4a9da959793b5acf3a336461,
      0x9cffddada1c113a2b54d414e644993a8, -9, 1⟩,
    ⟨0xafc39bac66434f27c3ea2cd93f316b33,
      0xbfcaabcf0318ef9585a480f694e7b857, -9, 1⟩,
    ⟨0xa7c8f8122773f38dfc679a28e9d9f212,
      0x487785d971aec0af61cbdae5b7255821, -9, 1⟩,
    ⟨0x9fce14cb9634cba6b20f215bd3b58c60,
      0xd8ba6eedf272eeb0574dfcf4f87b33e8, -9, 1⟩,
    ⟨0x97d2f1d4ba2c06f0d1aacedcefe9d376,
      0xb21c7fe4cdbc5967d35c35c4241c3714, -9, 1⟩,
    ⟨0x8fd78f299aa0c375cbef6fac33691e95,
      0x466fab846a1e3e70ef6ef4000ffc2f4b, -9, 1⟩,
    ⟨0x87dbecc63e7b01ede2f1775134c8da75,
      0x134f09715ee9c6cf48be7593379645aa, -9, 1⟩,
    ⟨0xffc0154d588733c53c742a7c76356395,
      0xb1d845d134023d8e66ad982559cdd0ce, -10, 1⟩,
    ⟨0xefc7d18dd4485b9eca47c52b7d7ffce2,
      0x13c8ea71e3d8fe308edd8e108ea7f135, -10, 1⟩,
    ⟨0xdfcf0e45fbce3e807e4cfbd830393b87,
      0x83304a61505642d8ceeccccf5069ebf8, -10, 1⟩,
    ⟨0xcfd5cb6dd9ef05dd7370ae83f9e72748,
      0x140f4a016e0c0d285aea5efc41fa18fd, -10, 1⟩,
    ⟨0xbfdc08fd78c229b9e6dbb624f9739781,
      0xbbd85b81581c98f8e1340de77cd6a600, -10, 1⟩,
    ⟨0xafe1c6ece1a058dd97fa2fd0c9dc723d,
      0x998985ef1e4636e0306c5597c846f0b9, -10, 1⟩,
    ⟨0x9fe705341d2361027199cd06ae5d39b3,
      0x067da60b1a110ff914c940c27f248ced, -10, 1⟩,
    ⟨0x8febc3cb332616ff7b6d1248c3e1fd3f,
      0xd8ceb8a313143c9ce1449e20d24508b2, -10, 1⟩,
    ⟨0xffe0055455887de026828c92649a3a38,
      0xc3585d8bbd3ac1b8d315929badc83115, -11, 1⟩,
    ⟨0xdfe7839214b4e8aeda6959f7f0e01bf0,
      0x3ff9151061ec91aa8f307c96ffa40bba, -11, 1⟩,
    ⟨0xbfee023faf0c2480b47505bfa5a03b06,
      0x2b8ff7c8377c90376cd9392c0d17528b, -11, 1⟩,
    ⟨0x9ff3814d2e4a36b2a8740b91c95df537,
      0x5526081fe3d93a563f68c3cd00e45f8b, -11, 1⟩,
    ⟨0xfff00155355888333c56c598c659c2a2,
      0xf5c74f2f07e4f272c451b2e04ebd63ee, -12, 1⟩,
    ⟨0xbff7008ff5e0c257379eba7e6465ff63,
      0x3535a7e74bbb00890937a324b4307d36, -12, 1⟩,
    ⟨0xfff8005551558885de026e271ee0549c,
      0x8cd0b8002d083c9b2e9198222f25f83c, -13, 1⟩,
    ⟨0x00000000000000000000000000000000,
      0x00000000000000000000000000000000, 255, 1⟩,
    ⟨0x00000000000000000000000000000000,
      0x00000000000000000000000000000000, 255, 1⟩,
    ⟨0xc004802401440c26dfeb485085f6f453,
      0xb62f8fe41e621f91274178d2188f9ea7, -13, 0⟩,
    ⟨0xa00640535a37a37a6bc1e20eac8448b4,
      0x0df9f60ec72f70626f190de53deca5e8, -12, 0⟩,
    ⟨0xe00c40e4bd6e4efdc72446cc1bf728bd,
      0x5e7d3be7e456c8a7180e4b0fc869da77, -12, 0⟩,
    ⟨0x900a20f319a3e273569b26aaa485ea5b,
      0xf5e4d6d9243bca812714208ba14d04c8, -11, 0⟩,
    ⟨0xb00f21bbe3e388ee5f69768284463b9b,
      0x018baa187613466f5b94041491764cd7, -11, 0⟩,
    ⟨0xd01522dcc4f8799114d9d76196d8043a,
      0x179e870f7485c2eb7931552a9aec92fb, -11, 0⟩,
    ⟨0xf01c2465c5e61b6f661e135f49a47c40,
      0x42882a135aa4aa8282166812bed98c2d, -11, 0⟩,
    ⟨0x881213337898871e9a31ba0cbc030352,
      0xdc58134f3ce2ed6e6c0826bdc4127939, -10, 0⟩,
    ⟨0x98169478296fad417ad1e9c315328f7d,
      0xcc0b6a758f391573a0bdfad5f77c4a7f, -10, 0⟩,
    ⟨0xa81b9608fc3c50ecf105b66ec4703ede,
      0x76406288c82a0e9cc06e5c3eaccc9b65, -10, 0⟩,
    ⟨0xb82117edf8832797d6aef30cd312169a,
      0x24ed9892618f8da16091c8f53e42724e, -10, 0⟩,
    ⟨0xc8271a2f2689e388e6e2acf8f4d4c249,
      0x830dad0cbcb297de6f8eeb67afc8978d, -10, 0⟩,
    ⟨0xd82d9cd48f574c0028bb3cd9f2a65fb4,
      0x9c8f264a305434a2719267af576b8da7, -10, 0⟩,
    ⟨0xe8349fe63cb35564224a96f5a7471c45,
      0xd39ed746e5b2ba94db742c4b8aeaa82e, -10, 0⟩,
    ⟨0xf83c236c39273972d462b63756c87e80,
      0x157ee3bffb879ef49e384ccad23b6068, -10, 0⟩,
    ⟨0x842213b747fec7bb3ff51287882500ed,
      0x124d4848d57cf1e2ca3575b044a7e9d6, -9, 0⟩,
    ⟨0x8c2655faa6a1323f1ab9679b55f78a6a,
      0x84963a91b59a785cf77577a5e4380677, -9, 0⟩,
    ⟨0x942ad8843ee1a9cd17e4b7ac6c600cb4,
      0x6767118f1a71745b98a85668eda9496f, -9, 0⟩,
    ⟨0x9c2f9b581787cf0dfd1a09c848e3950d,
      0xe0e66fad558345dbd0914651b6655eb2, -9, 0⟩,
    ⟨0xa4349e7a37bc21ed318b2ddd9d0a33b3,
      0x9dd7a4359a20f4ae176ea6faed5bf263, -9, 0⟩,
    ⟨0xac39e1eea7080dbc9dd91e52c79fd070,
      0x184596be172aa3d108a86b1bb367fee8, -9, 0⟩,
    ⟨0xb43f65b96d55f55a72de1d99ce252efd,
      0x149ec47368e2b10fb294ccdf83577dc0, -9, 0⟩,
    ⟨0xbc4529de92f13f58d7bd1d62ef25480d,
      0x7b1a44d708e0875b83a3462cb58566da, -9, 0⟩,
    ⟨0xc44b2e62208662277f921124f1ecb59e,
      0x7696655fbc6715a6b820b79a7e7be96f, -9, 0⟩,
    ⟨0xcc5173481f22f03f271ee1cd6d5cdf9d,
      0x808228274a503b4b3ec027918b227262, -9, 0⟩,
    ⟨0xd457f8949835a44efad0cc8b5faea8cb,
      0xa39dee1517d770f787b62eb6a5071ae6, -9, 0⟩,
    ⟨0xdc5ebe4b958e6d6be57a0acb9d5cd4de,
      0xd926113c7cf9cae42cc6a626c5980669, -9, 0⟩,
    ⟨0xe465c471215e7b41c81bb5a8d789f443,
      0x8c30a4efa2085a91d8416fa14d8a0531, -9, 0⟩,
    ⟨0xec6d0b0946384a469b1beb40437575f4,
      0x86e839aee0bd3623447c2a52014276c5, -9, 0⟩,
    ⟨0xf47492180f0fafef7944509046652d98,
      0xb65fa4f60aca7f764229769700e69546, -9, 0⟩,
    ⟨0xfc7c59a18739e6e794e51ebff53a2f15,
      0x12a476e601733b9fe7eb2f0e037ceedb, -9, 0⟩,
    ⟨0x824230d4dd36cda48bbc7f765b13ebbe,
      0x68772abd1ce3258ce7cf18b488213d56, -8, 0⟩,
    ⟨0x8646551a5a617b6bf61305ef7390939c,
      0x1819673e1d680b663bb660c119045dcb, -8, 0⟩,
    ⟨0x8a4a99a34159d69f3abc32a78afd4b7a,
      0xea68f0383acd9ff4e7d3305627ebab51, -8, 0⟩,
    ⟨0x8e4efe71988d842617596a598cb29436,
      0x3dddd5d01649b409314d41b7d5759903, -8, 0⟩,
    ⟨0x92538387669afa1b1c890bee9a9d743c,
      0x7139a25d67ed976c715b9888be5228e7, -8, 0⟩,
    ⟨0x965828e6b25185eceaafbd07b543145c,
      0xb28914b789a13376c286d314221430a0, -8, 0⟩,
    ⟨0x9a5cee9182b152806517bc4112d64b17,
      0x3e099f46da82a60f5ac8c579eeb8644c, -8, 0⟩,
    ⟨0x9e61d489deeb6e53db94a1dfd653d3a5,
      0x46503739bf42fb2eeabea04e3ce90eed, -8, 0⟩,
    ⟨0xa266dad1ce61d1a32ada01ce7ed3607f,
      0x99d41a958f2925232b08613964628dc6, -8, 0⟩,
    ⟨0xa66c016b58a7648cd3b36c029ea7bb5d,
      0x36f49e73617ad152967313472d10eeee, -8, 0⟩,
    ⟨0xaa71485885800538094c529f32403828,
      0x253f332743a0ff316548b3ed5877119a, -8, 0⟩,
    ⟨0xae76af9b5ce08dfbb6b6676248bba138,
      0xb6c98155115da0b76fcf6732c378b707, -8, 0⟩,
    ⟨0xb27c3735e6eedb867bdd0c2a9c7a679a,
      0x5fb1c32c4c750e98b5b84cc7549d184a, -8, 0⟩,
    ⟨0xb47f0724b190693523deb274e953a258,
      0x990d7e42e0f2ed1be6c4e93f7ba138fe, -8, 0⟩,
    ⟨0xb884bf4697559ffadae7e343fa859415,
      0x5e4e41c1b5e85e4af82d9009ecaad498, -8, 0⟩,
    ⟨0xbc8a97c544fdd5eb17759bff5c717992,
      0x949294749166f218780bea6b173a668d, -8, 0⟩,
    ⟨0xc09090a2c35aa07052e7e4dde874dacd,
      0xa952b40de6b303a646e9f250087d1466, -8, 0⟩,
    ⟨0xc496a9e11b6eb30ca88971f8277a4d10,
      0xcc6e1825f856fe7018193291e2b36381, -8, 0⟩,
    ⟨0xc89ce382566de587269de85f0df92587,
      0xe65771fd08853e310a9b4b0681339900, -8, 0⟩,
    ⟨0xcca33d887dbd3a1a180d255422c3377c,
      0x35564b2dfc6a51ccad4c9d66d29442ba, -8, 0⟩,
    ⟨0xd0a9b7f59af2e3a246da70925ee85c05,
      0x7b96716bbe5fc916949df14f9331856d, -8, 0⟩,
    ⟨0xd4b052cbb7d64bcf37968ceafaf7b452,
      0x866ac7791182f8a4879a1365f37550b8, -8, 0⟩,
    ⟨0xd8b70e0cde6019545dfba4cfdd38a058,
      0xc04093a8c6018f91343b553466b61759, -8, 0⟩,
    ⟨0xdcbde9bb18ba361b4ae21abe75d5a19a,
      0xd62f6d57c561e13549b45337d2f46eb8, -8, 0⟩,
    ⟨0xe0c4e5d8713fd576d3bd4fd98a1e6fe5,
      0x625d637fcaa83aa932bb34856444782c, -8, 0⟩,
    ⟨0xe4cc0266f27d7a5733cf7d5ebfb93ad3,
      0x6a8d8f7f711ab809e15b1d297f6f796c, -8, 0⟩,
    ⟨0xe8d33f68a730fd7f2743c805a4928086,
      0x8923300474737280d02a66f2f0de4bef, -8, 0⟩,
    ⟨0xecda9cdf9a4993ba005dbeb9795455a5,
      0x5b168ca67fe36520af0629427a97e44f, -8, 0⟩,
    ⟨0xf0e21acdd6e7d412b6ed80852ae6fd62,
      0xdfbedfa9caad16a45f822584035372e8, -8, 0⟩,
    ⟨0xf4e9b935685dbe0bf237cff1acb306b3,
      0x08557e05d2318ee05453667bec383296, -8, 0⟩,
    ⟨0xf8f178185a2ebfd90d81648249cece4c,
      0x3f4609735b1102e2295ae12732b36daf, -8, 0⟩,
    ⟨0xfcf95778b80fbc98176cd56887ac7fe8,
      0xaa02e8447626768d553f90bb90928bc4, -8, 0⟩,
    ⟨0x8080abac46f38946662d417ced007a45,
      0xc0be1062bd88c8e8e925964e76028722, -7, 0⟩]

/-- `2 ^ (i / 2 ^ 6)`, `0 ≤ i < 64` (`T1_3`). -/
@[expose] public def T13 : Array QInt := #[
    ⟨0x80000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x8164d1f3bc0307737be56527bd14def4,
      0x9eb851655e2e5c4dd08075ac1f200e4c, 0, 0⟩,
    ⟨0x82cd8698ac2ba1d73e2a475b46520bff,
      0x29f1a4afbefa5d7c2502f15067378a17, 0, 0⟩,
    ⟨0x843a28c3acde40461af92eca13fd1582,
      0x0d96b414ec4c9d06806bddad09d9c4a3, 0, 0⟩,
    ⟨0x85aac367cc487b14c5c95b8c2154c1b2,
      0x148a0459e75851515d42b362af1ee859, 0, 0⟩,
    ⟨0x871f61969e8d10103a1727c57b52a956,
      0x259ac58894f4fcb35229a7352c9b247b, 0, 0⟩,
    ⟨0x88980e8092da85275df8d76c98c67562,
      0xe623d58b3772ba138bc3587fb118c94d, 0, 0⟩,
    ⟨0x8a14d575496efd9a080ca1d92c3680c2,
      0x259c4df53d76e910e9c32d22e935007d, 0, 0⟩,
    ⟨0x8b95c1e3ea8bd6e6fbe4628758a53c90,
      0x1aa84ffbebac349f91e135ee84a3f734, 0, 0⟩,
    ⟨0x8d1adf5b7e5ba9e5b4c7b4968e41ad36,
      0x183926ae7d718dc2724a166325437476, 0, 0⟩,
    ⟨0x8ea4398b45cd53c02dc0144c8783d4c5,
      0xa11037230b367828eb90ce3700bf59b6, 0, 0⟩,
    ⟨0x9031dc431466b1dc775814a8494e87e2,
      0x43e90e15c20021326f398dfe3f7903f1, 0, 0⟩,
    ⟨0x91c3d373ab11c3360fd6d8e0ae5ac9d8,
      0x1942b34816fb4f26f1203caf65bfb9b9, 0, 0⟩,
    ⟨0x935a2b2f13e6e92bd339940e9d924ee7,
      0x2748c36eeaffa273583eab6852a22bb1, 0, 0⟩,
    ⟨0x94f4efa8fef709612e8afad12551de54,
      0x4856046901ff6c05035fb634c2e63a0f, 0, 0⟩,
    ⟨0x96942d3720185a0048ea9b683a9c22c4,
      0xe0e68d9f200c53589a22b1526bb6a2e4, 0, 0⟩,
    ⟨0x9837f0518db8a96f46ad23182e42f6f6,
      0x5e139a1b14fa8178d78b65cbefa7bb70, 0, 0⟩,
    ⟨0x99e0459320b7fa64e43086cb34b5fcae,
      0x8ac981ca9ceca6b31560e51a5df911dc, 0, 0⟩,
    ⟨0x9b8d39b9d54e5538a2a817a2a3cc3f1f,
      0x0928b5fce34cdf219769d9b0a908a786, 0, 0⟩,
    ⟨0x9d3ed9a72cffb750de494cf050e99b0b,
      0x1ff17c29677589a033a6fe2d4fd53e8a, 0, 0⟩,
    ⟨0x9ef5326091a111ada0911f09ebb9fdd1,
      0x65c15c122133e2a221f977fe7c7fa118, 0, 0⟩,
    ⟨0xa0b0510fb9714fc2192dc79edb0fd9a9,
      0x782a0735d02b1a209f33f7bc78dc629f, 0, 0⟩,
    ⟨0xa27043030c4968189b7a04ef80cfdea7,
      0x9da4384dbc2c8eae5a7a799221808de9, 0, 0⟩,
    ⟨0xa43515ae09e6809e0d1db4831781e1ee,
      0xbae743abfbc073764c72418596cc5bd0, 0, 0⟩,
    ⟨0xa5fed6a9b15138ea1cbd7f621710701b,
      0x1dd170ace2bcfc172589c98a8290d3f0, 0, 0⟩,
    ⟨0xa7cd93b4e96535699ec5b4d5039f72af,
      0x01424bd194d3999edd30939a1d1e929c, 0, 0⟩,
    ⟨0xa9a15ab4ea7c0ef8541e24ec3531fa73,
      0x3951f214c02d824a325c9e2203504517, 0, 0⟩,
    ⟨0xab7a39b5a93ed337658023b2759e0079,
      0x7ad59ec00ebe6393967357d6b36df9f8, 0, 0⟩,
    ⟨0xad583eea42a14ac64980a8c8f59a2ec4,
      0x6be409407034fdedb165f141833a67da, 0, 0⟩,
    ⟨0xaf3b78ad690a4374df26101ccbb35032,
      0xa4502c14f429ded95a8c73beaa946990, 0, 0⟩,
    ⟨0xb123f581d2ac258f87d037e96d215d8e,
      0x757cfb9913adc57797ced890d5b0b0c0, 0, 0⟩,
    ⟨0xb311c412a91124893ecf14dc798a519b,
      0xfa6e051d6f8bc3ffba1e54cf684354df, 0, 0⟩,
    ⟨0xb504f333f9de6484597d89b3754abe9f,
      0x1d6f60ba893ba84ced17ac8583339915, 0, 0⟩,
    ⟨0xb6fd91e328d1779107165f0ddd541a59,
      0xf88abbe777df360e20850e774a86cd8f, 0, 0⟩,
    ⟨0xb8fbaf4762fb9ee91b879778566b65a1,
      0xa5ab16cf451056ed322d7893ed4da9a8, 0, 0⟩,
    ⟨0xbaff5ab2133e45fb74d519d24593838c,
      0x02f30d0bdcaa516d6c373a75c2828202, 0, 0⟩,
    ⟨0xbd08a39f580c36bea8811fb66d0faf7a,
      0x15b34bbcb0298f410d9a4be023ece032, 0, 0⟩,
    ⟨0xbf1799b67a731082e815d0abcbf0b850,
      0xa13fc7e6faf9c83083ea957596be426d, 0, 0⟩,
    ⟨0xc12c4cca667094567c457d59a50087b5,
      0x6b2e5dd607a9969cdefefee72ae7a33d, 0, 0⟩,
    ⟨0xc346ccda2497640720ec856128b83a42,
      0x6b9f89b7dabbcb2b5b718d616c4fef19, 0, 0⟩,
    ⟨0xc5672a115506dadd3e2ad0c964dd9f37,
      0x6b0f939998251a36c7686006e4e6c093, 0, 0⟩,
    ⟨0xc78d74c8abb9b15cc13a2e3976c0277e,
      0x4da570a2c574a304cea65224bc9900d0, 0, 0⟩,
    ⟨0xc9b9bd866e2f27a280e1f92a0511697e,
      0x257ac0db1f419377f4dd023ff93c7ffb, 0, 0⟩,
    ⟨0xcbec14fef2727c5cf4907c8f45ebf6dc,
      0xeb8a25b7b40c0426639aa6f940962626, 0, 0⟩,
    ⟨0xce248c151f8480e3e235838f95f2c6ed,
      0x6f28610b8c36485a2bbd398af35c079f, 0, 0⟩,
    ⟨0xd06333daef2b2594d6d45c6559a4d502,
      0x11546d3ea28976d62a33269ab05c3e5d, 0, 0⟩,
    ⟨0xd2a81d91f12ae45a12248e57c3de4028,
      0x52029c0b81f7be57fa7663033f05357b, 0, 0⟩,
    ⟨0xd4f35aabcfedfa1f5921deffa6262c5a,
      0xb8e7a32e5783da5cfa628009459a2417, 0, 0⟩,
    ⟨0xd744fccad69d6af439a68bb9902d3fde,
      0x1d733af522058b16b5c13ada0e77829a, 0, 0⟩,
    ⟨0xd99d15c278afd7b5fe873deca3e12bab,
      0xc0edda4d891be43db70cfbb1bdf6eb5d, 0, 0⟩,
    ⟨0xdbfbb797daf237553d840d5a9e29aa64,
      0x481e1ab725b12d56613b0d1dbfa0d717, 0, 0⟩,
    ⟨0xde60f4825e0e9123dd07a2d9e8466859,
      0x01438495eacdf256cc2490c8643ef6b4, 0, 0⟩,
    ⟨0xe0ccdeec2a94e111065895048dd333ca,
      0x224b251b330920021cb99d3f1ff298a2, 0, 0⟩,
    ⟨0xe33f8972be8a5a5109bfe90795980eec,
      0xf358a8d368fceaeafa8fcbb2e85b853f, 0, 0⟩,
    ⟨0xe5b906e77c8348a81e5e8f4a4edbb0ec,
      0xaacd6065b6e9f6accefcd5b62a14b818, 0, 0⟩,
    ⟨0xe8396a503c4bdc68791790d0ac70c7dd,
      0xfe312f84fa6652043a1c6473409c261d, 0, 0⟩,
    ⟨0xeac0c6e7dd24392ed02d75b3706e54fa,
      0xc4faace043b7f91c17d8d1e8ca31880b, 0, 0⟩,
    ⟨0xed4f301ed9942b84600d2db6a64bfb12,
      0x3787630a764ae4c9c8e7c95b06416e6d, 0, 0⟩,
    ⟨0xefe4b99bdcdaf5cb46561cf6948db912,
      0xd4a277eaddaa925c9392870834f21a53, 0, 0⟩,
    ⟨0xf281773c59ffb139e8980a9cc8f47a4b,
      0x2cf0b49df0bd70e97c43b0ea5d43228d, 0, 0⟩,
    ⟨0xf5257d152486cc2c7b9d0c7aed980fc3,
      0x6f510308677709f5bdd80329364aa2a0, 0, 0⟩,
    ⟨0xf7d0df730ad13bb8fe90d496d60fb6ea,
      0xe914ffb4723793f1ef6797b5a11efb7c, 0, 0⟩,
    ⟨0xfa83b2db722a033a7c25bb14315d7fcc,
      0x8006fe21a95d14dc4844b29bf4af18e8, 0, 0⟩,
    ⟨0xfd3e0c0cf486c174853f3a5931e0ee03,
      0x061b7bb285a607919d2285b6754edd61, 0, 0⟩]

/-- `2 ^ (i / 2 ^ 12)`, `0 ≤ i < 64` (`T2_3`). -/
@[expose] public def T23 : Array QInt := #[
    ⟨0x80000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩,
    ⟨0x80058baf7fee3b5d1c718b38e549cb93,
      0x34a318717a85d198945b3ca6120b7d55, 0, 0⟩,
    ⟨0x800b179c82028fd0945e54e2ae18f2f0,
      0x36ee988aaff0362076cc37ff9584ce15, 0, 0⟩,
    ⟨0x8010a3c708e732822b96d62d51c15a07,
      0x68b51f6090715cdae7a99fea0d150e10, 0, 0⟩,
    ⟨0x8016302f174676283690dfe44d11d008,
      0x403605216aed73f049b8f71dcaa49423, 0, 0⟩,
    ⟨0x801bbcd4afcacb08e23a986bd3e626f0,
      0x5bdd95c213fb273c9e66ef0d411e38d0, 0, 0⟩,
    ⟨0x802149b7d51ebefb7bdbadbc888aeb29,
      0x201cf874aa8cafc492f52199af16c4de, 0, 0⟩,
    ⟨0x8026d6d889ecfd69b904bbfb40d3a2b6,
      0x84a6d5d525029ce232bdce1e8420f0a8, 0, 0⟩,
    ⟨0x802c6436d0e04f50ff8ce94a6797b3ce,
      0x345f82f5b1fae20e3d0b18c06975c162, 0, 0⟩,
    ⟨0x8031f1d2aca39b43ad9db772901d96b5,
      0x8f6321e8e84c97d33cc84ae246bf5abb, 0, 0⟩,
    ⟨0x80377fac1fe1e56a61cd0bffd7cfc682,
      0xc0432e96c959387bb9c4ef247a66c427, 0, 0⟩,
    ⟨0x803d0dc32d464f8543456f71b96affd4,
      0x34c51656768b527700b09b272d97fcc8, 0, 0⟩,
    ⟨0x80429c17d77c18ed49fc841afba9c3c5,
      0xaedee98517f79365836514d2d81fdf14, 0, 0⟩,
    ⟨0x80482aaa212e9e9586f7b54f6c45c85e,
      0x14747b1b6977fb14bec69e11682e0863, 0, 0⟩,
    ⟨0x804db97a0d095b0c6c9f1f7d1efcfe68,
      0x6b994b07993e35619e86080e1001781d, 0, 0⟩,
    ⟨0x805348879db7e67d171eb1ceef1d1f28,
      0x5629bb4d6d20a74a7407003ab22ffa82, 0, 0⟩,
    ⟨0x8058d7d2d5e5f6b094d589f608ee4aa2,
      0x2adc0c3f864ba0f59dc70119154b8f9a, 0, 0⟩,
    ⟨0x805e675bb83f5f0f2ed38ab8472b2143,
      0xc40f99da125c266f94d103f4365ed44b, 0, 0⟩,
    ⟨0x8063f722477010a1b1652de1378af1a0,
      0x8e5b66f89923f0ce4c9bb4d5be541cc3, 0, 0⟩,
    ⟨0x8069872686241a12b4ad9233a0390cac,
      0x930d2b4079a002bd5cf73638639bbbd6, 0, 0⟩,
    ⟨0x806f17687707a7afe54ec5f966eb1872,
      0x76754509f037248ad762ffd79b46d451, 0, 0⟩,
    ⟨0x8074a7e81cc7036b4d204ecfc11f4aaa,
      0xf02c00376690ea79233e0911cc8de5f9, 0, 0⟩,
    ⟨0x807a38a57a0e94dc9bf3ef4d9be2d1e4,
      0x6dbfe64309a2b0723c5cacc11f785d53, 0, 0⟩,
    ⟨0x807fc9a0918ae1427068ab2230585d12,
      0x9fe6067d9e828773dc2ac4e4e300cb2c, 0, 0⟩,
    ⟨0x80855ad965e88b83a0cc0a49c10ea66a,
      0xf0eb8fefacaf32d878899d5679c5b99e, 0, 0⟩,
    ⟨0x808aec4ff9d4543084099bf6830f2767,
      0x9a875f4408858619dfa0d299eae4aa3a, 0, 0⟩,
    ⟨0x80907e044ffb19843aa8b9cbbc65a8aa,
      0x8b22713e014be43847da7d37d3e079f6, 0, 0⟩,
    ⟨0x80960ff66b09d765f7d88c0928ba3946,
      0xd1441da0989f9760ff7e8daa7390655a, 0, 0⟩,
    ⟨0x809ba2264dada76a4a8a4f44bb703db6,
      0x212bb24b9d533796fcdbcb683daab7f0, 0, 0⟩,
    ⟨0x80a13493fa93c0d46699dc50dd96b773,
      0x8712128a139dc866ab9445c9a773244f, 0, 0⟩,
    ⟨0x80a6c73f746978976e0472ed4ccfa2df,
      0xc2857930dae5bef195df5640f17d2dbe, 0, 0⟩,
    ⟨0x80ac5a28bddc4157ba2dc7e0c72e51ba,
      0x6765fb22ac558aca9a33e936c809a0e7, 0, 0⟩,
    ⟨0x80b1ed4fd999ab6c25335719b6e6fd20,
      0x01f60261b05f120203c355acba4df4fa, 0, 0⟩,
    ⟨0x80b780b4ca4f64df534dfa7417846aa4,
      0x68164a4ae2414ea42c64cb5808ef6fa6, 0, 0⟩,
    ⟨0x80bd145792ab3970fc41c5c2d5336ccc,
      0x65250abea5b33d49ad82dbaac7bfa2e3, 0, 0⟩,
    ⟨0x80c2a838355b129734dc28baed8f3fde,
      0x533c9eca3a17497da1b8b14b109d4838, 0, 0⟩,
    ⟨0x80c83c56b50cf77fb880575ea03548c1,
      0x4704388d9f1b3cd286f4e188e2ca8a59, 0, 0⟩,
    ⟨0x80cdd0b3146f0d1132c1f98704428c71,
      0x7e5ed5955b2d48875b7e292a686df542, 0, 0⟩,
    ⟨0x80d3654d562f95ec890e222a5eb95372,
      0x1197e58ebf689d433896d92dd4431f8b, 0, 0⟩,
    ⟨0x80d8fa257cfcf26e24628efd9ca9d59a,
      0xc5f4be776ef6a61a101735de189170ec, 0, 0⟩,
    ⟨0x80de8f3b8b85a0af3b13310f5ad57fb0,
      0x9bad68937edd6b38eae4250b29447d4b, 0, 0⟩,
    ⟨0x80e4248f84783c871a9dfefaeb616563,
      0x94426c99024f23f0235b5252cafbaa02, 0, 0⟩,
    ⟨0x80e9ba216a837f8c718d1151d109bf97,
      0x85189bdd7ac4b0129bea88f10391b325, 0, 0⟩,
    ⟨0x80ef4ff140564116996709da2e25f04b,
      0xe18453f8dafeabf1f5867174289d8d94, 0, 0⟩,
    ⟨0x80f4e5ff089f763ee0adc640acaa6b0a,
      0x8b6d28b5eb20d2f2b125fb6305bf7e6d, 0, 0⟩,
    ⟨0x80fa7c4ac60e31e1d4eb5edc6b341283,
      0x370761b5ce7d7e44f1eb5df89b727f7c, 0, 0⟩,
    ⟨0x810012d47b51a4a08ccd7223820719e3,
      0x118525e07f78529c97f6dffe47385081, 0, 0⟩,
    ⟨0x8105a99c2b191ce1f24ebd6eb9ca4292,
      0x70f4efb7d5c905685301745d3b39c4d0, 0, 0⟩,
    ⟨0x810b40a1d81406d40cef03ab14a6654f,
      0xa9c9ffc2ca67ffdeada5b6f36036c85a, 0, 0⟩,
    ⟨0x8110d7e584f1ec6d4bf94297d1519822,
      0x09ee96b903910b0f45fe2b1237a101fc, 0, 0⟩,
    ⟨0x81166f673462756dd0d8372f966cf15d,
      0xb70c0ef050a08aa9d499953c6b9aa8f0, 0, 0⟩,
    ⟨0x811c0726e9156760b97931db7b7be2ec,
      0x135c526104fa1c29215ef11d179cc996, 0, 0⟩,
    ⟨0x81219f24a5baa59d6abd3b0eab9c7047,
      0xa7712808fe956328717f9b1d39438323, 0, 0⟩,
    ⟨0x812737606d023148daf888e965081519,
      0xada38ad7502e18a96ebf0e93981c95f2, 0, 0⟩,
    ⟨0x812ccfda419c2956dc8046821f46122d,
      0x8b2f742bd9d4370a5718a10a231edabf, 0, 0⟩,
    ⟨0x813268922638ca8b6846ad73a8d9027f,
      0x1163a8bcf6bffce302e1b37721d94b76, 0, 0⟩,
    ⟨0x813801881d886f7be885724f14131286,
      0x9cea3c3530355654f9c7f1fa9145fa7f, 0, 0⟩,
    ⟨0x813d9abc2a3b909083768490519df895,
      0x605362ea89eb07d44794c4e3bcb98244, 0, 0⟩,
    ⟨0x8143342e4f02c405661b22b45e25de17,
      0xa82b3121936ae61d91fe35aa6124aefb, 0, 0⟩,
    ⟨0x8148cdde8e8ebdec0f11430fef78c6ee,
      0x00932801def6b0fb8aa35adbcc33b28e, 0, 0⟩,
    ⟨0x814e67cceb90502c99775205944eadc4,
      0x2555ab2151b96f7c1ab6ca4ae6eda941, 0, 0⟩,
    ⟨0x815401f968b86a8707de463a40d18260,
      0xdc941f1fd7a051c0dddfd0f8f59dec56, 0, 0⟩,
    ⟨0x81599c6408b81a948f4a0b6748df795f,
      0x988da3f28bde163d951855dd23786b9c, 0, 0⟩,
    ⟨0x815f370cce408bc8e2404468cfe5ab9f,
      0x4db5f07dc6319207221ce2379e877086, 0, 0⟩]

/-- Polynomial for `log (1 + z)` (`P_3`). -/
@[expose] public def P3 : Array QInt := #[
    ⟨0xe38e39d490f62b2f0000000000000000,
      0x00000000000000000000000000000000, -5, 1⟩,
    ⟨0xf0f0f1e1e1d4e1cfbbb343000334fd0f,
      0x00000000000000000000000000000000, -5, 0⟩,
    ⟨0xffffffffffff88b8c17633c5a3181e76,
      0x00000000000000000000000000000000, -5, 1⟩,
    ⟨0x88888888888850888f6a4426b02f93be,
      0x00000000000000000000000000000000, -4, 0⟩,
    ⟨0x924924924924924924a2676c009fc980,
      0x00000000000000000000000000000000, -4, 1⟩,
    ⟨0x9d89d89d89d89d89d8ab89d5a96621f1,
      0x00000000000000000000000000000000, -4, 0⟩,
    ⟨0xaaaaaaaaaaaaaaaaaaaaaaaaa815192a,
      0x00000000000000000000000000000000, -4, 1⟩,
    ⟨0xba2e8ba2e8ba2e8ba2e8ba2e899ae964,
      0x00000000000000000000000000000000, -4, 0⟩,
    ⟨0xcccccccccccccccccccccccccccccccd,
      0x0cc491481418dc511cebff4e21be093e, -4, 1⟩,
    ⟨0xe38e38e38e38e38e38e38e38e38e38e3,
      0xba38ce3dcedbed7dfa2cc6f77565683f, -4, 0⟩,
    ⟨0xffffffffffffffffffffffffffffffff,
      0xfffffffc6072860a786bd58754911c58, -4, 1⟩,
    ⟨0x92492492492492492492492492492492,
      0x492492481c930545f0298bcd6e1b2310, -3, 0⟩,
    ⟨0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
      0xaaaaaaaaaaaaaab8d8b61a619485f089, -3, 1⟩,
    ⟨0xcccccccccccccccccccccccccccccccc,
      0xccccccccccccccd2ccc65d183d01d5ef, -3, 0⟩,
    ⟨0xffffffffffffffffffffffffffffffff,
      0xffffffffffffffffffffffcdc3a6a23c, -3, 1⟩,
    ⟨0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
      0xaaaaaaaaaaaaaaaaaaaaaaa4aab50b70, -2, 0⟩,
    ⟨0x80000000000000000000000000000000,
      0x0000000000000000000000000000000d, -1, 1⟩,
    ⟨0x80000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩]

/-- Polynomial for `exp z` (`Q_3`). -/
@[expose] public def Q3 : Array QInt := #[
    ⟨0xc9cba547af7494290000000000000000,
      0x00000000000000000000000000000000, -37, 0⟩,
    ⟨0xb092309ec73dd7db0000000000000000,
      0x00000000000000000000000000000000, -33, 0⟩,
    ⟨0x8f76c77fc6c4bda8cd9aab7578033f6d,
      0x00000000000000000000000000000000, -29, 0⟩,
    ⟨0xd7322b3faa271c7d0b3537cbfd60dcb9,
      0x00000000000000000000000000000000, -26, 0⟩,
    ⟨0x93f27dbbc4fae397780b69f6554de3d9,
      0x00000000000000000000000000000000, -22, 0⟩,
    ⟨0xb8ef1d2ab6399c7d560e44741a6a8e66,
      0x00000000000000000000000000000000, -19, 0⟩,
    ⟨0xd00d00d00d00d00d00d00d00d00d00cf,
      0x00000000000000000000000000000000, -16, 0⟩,
    ⟨0xd00d00d00d00d00d00d00d00d00d00ce,
      0xca5a80878f19216bd236a7fa15252936, -13, 0⟩,
    ⟨0xb60b60b60b60b60b60b60b60b60b60b6,
      0x0b60b60be6ac2e60800a9987617257e3, -10, 0⟩,
    ⟨0x88888888888888888888888888888888,
      0x888888890ac16c5a0f78e687c535a714, -7, 0⟩,
    ⟨0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
      0xaaaaaaaaaaaaaaaa6b3ad4c251cd03d5, -5, 0⟩,
    ⟨0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
      0xaaaaaaaaaaaaaaaa4df8c3de374c499e, -3, 0⟩,
    ⟨0x80000000000000000000000000000000,
      0x0000000000000000000000001446e270, -1, 0⟩,
    ⟨0x80000000000000000000000000000000,
      0x000000000000000000000000262ce809, 0, 0⟩,
    ⟨0x80000000000000000000000000000000,
      0x00000000000000000000000000000000, 0, 0⟩]

/-! ### First step: double-double arithmetic -/

/-- `exp z` as a double-double (`q_1`). -/
@[expose] public def q1 (z : Float) : Float × Float :=
  let q := Float.fma Q1[4]! z Q1[3]!
  let q := Float.fma q z Q1[2]!
  let h0 := Float.fma q z Q1[1]!
  let h1 := z * h0
  let l1 := Float.fma z h0 (-h1)
  let (h, l) := DoubleDouble.fastTwoSum Q1[0]! h1
  (h, l + l1)

/-- `log (1 + z) - z` as a double-double (`p_1`). -/
@[expose] public def p1 (z : Float) : Float × Float :=
  let wh := z * z
  let wl := Float.fma z z (-wh)
  let t := Float.fma P1[5]! z P1[4]!
  let u := Float.fma P1[3]! z P1[2]!
  let v := Float.fma P1[1]! z P1[0]!
  let u := Float.fma t wh u
  let v := Float.fma u wh v
  let u := v * wh
  (-0.5 * wh, Float.fma u z (-0.5 * wl))

/-- `log x` as a double-double, for positive finite `x`, and whether a cancellation occurred
(`log_1`). -/
@[expose] public def log1 (x : Float) : Float × Float × Bool :=
  let u := x.toBits
  let m := u &&& 0xfffffffffffff
  let e := (u >>> 52) &&& 0x7ff
  let (t, m, e) :=
    if e != 0 then
      (m ||| ((0x3ff : UInt64) <<< 52), m + ((1 : UInt64) <<< 52), e.toInt64 - 0x3ff)
    else
      let k := (63 - m.log2) - 11
      let m := m <<< k
      (m ||| ((0x3ff : UInt64) <<< 52), m, -0x3fe - k.toInt64)
  let c := m ≥ 0x16a09e667f3bcd
  let e := if c then e + 1 else e
  let E := e.toFloat
  let i := (m >>> (if c then 45 else 44)).toNat - 181
  let t := Float.ofBits t * (if c then 0.5 else 1.0)
  let r := inverse[i]!
  let l1 := logInv[2 * i]!
  let l2 := logInv[2 * i + 1]!
  let z := Float.fma r t (-1.0)
  let th := Float.fma E hexf!"0x1.62e42fefa38p-1" l1
  let tl := Float.fma E hexf!"0x1.ef35793c7673p-45" l2
  let (h, l) := DoubleDouble.fastTwoSum th z
  let l := l + tl
  let (ph, pl) := p1 z
  let (h, l') := DoubleDouble.fastTwoSum h ph
  let l := l' + (l + pl)
  if e == 0 && l.abs > h.abs * hexf!"0x1p-24" then
    let (h, l) := DoubleDouble.fastTwoSum h l
    (h, l, true)
  else (h, l, false)

/-- `d_mul`: `(ah + al) (bh + bl)` as a double-double. -/
@[expose, inline] public def dMul (ah al bh bl : Float) : Float × Float :=
  let h := ah * bh
  let s := Float.fma ah bh (-h)
  (h, Float.fma ah bl (Float.fma al bh s))

/-- `s * exp (rh + rl)` as a double-double, or NaNs when the result is too close to the
overflow or underflow thresholds (`exp_1`). -/
@[expose] public def exp1 (rh rl s : Float) : Float × Float :=
  if rh.isNaN || rh > hexf!"0x1.62e42e709a95bp+9" then
    if !rh.isNaN && rh > hexf!"0x1.62e4316ea5df9p+9" then
      (hexf!"0x1.fffffffffffffp+1023" * s, hexf!"0x1.fffffffffffffp+1023" * s)
    else (0.0 / 0.0, 0.0 / 0.0)
  else if rh < hexf!"-0x1.483b8cca421afp+9" then
    if rh < hexf!"-0x1.74910ee4e8a27p+9" then (0.0 * s, hexf!"0x1p-1074" * (0.5 * s))
    else (0.0 / 0.0, 0.0 / 0.0)
  else
    let (k, K) := DoubleDouble.roundEvenInt (rh * hexf!"0x1.71547652b82fep+12")
    let zh := Float.fma hexf!"0x1.62e42fefa39efp-13" (-k) rh
    let zl := Float.fma hexf!"0x1.abc9e3b39803fp-68" (-k) rl
    let M := (K >>> 12) + 0x3ff
    let i2 := ((K >>> 6) &&& 0x3f).toUInt64.toNat
    let i1 := (K &&& 0x3f).toUInt64.toNat
    let (eh, el) := dMul T2[2 * i1]! T2[2 * i1 + 1]! T1[2 * i2]! T1[2 * i2 + 1]!
    let (qh, ql) := q1 (zh + zl)
    let (eh, el) := dMul eh el qh ql
    let d := Float.ofBits (M.toUInt64 <<< 52) * s
    (eh * d, el * d)

/-! ### Second step: 128-bit arithmetic -/

/-- `log (1 + z)` (`p_2`). -/
@[expose] public def p2 (z : DInt) : DInt :=
  let r := add11D P2[1]! (mul11D z P2[0]!)
  let r := add11D P2[2]! (mul11D z r)
  let r := add11D P2[3]! (mul11D z r)
  let r := addD P2[4]! (mul11D z r)
  let r := addD P2[5]! (mul21D r z)
  let r := addD P2[6]! (mul21D r z)
  let r := addD P2[7]! (mul21D r z)
  let r := addD P2[8]! (mul21D r z)
  mul21D r z

/-- `exp y` (`q_2`). -/
@[expose] public def q2 (y : DInt) : DInt :=
  let r := add11D Q2[1]! (mul11D y Q2[0]!)
  let r := add11D Q2[2]! (mul11D y r)
  let r := addD Q2[3]! (mul11D y r)
  let r := addD Q2[4]! (mulD y r)
  let r := addD Q2[5]! (mulD y r)
  let r := addD Q2[6]! (mulD y r)
  addD Q2[7]! (mulD y r)

/-- `log x` for normalized positive `x` (`log_2`). -/
@[expose] public def log2 (x : DInt) : DInt :=
  let (E, i) :=
    if x.hi > 0xb504f333f9de6484 then (x.ex + 1, (x.hi >>> 57).toNat)
    else (x.ex, (x.hi >>> 56).toNat)
  let x := { x with ex := x.ex - E }
  let z := mul11D x inverse21[i - 90]!
  let j := ((z.hi >>> (50 - z.ex).toUInt64) &&& 0xffff).toNat
  let z := mul11D z inverse22[j - 8128]!
  let z := addD mOneD z
  let r := mulIntD log2D E
  let p := p2 z
  let p := addD logInv22[j - 8128]! p
  let p := addD logInv21[i - 90]! p
  addD p r

/-- `exp x` (`exp_2`). -/
@[expose] public def exp2 (x : DInt) : DInt :=
  if x.ex ≥ 10 then { x with ex := if x.sgn == 1 then -1076 else 1025, sgn := 0 } else
  let k := toiD (mul11D x log2InvD)
  let K := mulIntD log2D k
  let K := { K with ex := K.ex - 12, sgn := if K.sgn == 0 then 1 else 0 }
  let y := addD x K
  let i2 := ((k >>> 6) &&& 0x3f).toUInt64.toNat
  let i1 := (k &&& 0x3f).toUInt64.toNat
  let r := mulD T22[i1]! (mulD T12[i2]! (q2 y))
  { r with ex := r.ex + (k >>> 12) }

/-! ### Third step: 256-bit arithmetic -/

/-- `log (1 + z)` (`p_3`). -/
@[expose] public def p3 (z : QInt) : QInt :=
  let r := add22Q P3[1]! (mul11Q P3[0]! z)
  let r := add22Q P3[2]! (mul11Q r z)
  let r := add22Q P3[3]! (mul11Q r z)
  let r := (List.range' 4 4).foldl (fun r k => add22Q P3[k]! (mul21Q r z)) r
  let r := (List.range' 8 6).foldl (fun r k => addQ P3[k]! (mul31Q r z)) r
  let r := (List.range' 14 4).foldl (fun r k => addQ P3[k]! (mul41Q r z)) r
  mul41Q r z

/-- `exp y` (`q_3`). -/
@[expose] public def q3 (y : QInt) : QInt :=
  let r := add22Q Q3[1]! (mul11Q y Q3[0]!)
  let r := (List.range' 2 5).foldl (fun r k => add22Q Q3[k]! (mul22Q y r)) r
  let r := (List.range' 7 5).foldl (fun r k => addQ Q3[k]! (mul33Q y r)) r
  (List.range' 12 3).foldl (fun r k => addQ Q3[k]! (mulQ y r)) r

/-- `log x` for normalized positive `x` (`log_3`). -/
@[expose] public def log3 (x : QInt) : QInt :=
  let (E, i) :=
    if x.hh > 0xb504f333f9de6484 then (x.ex + 1, x.hh >>> 57) else (x.ex, x.hh >>> 56)
  let x := { x with ex := x.ex - E }
  let z := mulQ x inverse31[i - 90]!
  let j := ((z.hh.toUInt64 >>> (50 - z.ex).toUInt64) &&& 0xffff).toNat
  let z := mulQ z inverse32[j - 8128]!
  let z := addQ mOneQ z
  let r := mulIntQ E log2Q
  let p := p3 z
  let p := addQ logInv32[j - 8128]! p
  let p := addQ logInv31[i - 90]! p
  addQ p r

/-- `exp x` (`exp_3`). -/
@[expose] public def exp3 (x : QInt) : QInt :=
  let k := toiQ (mul11Q x log2InvQ)
  let K := mulIntQ k log2Q
  let K := { K with ex := K.ex - 12, sgn := if K.sgn == 0 then 1 else 0 }
  let y := addQ x K
  let i2 := ((k >>> 6) &&& 0x3f).toUInt64.toNat
  let i1 := (k &&& 0x3f).toUInt64.toNat
  let r := mulQ T23[i1]! (mulQ T13[i2]! (q3 y))
  { r with ex := r.ex + (k >>> 12) }

/-! ### Exact cases -/

/-- Whether `x` is an integer (`is_int`). -/
@[expose] public def isInt (x : Float) : Bool :=
  let u := x.toBits
  let e := ((u >>> 52) &&& 0x7ff).toNat
  if x.isNaN then false
  else if e < 0x3ff then u <<< 1 == 0
  else e ≥ 0x3ff + 52 || u &&& (((1 : UInt64) <<< (0x3ff + 52 - e).toUInt64) - 1) == 0

/-- Odd significand `m` and exponent `e` with `|x| = m 2 ^ e`, for nonzero finite `x`
(`extract`). -/
@[expose] public def extract (x : Float) : Int64 × UInt64 :=
  let u := x.toBits
  let e := (u >>> 52) &&& 0x7ff
  let m := (u &&& 0xfffffffffffff) + (if e != 0 then 0x10000000000000 else 0)
  let t := (m &&& (0 - m)).toNat.log2.toUInt64
  (e.toInt64 + t.toInt64 - (0x433 - (if e == 0 then 1 else 0)), m >>> t)

/-- `x * 2 ^ e` (`pow2`). -/
@[expose] public def pow2 (x : Float) (e : Int64) : Float :=
  let x := if e &&& 1 != 0 then x * 2.0 else x
  let e2 := Float.ofBits ((((e >>> 1) + 0x3ff).toUInt64 &&& 0x7ff) <<< 52)
  (x * e2) * e2

/-- `x ^ y` when it is exact and `z` approximates it (`exact_pow`). -/
@[expose] public def exactPow (x y : Float) (z : DInt) (exact : Bool) : Option Float :=
  let s : Int64 := if z.sgn != 0 then -1 else 1
  let (E, m) := extract x
  if m == 1 then
    let G := E.toFloat * y
    if isInt G then
      if G ≤ -1075 then some (s.toFloat * hexf!"0x1p-1074" * 0.5)
      else if 1024 ≤ G then
        some (s.toFloat * hexf!"0x1p1023" + s.toFloat * hexf!"0x1p1023")
      else some (pow2 (if z.sgn != 0 then -1.0 else 1.0) (DoubleDouble.roundEvenInt G).2)
    else none
  else if y < 0.0 || y > 34.0 then none
  else
    let (F, n) := extract y
    if n > 34 || F < -5 then none
    else if F < 0 then
      if E.toUInt64 &&& ((0xffffffffffffffff : UInt64) >>> (64 + F).toUInt64) != 0 then none
      else
        let g := (E >>> (0 - F)) * n.toInt64
        let G := z.ex - 53
        let k := (z.hi >>> 10) + ((z.hi >>> 9) &&& 1)
        let ok :=
          exact ||
            let cnt := 63 - k.log2
            let d : DInt := ⟨k <<< cnt, 0, G + 63 - cnt.toInt64, 1 - z.sgn⟩
            let d := addD z d
            Tan.cmpAbs { d with ex := d.ex + 116 } z == .lt
        if !ok || G > g then none
        else
          let sh := (g - G).toUInt64
          if k &&& ~~~((0xfffffffffffffffe : UInt64) <<< sh) == (1 : UInt64) <<< sh then
            some (pow2 ((k >>> sh).toInt64 * s).toFloat g)
          else none
    else
      match loop 64 (n <<< F.toUInt64) m 1 with
      | none => none
      | some k =>
        if k >>> 54 != 0 then none
        else some (pow2 ((k.toInt64 * s).toFloat) (E * (n <<< F.toUInt64).toInt64))
where
  /-- `m ^ t` by binary powering, failing on overflow (`__builtin_mul_overflow`); `t` has at
  most `fuel` bits. -/
  loop : Nat → UInt64 → UInt64 → Nat → Option UInt64
  | 0, _, _, k => some k.toUInt64
  | fuel + 1, t, m, k =>
    if t == 0 then some k.toUInt64 else
    let k := if t &&& 1 != 0 then m.toNat * k else k
    if k ≥ 2 ^ 63 then none else
    let t := t >>> 1
    if t != 0 && m.toNat * m.toNat ≥ 2 ^ 64 then none
    else loop fuel t (if t != 0 then m * m else m) k

/-- Number of trailing zeros of a nonzero `UInt64` (`__builtin_ctzll`). -/
@[expose, inline] public def ctz (m : UInt64) : UInt64 := (m &&& (0 - m)).toNat.log2.toUInt64

/-- Number of significant bits of a nonzero `UInt64` (`64 - __builtin_clzll`). -/
@[expose, inline] public def bitLen (m : UInt64) : Int64 := (m.toNat.log2 + 1).toInt64

/-- `xmax[n]` is the largest odd `m` with `m ^ n < 2 ^ 53` (`xmax` in `is_exact`). -/
@[expose] public def xmax : Array UInt64 := #[0, 0xffffffffffffffff, 94906265, 208063, 9741, 1551,
  455, 189, 97, 59, 39, 27, 21, 15, 13, 11, 9, 7, 7, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

/-- Odd significand `m` and exponent `e` with `|x| = m 2 ^ e`, for nonzero finite `x`, as in
`is_exact`. -/
@[expose] public def oddSig (x : Float) : UInt64 × Int64 :=
  let u := x.toBits
  let m := u &&& 0xfffffffffffff
  let e : Int64 := ((u <<< 1) >>> 53).toInt64 - 0x433
  let (m, e) := if e ≥ -1074 then (m ||| 0x10000000000000, e) else (m, e + 1)
  let t := ctz m
  (m >>> t, e + t.toInt64)

/-- Whether `x ^ y` is exactly representable, for positive finite `x` and finite nonzero `y`
(`is_exact`). -/
@[expose] public def isExact (x y : Float) : Bool :=
  let v := x.toBits
  let w := y.toBits
  if v <<< 1 != 0x7fe0000000000000 && w <<< 22 != 0 then false
  else if v <<< 1 == 0x7fe0000000000000 then true
  else if y ≥ 0.0 && isInt y then
    let (m, e) := oddSig x
    if y == 0.0 || y == 1.0 then true
    else if m == 1 then
      let ye := y * e.toFloat
      y ≤ 1074.0 && ye ≥ -1074.0 && ye < 1024.0
    else if y < 0.0 || 33.0 < y then false
    else
      -- `2 ≤ y ≤ 33` is an integer here
      let yi := (DoubleDouble.roundEvenInt y).2
      if m > xmax[yi.toUInt64.toNat]! then false
      else
        let my := (List.range (yi.toUInt64.toNat - 1)).foldl (fun acc _ => acc * m) m
        let ez := e * yi + bitLen my
        if ez ≤ -1074 || 1024 < ez then false else e * yi ≥ -1074
  else
    let (n, f) := oddSig y
    let (m, e) := oddSig x
    if y < 0.0 then
      if m != 1 then false
      else
        let ez? : Option Int64 :=
          if f ≥ 0 then
            some (if f < 12 then ((0 - n) * e.toUInt64 <<< f.toUInt64).toInt64 else 1024)
          else if (0 - f).toUInt64 > ctz e.toUInt64 then none
          else some ((((0 - e) >>> (0 - f)).toUInt64 * n).toInt64)
        match ez? with
        | none => false
        | some ez => ez ≥ -1074 && ez < 1024
    else
      -- `y > 0` is not an integer, so `f < 0`
      match loop (0 - f).toNatClampNeg m e with
      | none => false
      | some (m, e) =>
        if m > 1 && (33 < n || m > xmax[n.toNat]!) then false
        else
          let my := (List.range (n.toNat - 1)).foldl (fun acc _ => acc * m) m
          let en := e * n.toInt64
          en ≥ -1074 && en + bitLen my ≤ 1024
where
  /-- Takes `k` square roots of `m 2 ^ e`, failing unless each one is exact. -/
  loop : Nat → UInt64 → Int64 → Option (UInt64 × Int64)
  | 0, m, e => some (m, e)
  | k + 1, m, e =>
    if e &&& 1 != 0 then none
    else
      let s := m.toNat.sqrt
      if s * s != m.toNat then none else loop k s.toUInt64 (e / 2)

/-- Whether the integer `y` is odd. -/
@[expose] public def isOddInt (y : Float) : Bool :=
  let u := y.toBits
  let e := ((u >>> 52) &&& 0x7ff).toNat
  if e < 0x3ff || e > 0x3ff + 52 then false
  else ((u &&& 0xfffffffffffff) ||| 0x10000000000000) >>> (0x3ff + 52 - e).toUInt64 &&& 1 != 0

/-- Main path for finite positive `x` and finite nonzero `y`; `s = ±1` is the sign of the result
and `x0` the original base. -/
@[expose] public def main (x0 x y s : Float) : Float :=
  let (lh, ll, cancel) := log1 x
  let ey := (y.toBits >>> 52) &&& 0x7ff
  let (lh, ll) := if ey < 0x36 || ey ≥ 0x7f5 then (0.0 / 0.0, 0.0 / 0.0) else (lh, ll)
  -- `s_mul`
  let rh := y * lh
  let rl := Float.fma y ll (Float.fma y lh (-rh))
  let (resH, resL) := exp1 rh rl s
  let err := if cancel then hexf!"0x1.57p-58" else hexf!"0x1.27p-64"
  let resMin := resH + Float.fma err (-resH) resL
  let resMax := resH + Float.fma err resH resL
  let exact := isExact x y
  if resMin == resMax then resMax
  else if y == 1.0 then s * x
  else if y == 2.0 then x * x
  else if y == 0.5 then x.sqrt
  else
  -- second step
  let R := exp2 (mul21D (log2 { ofFloatD x with sgn := 0 }) (ofFloatD y))
  if R.ex < -1075 then 0.5 * (s * hexf!"0x1p-1074") else
  let rd :=
    if R.ex < -1022 then
      let ex := (0 - (1022 + R.ex)).toUInt64
      let m := (R.lo >>> (10 + ex)) ||| (R.hi <<< (54 - ex))
      m + 14 > 28
    else
      let lo := (R.lo >>> 10) ||| (R.hi <<< 54)
      lo + 28 > 56
  let R := { R with sgn := if s == -1.0 then 1 else 0 }
  if rd then toFloatD R else
  match exactPow x0 y R exact with
  | some e => e
  | none =>
  -- third step
  let qR := mul41Q (log3 { ofFloatQ x with sgn := 0 }) (ofFloatQ y)
  if qR.ex ≥ 10 then
    if qR.sgn == 0 then hexf!"0x1p1023" + hexf!"0x1p1023" else hexf!"0x1p-1074" * 0.5
  else
  let qZ := exp3 qR
  let hh := qZ.hh.toUInt64
  let hl := qZ.hl.toUInt64
  let lh := qZ.lh.toUInt64
  let ll := qZ.ll.toUInt64
  let r1 := (hh <<< 54) ||| (hl >>> 10)
  let r2 := (hl <<< 54) ||| (lh >>> 10)
  let r3 := (lh <<< 54) ||| (ll >>> 10)
  let hard := (r1 == 0 && r2 == 0 && r3 ≤ 60) || (~~~r1 == 0 && ~~~r2 == 0 && r3 + 120 ≤ 60)
  if !hard || qR.ex ≥ -56 then
    -- C aborts in the second case, which does not occur
    toFloatQ { qZ with sgn := if s == -1.0 then 1 else 0, rl := qZ.rl >>> 10 <<< 10 }
  else if qR.sgn == 0 then 1.0 + hexf!"0x1p-100" else 1.0 - hexf!"0x1p-100"

end CRMath.Pow

open CRMath CRMath.Pow in
/-- `x ^ y`, correctly rounded to nearest even. Special cases are those of C (C99 Annex F):
`pow x (±0) = 1` and `pow 1 y = 1` for all `x` and `y`, NaN included; `pow (-1) (±∞) = 1`; `pow x y`
is NaN for negative `x` and finite non-integer `y`; `pow (±0) y` is `±∞` for a negative odd integer
`y` and `∞` for other negative `y`. Port of CORE-MATH's `cr_pow`. -/
@[expose] public def Float.crPow (x y : Float) : Float :=
  let xu := x.toBits
  let yu := y.toBits
  let inf := 1.0 / 0.0
  let special : Option Float :=
    if xu ≥ 0x7ff0000000000000 || yu ≥ 0x7ff0000000000000 then
      if x.isNaN then some (if y == 0.0 then 1.0 else x + y)
      else if y.isNaN then some (if x == 1.0 then 1.0 else y + y)
      else
        let sx : Option Float :=
          if xu == 0x7ff0000000000000 then
            if y == 0.0 then some 1.0 else if y < 0.0 then some 0.0
            else if y > 0.0 then some inf else none
          else if xu == 0xfff0000000000000 then
            if yu == 0x7ff0000000000000 then some y
            else if yu == 0xfff0000000000000 then some 0.0
            else if isInt y && !isInt (y * 0.5) then some (if y < 0.0 then -0.0 else -inf)
            else if y < 0.0 then some 0.0 else if y > 0.0 then some inf else none
          else none
        match sx with
        | some r => some r
        | none =>
          if yu == 0x7ff0000000000000 then
            if x == 0.0 then some 0.0 else if x == -1.0 || x == 1.0 then some 1.0
            else if -1.0 < x && x < 1.0 then some 0.0 else some inf
          else if yu == 0xfff0000000000000 then
            if x == 0.0 then some inf else if x == -1.0 || x == 1.0 then some 1.0
            else if -1.0 < x && x < 1.0 then some inf else some 0.0
          else none
    else none
  match special with
  | some r => r
  | none =>
    if x ≤ 0.0 then
      if y == 0.0 then 1.0
      else if xu == 0 then
        if isInt y && !isInt (y * 0.5) then (if y < 0.0 then inf else 0.0)
        else if y > 0.0 then 0.0 else inf
      else if xu == 0x8000000000000000 then
        if isInt y && !isInt (y * 0.5) then (if y < 0.0 then -inf else -0.0)
        else if y > 0.0 then 0.0 else inf
      else if !isInt y then 0.0 / 0.0
      else main x (-x) y (if isOddInt y then -1.0 else 1.0)
    else main x x y 1.0
