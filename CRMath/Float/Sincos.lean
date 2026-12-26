/-
Copyright (c) 2026 Alexei Sibidanov and Paul Zimmermann. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.DoubleDouble
public import CRMath.Float.Sin
public import CRMath.Float.Cos

/-!
# Correctly rounded `sincos` for `Float`

Port of CORE-MATH's `cr_sincos` (`src/binary64/sincos/sincos.c`, commit 97a2730) by Alexei
Sibidanov and Paul Zimmermann. Only round-to-nearest-even is supported, and errno/exception flags
are not modeled. The tables, the argument reductions and the accurate paths are those of
`Float.crSin` and `Float.crCos`: `sincos.c` has the same tables and code, except that its
`sincos_large_accurate` computes the sine, the cosine or both. It is only ever called for one of
them, which is `Sin.largeAccurate` or `Cos.largeAccurate`. The C function stores its two results
through pointers; here they are returned as a pair. `Float.crSincos` and its fast path `moderate`
are inlined, so that a caller that uses the two results directly doesn't allocate the pair.
-/

namespace CRMath.Sincos

open Sin

/-- `sin (π j / 2 ^ 14)` and `cos (π j / 2 ^ 14)` as double-doubles, for `j` taken modulo `2 ^ 14`
(`s12h + s12l` and `c12h + c12l` of the fast paths). -/
@[expose, inline] public def sinCosDD (j : UInt64) : (Float × Float) × (Float × Float) :=
  let (s1h, s1l, c1h, c1l) := row U1 size_U1 (j >>> 7)
  let (s2h, s2l, c2h, c2l) := row U2 size_U2 j
  let (sh, sl) := DoubleDouble.mulDD s1h s1l c2h c2l
  let (th, tl) := DoubleDouble.mulDD c1h c1l s2h s2l
  let s12 := DoubleDouble.fastSum sh sl th tl
  let (ch, cl) := DoubleDouble.mulDD c1h c1l c2h c2l
  let (th, tl) := DoubleDouble.mulDD s1h s1l s2h s2l
  let c12 := DoubleDouble.fastSum ch cl (-th) (-tl)
  (s12, c12)

/-- The last part of both fast paths: combines `sin` and `cos` of `π j / 2 ^ 14` with
`sh ≈ sin r` and `ch ≈ 1 - cos r`, and rounds each result, or takes its accurate path if the error
bound `eps` doesn't allow that. -/
@[expose, inline] public def finish (x : Float) (sbit cbit j : UInt64) (sh ch eps : Float) :
    Float × Float :=
  let ((s12h, s12l), (c12h, c12l)) := sinCosDD j
  let s12l := s12l - (s12h * ch - c12h * sh)
  let c12l := c12l - (c12h * ch + s12h * sh)
  let s12h := s12h * sgn sbit
  let s12l := s12l * sgn sbit
  let c12h := c12h * sgn cbit
  let c12l := c12l * sgn cbit
  let lb := s12h + (s12l - eps)
  let ub := s12h + (s12l + eps)
  let s :=
    if ub == lb then lb
    -- never true for `2 ^ 31 ≤ |x|`, where the C code doesn't have this test
    else if x.abs < hexf!"0x1p-16" then smallAccurate x
    else largeAccurate x
  let lb := c12h + (c12l - eps)
  let ub := c12h + (c12l + eps)
  let c := if ub == lb then lb else Cos.largeAccurate x
  (s, c)

/-- Fast path for `2 ^ -27 ≤ |x| < 2 ^ 31` (`cr_sincos_moderate`). -/
@[expose, inline] public def moderate (x : Float) : Float × Float :=
  let ax := x.abs
  let (k, j) := DoubleDouble.roundEvenInt (hexf!"0x1.45f306dc9c883p+12" * ax)
  let rh := Float.fma k pih ax
  let rl := k * pil
  let r := rh + rl
  let r2 := r * r
  let j := j.toUInt64
  let cbit := (j >>> 14) &&& 1
  let sbit := (x.toBits >>> 63) ^^^ cbit
  let sh := r * (1.0 - hexf!"0x1.55555553068fp-3" * r2)
  let ch := r2 * (0.5 - hexf!"0x1.55555553bfd3p-5" * r2)
  finish x sbit cbit j sh ch hexf!"0x1.dep-64"

/-- Fast path for `2 ^ 31 ≤ |x|` (`cr_sincos_large`). -/
@[expose] public def large (x : Float) : Float × Float :=
  let (r, j) := reduceLarge x.abs
  let r2 := r * r
  let cbit := j >>> 14
  let sbit := (x.toBits >>> 63) ^^^ cbit
  let sh := r * (hexf!"0x1.921fb54442d18p2" - hexf!"0x1.4abbcdb6b26d1p5" * r2)
  let ch := r2 * (hexf!"0x1.3bd3cc9be45dep4" - hexf!"0x1.03c1eee483083p6" * r2)
  finish x sbit cbit j sh ch hexf!"0x1.01p-63"

end CRMath.Sincos

open CRMath CRMath.Sincos in
/-- `(sin x, cos x)` (`x` in radians), each correctly rounded to nearest even: the same results as
`x.crSin` and `x.crCos`, with a single argument reduction. `±0` gives `(±0, 1)`; both results are
NaN at `±∞`. Port of CORE-MATH's `cr_sincos`. -/
@[expose, inline] public def Float.crSincos (x : Float) : Float × Float :=
  let u := x.toBits
  let e := (u >>> 52) &&& 0x7ff
  if e < 0x3ff - 27 then -- |x| < 2^-27
    (if u <<< 1 == 0 then x else Float.fma x hexf!"-0x1p-54" x, Float.fma x (-x) 1.0)
  else if e < 0x3ff + 31 then moderate x -- |x| < 2^31
  else if e == 0x7ff then (0.0 / 0.0, 0.0 / 0.0) -- NaN or ±∞
  else large x
