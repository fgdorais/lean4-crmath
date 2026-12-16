/-
Copyright (c) 2023 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Float.Asinh

/-!
# Correctly rounded `acosh` for `Float`

Port of CORE-MATH's `cr_acosh` (`src/binary64/acosh/acosh.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.

The logarithm tables and the tables of the refinement step are the same as in `cr_asinh`
(`LL[1..3][16]` are zero here, but unused), so they are taken from `CRMath.Asinh`. So are
`muldd_acc`, `mulddd` and `polydd`, which round in the same way in both C files (`acosh.c`
spells some of the error terms with `fasttwosum`).
-/

namespace CRMath.Acosh

open DoubleDouble

/-- Two-sum in the form of `acosh.c` (`twosum`, Algorithm 4.4 of the Handbook of
Floating-Point Arithmetic). -/
@[expose, inline] public def twoSum (a b : Float) : Float × Float :=
  let s := a + b
  let a' := s - b
  let b' := s - a'
  (s, (a - a') + (b - b'))

/-- Sum of two double-doubles (`adddd` of `acosh.c`). -/
@[expose, inline] public def addDD (xh xl ch cl : Float) : Float × Float :=
  let (s, l) := twoSum xh ch
  (s, l + (xl + cl))

/-- Coefficients of `as_acosh_one` (pairs `(high, low)`). -/
@[expose] public def oneCh : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-4", hexf!"-0x1.5555555554af1p-58", hexf!"0x1.3333333333333p-6",
    hexf!"0x1.9999998933f0ep-61", hexf!"-0x1.6db6db6db6db7p-8", hexf!"0x1.24929b16ec6b7p-63",
    hexf!"0x1.f1c71c71c71c7p-10", hexf!"0x1.c56d45e265e2cp-66", hexf!"-0x1.6e8ba2e8ba2e9p-11",
    hexf!"0x1.6d50ce7188d3dp-65", hexf!"0x1.1c4ec4ec4ec43p-12", hexf!"0x1.c6791d1cf399ap-66",
    hexf!"-0x1.c99999999914fp-14", hexf!"0x1.ee0d9408a2e2ap-68", hexf!"0x1.7a878787648e2p-15",
    hexf!"-0x1.1cea281e08012p-69", hexf!"-0x1.3fde50d0cb4b9p-16", hexf!"0x1.0335101403d9dp-72",
    hexf!"0x1.12ef3bf8a0a74p-17", hexf!"0x1.f9c6b51787043p-80"]⟩

/-- Higher-degree coefficients of `as_acosh_one`. -/
@[expose] public def oneCl : FloatArray := ⟨#[
    hexf!"-0x1.df3b9d1296ea9p-19", hexf!"0x1.a681d7d2298ebp-20", hexf!"-0x1.77ead7b1ca449p-21",
    hexf!"0x1.4edd2ddb3721fp-22", hexf!"-0x1.1bf173531ee23p-23", hexf!"0x1.613229230e255p-25"]⟩

/-- Accurate path near 1 (`as_acosh_one`), for `z = x - 1` and `sh + sl ≈ sqrt (2 z)`. -/
@[expose] public def one (z sh sl : Float) : Float :=
  let y2 := z * (oneCl[0]! + z * (oneCl[1]! + z * (oneCl[2]! + z * (oneCl[3]! + z * (oneCl[4]! +
    z * oneCl[5]!)))))
  let (y1, y2) := Asinh.polyDD z 0 oneCh 10 y2
  let (y1, y2) := Asinh.mulDDD y1 y2 z
  let (y0, y1) := fastTwoSum 1.0 y1
  let (y0, y1) := Asinh.mulDD y0 (y1 + y2) sh sl
  y0 + y1

/-- Exceptional cases `(x, high, low)`. -/
@[expose] public def db : FloatArray := ⟨#[
    hexf!"0x1.5bff041b260fep+0", hexf!"0x1.a6031cd5f93bap-1", hexf!"0x1p-55",
    hexf!"0x1.9efdca62b700ap+0", hexf!"0x1.104b648f113a1p+0", hexf!"0x1p-54",
    hexf!"0x1.a5bf3acfde4b2p+0", hexf!"0x1.1585720f35cd9p+0", hexf!"-0x1p-54",
    hexf!"0x1.45ea160ddc71fp+7", hexf!"0x1.725811dcf6782p+2", hexf!"0x1p-52",
    hexf!"0x1.2a686e4b567cep+10", hexf!"0x1.f1c928e7f1e65p+2", hexf!"0x1p-52",
    hexf!"0x1.cb62eec26bd78p+15", hexf!"0x1.759a2ad4c4d56p+3", hexf!"0x1p-51",
    hexf!"0x1.3bf8009648dcp+16", hexf!"0x1.7fce95ea5c653p+3", hexf!"-0x1p-53"]⟩

/-- Correction for the exceptional cases (`as_acosh_database`). -/
@[expose] public def database (x f : Float) : Float :=
  loop (db.size / 3)
where
  /-- Linear search (the C code uses a binary search on the sorted table). -/
  loop : Nat → Float
  | 0 => f
  | i + 1 => if db[3 * i]! == x then db[3 * i + 1]! + db[3 * i + 2]! else loop i

/-- Accurate path (`as_acosh_refine`), with `a ≈ log2 (x + sqrt (x ^ 2 - 1))`. -/
@[expose] public def refine (x a : Float) : Float :=
  let ix := x.toBits
  let (zh, zl, huge) : Float × Float × Int64 :=
    if ix < 0x4190000000000000 then -- x < 2^26
      let x2h := x * x
      let x2l := Float.fma x x (-x2h)
      let (wh, wl) := fastTwoSum (x2h - 1.0) x2l
      let sh := wh.sqrt
      let sl := (wl - Float.fma sh sh (-wh)) / (2.0 * sh)
      let (zh, zl) := fastTwoSum x sh
      let (zh, zl) := fastTwoSum zh (zl + sl)
      (zh, zl, 0)
    else if ix < 0x4330000000000000 then (2.0 * x, -0.5 / x, 0) -- x < 2^52
    else (x, 0, 1)
  let tz := zh.toBits
  let e : Int64 := (tz >>> 52).toInt64 - 0x3ff + huge
  let tf := Float.ofBits ((tz &&& (0xfffffffffffff : UInt64)) ||| ((0x3ff : UInt64) <<< 52))
  let ed := ofInt64 e
  let ((th, tl), (l0, l1, l2), (_, el1, el2)) := Asinh.refineTables a ed
  let dh := th * tf
  let dl := Float.fma th tf (-dh)
  let sh := tl * tf
  let sl := Float.fma tl tf (-sh)
  let (xh, xl) := fastTwoSum (dh - 1.0) dl
  let xl := if zl != 0.0 then
      xl + th * Float.ofBits (zl.toBits - (e <<< 52).toUInt64)
    else xl
  let (xh, xl) := addDD xh xl sh sl
  let sl := xh * (Asinh.refCl[0]! + xh * (Asinh.refCl[1]! + xh * Asinh.refCl[2]!))
  let (sh, sl) := Asinh.polyDD xh xl Asinh.refCh 3 sl
  let (sh, sl) := Asinh.mulDD xh xl sh sl
  let (sh, sl) := addDD sh sl el1 el2
  let (sh, sl) := addDD sh sl l1 l2
  let (v0, v2) := fastTwoSum l0 sh
  let (v1, v2) := fastTwoSum v2 sl
  let v0 := v0 * 2.0
  let v1 := Sinh.nudge (v1 * 2.0) (v2 * 2.0)
  let t := v1.toBits
  let er := (t + 7) &&& (0xfffffffffffff : UInt64)
  let b0 : UInt64 := v0.toBits
  let de := ((b0 >>> 52) &&& (0x7ff : UInt64)) - ((t >>> 52) &&& (0x7ff : UInt64))
  let res := v0 + v1
  if de > 102 || er < 15 then database x res else res

/-- Coefficients for `1 < x < 0x1.1e83e425aee63p+0`. -/
@[expose] public def c1 : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-4", hexf!"0x1.3333333332f95p-6", hexf!"-0x1.6db6db6d5534cp-8",
    hexf!"0x1.f1c71c1e04356p-10", hexf!"-0x1.6e8b8e3e40d58p-11", hexf!"0x1.1c4ba825ac4fep-12",
    hexf!"-0x1.c9045534e6d9ep-14", hexf!"0x1.71fedae26a76bp-15", hexf!"-0x1.f1f4f8cc65342p-17"]⟩

/-- Coefficients for `111.75 ≤ x < 738`. -/
@[expose] public def c3 : FloatArray := ⟨#[
    hexf!"0x1.5c4b6148816e2p-66", hexf!"-0x1.000000000005cp-2", hexf!"-0x1.7fffffebf3e6cp-4",
    hexf!"-0x1.aab6691f2bae7p-5"]⟩

/-- Coefficients for `738 ≤ x < 32896`. -/
@[expose] public def c4 : FloatArray := ⟨#[
    hexf!"-0x1.7f77c8429c6c6p-67", hexf!"-0x1.ffffffffff214p-3", hexf!"-0x1.8000268641bfep-4"]⟩

/-- Coefficients for `32896 ≤ x < 0x1.ap+31`. -/
@[expose] public def c5 : FloatArray := ⟨#[
    hexf!"0x1.7a0ed2effdd1p-67", hexf!"-0x1.000000017d048p-2"]⟩

end CRMath.Acosh

open CRMath CRMath.Acosh in
/-- `acosh x`, correctly rounded to nearest even. Port of CORE-MATH's `cr_acosh`. -/
@[expose] public def Float.crAcosh (x : Float) : Float :=
  let ix := x.toBits
  if ix ≥ 0x7ff0000000000000 then -- x < 0, NaN or +∞
    if ix == 0x7ff0000000000000 || ix <<< 1 > (0x7ff : UInt64) <<< 53 then x + x
    else 0.0 / 0.0
  else if ix ≤ 0x3ff0000000000000 then -- 0 ≤ x ≤ 1
    if ix == 0x3ff0000000000000 then 0.0 else 0.0 / 0.0
  else if ix < 0x3ff1e83e425aee63 then -- 1 < x < 0x1.1e83e425aee63p+0
    let z := x - 1.0
    let iz := -0.25 / z
    let zt := 2.0 * z
    let sh := zt.sqrt
    let sl := Float.fma sh sh (-zt) * (sh * iz)
    let z2 := z * z
    let z4 := z2 * z2
    let ds := Float.fma (sh * z) (c1[0]! + z * (((c1[1]! + z * c1[2]!) + z2 * (c1[3]! +
      z * c1[4]!)) + z4 * ((c1[5]! + z * c1[6]!) + z2 * (c1[7]! + z * c1[8]!)))) sl
    let eps := ds * hexf!"0x1.00p-50" - hexf!"0x1p-104" * sh
    let lb := sh + (ds - eps)
    let ub := sh + (ds + eps)
    if lb == ub then lb else one z sh sl
  else
    let (t, off, g, eps) : UInt64 × UInt64 × Float × Float :=
      if ix < 0x405bf00000000000 then -- x < 111.75
        let x2h := x * x
        let wh := x2h - 1.0
        let wl := Float.fma x x (-x2h)
        let sh := wh.sqrt
        let ish := 0.5 / wh
        let sl := (wl - Float.fma sh sh (-wh)) * (sh * ish)
        let (th, tl) := DoubleDouble.fastTwoSum x sh
        let tl := tl + sl
        (th.toBits, 0x3ff, tl / th, hexf!"0x1.81p-63")
      else if ix < 0x4087100000000000 then -- x < 738
        let z := 1.0 / (x * x)
        (ix, 0x3fe, c3[0]! + z * (c3[1]! + z * (c3[2]! + z * c3[3]!)), hexf!"0x1.c3p-63")
      else if ix < 0x40e0100000000000 then -- x < 32896
        let z := 1.0 / (x * x)
        (ix, 0x3fe, c4[0]! + z * (c4[1]! + z * c4[2]!), hexf!"0x1.9ap-63")
      else if ix < 0x41ea000000000000 then -- x < 0x1.ap+31
        let z := 1.0 / (x * x)
        (ix, 0x3fe, c5[0]! + z * c5[1]!, hexf!"0x1.99p-63")
      else (ix, 0x3fe, 0, hexf!"0x1.b2p-63")
    let ed := DoubleDouble.ofInt64 ((t >>> 52).toInt64 - off.toInt64)
    let (dx, f, lh, l1lo, l2lo) := Asinh.logFast (t &&& 0xfffffffffffff)
    let lh := lh + hexf!"0x1.62e42fefa38p-1" * ed
    let t1 := hexf!"0x1.ef35793c7673p-45" * ed + (l1lo + l2lo)
    let ll := dx + (g + (f + t1))
    let lb := lh + (ll - eps)
    let ub := lh + (ll + eps)
    if lb == ub then lb else refine x (hexf!"0x1.71547652b82fep+0" * lb)
