/-
Copyright (c) 2024-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Float.Asin

/-!
# Correctly rounded `acos` for `Float`

Port of CORE-MATH's `cr_acos` (`src/binary64/acos/acos.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The tables `cc`, `s`, `c` and `ct` are the same as in `cr_asin` and are shared with
`Float.crAsin`.
-/

namespace CRMath.Acos

open DoubleDouble Asin in
/-- `acos x` near the approximation `phi` by an angle rotation (`as_acos_refine`). -/
@[expose] public def refine (x phi : Float) : Float :=
  let s2 := x * x
  let dx2 := Float.fma x x (-s2)
  let (c2h, c2l) := fastTwoSum 1.0 (-s2)
  let c2l := c2l - dx2
  let (c2h, c2l) := fastTwoSum c2h c2l
  let ch := c2h.sqrt
  let cl := (c2l - Float.fma ch ch (-c2h)) * (0.5 / ch)
  let (jf, j) := roundEvenInt ((phi - hexf!"0x1.921fb54442d18p+0").abs *
    hexf!"0x1.45f306dc9c883p+4")
  let j := j.toUInt64.toNat
  let Ch := s[2 * (32 - j) + 1]!
  let Cl := s[2 * (32 - j)]!
  let Sh := s[2 * j + 1]!
  let Sl := s[2 * j]!
  let ax := x.abs
  let dsh := ax - Sh
  let dsl := -Sl
  let dch := ch - Ch
  let dcl := cl - Cl
  let magic := hexf!"0x1.8p-4"
  let Sc := Float.fma Sh dch magic - magic
  let dSc := Float.fma Sh dch (-Sc)
  let Cs := Float.fma Ch dsh magic - magic
  let dCs := Float.fma Ch dsh (-Cs)
  let v := Cs - Sc
  let dv := ((Ch * dsl + Cl * dsh) - (Sh * dcl + Sl * dch)) - (dSc - dCs)
  let (v, dv) := fastTwoSum v dv
  let sgn := Float.copySign 1.0 x
  let jt := 32.0 - jf * sgn
  let (v2, dv2) := mulDD v dv v dv
  let v := v * -sgn
  let dv := dv * -sgn
  let fl := v2 * (ct[0]! + v2 * (ct[1]! + v2 * ct[2]!))
  let (fh, fl) := polyDDL v2 dv2 c 5 fl
  let (fh, fl) := mulDD v dv fh fl
  -- `pih + pil + pis` approximates `π / 64`
  let ph := jt * hexf!"0x1.921fb54442dp-5"
  let pl := hexf!"0x1.8469898cc518p-53" * jt
  let ps := hexf!"-0x1.fc8f8cbb5bf6cp-102" * jt
  let (pl, ps) := sumDD fh fl pl ps
  let (ph, pl) := fastTwoSum ph pl
  let (pl, ps) := fastTwoSum pl ps
  let (ph, pl) := fastTwoSum ph pl
  let (pl, ps) := fastTwoSum pl ps
  let t := pl.toBits
  let e := ((t >>> 52) &&& 0x7ff).toInt64 - 1023
  let e := 52 - (107 + e)
  let e := if e < 0 then 0 else e
  let e := (if e > 52 then 52 else e).toUInt64
  let m := ((1 : UInt64) <<< 52) - ((1 : UInt64) <<< e)
  let e := if e == 0 then 64 else e
  if (t + ((1 : UInt64) <<< (e - 1))) &&& m == 0 then
    if x == hexf!"0x1.ffffffffffdc0p-1" then hexf!"0x1.8000000000024p-22" + hexf!"0x1p-76"
    else if x == hexf!"0x1.53ea6c7255e88p-4" then hexf!"0x1.7cdacb6bbe707p+0" + hexf!"0x1p-54"
    else if x == hexf!"0x1.fd737be914578p-11" then hexf!"0x1.91e006d41d8d8p+0" + hexf!"0x1.8p-53"
    else if x == hexf!"0x1.fffffffffff70p-1" then hexf!"0x1.8000000000009p-23" + hexf!"0x1p-77"
    else if x == hexf!"0x1.390e6939cd1a6p-5" then hexf!"0x1.8856a5d3296a4p+0" - hexf!"0x1p-109"
    else
      let t := if (ps.toBits ^^^ t) >>> 63 != 0 then t - 1 else t + 1
      ph + Float.ofBits t
  else ph + pl

open DoubleDouble Asin in
/-- The fast path of `cr_acos` after argument reduction: `f0 + (z + zl) * (cc[j][0] + cc[j][1] +
t * P(t))`, with error bound `eps`. -/
@[expose] public def fast (x f0h f0l z zl t : Float) (j : Nat) (eps : Float) : Float :=
  let b := 8 * j
  let t2 := t * t
  let d := t * ((cc[b + 2]! + t * cc[b + 3]!) +
    t2 * ((cc[b + 4]! + t * cc[b + 5]!) + t2 * (cc[b + 6]! + t * cc[b + 7]!)))
  let (fh, fl) := mulDD z zl cc[b]! (cc[b + 1]! + d)
  let (fh, fl) := fastSum f0h f0l fh fl
  let lb := fh + (fl - eps)
  let ub := fh + (fl + eps)
  if lb != ub then refine x lb else lb

end CRMath.Acos

open CRMath CRMath.Acos DoubleDouble in
/-- `acos x` in radians (in `[0, π]` before rounding), correctly rounded to nearest even.
`acos 1 = +0`, and `acos x` is NaN for `|x| > 1`. Port of CORE-MATH's `cr_acos`. -/
@[expose] public def Float.crAcos (x : Float) : Float :=
  let ux := x.toBits
  let ax := ux <<< 1
  if ax > 0x7fc0000000000000 then -- |x| > 0.5
    let (f0h, f0l) : Float × Float :=
      if ux >>> 63 == 0 then (0.0, 0.0)
      else (hexf!"0x1.921fb54442d18p+1", hexf!"0x1.1a62633145c07p-53")
    if ax ≥ 0x7fe0000000000000 then -- |x| ≥ 1
      if ax == 0x7fe0000000000000 then f0h + f0l
      else if ax > 0xffe0000000000000 then x + x -- NaN
      else 0.0 / 0.0
    else
      -- `acos x = 2 * asin (√((1 - x) / 2))` and `acos x = π - 2 * asin (√((1 + x) / 2))`
      let t := 2.0 - 2.0 * x.abs
      let (jd, j) := roundEvenInt (t * hexf!"0x1p5")
      let z := Float.copySign t.sqrt x
      let zl := Float.fma z z (-t) * ((-0.5 / t) * z)
      let t := 0.25 * t - jd * hexf!"0x1p-7"
      let eps := (z * t).abs * hexf!"0x1.8cp-52" + hexf!"0x1p-105"
      fast x f0h f0l z zl t j.toUInt64.toNat eps
  else
    let f0h := hexf!"0x1.921fb54442d18p+0"
    let f0l := hexf!"0x1.1a62633145c07p-54"
    if ax ≤ 0x7e00000000000000 then -- |x| ≤ 2^-15
      let v := if ax ≤ 0x791967670d2e8fe8 then 0.0
        else (x * x) * (hexf!"-0x1.5555555555555p-3" * x)
      let (h, w) := fastTwoSum f0h (-x)
      let l := v + (w + f0l)
      let eps1 := hexf!"0x1.34p-79"
      let lb := h + (l - eps1)
      let ub := h + (l + eps1)
      if lb != ub then refine x lb else lb
    else
      -- `acos x = π / 2 - asin x`
      let t := x * x
      let (jd, j) := roundEvenInt (t * hexf!"0x1p7")
      let t := Float.fma x x (-hexf!"0x1p-7" * jd)
      let z := -x
      let eps := (z * t) * hexf!"0x1.81p-52"
      fast x f0h f0l z 0.0 t j.toUInt64.toNat eps
