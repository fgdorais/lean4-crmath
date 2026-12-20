/-
Copyright (c) 2022-2026 Alexei Sibidanov and Paul Zimmermann. Lean port (c) 2026 François G.
Dorais. Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble

/-!
# Correctly rounded `atan2` for `Float32`

Port of CORE-MATH's `cr_atan2f` (`src/binary32/atan2/atan2f.c`, commit 97a2730) by Alexei
Sibidanov and Paul Zimmermann. Only round-to-nearest-even is supported, and errno/exception flags
are not modeled.
-/

namespace CRMath.Atan2f

/-- Numerator of the rational approximation `atan z ≈ z * cn(z²) / cd(z²)` for `|z| ≤ 1`. -/
@[expose] public def cn : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.40e0698f94c35p+1", hexf!"0x1.248c5da347f0dp+1",
    hexf!"0x1.d873386572976p-1", hexf!"0x1.46fa40b20f1dp-3", hexf!"0x1.33f5e041eed0fp-7",
    hexf!"0x1.546bbf28667c5p-14"]⟩

/-- Denominator of the rational approximation. -/
@[expose] public def cd : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.6b8b143a3f6dap+1", hexf!"0x1.8421201d18ed5p+1",
    hexf!"0x1.8221d086914ebp+0", hexf!"0x1.670657e3a07bap-2", hexf!"0x1.0f4951fd1e72dp-5",
    hexf!"0x1.b3874b8798286p-11"]⟩

/-- `π` rounded to binary64. -/
@[expose] public def pi : Float := hexf!"0x1.921fb54442d18p+1"

/-- `π / 2` rounded to binary64. -/
@[expose] public def pi2 : Float := hexf!"0x1.921fb54442d18p+0"

/-- Offsets `off[i]` by quadrant `i = 4 * sign y + 2 * sign x + (|y| > |x|)`. -/
@[expose] public def off : FloatArray := ⟨#[0.0, pi2, pi, pi2, -0.0, -pi2, -pi, -pi2]⟩

/-- Low parts of the offsets. -/
@[expose] public def offl : FloatArray := ⟨#[
    0.0, hexf!"0x1.1a62633145c07p-54", hexf!"0x1.1a62633145c07p-53", hexf!"0x1.1a62633145c07p-54",
    -0.0, hexf!"-0x1.1a62633145c07p-54", hexf!"-0x1.1a62633145c07p-53",
    hexf!"-0x1.1a62633145c07p-54"]⟩

/-- Double-double coefficients of the accurate odd polynomial for `atan`, `{hi, lo}` pairs. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"-0x1.f54b39202367p-108", hexf!"-0x1.5555555555555p-2",
    hexf!"-0x1.5555555553c5bp-56", hexf!"0x1.999999999999ap-3", hexf!"-0x1.999999a03b7b1p-57",
    hexf!"-0x1.2492492492492p-3", hexf!"-0x1.249243845da75p-57", hexf!"0x1.c71c71c71c71cp-4",
    hexf!"0x1.c71758a0994cfp-58", hexf!"-0x1.745d1745d1746p-4", hexf!"0x1.773a136088f0cp-59",
    hexf!"0x1.3b13b13b13b14p-4", hexf!"-0x1.80e1a68002b5ap-58", hexf!"-0x1.111111111110fp-4",
    hexf!"0x1.509ec760b1712p-58", hexf!"0x1.e1e1e1e1e1d9fp-5", hexf!"0x1.ac329985f21c6p-59",
    hexf!"-0x1.af286bca1a4fbp-5", hexf!"-0x1.733f50c077ddap-59", hexf!"0x1.861861860df4bp-5",
    hexf!"-0x1.e3d7be4c4f7efp-59", hexf!"-0x1.642c8590271acp-5", hexf!"-0x1.f507c4cd57f3dp-59",
    hexf!"0x1.47ae1474e5e95p-5", hexf!"-0x1.2a2236f400b31p-63", hexf!"-0x1.2f684ba2df0d2p-5",
    hexf!"0x1.c8917e625652ep-60", hexf!"0x1.1a7b9462444aep-5", hexf!"0x1.9f014770ba99ap-59",
    hexf!"-0x1.08420542dfdf2p-5", hexf!"-0x1.269b5b87ea3c6p-60", hexf!"0x1.f07b9d85e9e7ap-6",
    hexf!"-0x1.382cb6d9e62aap-63", hexf!"-0x1.d41abbafee9bcp-6", hexf!"-0x1.e34acb821089ap-60",
    hexf!"0x1.bac495a191284p-6", hexf!"0x1.71c573cb85acp-60", hexf!"-0x1.a3f05da330b5cp-6",
    hexf!"0x1.89f376cc690d7p-60", hexf!"0x1.8f0f71dd71f45p-6", hexf!"0x1.d9ec721225064p-61",
    hexf!"-0x1.7b649e65046fbp-6", hexf!"-0x1.8fdde9c5935eap-61", hexf!"0x1.67ccaafe6a94ep-6",
    hexf!"0x1.01ecd1b84b532p-61", hexf!"-0x1.528df69730b57p-6", hexf!"-0x1.d8251501b2b7p-60",
    hexf!"0x1.396309aafbd36p-6", hexf!"0x1.8bbcce2773e0cp-60", hexf!"-0x1.19fe2fc6ddc6ap-6",
    hexf!"-0x1.c40d6f4eeee8bp-61", hexf!"0x1.e624313891fc1p-7", hexf!"0x1.20cc7590c1a1ep-64",
    hexf!"-0x1.8af3578592d2fp-7", hexf!"0x1.de3b15c37f067p-64", hexf!"0x1.296bd710c7f77p-7",
    hexf!"0x1.5c3e4434f420fp-61", hexf!"-0x1.98784ba29866cp-8", hexf!"0x1.3a6200b2f6dc8p-62",
    hexf!"0x1.f768a067c89a6p-9", hexf!"-0x1.ac1c06c977a74p-64", hexf!"-0x1.11f0c2a247746p-9",
    hexf!"0x1.d551cfc3d45bdp-65", hexf!"0x1.02e03a233033dp-10", hexf!"-0x1.23564e0d06dbp-69",
    hexf!"-0x1.a0dc69bc309bfp-12", hexf!"0x1.f756430f06439p-72", hexf!"0x1.177dfa90ec884p-13",
    hexf!"-0x1.db3bfc5776783p-67", hexf!"-0x1.2ef944b87e2d2p-15", hexf!"0x1.19318d105a999p-71",
    hexf!"0x1.fd49cf4251e6ep-18", hexf!"-0x1.3bf24affec5adp-72", hexf!"-0x1.36fab0b722d3ap-20",
    hexf!"0x1.f3a497841e34ap-75", hexf!"0x1.ea66b8828c9d9p-24", hexf!"-0x1.7fefc41e5a088p-79",
    hexf!"-0x1.767ab6da14ccfp-28", hexf!"0x1.418403c6477f4p-84"]⟩

/-- `1` or `-1` according to the sign bit `s` (`sgn[s]`). -/
@[expose, inline] public def sgn (s : UInt32) : Float := if s == 0 then 1.0 else -1.0

/-- `atan2 y x` when `y / x` is tiny, using `z - z³ / 3` (`cr_atan2f_tiny`). -/
@[expose] public def tiny (y x : Float32) : Float32 :=
  let dy := widen y
  let dx := widen x
  let z := dy / dx
  let e := Float.fma (-z) dx dy
  let zz := z * z
  let cz := hexf!"-0x1.5555555555555p-2" * z
  let e := e / dx + cz * zz
  let t := z.toBits
  let t := if t &&& 0xfffffff == 0 then (if z * e > 0.0 then t + 1 else t - 1) else t
  narrow (Float.ofBits t)

open DoubleDouble in
/-- Accurate path of `cr_atan2f`, with `gt = (|y| > |x|)` and quadrant index `i`. -/
@[expose] public def accurate (zy zx : Float) (gt : Bool) (i : Nat) : Float :=
  let (zh, zl) :=
    if !gt then
      let zh := zy / zx
      (zh, Float.fma zh (-zx) zy / zx)
    else
      let zh := zx / zy
      (zh, Float.fma zh (-zy) zx / zy)
  let (z2h, z2l) := mulDD zh zl zh zl
  let (ph, pl) := polyDD z2h z2l c 40
  let s := if gt then -1.0 else 1.0
  let zh := zh * s
  let zl := zl * s
  let (ph, pl) := mulDD zh zl ph pl
  let sh := ph + off[i]!
  let sl := (((off[i]! - sh) + ph) + pl) + offl[i]!
  let (sh, sl) := fastTwoSum sh sl
  let th := sh.toBits
  let th :=
    if sh + sh * hexf!"0x1p-60" == sh - sh * hexf!"0x1p-60" then
      let th := if sh * sl < 0.0 then th - (if th &&& 0xfffffff == 0 then 1 else 0) else th
      if sh * sl > 0.0 then th ||| 1 else th
    else th
  Float.ofBits th

end CRMath.Atan2f

open CRMath CRMath.Atan2f in
/-- `atan2 y x`, the argument of `x + i y` in radians (in `[-π, π]` before rounding), correctly
rounded to nearest even. Zeros and infinities are handled as in C (C99 Annex F), for example
`atan2 (±0) (-0) = ±π`, `atan2 (±0) (+0) = ±0` and `atan2 ∞ (-∞) = 3π/4` (rounded). Port of
CORE-MATH's `cr_atan2f`. -/
@[expose] public def Float32.crAtan2 (y x : Float32) : Float32 :=
  let ux := x.toBits
  let uy := y.toBits
  let ax := ux &&& 0x7fffffff
  let ay := uy &&& 0x7fffffff
  let sx := ux >>> 31
  let sy := uy >>> 31
  if ay ≥ 0x7f800000 || ax ≥ 0x7f800000 then -- x or y is NaN or ±∞
    if ay > 0x7f800000 || ax > 0x7f800000 then x + y
    else
      let yinf := ay == 0x7f800000
      let xinf := ax == 0x7f800000
      narrow <|
        if yinf && xinf then
          (if sx != 0 then hexf!"0x1.2d97c7f3321d2p+1" else hexf!"0x1.921fb54442d18p-1") * sgn sy
        else if xinf then (if sx != 0 then pi else 0.0) * sgn sy
        else pi2 * sgn sy
  else if ay == 0 && ax == 0 then
    let i := (sy * 4 + sx * 2).toNat
    narrow (if sx != 0 then off[i]! + offl[i]! else off[i]!)
  else if ay == 0 && sx == 0 then narrow (0.0 * sgn sy)
  else
    let gt := ay > ax
    let i := (sy * 4 + sx * 2 + (if gt then 1 else 0)).toNat
    let zx := widen x
    let zy := widen y
    let (mg, mn) : Float × Float := if gt then (1.0, 0.0) else (0.0, 1.0)
    let z := (mg * zx + mn * zy) / (mg * zy + mn * zx)
    let d := ax.toInt32 - ay.toInt32
    let r :=
      if d < 0xd800000 && d > -0xd800000 then -- 27 <<< 23
        let z2 := z * z
        let z4 := z2 * z2
        let z8 := z4 * z4
        let cn0 := cn[0]! + z2 * cn[1]!
        let cn2 := cn[2]! + z2 * cn[3]!
        let cn4 := cn[4]! + z2 * cn[5]!
        let cn6 := cn[6]!
        let cn0 := cn0 + z4 * cn2
        let cn4 := cn4 + z4 * cn6
        let cn0 := cn0 + z8 * cn4
        let cd0 := cd[0]! + z2 * cd[1]!
        let cd2 := cd[2]! + z2 * cd[3]!
        let cd4 := cd[4]! + z2 * cd[5]!
        let cd6 := cd[6]!
        let cd0 := cd0 + z4 * cd2
        let cd4 := cd4 + z4 * cd6
        let cd0 := cd0 + z8 * cd4
        cn0 / cd0
      else 1.0
    let z := z * (if gt then -1.0 else 1.0)
    let r := z * r + off[i]!
    if ((r.toBits + 8) &&& 0xfffffff) ≤ 16 then
      if ay < ax && (ax - ay) >>> 23 ≥ 25 then tiny y x
      else narrow (accurate zy zx gt i)
    else narrow r
