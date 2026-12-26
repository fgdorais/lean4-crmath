/-
Copyright (c) 2023-2026 Alexei Sibidanov and Paul Zimmermann. Lean port (c) 2026 François G.
Dorais. Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Float.Expm1

/-!
# Correctly rounded `sinh` for `Float`

Port of CORE-MATH's `cr_sinh` (`src/binary64/sinh/sinh.c`, commit 97a2730) by Alexei Sibidanov
and Paul Zimmermann. Only round-to-nearest-even is supported, and errno/exception flags are not
modeled.

The tables `t0`, `t1` and the constants `l2h`, `l2l`, `l2ll` are the same as in `cr_expm1`, so
they are taken from `CRMath.Expm1`. The helpers below (`as_exp_accurate` and the double-double
operations of `sinh.c`) are shared with `Float.crCosh`.
-/

namespace CRMath.Sinh

/-- Product of two double-doubles, in the rounding order of `sinh.c` (`muldd`). -/
@[expose, inline] public def mulDD (xh xl ch cl : Float) : Float × Float :=
  let h := xh * ch
  (h, (Float.fma xh ch (-h) + xh * cl) + xl * ch)

/-- Product of a double-double and a double, in the rounding order of `sinh.c` (`mulddd`). -/
@[expose, inline] public def mulDDD (xh xl ch : Float) : Float × Float :=
  let h := xh * ch
  (h, Float.fma xh ch (-h) + xl * ch)

/-- Horner evaluation of a polynomial with `n ≥ 1` double-double coefficients `(c[2i], c[2i+1])`
(high part first) at a double-double point, with an extra low part `l` added to the leading
coefficient (`polydd` of `sinh.c`). -/
@[expose, inline] public def polyDD (xh xl : Float) (c : FloatArray) (n : Nat) (l : Float) :
    Float × Float :=
  let (ch, cl) := DoubleDouble.fastTwoSum c[2 * (n - 1)]! l
  loop (n - 1) ch (cl + c[2 * (n - 1) + 1]!)
where
  /-- Horner loop over coefficients `i - 1, …, 0`. -/
  loop : Nat → Float → Float → Float × Float
  | 0, ch, cl => (ch, cl)
  | i + 1, ch, cl =>
    let (ch, cl) := mulDD xh xl ch cl
    let (ch, e) := DoubleDouble.fastTwoSum c[2 * i]! ch
    loop i ch ((cl + c[2 * i + 1]!) + e)

/-- Coefficients of `as_exp_accurate` (pairs `(high, low)`). -/
@[expose] public def accCh : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.6c16bd194535dp-94", hexf!"0x1p-1",
    hexf!"-0x1.8259d904fd34fp-93", hexf!"0x1.5555555555555p-3", hexf!"0x1.53e93e9f26e62p-57"]⟩

/-- `exp x` as a double-double, given `t` and the double-double `th + tl ≈ 2 ^ (t / 4096)`
(possibly scaled by a power of 2), where `t` is close to `x * 4096 / log 2`
(`as_exp_accurate`). -/
@[expose] public def expAccurate (x t th tl : Float) : Float × Float :=
  let dx := x - Expm1.l2h * t
  let dxl := Expm1.l2l * t
  let dxll := Expm1.l2ll * t + Float.fma Expm1.l2l t (-dxl)
  let dxh := dx + dxl
  let dxl := ((dx - dxh) + dxl) + dxll
  let fl := dxh * (hexf!"0x1.5555555555555p-5" + dxh * (hexf!"0x1.11111113e93e9p-7" +
    dxh * hexf!"0x1.6c16c169400a7p-10"))
  let (fh, fl) := polyDD dxh dxl accCh 3 fl
  let (fh, fl) := mulDD dxh dxl fh fl
  let (fh, fl) := mulDD th tl fh fl
  let zh := th + fh
  let zl := (th - zh) + fh
  let uh := zh + tl
  let ul := ((zh - uh) + tl) + zl
  let vh := uh + fl
  (vh, ((uh - vh) + fl) + ul)

/-- Moves `y1` one ulp towards `y2` when its significand field is zero (end of `as_sinh_zero`
and `as_cosh_zero`). -/
@[expose, inline] public def nudge (y1 y2 : Float) : Float :=
  let t := y1.toBits
  if t &&& 0xfffffffffffff == 0 then
    Float.ofBits (if (y2.toBits ^^^ t) >>> 63 != 0 then t - 1 else t + 1)
  else y1

/-- Coefficients of `as_sinh_zero` (pairs `(high, low)`). -/
@[expose] public def zeroCh : FloatArray := ⟨#[
    hexf!"0x1.5555555555555p-3", hexf!"0x1.555555555552fp-57", hexf!"0x1.1111111111111p-7",
    hexf!"0x1.11111115cf00dp-63", hexf!"0x1.a01a01a01a01ap-13", hexf!"0x1.a0011c925b85cp-73",
    hexf!"0x1.71de3a556c734p-19", hexf!"-0x1.b4e2835532bcdp-73", hexf!"0x1.ae64567f54482p-26",
    hexf!"-0x1.defcf17a6ab79p-81"]⟩

/-- Accurate path for `|x| < 1/4` (`as_sinh_zero`). -/
@[expose] public def zero (x : Float) : Float :=
  let x2 := x * x
  let x2l := Float.fma x x (-x2)
  let y2 := x2 * (hexf!"0x1.6124613aef206p-33" + x2 * (hexf!"0x1.ae7f36beea815p-41" +
    x2 * hexf!"0x1.95785063cd974p-49"))
  let (y1, y2) := polyDD x2 x2l zeroCh 5 y2
  let (y1, y2) := mulDDD y1 y2 x
  let (y1, y2) := mulDD y1 y2 x2 x2l
  let (y0, y1) := DoubleDouble.fastTwoSum x y1
  let (y1, y2) := DoubleDouble.fastTwoSum y1 y2
  y0 + nudge y1 y2

/-- Exceptional cases `(|x|, high, low)`. -/
@[expose] public def db : FloatArray := ⟨#[
    hexf!"0x1.364303e1ad8f6p-2", hexf!"0x1.3b07e0c779ddap-2", hexf!"-0x1.bcp-106",
    hexf!"0x1.4169f234f23b9p-2", hexf!"0x1.46b7b3b358f99p-2", hexf!"-0x1p-56",
    hexf!"0x1.616cc75d49226p-2", hexf!"0x1.687bd068c1c1ep-2", hexf!"0x1.ap-111",
    hexf!"0x1.ae3773250e7d2p-2", hexf!"0x1.bafc3479fc9ccp-2", hexf!"-0x1p-105",
    hexf!"0x1.b7efa91915c95p-2", hexf!"0x1.c59869f17b483p-2", hexf!"-0x1p-104",
    hexf!"0x1.d68039861ab53p-2", hexf!"0x1.e73b46abb01e1p-2", hexf!"-0x1.2p-109",
    hexf!"0x1.e90f16eb88c09p-2", hexf!"0x1.fbdd4a37760b7p-2", hexf!"-0x1.f8p-108",
    hexf!"0x1.a3fc7e4dd47d1p-1", hexf!"0x1.d4b21ebf542fp-1", hexf!"0x1.ep-107",
    hexf!"0x1.aa3b649a96091p-1", hexf!"0x1.dd32c5ed1e93p-1", hexf!"0x1.8ap-106",
    hexf!"0x1.c13876341b62ep-1", hexf!"0x1.fd1d7f1c8170cp-1", hexf!"0x1.72p-105",
    hexf!"0x1.2f5d3b178914ap+0", hexf!"0x1.7b8516ffd2406p+0", hexf!"-0x1.28p-104",
    hexf!"0x1.3ffc12b81cbc2p+0", hexf!"0x1.9a0ff413a1af3p+0", hexf!"0x1.cp-107",
    hexf!"0x1.44f65dff00782p+0", hexf!"0x1.a38a3c3227609p+0", hexf!"-0x1p-103",
    hexf!"0x1.7346e3c591a14p+0", hexf!"0x1.01e9cfa77b855p+1", hexf!"0x1.p-102",
    hexf!"0x1.b6e2c73f41415p+0", hexf!"0x1.57e377b3f0b4bp+1", hexf!"-0x1p-102",
    hexf!"0x1.dc5059d4e507dp+0", hexf!"0x1.9168c60ed5256p+1", hexf!"0x1.c6p-104",
    hexf!"0x1.f737f1e8378c7p+0", hexf!"0x1.bffd3f94f40fbp+1", hexf!"0x1.a4p-104",
    hexf!"0x1.3359640329982p+1", hexf!"0x1.5e40df3f985bep+2", hexf!"0x1.97p-102",
    hexf!"0x1.58a4ff5adac35p+1", hexf!"0x1.d671928665bddp+2", hexf!"0x1p-102",
    hexf!"0x1.8c0a26d055288p+1", hexf!"0x1.6056b06a21918p+3", hexf!"-0x1.bep-102",
    hexf!"0x1.bc3c2d0c95f52p+1", hexf!"0x1.00fef7383a978p+4", hexf!"0x1.61p-100",
    hexf!"0x1.0a19aebb51e9p+3", hexf!"0x1.fee8f69c4cd25p+10", hexf!"0x1.48p-95",
    hexf!"0x1.3eb8f61734227p+3", hexf!"0x1.4ab1cf45e4e26p+13", hexf!"0x1p-90",
    hexf!"0x1.43a81752eabe7p+3", hexf!"0x1.81d364845ecfap+13", hexf!"-0x1p-90",
    hexf!"0x1.16369cd53bb69p+4", hexf!"0x1.0fbc6c02b1c9p+24", hexf!"-0x1.9p-81",
    hexf!"0x1.20e29ea8b51e2p+4", hexf!"0x1.08b8abba28abcp+25", hexf!"0x1.9bp-79",
    hexf!"0x1.92a5c27afbe82p+4", hexf!"0x1.3c81f9a247253p+35", hexf!"0x1p-67",
    hexf!"0x1.a1e4f11b513d7p+4", hexf!"0x1.9a65b6c2e2185p+36", hexf!"-0x1.bcp-70",
    hexf!"0x1.c089fcf166171p+4", hexf!"0x1.5c452e0e37569p+39", hexf!"0x1.4p-69",
    hexf!"0x1.e42a98b3a0be5p+4", hexf!"0x1.938768ca4f8aap+42", hexf!"0x1.6dp-62",
    hexf!"0x1.04db52248cbb8p+5", hexf!"0x1.0794072349523p+46", hexf!"0x1.0e8p-57",
    hexf!"0x1.21bc021eeb97ep+5", hexf!"0x1.3065064a170fbp+51", hexf!"0x1.088p-52",
    hexf!"0x1.39fc4d3bb711p+5", hexf!"0x1.8a4e90733b95ep+55", hexf!"0x1.6ep-50",
    hexf!"0x1.3c895d86e96c9p+5", hexf!"0x1.0f33837882a6p+56", hexf!"-0x1.28p-49",
    hexf!"0x1.e07e71bfcf06fp+5", hexf!"0x1.91ec4412c344fp+85", hexf!"0x1p-24",
    hexf!"0x1.f7216c4b435c9p+5", hexf!"0x1.a97e7be23e65ap+89", hexf!"-0x1p-15",
    hexf!"0x1.6474c604cc0d7p+6", hexf!"0x1.7a8f65ad009bdp+127", hexf!"-0x1.08p+20",
    hexf!"0x1.7a60ee15e3e9dp+6", hexf!"0x1.62e4dc3bbf53fp+135", hexf!"0x1.bp+29",
    hexf!"0x1.1f0da93354198p+7", hexf!"0x1.0bd73b73fc74cp+206", hexf!"0x1.59p+102",
    hexf!"0x1.54cd1fea7663ap+7", hexf!"0x1.c90810d354618p+244", hexf!"0x1.2p+135",
    hexf!"0x1.556c678d5e976p+7", hexf!"0x1.37e7ac4e7f9b3p+245", hexf!"0x1.02p+141",
    hexf!"0x1.7945e34b18a9ap+7", hexf!"0x1.1b0e4936a8c9bp+271", hexf!"-0x1.fap+166",
    hexf!"0x1.2da9e5e6af0bp+8", hexf!"0x1.27d6fe867d6f6p+434", hexf!"0x1.0ap+329",
    hexf!"0x1.54ceba01331d5p+8", hexf!"0x1.9a86785b5ef3ep+490", hexf!"-0x1.22p+386",
    hexf!"0x1.9e7b643238a14p+8", hexf!"0x1.f5da7fe652978p+596", hexf!"0x1p+493",
    hexf!"0x1.c7206c1b753e4p+8", hexf!"0x1.8670de0b68cadp+655", hexf!"-0x1.78p+548",
    hexf!"0x1.d6479eba7c971p+8", hexf!"0x1.62a88613629b6p+677", hexf!"-0x1.4p+568",
    hexf!"0x1.eb9914d4ac1c8p+8", hexf!"0x1.2b67eff65dce8p+708", hexf!"-0x1.02p+603",
    hexf!"0x1.0bc04af1b09f5p+9", hexf!"0x1.7b1d97c902985p+771", hexf!"0x1.56p+666",
    hexf!"0x1.26ee1a46d8c8bp+9", hexf!"0x1.fbe20477df4a7p+849", hexf!"-0x1.55p+745",
    hexf!"0x1.4a869881f72acp+9", hexf!"0x1.9ea7540a3d1f9p+952", hexf!"-0x1.2dp+848"]⟩

/-- Correction for the exceptional cases (`as_sinh_database`). -/
@[expose] public def database (x f : Float) : Float :=
  loop (db.size / 3)
where
  /-- Linear search (the C code uses a binary search on the sorted table). -/
  loop : Nat → Float
  | 0 => f
  | i + 1 =>
    if db[3 * i]! == x.abs then
      let sgn := CRMath.copySign 1.0 x
      sgn * db[3 * i + 1]! + sgn * db[3 * i + 2]!
    else loop i

/-- Coefficients of the fast path for `|x| < 1/4`. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.5555555555555p-3", hexf!"0x1.111111111151ep-7", hexf!"0x1.a01a019d0c767p-13",
    hexf!"0x1.71de444a96e11p-19", hexf!"0x1.ae8465375242p-26"]⟩

/-- Coefficients of the fast path for `exp dx - 1`. -/
@[expose] public def ch : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1p-1", hexf!"0x1.5555555aaaaaep-3",
    hexf!"0x1.55555551c98cp-5"]⟩

/-- Argument reduction shared by `cr_sinh` and `cr_cosh`, for `1/8 ≤ ax < 711`: returns `t`,
the integer `il = round (ax * 4096 / log 2)`, and the double-double `th + tl ≈ 2 ^ (il / 4096)`
up to the factor `2 ^ (il >> 12)`, and `dx = ax - t * log 2 / 4096`. -/
@[expose, inline] public def reduce (ax : Float) : Float × Int64 × Float × Float × Float :=
  let v0 := Float.fma ax hexf!"0x1.71547652b82fep+12" hexf!"0x1.8000002p+26"
  let t := Float.ofBits (v0.toBits &&& 0xfffffffffc000000) - hexf!"0x1.8p26"
  let il := ((v0.toBits <<< 14) >>> 40).toInt64
  let i1 := (il &&& 0x3f).toUInt64.toNat
  let i0 := ((il >>> 6) &&& 0x3f).toUInt64.toNat
  let t0h := Expm1.t0[2 * i0 + 1]!
  let t0l := Expm1.t0[2 * i0]!
  let t1h := Expm1.t1[2 * i1 + 1]!
  let t1l := Expm1.t1[2 * i1]!
  let th := t0h * t1h
  let tl := (t0h * t1l + t1h * t0l) + Float.fma t0h t1h (-th)
  let dx := (ax - Expm1.l2h * t) + Expm1.l2l * t
  (t, il, th, tl, dx)

/-- The double-double `qh + ql ≈ 2 ^ (jl / 4096)` up to the factor `2 ^ (jl >> 12)`. -/
@[expose, inline] public def table (jl : Int64) : Float × Float :=
  let j1 := (jl &&& 0x3f).toUInt64.toNat
  let j0 := ((jl >>> 6) &&& 0x3f).toUInt64.toNat
  let q0h := Expm1.t0[2 * j0 + 1]!
  let q0l := Expm1.t0[2 * j0]!
  let q1h := Expm1.t1[2 * j1 + 1]!
  let q1l := Expm1.t1[2 * j1]!
  let qh := q0h * q1h
  (qh, (q0h * q1l + q1h * q0l) + Float.fma q0h q1h (-qh))

/-- `2 ^ (k - 1)` (normal results only). -/
@[expose, inline] public def scale (k : Int64) : Float := Float.ofBits ((1022 + k).toUInt64 <<< 52)

/-- `exp p - 1` for the fast paths. -/
@[expose, inline] public def expm1Fast (p p2 : Float) : Float :=
  p * ((ch[0]! + p * ch[1]!) + p2 * (ch[2]! + p * ch[3]!))

/-- `rh + rl` when its last bits are not too close to a rounding boundary, else via the
exceptional cases (the end of `cr_sinh`). -/
@[expose, inline] public def finish (x rh rl : Float) : Float :=
  let (rh, rl) := DoubleDouble.fastTwoSum rh rl
  let ml := (rl.toBits + 8) &&& 0xfffffffffffff
  let sgn := CRMath.copySign 1.0 x
  let rh := sgn * rh + sgn * rl
  if ml ≤ 16 then database x rh else rh

end CRMath.Sinh

open CRMath CRMath.Sinh in
/-- `sinh x`, correctly rounded to nearest even. Odd, with `sinh (±∞) = ±∞`. Port of CORE-MATH's
`cr_sinh`. -/
@[expose] public def Float.crSinh (x : Float) : Float :=
  let ax := x.abs
  let aix := ax.toBits
  if aix < 0x3fd0000000000000 then -- |x| < 1/4
    if aix < 0x3e57137449123ef7 then Float.fma x hexf!"0x1p-55" x -- |x| < 0x1.7137449123ef7p-26
    else
      let x2 := x * x
      let x3 := x2 * x
      let x4 := x2 * x2
      let p := x3 * ((c[0]! + x2 * c[1]!) + x4 * ((c[2]! + x2 * c[3]!) + x4 * c[4]!))
      let e := x3 * hexf!"0x1.cp-53"
      let lb := x + (p - e)
      let ub := x + (p + e)
      if lb == ub then lb else zero x
  else if aix > 0x408633ce8fb9f87d then -- |x| ≳ 710.47586
    if aix ≥ 0x7ff0000000000000 then x + x -- NaN, ±∞
    else CRMath.copySign hexf!"0x1p1023" x * 2.0
  else
    let sgn := CRMath.copySign 1.0 x
    let (t, il, th, tl, dx) := reduce ax
    let jl := -il
    let ie := il >>> 12
    let je := jl >>> 12
    let dx2 := dx * dx
    let mx := -dx
    let pp := expm1Fast dx dx2
    if aix > 0x4014000000000000 then -- |x| > 5
      if aix > 0x40425e4f7b2737fa then -- |x| ≳ 36.736801
        let sp := Float.ofBits ((1021 + ie).toUInt64 <<< 52)
        let rh := sgn * th
        let rl := sgn * (tl + th * pp)
        let e := hexf!"0x1.1b6p-63" * th
        let lb := rh + (rl - e)
        let ub := rh + (rl + e)
        if lb == ub then (lb * sp) * 2.0
        else
          let (th, tl) := expAccurate ax t th tl
          let (th, tl) := DoubleDouble.fastTwoSum th tl
          let th := sgn * th
          let tl := sgn * tl
          let ml := (tl.toBits + 8) &&& 0xfffffffffffff
          let th := ((th + tl) * 2.0) * sp
          if ml ≤ 16 then database x th else th
      else -- 5 < |x| < 36.736801
        let sp := scale ie
        let sm := scale je
        let qh := Expm1.t0[2 * ((jl >>> 6) &&& 0x3f).toUInt64.toNat + 1]! *
          Expm1.t1[2 * (jl &&& 0x3f).toUInt64.toNat + 1]!
        let th := th * sp
        let tl := tl * sp
        let qh := qh * sm
        let pm := expm1Fast mx dx2
        let em := qh + qh * pm
        let rh := sgn * th
        let rl := sgn * ((tl - em) + th * pp)
        let e := hexf!"0x1.202p-63" * rh
        let lb := rh + (rl - e)
        let ub := rh + (rl + e)
        if lb == ub then lb
        else
          let (th, tl) := expAccurate ax t th tl
          if aix > 0x403f666666666666 then -- |x| > 31.4
            let rh := th - qh
            finish x rh (((th - rh) - qh) + tl)
          else
            let (qh, ql) := table jl
            let (qh, ql) := expAccurate (-ax) (-t) (qh * sm) (ql * sm)
            let rh := th - qh
            finish x rh ((((th - rh) - qh) - ql) + tl)
    else -- 1/4 ≤ |x| ≤ 5
      let sp := scale ie
      let sm := scale je
      let (qh, ql) := table jl
      let th := th * sp
      let tl := tl * sp
      let qh := qh * sm
      let ql := ql * sm
      let pm := expm1Fast mx dx2
      let fpl := tl + th * pp
      let fml := ql + qh * pm
      let rh := th - qh
      let rl := (((th - rh) - qh) - fml) + fpl
      let e := hexf!"0x1.c0ap-62" * (sgn * rh)
      let lb := sgn * rh + (sgn * rl - e)
      let ub := sgn * rh + (sgn * rl + e)
      if lb == ub then lb
      else
        let (th, tl) := expAccurate ax t th tl
        let (qh, ql) := expAccurate (-ax) (-t) qh ql
        let rh := th - qh
        finish x rh ((((th - rh) - qh) - ql) + tl)
