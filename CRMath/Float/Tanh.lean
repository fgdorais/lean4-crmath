/-
Copyright (c) 2023-2026 Alexei Sibidanov, Cyprien Peignier, Paul Zimmermann. Lean port (c) 2026
François G. Dorais. Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Float.Sinh

/-!
# Correctly rounded `tanh` for `Float`

Port of CORE-MATH's `cr_tanh` (`src/binary64/tanh/tanh.c`, commit 97a2730) by Alexei Sibidanov,
Cyprien Peignier and Paul Zimmermann. Only round-to-nearest-even is supported, and errno/exception
flags are not modeled.

The tables `t0`, `t1`, the constants `l2h`, `l2l`, `l2ll` and the coefficients of
`as_exp_accurate` are the same as in `cr_expm1` and `cr_sinh`, so they are taken from
`CRMath.Expm1` and `CRMath.Sinh`. The double-double products of `tanh.c` renormalize their
results, so `as_exp_accurate` is ported again here.
-/

namespace CRMath.Tanh

open DoubleDouble

/-- Fast two-difference: `s + e = x - y` exactly when `|x| ≥ |y|` (`fasttwosub`). -/
@[expose, inline] public def fastTwoSub (x y : Float) : Float × Float :=
  let s := x - y
  let z := x - s
  (s, z - y)

/-- Product of two double-doubles, renormalized (`muldd_acc`). -/
@[expose, inline] public def mulDD (xh xl ch cl : Float) : Float × Float :=
  let plh := xl * ch
  let phl := xh * cl
  let phh := xh * ch
  fastTwoSum phh (Float.fma xh ch (-phh) + (phl + plh))

/-- Product of a double-double and a double, renormalized (`mulddd_acc`). -/
@[expose, inline] public def mulDDD (xh xl c : Float) : Float × Float :=
  let pl := xl * c
  let ph := xh * c
  fastTwoSum ph (Float.fma xh c (-ph) + pl)

/-- Horner evaluation of a polynomial with `n ≥ 1` double-double coefficients `(c[2i], c[2i+1])`
(high part first) at a double-double point, with an extra low part `l` added to the leading
coefficient (`polydd` of `tanh.c`). -/
@[expose, inline] public def polyDD (xh xl : Float) (c : FloatArray) (n : Nat) (l : Float) :
    Float × Float :=
  let (ch, t) := fastTwoSum c[2 * (n - 1)]! l
  loop (n - 1) ch (t + c[2 * (n - 1) + 1]!)
where
  /-- Horner loop over coefficients `i - 1, …, 0`. -/
  loop : Nat → Float → Float → Float × Float
  | 0, ch, cl => (ch, cl)
  | i + 1, ch, cl =>
    let (ch, cl) := mulDD xh xl ch cl
    let (th, tl) := fastTwoSum c[2 * i]! ch
    loop i th ((cl + c[2 * i + 1]!) + tl)

/-- `exp x` as a double-double, given `t` and the double-double `th + tl ≈ 2 ^ (t / 4096)`
(possibly scaled by a power of 2), where `t` is close to `x * 4096 / log 2`
(`as_exp_accurate` of `tanh.c`). -/
@[expose] public def expAccurate (x t th tl : Float) : Float × Float :=
  let dx := x - Expm1.l2h * t
  let dxl := Expm1.l2l * t
  let dxll := Expm1.l2ll * t + Float.fma Expm1.l2l t (-dxl)
  let dxh := dx + dxl
  let dxl := ((dx - dxh) + dxl) + dxll
  let fl := dxh * (hexf!"0x1.5555555555555p-5" + dxh * (hexf!"0x1.11111113e93e9p-7" +
    dxh * hexf!"0x1.6c16c169400a7p-10"))
  let (fh, fl) := polyDD dxh dxl Sinh.accCh 3 fl
  let (fh, fl) := mulDD dxh dxl fh fl
  let (fh, fl) := mulDD th tl fh fl
  let zh := th + fh
  let zl := (th - zh) + fh
  let uh := zh + tl
  let ul := ((zh - uh) + tl) + zl
  let vh := uh + fl
  (vh, ((uh - vh) + fl) + ul)

/-- Exceptional cases `(|x|, high, low)`. -/
@[expose] public def db : FloatArray := ⟨#[
    hexf!"0x1.ac343b179fec4p-3", hexf!"0x1.a612499c53078p-3", hexf!"0x1p-57",
    hexf!"0x1.00764a988bf73p-2", hexf!"0x1.f676484c0703bp-3", hexf!"-0x1p-104",
    hexf!"0x1.17d1e8a63711fp-2", hexf!"0x1.110e96a6c2d96p-2", hexf!"-0x1p-105",
    hexf!"0x1.291c601a05276p-2", hexf!"0x1.210b7d0c03743p-2", hexf!"0x1p-56",
    hexf!"0x1.36f33d51c264dp-2", hexf!"0x1.2dbb7b1c91363p-2", hexf!"-0x1p-106",
    hexf!"0x1.43eaea23649c3p-2", hexf!"0x1.39877ed028641p-2", hexf!"-0x1p-55",
    hexf!"0x1.d88d7550b2826p-2", hexf!"0x1.b9a3637366afdp-2", hexf!"0x1p-56",
    hexf!"0x1.e611aa58ab608p-2", hexf!"0x1.c493dc899e4a6p-2", hexf!"-0x1p-55",
    hexf!"0x1.01efe7ac8c15dp-1", hexf!"0x1.dc3fe1b524821p-2", hexf!"-0x1p-104",
    hexf!"0x1.1005ec0bccabbp-1", hexf!"0x1.f20b1c8557dedp-2", hexf!"-0x1p-55",
    hexf!"0x1.33dfeb0fa4bfep-1", hexf!"0x1.1372f9ee76e99p-1", hexf!"0x1p-55",
    hexf!"0x1.49f24ac5cac35p-1", hexf!"0x1.22c495ff06104p-1", hexf!"-0x1p-104"]⟩

/-- Correction for the exceptional cases (`as_tanh_database`). -/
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

/-- Coefficients of `as_tanh_zero` (pairs `(high, low)`) for degrees 3 to 19. -/
@[expose] public def zeroCh : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-2", hexf!"-0x1.5555555554cc4p-56", hexf!"0x1.1111111111111p-3",
    hexf!"0x1.111110f8c0178p-59", hexf!"-0x1.ba1ba1ba1ba1cp-5", hexf!"0x1.7917c1d676ff5p-59",
    hexf!"0x1.664f4882c10fap-6", hexf!"-0x1.9d5cb27c0af28p-63", hexf!"-0x1.226e355e6c23cp-7",
    hexf!"-0x1.c9674586913f3p-61", hexf!"0x1.d6d3d0e157db3p-9", hexf!"-0x1.71376fa06ce94p-65",
    hexf!"-0x1.7da36452b5e46p-10", hexf!"-0x1.aba8d51bd9cp-65", hexf!"0x1.3558247faa32dp-11",
    hexf!"-0x1.e0cfb423aedfdp-65", hexf!"-0x1.f57d76ea30928p-13", hexf!"-0x1.c30601213cae9p-67"]⟩

/-- Coefficients of `as_tanh_zero` for degrees 21 to 29. -/
@[expose] public def zeroCl : FloatArray := ⟨#[
    hexf!"0x1.967e0a63ca836p-14", hexf!"-0x1.497b99d2a77d1p-15", hexf!"0x1.0ae346258cbdep-16",
    hexf!"-0x1.aade68fb2f076p-18", hexf!"0x1.22e609bf8671fp-19"]⟩

/-- Accurate path for `|x| < 1/4` (`as_tanh_zero`). -/
@[expose] public def zero (x : Float) : Float :=
  let x2 := x * x
  let x2l := Float.fma x x (-x2)
  let y2 := x2 * (zeroCl[0]! + x2 * (zeroCl[1]! + x2 * (zeroCl[2]! + x2 * (zeroCl[3]! +
    x2 * zeroCl[4]!))))
  let (y1, y2) := polyDD x2 x2l zeroCh 9 y2
  let (y1, y2) := mulDDD y1 y2 x
  let (y1, y2) := mulDD y1 y2 x2 x2l
  let (y0, y1) := fastTwoSum x y1
  let (y1, y2) := fastTwoSum y1 y2
  if y1.toBits &&& 0xfffffffffffff == 0 then
    let y1 := Sinh.nudge y1 y2
    if x.abs == hexf!"0x1.ac343b179fec4p-3" then database x (y0 + y1) else y0 + y1
  else y0 + y1

/-- Coefficients of the fast path for `|x| < 1/4`. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-2", hexf!"0x1.1111111110f33p-3", hexf!"-0x1.ba1ba1b9b8ea6p-5",
    hexf!"0x1.664f4838e0a43p-6", hexf!"-0x1.226e17d1bc09bp-7", hexf!"0x1.d6c64dfba2565p-9",
    hexf!"-0x1.7bdd094d327afp-10", hexf!"0x1.1535ad0c31d0ep-11"]⟩

/-- Coefficients of the fast path for `exp (2 dx) - 1`. -/
@[expose] public def ch : FloatArray := ⟨#[
    hexf!"0x1p+1", hexf!"0x1p+1", hexf!"0x1.55555557e54ffp+0",
    hexf!"0x1.55555553a12f4p-1"]⟩

/-- `1 / (qh + ql)` as a double-double, for `qh + ql` normalized. -/
@[expose, inline] public def inv (qh ql : Float) : Float × Float :=
  let rqh := 1.0 / qh
  (rqh, (ql * rqh + Float.fma rqh qh (-1.0)) * -rqh)

/-- Accurate path, given `t`, and the double-double `th + tl ≈ 2 ^ (t / 4096)` (up to a power of
2) with `t ≈ -2 * |x| * 4096 / log 2` (the end of `cr_tanh`). -/
@[expose] public def accurate (x ax t th tl : Float) : Float :=
  let (rh, rl) := expAccurate (-2.0 * ax) t th tl
  let (qh, qd) := fastTwoSum 1.0 rh
  let (qh, ql) := fastTwoSum qh (rl + qd)
  let (rqh, rql) := inv qh ql
  let (ph, pl) := mulDD rh rl rqh rql
  let (rh, rl) := fastTwoSub 0.5 ph
  let (rh, rl) := fastTwoSum rh (rl - pl)
  let res := CRMath.copySign 2.0 x * rh + CRMath.copySign 2.0 x * rl
  if ((rl.toBits + 32) &&& 0xfffffffffffff) < 65 then database x res else res

end CRMath.Tanh

open CRMath CRMath.Tanh in
/-- `tanh x`, correctly rounded to nearest even. Odd, with `tanh (±∞) = ±1`. Port of CORE-MATH's
`cr_tanh`. -/
@[expose] public def Float.crTanh (x : Float) : Float :=
  let ax := x.abs
  let aix := ax.toBits
  if aix ≥ 0x40330fc1931f09ca then -- |x| ≥ 0x1.30fc1931f09cap+4: tanh x rounds to ±1
    if aix > 0x7ff0000000000000 then x + x -- NaN
    else if aix == 0x7ff0000000000000 then CRMath.copySign 1.0 x
    else CRMath.copySign 1.0 x - CRMath.copySign hexf!"0x1p-55" x
  else if aix < 0x3fd0000000000000 then -- |x| < 1/4
    if aix ≤ 0x3e4d12ed0af1a27f then -- |x| ≤ 0x1.d12ed0af1a27fp-27
      if aix == 0 then x else Float.fma x hexf!"-0x1p-55" x
    else
      let x2 := x * x
      let x3 := x2 * x
      let x4 := x2 * x2
      let x8 := x4 * x4
      let p1 := (c[4]! + x2 * c[5]!) + x4 * (c[6]! + x2 * c[7]!)
      let p0 := (c[0]! + x2 * c[1]!) + x4 * (c[2]! + x2 * c[3]!)
      let p0 := (p0 + x8 * p1) * x3
      let (rh, rl) := DoubleDouble.fastTwoSum x p0
      let e := x3 * hexf!"0x1.c0p-52"
      let lb := rh + (rl - e)
      let ub := rh + (rl + e)
      if lb == ub then lb else zero x
  else
    let v0 := Float.fma ax hexf!"-0x1.71547652b82fep+13" hexf!"0x1.8000004p+25"
    let jt := v0.toBits
    let t := Float.ofBits (jt &&& 0xfffffffff8000000) - hexf!"0x1.8p25"
    let i1 := ((jt >>> 27) &&& 0x3f).toNat
    let i0 := ((jt >>> 33) &&& 0x3f).toNat
    let ie := (jt <<< 13).toInt64 >>> 52
    let sp := Float.ofBits ((1023 + ie).toUInt64 <<< 52)
    let t0h := Expm1.t0[2 * i0 + 1]!
    let t1h := Expm1.t1[2 * i1 + 1]!
    let th := t0h * t1h
    let tl := (t0h * Expm1.t1[2 * i1]! + t1h * Expm1.t0[2 * i0]!) + Float.fma t0h t1h (-th)
    let poly (dx : Float) : Float :=
      let dx2 := dx * dx
      dx * ((ch[0]! + dx * ch[1]!) + dx2 * (ch[2]! + dx * ch[3]!))
    if aix < 0x400d76c8b4395810 then -- |x| ≲ 3.683
      let th := th * sp
      let tl := tl * sp
      let dx := (hexf!"-0x1.62e42ffp-14" * t - ax) - hexf!"-0x1.718432a1b0e26p-48" * t
      let (rh, rl) := DoubleDouble.fastTwoSum th (tl + th * poly dx)
      let (qh, qd) := DoubleDouble.fastTwoSum 1.0 rh
      let (rqh, rql) := inv qh (rl + qd)
      let (ph, pl) := mulDD rh rl rqh rql
      let e := rh * hexf!"0x1.0dp-62"
      let (rh', rl') := fastTwoSub 0.5 ph
      let rh' := CRMath.copySign 2.0 x * rh'
      let rl' := CRMath.copySign 2.0 x * (rl' - pl)
      let lb := rh' + (rl' - e)
      let ub := rh' + (rl' + e)
      if lb == ub then lb else accurate x ax t th tl
    else -- 3.683 ≲ |x| < 0x1.30fc1931f09cap+4
      let dx := Float.fma hexf!"-0x1.62e42fefa39efp-14" t (-ax)
      let p := poly dx
      let rh := (t0h * t1h) * sp
      let rh := rh + (p + hexf!"0x1.3p-54" * ax) * rh -- 2 * 0x1.3p-55 * ax
      let e := rh * hexf!"0x1.1p-49"
      let rh := (2.0 * rh) / (1.0 + rh)
      let one := CRMath.copySign 1.0 x
      let rh := CRMath.copySign rh x
      let lb := one - (rh + e)
      let ub := one - (rh - e)
      if lb == ub then lb else accurate x ax t (th * sp) (tl * sp)
