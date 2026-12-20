/-
Copyright (c) 2023-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Float.Sinh

/-!
# Correctly rounded `cosh` for `Float`

Port of CORE-MATH's `cr_cosh` (`src/binary64/cosh/cosh.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.

The tables, the argument reduction and `as_exp_accurate` are the same as in `cr_sinh` (and
`muldd`, `polydd` round in the same order), so they are taken from `CRMath.Sinh`.
-/

namespace CRMath.Cosh

/-- Coefficients of `as_cosh_zero` (pairs `(high, low)`) for degrees 2 to 8. -/
@[expose] public def zeroCh : FloatArray := ⟨#[
    hexf!"0x1p-1", hexf!"-0x1.c7e8db669f624p-111", hexf!"0x1.5555555555555p-5",
    hexf!"0x1.5555555556135p-59", hexf!"0x1.6c16c16c16c17p-10", hexf!"-0x1.f49f4a6e838f2p-65",
    hexf!"0x1.a01a01a01a01ap-16", hexf!"0x1.a4ffbe15316aap-76"]⟩

/-- Coefficients of `as_cosh_zero` for degrees 10 to 16. -/
@[expose] public def zeroCl : FloatArray := ⟨#[
    hexf!"0x1.27e4fb7789f5cp-22", hexf!"0x1.1eed8eff9089cp-29", hexf!"0x1.939749ce13dadp-37",
    hexf!"0x1.ae9891efb6691p-45"]⟩

/-- Exceptional cases `(|x|, high, low)`. -/
@[expose] public def db : FloatArray := ⟨#[
    hexf!"0x1.9a5e3cbe1985ep-4", hexf!"0x1.01492f72f984bp+0", hexf!"-0x1p-107",
    hexf!"0x1.52a11832e847dp-3", hexf!"0x1.0381e68cac923p+0", hexf!"0x1p-104",
    hexf!"0x1.bf0305e2c6c37p-3", hexf!"0x1.061f4c39e16f2p+0", hexf!"0x1p-107",
    hexf!"0x1.17326ffc09f68p-2", hexf!"0x1.099318a43ac8p+0", hexf!"0x1p-104",
    hexf!"0x1.3d27bf16d8bdbp-2", hexf!"0x1.0c6091056e06ap+0", hexf!"-0x1p-107",
    hexf!"0x1.03923f2b47c07p-1", hexf!"0x1.219c1989e3373p+0", hexf!"-0x1p-54",
    hexf!"0x1.a6031cd5f93bap-1", hexf!"0x1.5bff041b260fep+0", hexf!"-0x1p-107",
    hexf!"0x1.104b648f113a1p+0", hexf!"0x1.9efdca62b700ap+0", hexf!"-0x1p-109",
    hexf!"0x1.1585720f35cd9p+0", hexf!"0x1.a5bf3acfde4b2p+0", hexf!"0x1p-105",
    hexf!"0x1.e9cc7ed2e1a7ep+0", hexf!"0x1.bb0ff220d8eb5p+1", hexf!"-0x1p-53",
    hexf!"0x1.43180ea854696p+1", hexf!"0x1.91f1122b6b63ap+2", hexf!"0x1p-102",
    hexf!"0x1.725811dcf6782p+2", hexf!"0x1.45ea160ddc71fp+7", hexf!"-0x1p-100",
    hexf!"0x1.5afd56f7d565bp+3", hexf!"0x1.8ff8e0ccea7cp+14", hexf!"0x1p-90",
    hexf!"0x1.759a2ad4c4d56p+3", hexf!"0x1.cb62eec26bd78p+15", hexf!"-0x1p-92",
    hexf!"0x1.7fce95ea5c653p+3", hexf!"0x1.3bf8009648dcp+16", hexf!"0x1p-88",
    hexf!"0x1.743d5609348acp+4", hexf!"0x1.7a87a8bb7fa28p+32", hexf!"-0x1p-22",
    hexf!"0x1.e07e71bfcf06fp+5", hexf!"0x1.91ec4412c344fp+85", hexf!"0x1p-24",
    hexf!"0x1.6474c604cc0d7p+6", hexf!"0x1.7a8f65ad009bdp+127", hexf!"-0x1p+20",
    hexf!"0x1.54cd1fea7663ap+7", hexf!"0x1.c90810d354618p+244", hexf!"0x1p+135",
    hexf!"0x1.2da9e5e6af0bp+8", hexf!"0x1.27d6fe867d6f6p+434", hexf!"0x1p+329",
    hexf!"0x1.d6479eba7c971p+8", hexf!"0x1.62a88613629b6p+677", hexf!"-0x1p+568"]⟩

/-- Correction for the exceptional cases (`as_cosh_database`). -/
@[expose] public def database (x f : Float) : Float :=
  loop (db.size / 3)
where
  /-- Linear search (the C code uses a binary search on the sorted table). -/
  loop : Nat → Float
  | 0 => f
  | i + 1 => if db[3 * i]! == x.abs then db[3 * i + 1]! + db[3 * i + 2]! else loop i

/-- Accurate path for `|x| < 1/8` (`as_cosh_zero`). -/
@[expose] public def zero (x : Float) : Float :=
  let x2 := x * x
  let x2l := Float.fma x x (-x2)
  let y2 := x2 * (zeroCl[0]! + x2 * (zeroCl[1]! + x2 * (zeroCl[2]! + x2 * zeroCl[3]!)))
  let (y1, y2) := Sinh.polyDD x2 x2l zeroCh 4 y2
  let (y1, y2) := Sinh.mulDD y1 y2 x2 x2l
  let (y0, y1) := DoubleDouble.fastTwoSum 1.0 y1
  let (y1, y2) := DoubleDouble.fastTwoSum y1 y2
  let y1 := Sinh.nudge y1 y2
  if y1.toBits &&& 0xfffffffffffff == 0xfffffffffffff then database x (y0 + y1) else y0 + y1

/-- Coefficients of the fast path for `|x| < 1/8`. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1p-1", hexf!"0x1.5555555555554p-5", hexf!"0x1.6c16c16c1d0cp-10",
    hexf!"0x1.a01a0075066b4p-16", hexf!"0x1.27faff8dcc1c8p-22"]⟩

/-- `rh + rl` when its last bits are not too close to a rounding boundary, else via the
exceptional cases (the end of `cr_cosh`). -/
@[expose, inline] public def finish (x rh rl : Float) : Float :=
  let (rh, rl) := DoubleDouble.fastTwoSum rh rl
  let ml := (rl.toBits + 8) &&& 0xfffffffffffff
  let rh := rh + rl
  if ml ≤ 16 then database x rh else rh

end CRMath.Cosh

open CRMath CRMath.Cosh in
/-- `cosh x`, correctly rounded to nearest even. Even, with `cosh (±∞) = ∞`. Port of CORE-MATH's
`cr_cosh`. -/
@[expose] public def Float.crCosh (x : Float) : Float :=
  let ax := x.abs
  let aix := ax.toBits
  if aix < 0x3fc0000000000000 then -- |x| < 1/8
    if aix < 0x3e50000000000000 then Float.fma ax hexf!"0x1p-55" 1.0 -- |x| < 0x1p-26
    else
      let x2 := x * x
      let x4 := x2 * x2
      let p := x2 * ((c[0]! + x2 * c[1]!) + x4 * ((c[2]! + x2 * c[3]!) + x4 * c[4]!))
      let e := x2 * hexf!"0x1.84p-51"
      let lb := 1.0 + (p - e)
      let ub := 1.0 + (p + e)
      if lb == ub then lb else zero x
  else if aix > 0x408633ce8fb9f87d then -- |x| > 0x1.633ce8fb9f87dp+9
    if aix > 0x7ff0000000000000 then x + x -- NaN
    else if aix == 0x7ff0000000000000 then ax -- ±∞
    else hexf!"0x1p1023" * 2.0
  else
    let (t, il, th, tl, dx) := Sinh.reduce ax
    let jl := -il
    let ie := il >>> 12
    let je := jl >>> 12
    let dx2 := dx * dx
    let mx := -dx
    let pp := Sinh.expm1Fast dx dx2
    if aix > 0x4014000000000000 then -- |x| > 5
      if aix > 0x40425e4f7b2737fa then -- |x| ≳ 36.736801
        let sp := Float.ofBits ((1021 + ie).toUInt64 <<< 52)
        let rl := tl + th * pp
        let e := hexf!"0x1.1b578c96db19bp-63" * th -- 0.12e-18
        let lb := th + (rl - e)
        let ub := th + (rl + e)
        if lb == ub then (lb * sp) * 2.0
        else
          let (th, tl) := Sinh.expAccurate ax t th tl
          let (th, tl) := DoubleDouble.fastTwoSum th tl
          let ml := (tl.toBits + 8) &&& 0xfffffffffffff
          let th := ((th + tl) * 2.0) * sp
          if ml ≤ 16 then database x th else th
      else -- 5 < |x| < 36.736801
        let sp := Sinh.scale ie
        let sm := Sinh.scale je
        let qh := Expm1.t0[2 * ((jl >>> 6) &&& 0x3f).toUInt64.toNat + 1]! *
          Expm1.t1[2 * (jl &&& 0x3f).toUInt64.toNat + 1]!
        let th := th * sp
        let tl := tl * sp
        let qh := qh * sm
        let pm := Sinh.expm1Fast mx dx2
        let em := qh + qh * pm
        let rl := (tl + em) + th * pp
        let e := hexf!"0x1.202p-63" * th
        let lb := th + (rl - e)
        let ub := th + (rl + e)
        if lb == ub then lb
        else
          let (th, tl) := Sinh.expAccurate ax t th tl
          if aix > 0x403f666666666666 then -- |x| > 0x1.f666666666666p+4
            let rh := th + qh
            finish x rh (((th - rh) + qh) + tl)
          else
            let (qh, ql) := Sinh.table jl
            let (qh, ql) := Sinh.expAccurate (-ax) (-t) (qh * sm) (ql * sm)
            let rh := th + qh
            finish x rh ((((th - rh) + qh) + ql) + tl)
    else -- 1/8 ≤ |x| ≤ 5
      let sp := Sinh.scale ie
      let sm := Sinh.scale je
      let (qh, ql) := Sinh.table jl
      let th := th * sp
      let tl := tl * sp
      let qh := qh * sm
      let ql := ql * sm
      let pm := Sinh.expm1Fast mx dx2
      let fpl := tl + th * pp
      let fml := ql + qh * pm
      let rh := th + qh
      let rl := (((th - rh) + qh) + fml) + fpl
      let e := hexf!"0x1.c0ap-62" * rh
      let lb := rh + (rl - e)
      let ub := rh + (rl + e)
      if lb == ub then lb
      else
        let (th, tl) := Sinh.expAccurate ax t th tl
        let (qh, ql) := Sinh.expAccurate (-ax) (-t) qh ql
        let rh := th + qh
        finish x rh ((((th - rh) + qh) + ql) + tl)
