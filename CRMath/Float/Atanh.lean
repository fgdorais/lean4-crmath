/-
Copyright (c) 2023-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Float.Asinh

/-!
# Correctly rounded `atanh` for `Float`

Port of CORE-MATH's `cr_atanh` (`src/binary64/atanh/atanh.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.

The tables `B`, `r1`, `r2`, `t1` to `t4`, `LL` and the refinement polynomial are the same as in
`cr_asinh`, so they are taken from `CRMath.Asinh`, as are `adddd`, `muldd_acc` and `polydd`,
which round in the same way in both C files.
-/

namespace CRMath.Atanh

open DoubleDouble

/-- Fast two-difference: `s + e = x - y` exactly when `|x| ≥ |y|` (`fasttwosub`). -/
@[expose, inline] public def fastTwoSub (x y : Float) : Float × Float :=
  let s := x - y
  let z := x - s
  (s, z - y)

/-- Product of two double-doubles, not renormalized (`muldd` of `atanh.c`). -/
@[expose, inline] public def mulDD (xh xl ch cl : Float) : Float × Float :=
  let ahlh := ch * xl
  let alhh := cl * xh
  let ahhh := ch * xh
  (ahhh, Float.fma ch xh (-ahhh) + (alhh + ahlh))

/-- Product of a double-double and a double, not renormalized (`mulddd` of `atanh.c`). -/
@[expose, inline] public def mulDDD (xh xl ch : Float) : Float × Float :=
  let hh := xh * ch
  (hh, Float.fma ch xh (-hh) + xl * ch)

/-- Coefficients of `as_atanh_zero` (pairs `(high, low)`) for degrees 3 to 27. -/
@[expose] public def zeroCh : FloatArray := ⟨#[
    hexf!"0x1.5555555555555p-2", hexf!"0x1.5555555555555p-56", hexf!"0x1.999999999999ap-3",
    hexf!"-0x1.999999999611cp-57", hexf!"0x1.2492492492492p-3", hexf!"0x1.2492490f76b25p-57",
    hexf!"0x1.c71c71c71c71cp-4", hexf!"0x1.c71cd5c38a112p-58", hexf!"0x1.745d1745d1746p-4",
    hexf!"-0x1.7556c4165f4cap-59", hexf!"0x1.3b13b13b13b14p-4", hexf!"-0x1.b893c3b36052ep-59",
    hexf!"0x1.1111111111105p-4", hexf!"0x1.4e1afd723ed1fp-59", hexf!"0x1.e1e1e1e1e2678p-5",
    hexf!"-0x1.f86ea96fb1435p-59", hexf!"0x1.af286bc9f90ccp-5", hexf!"0x1.1e51a6e54fde9p-60",
    hexf!"0x1.8618618c779b6p-5", hexf!"-0x1.ab913de95c3bfp-61", hexf!"0x1.642c84aa383ebp-5",
    hexf!"0x1.632e747641b12p-59", hexf!"0x1.47ae2d205013cp-5", hexf!"-0x1.0c9617e7bcff2p-60",
    hexf!"0x1.2f664d60473f9p-5", hexf!"0x1.3adb3e2b7f35ep-61"]⟩

/-- Coefficients of `as_atanh_zero` for degrees 29 to 37. -/
@[expose] public def zeroCl : FloatArray := ⟨#[
    hexf!"0x1.1a9a91fd692afp-5", hexf!"0x1.06dfbb35e7f44p-5", hexf!"0x1.037bed4d7588fp-5",
    hexf!"0x1.5aca6d6d720d6p-6", hexf!"0x1.99ea5700d53a5p-5"]⟩

/-- Accurate path for `|x| < 1/4` (`as_atanh_zero`). -/
@[expose] public def zero (x : Float) : Float :=
  let x2 := x * x
  let x2l := Float.fma x x (-x2)
  let y2 := x2 * (zeroCl[0]! + x2 * (zeroCl[1]! + x2 * (zeroCl[2]! + x2 * (zeroCl[3]! +
    x2 * zeroCl[4]!))))
  let (y1, y2) := Asinh.polyDD x2 x2l zeroCh 13 y2
  let (y1, y2) := mulDDD y1 y2 x
  let (y1, y2) := Asinh.mulDD x2 x2l y1 y2
  let (y0, y1) := fastTwoSum x y1
  let (y1, y2) := fastTwoSum y1 y2
  y0 + Sinh.nudge y1 y2

/-- Coefficients of the fast path for `|x| < 1/4`. -/
@[expose] public def cs : FloatArray := ⟨#[
    hexf!"0x1.999999999999ap-3", hexf!"0x1.2492492492244p-3", hexf!"0x1.c71c71c79715fp-4",
    hexf!"0x1.745d16f777723p-4", hexf!"0x1.3b13ca4174634p-4", hexf!"0x1.110c9724989bdp-4",
    hexf!"0x1.e2d17608a5b2ep-5", hexf!"0x1.a0b56308cba0bp-5", hexf!"0x1.fb6341208ad2ep-5"]⟩

/-- `log (1 / r1[i]) / 2` as pairs `(low, high)`. -/
@[expose] public def l1 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"-0x1.532c1269e2038p-27",
    hexf!"0x1.62e5p-7", hexf!"0x1.ce42d81b54e84p-27", hexf!"0x1.62e3cp-6",
    hexf!"-0x1.25826f815ec3dp-26", hexf!"0x1.0a2acp-5", hexf!"0x1.0db1b1e7cee11p-26",
    hexf!"0x1.62e4ap-5", hexf!"-0x1.1f3a8c6c95003p-26", hexf!"0x1.bb9dcp-5",
    hexf!"-0x1.774cd4fb8c30dp-26", hexf!"0x1.0a2b2p-4", hexf!"0x1.452e56c030a0ap-29",
    hexf!"0x1.3687fp-4", hexf!"0x1.6b63c4966a79ap-28", hexf!"0x1.62e41p-4",
    hexf!"-0x1.b20a21ccb525ep-28", hexf!"0x1.8f40ap-4", hexf!"0x1.4006cfb3d8f85p-26",
    hexf!"0x1.bb9d1p-4", hexf!"-0x1.cdb026b310c41p-26", hexf!"0x1.e7f9bp-4",
    hexf!"-0x1.69124fdc0f16dp-26", hexf!"0x1.0a2b08p-3", hexf!"-0x1.084656cdc2727p-26",
    hexf!"0x1.205958p-3", hexf!"-0x1.376fa8b0357fdp-26", hexf!"0x1.3687cp-3",
    hexf!"0x1.e56ae55a47b4ap-28", hexf!"0x1.4cb5e8p-3", hexf!"0x1.070ff8834eeb4p-26",
    hexf!"0x1.62e44p-3", hexf!"0x1.623516109f4fep-26", hexf!"0x1.79129p-3",
    hexf!"-0x1.ec656b95fbdacp-29", hexf!"0x1.8f40bp-3", hexf!"0x1.f0ca2e729f51p-28",
    hexf!"0x1.a56ed8p-3", hexf!"-0x1.7d260a858354ap-26", hexf!"0x1.bb9d68p-3",
    hexf!"0x1.e7279075503d3p-27", hexf!"0x1.d1cb9p-3", hexf!"0x1.39e1a0a503873p-27",
    hexf!"0x1.e7f9dp-3", hexf!"0x1.cd86d7b87c3d6p-26", hexf!"0x1.fe27d8p-3",
    hexf!"0x1.060ab88de341ep-26", hexf!"0x1.0a2b24p-2", hexf!"0x1.20a860d3f939p-28",
    hexf!"0x1.154244p-2", hexf!"-0x1.dacee95fc2f1p-27", hexf!"0x1.205974p-2",
    hexf!"0x1.45de3a86e0acap-26", hexf!"0x1.2b707p-2", hexf!"0x1.c164cbfb991afp-27",
    hexf!"0x1.3687bp-2", hexf!"0x1.d3f66b24225efp-26", hexf!"0x1.419ec4p-2",
    hexf!"0x1.fc023efa144bap-26", hexf!"0x1.4cb5f8p-2", hexf!"0x1.086a8af6f26cp-28",
    hexf!"0x1.57cd28p-2", hexf!"-0x1.05c610ca86c39p-30", hexf!"0x1.62e43p-2"]⟩

/-- `log (1 / r2[i]) / 2` as pairs `(low, high)`. -/
@[expose] public def l2 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"-0x1.37e152a129e4ep-28",
    hexf!"0x1.632p-12", hexf!"-0x1.3f6c916b8be9cp-26", hexf!"0x1.63p-11",
    hexf!"0x1.20505936739d5p-26", hexf!"0x1.0a24p-10", hexf!"-0x1.23e2e8cb541bap-26",
    hexf!"0x1.62dcp-10", hexf!"-0x1.acb7983ac4f5ep-32", hexf!"0x1.bbap-10",
    hexf!"0x1.6f7c7689c63aep-28", hexf!"0x1.0a2ap-9", hexf!"0x1.f5ca695b4c58bp-30",
    hexf!"0x1.368cp-9", hexf!"-0x1.c6c18bd953226p-27", hexf!"0x1.62e6p-9",
    hexf!"0x1.7a516c34846bdp-26", hexf!"0x1.8f46p-9", hexf!"-0x1.f3b83dd8b853p-27",
    hexf!"0x1.bbap-9", hexf!"-0x1.c3459046e4e57p-31", hexf!"0x1.e8p-9",
    hexf!"0x1.b5c7e34cb79f6p-38", hexf!"0x1.0a2cp-8", hexf!"-0x1.2487e9af9a692p-27",
    hexf!"0x1.205cp-8", hexf!"0x1.f21bbc4ad79cep-26", hexf!"0x1.3687p-8",
    hexf!"-0x1.550ffc857b731p-29", hexf!"0x1.4cb7p-8", hexf!"0x1.87458ec1b7b34p-27",
    hexf!"0x1.62e2p-8", hexf!"0x1.103d4fe83ee81p-26", hexf!"0x1.7911p-8",
    hexf!"0x1.810483d3b398cp-27", hexf!"0x1.8f44p-8", hexf!"-0x1.2085cb340608ep-27",
    hexf!"0x1.a573p-8", hexf!"0x1.12698a119c42fp-26", hexf!"0x1.bb9dp-8",
    hexf!"-0x1.edb8c172b4c33p-26", hexf!"0x1.d1ccp-8", hexf!"-0x1.8b55b87a5e238p-26",
    hexf!"0x1.e7fep-8", hexf!"0x1.be5e17763f78ap-26", hexf!"0x1.fe2bp-8",
    hexf!"-0x1.c2d496790073ep-30", hexf!"0x1.0a2a8p-7", hexf!"0x1.6542f523abeecp-26",
    hexf!"0x1.1541p-7", hexf!"-0x1.b7fdbe5b193f8p-26", hexf!"0x1.205ap-7",
    hexf!"0x1.fa4d42fe30c7cp-26", hexf!"0x1.2b7p-7", hexf!"0x1.0d46ad04adc86p-26",
    hexf!"0x1.36888p-7", hexf!"-0x1.1c22d02d17c4cp-26", hexf!"0x1.419fp-7",
    hexf!"0x1.a7d1e330dcccep-30", hexf!"0x1.4cb7p-7", hexf!"0x1.187025e656ba3p-31",
    hexf!"0x1.57cdp-7", hexf!"-0x1.532c1269e2038p-27", hexf!"0x1.62e5p-7"]⟩

/-- Coefficients of `(log (1 + 2 dx) - 2 dx) / 2` (from degree 2). -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"-0x1p+0", hexf!"0x1.555555555553p+0", hexf!"-0x1.fffffffffffap+0",
    hexf!"0x1.99999e33a6366p+1", hexf!"-0x1.555559ef9525fp+2"]⟩

/-- Exceptional cases `(|x|, high, low)`. -/
@[expose] public def db : FloatArray := ⟨#[
    hexf!"0x1.2dbb7b1c91363p-2", hexf!"0x1.36f33d51c264dp-2", hexf!"0x1p-56",
    hexf!"0x1.c493dc899e4a5p-2", hexf!"0x1.e611aa58ab608p-2", hexf!"-0x1p-56"]⟩

/-- Correction for the exceptional cases (`as_atanh_database`). -/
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

/-- Accurate path (`as_atanh_refine`): `zh + zl ≈ (1 + |x|) / (1 - |x|)` and
`a ≈ log2 (zh + zl)`. -/
@[expose] public def refine (x zh zl a : Float) : Float :=
  let tz := zh.toBits
  let e : Int64 := (tz >>> 52).toInt64 - 0x3ff
  let tf := Float.ofBits ((tz &&& (0xfffffffffffff : UInt64)) ||| ((0x3ff : UInt64) <<< 52))
  let ed := e.toFloat
  let v := (a - ed) + hexf!"0x1.00008p+0"
  let i := (v.toBits - ((0x3ff : UInt64) <<< 52)) >>> 36
  let i1 := (i >>> 12).toNat
  let i2 := ((i >>> 8) &&& 0xf).toNat
  let i3 := ((i >>> 4) &&& 0xf).toNat
  let i4 := (i &&& 0xf).toNat
  let el2 := hexf!"0x1.f97b57a079ap-104" * ed
  let el1 := hexf!"-0x1.0ca86c3898dp-50" * ed
  let el0 := hexf!"0x1.62e42fefa3ap-2" * ed
  let LL := Asinh.LL
  let ll (m : Nat) : Float :=
    (LL[3 * i1 + m]! + LL[51 + 3 * i2 + m]!) + (LL[102 + 3 * i3 + m]! + LL[153 + 3 * i4 + m]!)
  let t12 := Asinh.t1[i1]! * Asinh.t2[i2]!
  let t34 := Asinh.t3[i3]! * Asinh.t4[i4]!
  let th := t12 * t34
  let tl := Float.fma t12 t34 (-th)
  let dh := th * tf
  let dl := Float.fma th tf (-dh)
  let sh := tl * tf
  let sl := Float.fma tl tf (-sh)
  let (xh, xl) := fastTwoSum (dh - 1.0) dl
  let xl := xl + th * Float.ofBits (zl.toBits - (e <<< 52).toUInt64)
  let (xh, xl) := Asinh.addDD xh xl sh sl
  let rc := Asinh.refCl
  let sl := xh * (rc[0]! + xh * (rc[1]! + xh * rc[2]!))
  let (sh, sl) := Asinh.polyDD xh xl Asinh.refCh 3 sl
  let (sh, sl) := Asinh.mulDD xh xl sh sl
  let (sh, sl) := Asinh.addDD sh sl el1 el2
  let (sh, sl) := Asinh.addDD sh sl (ll 1) (ll 2)
  let (v0, v2) := fastTwoSum (ll 0 + el0) sh
  let (v1, _) := fastTwoSum v2 sl
  let t := v1.toBits
  -- v1 a power of 2: in all such cases `v1` and `v2` have the same sign
  let t := if t &&& (0xfffffffffffff : UInt64) == 0 then t + 1 else t
  let er := (t + 1) &&& (0xfffffffffffff : UInt64)
  let b0 : UInt64 := v0.toBits
  let de := ((b0 >>> 52) &&& (0x7ff : UInt64)) - ((t >>> 52) &&& (0x7ff : UInt64))
  let sgn := CRMath.copySign 1.0 x
  let res := v0 * sgn + Float.ofBits t * sgn
  if de > 104 || er < 3 then database x res else res

end CRMath.Atanh

open CRMath CRMath.Atanh in
/-- `atanh x`, correctly rounded to nearest even. Odd, with `atanh (±1) = ±∞`; `atanh x` is NaN for
`|x| > 1`. Port of CORE-MATH's `cr_atanh`. -/
@[expose] public def Float.crAtanh (x : Float) : Float :=
  let ax := x.abs
  let aix := ax.toBits
  if aix ≥ 0x3ff0000000000000 then -- |x| ≥ 1
    if aix == 0x3ff0000000000000 then CRMath.copySign 1.0 x / 0.0
    else if aix > 0x7ff0000000000000 then x + x -- NaN
    else (-1.0 : Float).sqrt
  else if aix < 0x3fd0000000000000 then -- |x| < 1/4
    if aix < 0x3e4d12ed0af1a27f then Float.fma x hexf!"0x1p-55" x -- |x| < 0x1.d12ed0af1a27fp-27
    else
      let x2 := x * x
      let dx2 := Float.fma x x (-x2)
      let x4 := x2 * x2
      let x3 := x2 * x
      let x8 := x4 * x4
      let dx3 := Float.fma x2 x (-x3) + dx2 * x
      let p := ((cs[0]! + x2 * cs[1]!) + x4 * (cs[2]! + x2 * cs[3]!)) +
        x8 * (((cs[4]! + x2 * cs[5]!) + x4 * (cs[6]! + x2 * cs[7]!)) + x8 * cs[8]!)
      let t := Float.fma x2 p hexf!"0x1.5555555555555p-56"
      let (ph, pl) := DoubleDouble.fastTwoSum hexf!"0x1.5555555555555p-2" t
      let (ph, pl) := mulDD ph pl x3 dx3
      let (ph, tl) := DoubleDouble.fastTwoSum x ph
      let pl := pl + tl
      let eps := x * (x4 * hexf!"0x1.dp-53" + hexf!"0x1p-103")
      let lb := ph + (pl - eps)
      let ub := ph + (pl + eps)
      if lb == ub then lb else zero x
  else
    let (ph, pl) := DoubleDouble.fastTwoSum 1.0 ax
    let (qh, ql) := fastTwoSub 1.0 ax
    let iqh := 1.0 / qh
    let th := ph * iqh
    let tl := Float.fma ph iqh (-th) +
      (pl + ph * (Float.fma (-qh) iqh 1.0 - ql * iqh)) * iqh
    let tb := th.toBits
    let ed := ((tb >>> 52).toInt64 - 0x3ff).toFloat
    let t := tb &&& (0xfffffffffffff : UInt64)
    let i := (t >>> 47).toNat
    let d := (t &&& 0x7fffffffffff).toInt64
    let j := (t + (Asinh.bc0[i]! <<< 33) + (Asinh.bc1[i]! * (d >>> 16)).toUInt64) >>> 42
    let tf := Float.ofBits (t ||| ((0x3ff : UInt64) <<< 52))
    let i1 := (j >>> 5).toNat
    let i2 := (j &&& 0x1f).toNat
    let r := (0.5 * Asinh.r1[i1]!) * Asinh.r2[i2]!
    let dx := Float.fma r tf (-0.5)
    let dx2 := dx * dx
    let rx := r * tf
    let dxl := Float.fma r tf (-rx)
    let f := dx2 * ((c[0]! + dx * c[1]!) + dx2 * ((c[2]! + dx * c[3]!) + dx2 * c[4]!))
    let lh := (l1[2 * i1 + 1]! + l2[2 * i2 + 1]!) + hexf!"0x1.62e42fefa3ap-2" * ed
    let (lh, ll) := DoubleDouble.fastTwoSum lh (rx - 0.5)
    let ll := ll + (((hexf!"-0x1.0ca86c3898dp-50" * ed + (l1[2 * i1]! + l2[2 * i2]!)) + dxl) +
      (0.5 * tl) / th)
    let ll := ll + f
    let sgn := CRMath.copySign 1.0 x
    let lh := lh * sgn
    let ll := ll * sgn
    let eps := hexf!"0x1.6f83716782967p-75" + dx2 * hexf!"0x1p-49" -- 38e-24 + dx2 * 2^-49
    let lb := lh + (ll - eps)
    let ub := lh + (ll + eps)
    if lb == ub then lb
    else
      let (th, tl) := DoubleDouble.fastTwoSum th tl
      refine x th tl (hexf!"0x1.71547652b82fep+1" * (lh + ll).abs)
