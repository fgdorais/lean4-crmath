/-
Copyright (c) 2022-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble

/-!
# Correctly rounded `sin` for `Float32`

Port of CORE-MATH's `cr_sinf` (`src/binary32/sin/sinf.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The argument reductions `rbig`, `rltl` and `rltl0` and the polynomials `a` and `b` are shared with
`Float32.crCos` (`cosf.c` has the same code), and `rbig` with `Float32.crTan`.
-/

namespace CRMath.Sinf

/-- Bits of `2 / π`, least significant word first (`ipi`). -/
@[expose] public def ipi : Array Nat :=
  #[0xfe5163abdebbc562, 0xdb6295993c439041, 0xfc2757d1f534ddc0, 0xa2f9836e4e441529]

/-- Payne–Hanek reduction of the binary32 number with bits `u`, for `2 ^ 28 ≤ |x| < ∞`
(`rbig`): returns `z` and `q` with `x * 2 ^ (127 - off) * 2 / π = q + z` up to the sign of `x`,
where `off = 124` for `sinf`/`cosf` (`k = e - 124`) and `off = 127` for `tanf` (`k = e - 127`).
The C code works with `u128` products; here the 4-word product is one `Nat`. -/
@[expose] public def rbig (u : UInt32) (off : Nat) : Float × UInt32 :=
  let e := ((u >>> 23) &&& 0xff).toNat
  let m := ((u &&& 0x7fffff) ||| 0x800000).toNat
  let p0 := m * ipi[0]!
  let p1 := m * ipi[1]! + (p0 >>> 64)
  let p2 := m * ipi[2]! + (p1 >>> 64)
  let p3 := m * ipi[3]! + (p2 >>> 64)
  let P := (p3 <<< 128) + ((p2 % 2 ^ 64) <<< 64) + p1 % 2 ^ 64
  let s := e - off - 23 -- `5 ≤ s ≤ 104`
  let i := (P >>> (192 - s)).toUInt32
  let a := (P >>> (128 - s)).toUInt64.toInt64
  let sgn : Int64 := if u >>> 31 != 0 then -1 else 0
  let i := if a < 0 then i + 1 else i
  let z := (a ^^^ sgn).toFloat * hexf!"0x1p-64"
  let sgn32 : UInt32 := sgn.toUInt64.toUInt32
  let i := (i ^^^ sgn32) - sgn32
  (z, i)

/-- Reduction modulo `π / 16` for `|x| < 2 ^ 28` (`rltl`). -/
@[expose] public def rltl (x : Float) : Float × UInt32 :=
  let idl := hexf!"-0x1.b1bbead603d8bp-29" * x
  let idh := hexf!"0x1.45f306ep+2" * x
  let (id, q) := DoubleDouble.roundEvenInt idh
  ((idh - id) + idl, q.toUInt64.toUInt32)

/-- Reduction modulo `π / 16` for small `|x|` (`rltl0`). -/
@[expose] public def rltl0 (x : Float) : Float × UInt32 :=
  let idh := hexf!"0x1.45f306dc9c883p+2" * x
  let (id, q) := DoubleDouble.roundEvenInt idh
  (idh - id, q.toUInt64.toUInt32)

/-- Polynomial for `(1 - cos (π z / 16)) / z²`-like terms (`b`). -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.3bd3cc9be45dcp-6", hexf!"-0x1.03c1f081b0833p-14", hexf!"0x1.55d3c6fc9ac1fp-24",
    hexf!"-0x1.e1d3ff281b40dp-35"]⟩

/-- Polynomial for `sin (π z / 16) / z` (`a`). -/
@[expose] public def a : FloatArray := ⟨#[
    hexf!"0x1.921fb54442d17p-3", hexf!"-0x1.4abbce6256a39p-10", hexf!"0x1.466bc5a518c16p-19",
    hexf!"-0x1.32bdc61074ff6p-29"]⟩

/-- `sin (π i / 16)` for `0 ≤ i < 32` (`tb`). -/
@[expose] public def tb : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x1.8f8b83c69a60bp-3", hexf!"0x1.87de2a6aea963p-2",
    hexf!"0x1.1c73b39ae68c8p-1", hexf!"0x1.6a09e667f3bcdp-1", hexf!"0x1.a9b66290ea1a3p-1",
    hexf!"0x1.d906bcf328d46p-1", hexf!"0x1.f6297cff75cbp-1", hexf!"0x1p+0",
    hexf!"0x1.f6297cff75cbp-1", hexf!"0x1.d906bcf328d46p-1", hexf!"0x1.a9b66290ea1a3p-1",
    hexf!"0x1.6a09e667f3bcdp-1", hexf!"0x1.1c73b39ae68c8p-1", hexf!"0x1.87de2a6aea963p-2",
    hexf!"0x1.8f8b83c69a60bp-3", hexf!"0x0p+0", hexf!"-0x1.8f8b83c69a60bp-3",
    hexf!"-0x1.87de2a6aea963p-2", hexf!"-0x1.1c73b39ae68c8p-1", hexf!"-0x1.6a09e667f3bcdp-1",
    hexf!"-0x1.a9b66290ea1a3p-1", hexf!"-0x1.d906bcf328d46p-1", hexf!"-0x1.f6297cff75cbp-1",
    hexf!"-0x1p+0", hexf!"-0x1.f6297cff75cbp-1", hexf!"-0x1.d906bcf328d46p-1",
    hexf!"-0x1.a9b66290ea1a3p-1", hexf!"-0x1.6a09e667f3bcdp-1", hexf!"-0x1.1c73b39ae68c8p-1",
    hexf!"-0x1.87de2a6aea963p-2", hexf!"-0x1.8f8b83c69a60bp-3"]⟩

/-- `aa` and `bb` of the C code at `z2 = z * z`. -/
@[expose, inline] public def ab (z2 : Float) : Float × Float :=
  let z4 := z2 * z2
  ((a[0]! + z2 * a[1]!) + z4 * (a[2]! + z2 * a[3]!),
   (b[0]! + z2 * b[1]!) + z4 * (b[2]! + z2 * b[3]!))

/-- `copysignf(1, x) * rh + copysignf(1, x) * rl` (`add_sign`). -/
@[expose, inline] public def addSign (x rh rl : Float32) : Float32 :=
  let sgn := Float32.copySign 1.0 x
  sgn * rh + sgn * rl

/-- Exceptional cases `{|x|, rh, rl}` of `cr_sinf` (`st` of `as_sinf_database`). -/
@[expose] public def st : Array (UInt32 × Float32 × Float32) := #[
    (0x46199998, hexf32!"-0x1.63f4bap-2", hexf32!"-0x1p-27"),
    (0x3f3adc51, hexf32!"0x1.55688ap-1", hexf32!"-0x1p-26"),
    (0x3fa7832a, hexf32!"0x1.ee836cp-1", hexf32!"-0x1p-26"),
    (0x4116cbe4, hexf32!"-0x1.99bc5ap-26", hexf32!"-0x1p-51")]

/-- Correctly rounded results for the exceptional cases, else `r` (`as_sinf_database`). -/
@[expose] public def database (x r : Float32) : Float32 :=
  let ax := x.toBits &&& 0x7fffffff
  match st.find? (·.1 == ax) with
  | some (_, rh, rl) => addSign x rh rl
  | none => r

/-- `cr_sinf` for `|x| > 2 ^ 26`, NaN and infinities (`as_sinf_big`). -/
@[expose] public def big (x : Float32) : Float32 :=
  let u := x.toBits
  let ax := u <<< 1
  if ax ≥ 0xff000000 then -- NaN or ±∞
    if ax <<< 8 != 0 then x + x else 0.0 / 0.0
  else
    let (z, ia) := rbig u 124
    let z2 := z * z
    let (aa, bb) := ab z2
    let s0 := tb[(ia &&& 31).toNat]!
    let c0 := tb[((ia + 8) &&& 31).toNat]!
    Float.toFloat32RN (s0 + z * (aa * c0 - bb * (z * s0)))

end CRMath.Sinf

open CRMath CRMath.Sinf in
/-- `sin x` (`x` in radians), correctly rounded to nearest even. Port of CORE-MATH's `cr_sinf`. -/
@[expose] public def Float32.crSin (x : Float32) : Float32 :=
  let ax := x.toBits <<< 1
  if ax > 0x99000000 || ax < 0x73000000 then -- |x| > 0x1p+26 or |x| < 0x1p-12
    if ax < 0x73000000 then
      if ax < 0x66000000 then -- |x| < 0x1p-25
        if ax == 0 then x else Float32.fma (-x) x.abs x
      else (hexf32!"-0x1.555556p-3" * x) * (x * x) + x
    else big x
  else
    let z0 := Float32.toFloatExact x
    let r : Option (Float × UInt32) :=
      if ax < 0x822d97c8 then
        if ax == 0x7e75b8a2 || ax == 0x7f4f0654 then none else some (rltl0 z0)
      else if ax == 0x8c333330 then none else some (rltl z0)
    match r with
    | none => database x 0.0
    | some (z, ia) =>
      let z2 := z * z
      let (aa, bb) := ab z2
      let s0 := tb[(ia &&& 31).toNat]!
      let c0 := tb[((ia + 8) &&& 31).toNat]!
      Float.toFloat32RN ((s0 + aa * (z * c0)) - bb * (z2 * s0))
