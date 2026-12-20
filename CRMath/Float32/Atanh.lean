/-
Copyright (c) 2023-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.Bits

/-!
# Correctly rounded `atanh` for `Float32`

Port of CORE-MATH's `cr_atanhf` (`src/binary32/atanh/atanhf.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
It computes `atanh x = (log (1 + x) - log (1 - x)) / 2`.
-/

namespace CRMath.Atanhf

/-- `tr[j]`: approximations of `1 / (1 + (j + 1/2) / 64)`. -/
@[expose] public def tr : FloatArray := ⟨#[
    hexf!"0x1.fc07f02p-1", hexf!"0x1.f44659ep-1", hexf!"0x1.ecc07b3p-1", hexf!"0x1.e573ac9p-1",
    hexf!"0x1.de5d6e4p-1", hexf!"0x1.d77b655p-1", hexf!"0x1.d0cb58fp-1", hexf!"0x1.ca4b305p-1",
    hexf!"0x1.c3f8f02p-1", hexf!"0x1.bdd2b8ap-1", hexf!"0x1.b7d6c3ep-1", hexf!"0x1.b20364p-1",
    hexf!"0x1.ac5701bp-1", hexf!"0x1.a6d01a7p-1", hexf!"0x1.a16d3f9p-1", hexf!"0x1.9c2d14fp-1",
    hexf!"0x1.970e4f8p-1", hexf!"0x1.920fb4ap-1", hexf!"0x1.8d3018dp-1", hexf!"0x1.886e5f1p-1",
    hexf!"0x1.83c977bp-1", hexf!"0x1.7f405fdp-1", hexf!"0x1.7ad2209p-1", hexf!"0x1.767dce4p-1",
    hexf!"0x1.724287fp-1", hexf!"0x1.6e1f76bp-1", hexf!"0x1.6a13cd1p-1", hexf!"0x1.661ec6ap-1",
    hexf!"0x1.623fa77p-1", hexf!"0x1.5e75bb9p-1", hexf!"0x1.5ac056bp-1", hexf!"0x1.571ed3cp-1",
    hexf!"0x1.5390949p-1", hexf!"0x1.5015015p-1", hexf!"0x1.4cab887p-1", hexf!"0x1.49539e4p-1",
    hexf!"0x1.460cbc8p-1", hexf!"0x1.42d6626p-1", hexf!"0x1.3fb014p-1", hexf!"0x1.3c995a4p-1",
    hexf!"0x1.3991c2cp-1", hexf!"0x1.3698df4p-1", hexf!"0x1.33ae45bp-1", hexf!"0x1.30d1901p-1",
    hexf!"0x1.2e025cp-1", hexf!"0x1.2b404adp-1", hexf!"0x1.288b013p-1", hexf!"0x1.25e2271p-1",
    hexf!"0x1.2345679p-1", hexf!"0x1.20b470cp-1", hexf!"0x1.1e2ef3bp-1", hexf!"0x1.1bb4a4p-1",
    hexf!"0x1.1945381p-1", hexf!"0x1.16e0689p-1", hexf!"0x1.1485f0ep-1", hexf!"0x1.12358e7p-1",
    hexf!"0x1.0fef011p-1", hexf!"0x1.0db20a9p-1", hexf!"0x1.0b7e6ecp-1", hexf!"0x1.0953f39p-1",
    hexf!"0x1.073260ap-1", hexf!"0x1.05197f8p-1", hexf!"0x1.03091b5p-1", hexf!"0x1.010101p-1"]⟩

/-- `tl[j]`: approximations of `-log (tr[j]) / 2`. -/
@[expose] public def tl : FloatArray := ⟨#[
    hexf!"0x1.fe02a69106789p-9", hexf!"0x1.7b91b1155b11bp-7", hexf!"0x1.39e87ba1ebd6p-6",
    hexf!"0x1.b42dd713971bfp-6", hexf!"0x1.16536ee637ae1p-5", hexf!"0x1.51b073c96183fp-5",
    hexf!"0x1.8c345da019b21p-5", hexf!"0x1.c5e5492abc743p-5", hexf!"0x1.fec912fbbeabbp-5",
    hexf!"0x1.1b72ad33f67ap-4", hexf!"0x1.371fc1f6e8f74p-4", hexf!"0x1.526e5e5a1b438p-4",
    hexf!"0x1.6d60fe601d21dp-4", hexf!"0x1.87fa06438c911p-4", hexf!"0x1.a23bc223ab563p-4",
    hexf!"0x1.bc28673a58cd6p-4", hexf!"0x1.d5c216b8fbb91p-4", hexf!"0x1.ef0adcaec5936p-4",
    hexf!"0x1.040259530d041p-3", hexf!"0x1.1058bf8d24ad5p-3", hexf!"0x1.1c898c09d99fbp-3",
    hexf!"0x1.2895a13e286a3p-3", hexf!"0x1.347dd9a447d55p-3", hexf!"0x1.404308716a7e4p-3",
    hexf!"0x1.4be5f963b78a1p-3", hexf!"0x1.5767718015a6cp-3", hexf!"0x1.62c82f3a5c795p-3",
    hexf!"0x1.6e08eab13a1e4p-3", hexf!"0x1.792a55fe147a2p-3", hexf!"0x1.842d1d9928b17p-3",
    hexf!"0x1.8f11e873a62c7p-3", hexf!"0x1.99d958207e08bp-3", hexf!"0x1.a484090c1bb0ap-3",
    hexf!"0x1.af129324b786bp-3", hexf!"0x1.b9858970710fbp-3", hexf!"0x1.c3dd7a6ddad4dp-3",
    hexf!"0x1.ce1af0b65f3ebp-3", hexf!"0x1.d83e725022f3ep-3", hexf!"0x1.e2488197c6c26p-3",
    hexf!"0x1.ec399d3d68ccp-3", hexf!"0x1.f6123fac028acp-3", hexf!"0x1.ffd2e07e7f498p-3",
    hexf!"0x1.04bdf9e3b26d2p-2", hexf!"0x1.0986f4fa93521p-2", hexf!"0x1.0e4498651cc8cp-2",
    hexf!"0x1.12f719595efbcp-2", hexf!"0x1.179eabb0a99a1p-2", hexf!"0x1.1c3b81e933c25p-2",
    hexf!"0x1.20cdcd0e0ab6ep-2", hexf!"0x1.2555bcf50f7cbp-2", hexf!"0x1.29d37ff34b08bp-2",
    hexf!"0x1.2e47437640268p-2", hexf!"0x1.32b1338401d71p-2", hexf!"0x1.37117b5c147b6p-2",
    hexf!"0x1.3b6844a13fc23p-2", hexf!"0x1.3fb5b857f6f42p-2", hexf!"0x1.43f9fe2f7ce67p-2",
    hexf!"0x1.48353d11488dfp-2", hexf!"0x1.4c679b014ee3ap-2", hexf!"0x1.50913cc03686bp-2",
    hexf!"0x1.54b2468259498p-2", hexf!"0x1.58cadb57d7989p-2", hexf!"0x1.5cdb1dcaa1765p-2",
    hexf!"0x1.60e32f46788d9p-2"]⟩

/-- `ln2n[n - 1]`: approximations of `n * log 2 / 2`. -/
@[expose] public def ln2n : FloatArray := ⟨#[
    hexf!"0x1.62e42fedb2a44p-2", hexf!"0x1.62e42feeab21ap-1", hexf!"0x1.0a2b23f33e789p+0",
    hexf!"0x1.62e42fef27604p+0", hexf!"0x1.bb9d3beb1048p+0", hexf!"0x1.0a2b23f37c97ep+1",
    hexf!"0x1.3687a9f1710bcp+1", hexf!"0x1.62e42fef657fap+1", hexf!"0x1.8f40b5ed59f38p+1",
    hexf!"0x1.bb9d3beb4e676p+1", hexf!"0x1.e7f9c1e942db4p+1", hexf!"0x1.0a2b23f39ba79p+2",
    hexf!"0x1.205966f295e18p+2", hexf!"0x1.3687a9f1901b7p+2", hexf!"0x1.4cb5ecf08a556p+2",
    hexf!"0x1.62e42fef848f5p+2", hexf!"0x1.791272ee7ec93p+2", hexf!"0x1.8f40b5ed79032p+2",
    hexf!"0x1.a56ef8ec733d1p+2", hexf!"0x1.bb9d3beb6d77p+2", hexf!"0x1.d1cb7eea67b0fp+2",
    hexf!"0x1.e7f9c1e961eaep+2", hexf!"0x1.fe2804e85c24dp+2", hexf!"0x1.0a2b23f3ab2f6p+3"]⟩

/-- Coefficients of the fast path for `log (1 + z) / 2`. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.fffffffce5a6ap-2", hexf!"-0x1.0001f81ec0ab8p-2", hexf!"0x1.555a0f53d79a5p-3"]⟩

/-- Odd polynomial for `|x| < 0x1.5a3116p-5`. -/
@[expose] public def cs : FloatArray := ⟨#[
    hexf!"0x1.5555555555527p-2", hexf!"0x1.9999999ba4ee8p-3", hexf!"0x1.24922c280990ap-3",
    hexf!"0x1.c8236aae809c6p-4"]⟩

/-- Coefficients of the accurate path for `log (1 + z) / 2`. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1p-1", hexf!"-0x1.000000000001bp-2", hexf!"0x1.55555555555bap-3",
    hexf!"-0x1.fffffff26d72ep-4", hexf!"0x1.99999989035p-4", hexf!"-0x1.555c39cb9ee8p-4",
    hexf!"0x1.24992d8b014a1p-4"]⟩

/-- The accurate polynomial `z * (c[0] + c[1] z + ⋯ + c[6] z ^ 6)`. -/
@[expose, inline] public def poly (z : Float) : Float :=
  let z2 := z * z
  let z4 := z2 * z2
  z * (((c[0]! + z * c[1]!) + z2 * (c[2]! + z * c[3]!)) + z4 * ((c[4]! + z * c[5]!) + z2 * c[6]!))

end CRMath.Atanhf

open CRMath CRMath.Atanhf in
/-- `atanh x`, correctly rounded to nearest even. Odd, with `atanh (±1) = ±∞`; `atanh x` is NaN for
`|x| > 1`. Port of CORE-MATH's `cr_atanhf`. -/
@[expose] public def Float32.crAtanh (x : Float32) : Float32 :=
  let ux := x.toBits
  let ax := ux <<< 1
  if ax ≥ 0x7f000000 then -- `as_special`: |x| ≥ 1 or NaN
    if ax == 0x7f000000 then x / 0.0 -- ±1
    else if ax > 0xff000000 then x + x -- NaN
    else 0.0 / 0.0
  else if ax < 0x7a300000 then -- |x| < 0x1.5a3116p-5
    if ax < 0x73713744 then -- |x| < 0x1.f5a956p-12
      if ax == 0 then x else Float32.fma x hexf32!"0x1p-25" x
    else
      let z := widen x
      let z2 := z * z
      let z4 := z2 * z2
      let r := cs[0]! + z2 * cs[1]! + z4 * (cs[2]! + z2 * cs[3]!)
      narrow (z + (z * z2) * r)
  else
    let sgn : Float := if ux >>> 31 == 0 then 1.0 else -1.0
    let e := ax >>> 24
    let md := ((ux <<< 8) ||| 0x80000000) >>> (126 - e)
    let mn := 0 - md
    let nz := 31 - log2u32 mn + 1
    let mn := mn <<< nz
    let jn := (mn >>> 26).toNat
    let jd := (md >>> 26).toNat
    let tn := Float.ofBits ((mn.toUInt64 <<< 20) ||| ((1023 : UInt64) <<< 52))
    let td := Float.ofBits ((md.toUInt64 <<< 20) ||| ((1023 : UInt64) <<< 52))
    let zn := tn * tr[jn]! - 1.0
    let zd := td * tr[jd]! - 1.0
    let zn2 := zn * zn
    let zd2 := zd * zd
    let rn := ((tl[jn]! - ln2n[nz.toNat - 1]!) + zn * b[0]!) + zn2 * (b[1]! + zn * b[2]!)
    let rd := (tl[jd]! + zd * b[0]!) + zd2 * (b[1]! + zd * b[2]!)
    let r := sgn * (rd - rn)
    let ub := narrow r
    let lb := narrow (r + sgn * hexf!"0x1.f0fab08151146p-33") -- 0.226e-9
    if ub != lb then
      let fnz := nz.toUInt64.toFloat
      let fn := poly zn
      let fn := fn + hexf!"0x1.0ca86c3898dp-50" * fnz
      let fn := fn + tl[jn]!
      let en := fnz * hexf!"0x1.62e42fefa3ap-2"
      let fd := poly zd + tl[jd]!
      narrow (sgn * (fd - fn + en))
    else ub
