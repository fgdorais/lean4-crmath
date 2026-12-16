/-
Copyright (c) 2023-2026 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Util.DoubleDouble
public import CRMath.Util.Convert

/-!
# Correctly rounded `log1p` for `Float32`

Port of CORE-MATH's `cr_log1pf` (`src/binary32/log1p/log1pf.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Log1pf

/-- `x0[j]`: `1 / (1 + (j + 0.5) / 32)` rounded to 23 bits. -/
@[expose] public def x0 : FloatArray := ⟨#[
    hexf!"0x1.f81f80p-1", hexf!"0x1.e9131cp-1", hexf!"0x1.dae608p-1",
    hexf!"0x1.cd8568p-1", hexf!"0x1.c0e070p-1", hexf!"0x1.b4e81cp-1",
    hexf!"0x1.a98ef8p-1", hexf!"0x1.9ec8e8p-1", hexf!"0x1.948b10p-1",
    hexf!"0x1.8acb90p-1", hexf!"0x1.818180p-1", hexf!"0x1.78a4c8p-1",
    hexf!"0x1.702e04p-1", hexf!"0x1.681680p-1", hexf!"0x1.605818p-1",
    hexf!"0x1.58ed24p-1", hexf!"0x1.51d080p-1", hexf!"0x1.4afd6cp-1",
    hexf!"0x1.446f88p-1", hexf!"0x1.3e22ccp-1", hexf!"0x1.381380p-1",
    hexf!"0x1.323e34p-1", hexf!"0x1.2c9fb4p-1", hexf!"0x1.27350cp-1",
    hexf!"0x1.21fb78p-1", hexf!"0x1.1cf06cp-1", hexf!"0x1.181180p-1",
    hexf!"0x1.135c80p-1", hexf!"0x1.0ecf58p-1", hexf!"0x1.0a6810p-1",
    hexf!"0x1.0624dcp-1", hexf!"0x1.020408p-1"]⟩

/-- `lix[j] = -log x0[j]`, offset by `0x1.7654p-37`. -/
@[expose] public def lix : FloatArray := ⟨#[
    hexf!"0x1.fc0b0b1599ce4p-7", hexf!"0x1.77457a64a42abp-5", hexf!"0x1.341d74627847dp-4",
    hexf!"0x1.a926d8a568810p-4", hexf!"0x1.0d77e8cd667aap-3", hexf!"0x1.44d2b38d15679p-3",
    hexf!"0x1.7ab886a16b2b3p-3", hexf!"0x1.af3c9b686996dp-3", hexf!"0x1.e27075e30cc37p-3",
    hexf!"0x1.0a3250a767d98p-2", hexf!"0x1.229423bd2662ep-2", hexf!"0x1.3a64c596c3292p-2",
    hexf!"0x1.51aadd530e505p-2", hexf!"0x1.686c85e9e0177p-2", hexf!"0x1.7eaf7df859caep-2",
    hexf!"0x1.94793ee2403b3p-2", hexf!"0x1.a9cec5a9cf512p-2", hexf!"0x1.beb4d3baa086fp-2",
    hexf!"0x1.d32fe2a03d8b5p-2", hexf!"0x1.e744257d97431p-2", hexf!"0x1.faf58cf7bdfe7p-2",
    hexf!"0x1.0723e6d1e5599p-1", hexf!"0x1.109f3b52ec2f3p-1", hexf!"0x1.19ee6a7693fc5p-1",
    hexf!"0x1.23130d9c03597p-1", hexf!"0x1.2c0e9cc4604f1p-1", hexf!"0x1.34e28bd9e5837p-1",
    hexf!"0x1.3d9028a72cd5fp-1", hexf!"0x1.4618b9c1dd52dp-1", hexf!"0x1.4e7d825b8d20bp-1",
    hexf!"0x1.56bf9fab56a02p-1", hexf!"0x1.5ee02ab258ccap-1"]⟩

/-- Coefficients of `log (1 + z)`. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"-0x1p-1", hexf!"0x1.5555555556f6bp-2",
    hexf!"-0x1.00000000029b9p-2", hexf!"0x1.9999988d176e4p-3", hexf!"-0x1.55555418889a7p-3",
    hexf!"0x1.24adeca50e2bcp-3", hexf!"-0x1.001ba33bf57cfp-3"]⟩

/-- Coefficients of the fast path. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.ffffffe1eac82p-1", hexf!"-0x1.ffffff7da1724p-2", hexf!"0x1.5564d8fa59d0cp-2",
    hexf!"-0x1.001219d3dba2ap-2"]⟩

/-- `copysignf`. -/
@[expose, inline] public def copySign32 (x y : Float32) : Float32 :=
  Float32.ofBits ((x.toBits &&& 0x7fffffff) ||| (y.toBits &&& 0x80000000))

end CRMath.Log1pf

open CRMath CRMath.Log1pf DoubleDouble in
/-- `log (1 + x)`, correctly rounded to nearest even. Port of CORE-MATH's `cr_log1pf`. -/
@[expose] public def Float32.crLog1p (x : Float32) : Float32 :=
  let ux := x.toBits
  let ax := ux &&& 0x7fffffff
  if ux ≥ 0xbf800000 || ax ≥ 0x7f800000 then -- x ≤ -1, ±∞ or NaN (`as_special`)
    if ux == 0xbf800000 then -1.0 / 0.0
    else if ux == 0x7f800000 then x
    else if ux <<< 1 > 0xff000000 then x + x
    else 0.0 / 0.0
  else if ax < 0x3c880000 then -- |x| < 0x1.1p-6
    if ax < 0x33000000 then -- |x| < 0x1p-25
      if ax == 0 then x else Float32.fma x (-x) x
    else
      let z := Float32.toFloatExact x
      let z2 := z * z
      let z4 := z2 * z2
      let f := z2 * ((b[1]! + z * b[2]!) + z2 * (b[3]! + z * b[4]!) +
        z4 * (b[5]! + z * (b[6]! + z * b[7]!)))
      let r := z + f
      let r := if r.toBits &&& 0xfffffff == 0 then r + hexf!"0x1p14" * (f + (z - r)) else r
      Float.toFloat32RN r
  else
    let z := Float32.toFloatExact x
    let tp := (z + 1.0).toBits
    let e := ofInt64 ((tp >>> 52).toInt64 - 0x3ff)
    let m52 := tp &&& 0x000fffffffffffff
    let j := ((tp >>> 47) &&& 31).toNat
    let xd := Float.ofBits (m52 ||| 0x3ff0000000000000)
    let z := xd * x0[j]! - 1
    let z2 := z * z
    let r := (hexf!"0x1.62e42fefa39efp-1" * e + lix[j]!) +
      z * ((c[0]! + z * c[1]!) + z2 * (c[2]! + z * c[3]!))
    let ub := Float.toFloat32RN r
    let lb := Float.toFloat32RN (r - hexf!"0x1.7b33170824155p-36") -- 2.1555e-11
    if ub != lb then
      let z4 := z2 * z2
      let f := z2 * ((b[1]! + z * b[2]!) + z2 * (b[3]! + z * b[4]!) +
        z4 * (b[5]! + z * (b[6]! + z * b[7]!)))
      let lj := lix[j]! - hexf!"0x1.7654p-37"
      let lh := hexf!"0x1.62e4p-1" * e
      let ll := hexf!"0x1.7f7d1cf79abcap-20" * e + z
      let rh := lh + lj
      let rl := ((lh - rh) + lj) + (ll + f)
      let fh := Float.toFloat32RN (rh + rl)
      let fl' := (rh - Float32.toFloatExact fh) + rl
      let fl := Float.toFloat32RN fl'
      let tfl := fl * 2.0
      let fl :=
        if (fh + tfl) - fh == tfl then
          fl + copySign32 0.5 (Float.toFloat32RN (fl' - Float32.toFloatExact fl)) * fl.abs
        else fl
      fh + fl
    else ub
