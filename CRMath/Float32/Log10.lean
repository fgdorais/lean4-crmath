/-
Copyright (c) 2022-2026 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `log10` for `Float32`

Port of CORE-MATH's `cr_log10f` (`src/binary32/log10/log10f.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Log10f

/-- `tr[j]`: approximations of `1 / (1 + j / 64)`. -/
@[expose] public def tr : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.f81f82p-1", hexf!"0x1.f07c1fp-1",
    hexf!"0x1.e9131acp-1", hexf!"0x1.e1e1e1ep-1", hexf!"0x1.dae6077p-1",
    hexf!"0x1.d41d41dp-1", hexf!"0x1.cd85689p-1", hexf!"0x1.c71c71cp-1",
    hexf!"0x1.c0e0704p-1", hexf!"0x1.bacf915p-1", hexf!"0x1.b4e81b5p-1",
    hexf!"0x1.af286bdp-1", hexf!"0x1.a98ef6p-1", hexf!"0x1.a41a41ap-1",
    hexf!"0x1.9ec8e95p-1", hexf!"0x1.999999ap-1", hexf!"0x1.948b0fdp-1",
    hexf!"0x1.8f9c19p-1", hexf!"0x1.8acb90fp-1", hexf!"0x1.8618618p-1",
    hexf!"0x1.8181818p-1", hexf!"0x1.7d05f41p-1", hexf!"0x1.78a4c81p-1",
    hexf!"0x1.745d174p-1", hexf!"0x1.702e05cp-1", hexf!"0x1.6c16c17p-1",
    hexf!"0x1.6816817p-1", hexf!"0x1.642c859p-1", hexf!"0x1.605816p-1",
    hexf!"0x1.5c9882cp-1", hexf!"0x1.58ed231p-1", hexf!"0x1.5555555p-1",
    hexf!"0x1.51d07ebp-1", hexf!"0x1.4e5e0a7p-1", hexf!"0x1.4afd6ap-1",
    hexf!"0x1.47ae148p-1", hexf!"0x1.446f865p-1", hexf!"0x1.4141414p-1",
    hexf!"0x1.3e22cbdp-1", hexf!"0x1.3b13b14p-1", hexf!"0x1.3813814p-1",
    hexf!"0x1.3521cfbp-1", hexf!"0x1.323e34ap-1", hexf!"0x1.2f684bep-1",
    hexf!"0x1.2c9fb4ep-1", hexf!"0x1.29e412ap-1", hexf!"0x1.27350b9p-1",
    hexf!"0x1.2492492p-1", hexf!"0x1.21fb781p-1", hexf!"0x1.1f7047ep-1",
    hexf!"0x1.1cf06aep-1", hexf!"0x1.1a7b961p-1", hexf!"0x1.1811812p-1",
    hexf!"0x1.15b1e5fp-1", hexf!"0x1.135c811p-1", hexf!"0x1.1111111p-1",
    hexf!"0x1.0ecf56cp-1", hexf!"0x1.0c9715p-1", hexf!"0x1.0a6810ap-1",
    hexf!"0x1.0842108p-1", hexf!"0x1.0624dd3p-1", hexf!"0x1.041041p-1",
    hexf!"0x1.0204081p-1", hexf!"0x1.0000000000000p-1"]⟩

/-- `tl[j]`: approximations of `-log10 tr[j]`. -/
@[expose] public def tl : FloatArray := ⟨#[
    hexf!"-0x1.2p-46", hexf!"0x1.b947689310dfap-8", hexf!"0x1.b5e909c96d11bp-7",
    hexf!"0x1.45f4f59ed1e08p-6", hexf!"0x1.af5f92cbd8bc1p-6", hexf!"0x1.0ba01a606dcdep-5",
    hexf!"0x1.3ed119b9a29cdp-5", hexf!"0x1.714834298ed14p-5", hexf!"0x1.a30a9d983564cp-5",
    hexf!"0x1.d41d512670665p-5", hexf!"0x1.02428c0f65442p-4", hexf!"0x1.1a23444eecb67p-4",
    hexf!"0x1.31b30543f4bddp-4", hexf!"0x1.48f3ed39bfc2dp-4", hexf!"0x1.5fe8049a0e34bp-4",
    hexf!"0x1.769140a6a9f3p-4", hexf!"0x1.8cf1836c98bdbp-4", hexf!"0x1.a30a9d55540cap-4",
    hexf!"0x1.b8de4d1ee8167p-4", hexf!"0x1.ce6e4202ca20fp-4", hexf!"0x1.e3bc1accacd3p-4",
    hexf!"0x1.f8c9683b5aafdp-4", hexf!"0x1.06cbd68ca9a03p-3", hexf!"0x1.11142f19df6c5p-3",
    hexf!"0x1.1b3e71fa7a913p-3", hexf!"0x1.254b4d37a4677p-3", hexf!"0x1.2f3b6912cbe9cp-3",
    hexf!"0x1.390f68311581ap-3", hexf!"0x1.42c7e7fffc53dp-3", hexf!"0x1.4c65808c78cd1p-3",
    hexf!"0x1.55e8c50751beap-3", hexf!"0x1.5f52445dec36cp-3", hexf!"0x1.68a288c3f1195p-3",
    hexf!"0x1.71da17bdf0cadp-3", hexf!"0x1.7af973608af6ep-3", hexf!"0x1.84011952a250ep-3",
    hexf!"0x1.8cf1837a7e9f4p-3", hexf!"0x1.95cb2891e436ap-3", hexf!"0x1.9e8e7b0f86974p-3",
    hexf!"0x1.a73beaa5db121p-3", hexf!"0x1.afd3e39455867p-3", hexf!"0x1.b856cf060d985p-3",
    hexf!"0x1.c0c5134de1f9p-3", hexf!"0x1.c91f1371bc934p-3", hexf!"0x1.d1652ffcd3ee8p-3",
    hexf!"0x1.d997c6f635e09p-3", hexf!"0x1.e1b733ab90edp-3", hexf!"0x1.e9c3ceadac7ebp-3",
    hexf!"0x1.f1bdeec43a29ap-3", hexf!"0x1.f9a5e7a5fa392p-3", hexf!"0x1.00be05ac02ef5p-2",
    hexf!"0x1.04a054d81a29ep-2", hexf!"0x1.087a0835957c5p-2", hexf!"0x1.0c4b4570994e1p-2",
    hexf!"0x1.101431aa1fe1bp-2", hexf!"0x1.13d4f08b98da2p-2", hexf!"0x1.178da53edb85cp-2",
    hexf!"0x1.1b3e71e9f9d22p-2", hexf!"0x1.1ee777defdeb7p-2", hexf!"0x1.2288d7b48e205p-2",
    hexf!"0x1.2622b0f52e469p-2", hexf!"0x1.29b522a4c62dep-2", hexf!"0x1.2d404b0e30f4ap-2",
    hexf!"0x1.30c4478f3fbafp-2", hexf!"0x1.34413509f78dfp-2"]⟩

/-- `st[i]`: the power of ten (or zero) whose encoding has bits `24` to `27` equal to `i`. -/
@[expose] public def st : Array UInt32 := #[
    (hexf32!"0x1.2a05f2p+33").toBits, (hexf32!"0x1.4p+3").toBits, (hexf32!"0x1.9p+6").toBits,
    (hexf32!"0x0.0p+0").toBits, (hexf32!"0x1.f4p+9").toBits, (hexf32!"0x0.0p+0").toBits,
    (hexf32!"0x1.388p+13").toBits, (hexf32!"0x1.86ap+16").toBits, (hexf32!"0x0.0p+0").toBits,
    (hexf32!"0x1.e848p+19").toBits, (hexf32!"0x0.0p+0").toBits, (hexf32!"0x1.312dp+23").toBits,
    (hexf32!"0x1.7d784p+26").toBits, (hexf32!"0x0.0p+0").toBits, (hexf32!"0x1.dcd65p+29").toBits,
    (hexf32!"0x1p+0").toBits]

/-- Coefficients of the fast path. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.bcb7b15d35067p-2", hexf!"-0x1.bcbb1cd29cbafp-3", hexf!"0x1.2870e2624ce4ep-3"]⟩

/-- Coefficients of the accurate path. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.bcb7b1526e50ep-2", hexf!"-0x1.bcb7b1526e53dp-3", hexf!"0x1.287a7636f3fa2p-3",
    hexf!"-0x1.bcb7b146a14b3p-4", hexf!"0x1.63c627d5219cbp-4", hexf!"-0x1.2880736c8762dp-4",
    hexf!"0x1.fc1ecf913961ap-5"]⟩

end CRMath.Log10f

open CRMath CRMath.Log10f in
/-- `log₁₀ x`, correctly rounded to nearest even. `log₁₀ (±0) = -∞`, `log₁₀ ∞ = ∞`, and `log₁₀ x` is
NaN for negative `x` (`-∞` included). Port of CORE-MATH's `cr_log10f`. -/
@[expose] public def Float32.crLog10 (x : Float32) : Float32 :=
  let ux := x.toBits
  if ux == 0 || ux ≥ 0x7f800000 then logSpecial32 x
  else if ux == st[((ux >>> 24) &&& 0xf).toNat]! then -- x = 10 ^ n
    let je := (ux.toInt32 >>> 23).toUInt32 - 126
    narrow ((je * 0x4d104d4) >>> 28).toUInt64.toFloat
  else
  let ux := -- normalize subnormals (the exponent field wraps below zero)
    if ux < 0x800000 then
      let n := 31 - ux.log2 - 8
      (ux <<< n) - (n <<< 23)
    else ux
  let e := ((ux.toInt32 >>> 23) - 127).toFloat
  let m := ux &&& 0x7fffff
  let j := ((m + 0x10000) >>> 17).toNat
  let z := Float.ofBits ((m.toUInt64 <<< 29) ||| 0x3ff0000000000000) * tr[j]! - 1
  let z2 := z * z
  let r := ((e * hexf!"0x1.34413509f79ffp-2" + tl[j]!) + z * b[0]!) + z2 * (b[1]! + z * b[2]!)
  let ub := narrow r
  let lb := narrow (r + hexf!"0x1.af23fp-34")
  if ub != lb then
    let f := z * ((c[0]! + z * c[1]!) + z2 * ((c[2]! + z * c[3]!) +
      z2 * (c[4]! + z * c[5]! + z2 * c[6]!)))
    let f := f + hexf!"-0x1.0cee0ed4ca7e9p-54" * e
    let f := f + (tl[j]! - tl[0]!)
    let el := e * hexf!"0x1.34413509f7ap-2"
    let r := el + f
    if r.toBits &&& 0xfffffff == 0 then narrow (r + ((el - r) + f) * 32)
    else narrow r
  else ub
