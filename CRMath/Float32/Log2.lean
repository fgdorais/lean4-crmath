/-
Copyright (c) 2022-2026 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `log2` for `Float32`

Port of CORE-MATH's `cr_log2f` (`src/binary32/log2/log2f.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Log2f

/-- `ix[j]`: approximations of `1 / (1 + j / 64)`. -/
@[expose] public def ix : FloatArray := ⟨#[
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

/-- `lix[j]`: approximations of `log2 ix[j]`. -/
@[expose] public def lix : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"-0x1.6e7966ead8ac5p-6", hexf!"-0x1.6bad38119a13ap-5",
    hexf!"-0x1.0eb389ee9f56p-4", hexf!"-0x1.663f6fc3a678dp-4", hexf!"-0x1.bc8423d408321p-4",
    hexf!"-0x1.08c588e79f8e9p-3", hexf!"-0x1.32ae9e28fc362p-3", hexf!"-0x1.5c01a3cde7f74p-3",
    hexf!"-0x1.84c2bccf005a9p-3", hexf!"-0x1.acf5e2c156d8fp-3", hexf!"-0x1.d49ee4b90c47cp-3",
    hexf!"-0x1.fbc16b67c143bp-3", hexf!"-0x1.11307dc445fecp-2", hexf!"-0x1.24407abf4dc03p-2",
    hexf!"-0x1.37124cede831fp-2", hexf!"-0x1.49a784a5bc715p-2", hexf!"-0x1.5c01a3965cc38p-2",
    hexf!"-0x1.6e221cc2bb868p-2", hexf!"-0x1.800a564aa10b6p-2", hexf!"-0x1.91bba8a906b7fp-2",
    hexf!"-0x1.a33760adbb56ep-2", hexf!"-0x1.b47ebf91d417cp-2", hexf!"-0x1.c592faf028f8ep-2",
    hexf!"-0x1.d6753e1a43e85p-2", hexf!"-0x1.e726aa2157f61p-2", hexf!"-0x1.f7a8567cd1cbdp-2",
    hexf!"-0x1.03fda8a93ea1cp-1", hexf!"-0x1.0c10500ed4feep-1", hexf!"-0x1.140c9fb5a8f7fp-1",
    hexf!"-0x1.1bf311daefb44p-1", hexf!"-0x1.23c41d317edc1p-1", hexf!"-0x1.2b80347f8250cp-1",
    hexf!"-0x1.3327c6a752222p-1", hexf!"-0x1.3abb3fb080128p-1", hexf!"-0x1.423b07f5114e5p-1",
    hexf!"-0x1.49a784b14715p-1", hexf!"-0x1.5101187e9b871p-1", hexf!"-0x1.5848226c6c7c3p-1",
    hexf!"-0x1.5f7cff3de8f2ap-1", hexf!"-0x1.66a008d8ede91p-1", hexf!"-0x1.6db19694a04aap-1",
    hexf!"-0x1.74b1fd6b5e715p-1", hexf!"-0x1.7ba18f99ce2a5p-1", hexf!"-0x1.82809d4d79ba9p-1",
    hexf!"-0x1.894f749cf5047p-1", hexf!"-0x1.900e615bac2f7p-1", hexf!"-0x1.96bdad16f516p-1",
    hexf!"-0x1.9d5d9fe08baefp-1", hexf!"-0x1.a3ee7f3e4a7ebp-1", hexf!"-0x1.aa708f4de7fep-1",
    hexf!"-0x1.b0e4125ca68fep-1", hexf!"-0x1.b74948f9a72bp-1", hexf!"-0x1.bda071b77c9e2p-1",
    hexf!"-0x1.c3e9ca4193f99p-1", hexf!"-0x1.ca258dd397814p-1", hexf!"-0x1.d053f6d543325p-1",
    hexf!"-0x1.d6753dfedaa39p-1", hexf!"-0x1.dc899aa874b31p-1", hexf!"-0x1.e29142f2e8b3dp-1",
    hexf!"-0x1.e88c6b41b14aep-1", hexf!"-0x1.ee7b4718b4414p-1", hexf!"-0x1.f45e08c87b09p-1",
    hexf!"-0x1.fa34e117d8785p-1", hexf!"-0x1p+0"]⟩

/-- Coefficients of the fast path. -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"0x1.7154765bab2b5p+0", hexf!"-0x1.71574d6939f6cp-1", hexf!"0x1.ec60b584ca47fp-2"]⟩

/-- Coefficients of the accurate path. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.71547652b8314p+0", hexf!"-0x1.71547652b7f67p-1", hexf!"0x1.ec709db872c63p-2",
    hexf!"-0x1.715476b064cdfp-2", hexf!"0x1.277c72c15441fp-2", hexf!"-0x1.ec4ff35b64c31p-3"]⟩

end CRMath.Log2f

open CRMath CRMath.Log2f in
/-- `log₂ x`, correctly rounded to nearest even. `log₂ (±0) = -∞`, `log₂ ∞ = ∞`, and `log₂ x` is NaN
for negative `x` (`-∞` included). Port of CORE-MATH's `cr_log2f`. -/
@[expose] public def Float32.crLog2 (x : Float32) : Float32 :=
  let ux := x.toBits
  if ux == 0 || ux ≥ 0x7f800000 then logSpecial32 x
  else
  let ux := -- normalize subnormals (the exponent field wraps below zero)
    if ux < 0x800000 then
      let n := 31 - ux.log2 - 8
      (ux <<< n) - (n <<< 23)
    else ux
  let e := ((ux.toInt32 >>> 23) - 0x7f).toFloat
  let m := ux &&& 0x7fffff
  if m == 0 then narrow e
  else
  let j := ((m + 0x10000) >>> 17).toNat
  let z := Float.ofBits ((m.toUInt64 <<< 29) ||| 0x3ff0000000000000) * ix[j]! - 1.0
  let z2 := z * z
  let el := e - lix[j]!
  let f := (el + z * b[0]!) + z2 * (b[1]! + z * b[2]!)
  let lb := narrow f
  let ub := narrow (f + hexf!"0x1.661p-32")
  if lb == ub then lb
  else
    let c0 := c[0]! + z * c[1]!
    let c2 := c[2]! + z * c[3]!
    let c4 := c[4]! + z * c[5]!
    let c0 := c0 + z2 * (c2 + z2 * c4)
    narrow (el + z * c0)
