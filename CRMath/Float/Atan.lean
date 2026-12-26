/-
Copyright (c) 2023-2026 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Float.Asinh

/-!
# Correctly rounded `atan` for `Float`

Port of CORE-MATH's `cr_atan` (`src/binary64/atan/atan.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The double-double helpers `adddd`, `muldd_acc` and `polydd` of `atan.c` are the same as those of
`asinh.c`, so they are shared with `Float.crAsinh`.
-/

namespace CRMath.Atan

/-- `A[j][0]` approximates `tan (π * j / 256)` and `A[j][1]` approximates
`atan (A[j][0]) - π * j / 256`, for `0 ≤ j ≤ 128` (`A`). -/
@[expose] public def A : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"0x1.9224e047e368ep-7",
    hexf!"0x1.a3ca6c727c59dp-62", hexf!"0x1.92346247a91fp-6", hexf!"0x1.138b0ef96a186p-64",
    hexf!"0x1.2dbaae9a05dbp-5", hexf!"0x1.36e7f8a3f5e42p-59", hexf!"0x1.927278a3b1162p-5",
    hexf!"-0x1.ac986efb92662p-64", hexf!"0x1.f7495ea3f3783p-5", hexf!"0x1.06ec8011ee816p-59",
    hexf!"0x1.2e239ccff3831p-4", hexf!"-0x1.858437d431332p-58", hexf!"0x1.60b9f7597fdecp-4",
    hexf!"-0x1.cebd13eb7c513p-60", hexf!"0x1.936bb8c5b2da2p-4", hexf!"-0x1.840cac0d81db5p-58",
    hexf!"0x1.c63ce377fc802p-4", hexf!"0x1.400b0fdaa109ep-58", hexf!"0x1.f93183a8db9e9p-4",
    hexf!"0x1.0e04e06c86e72p-59", hexf!"0x1.1626d85a91e7p-3", hexf!"0x1.f7ad829163ca7p-59",
    hexf!"0x1.2fcac73a6064p-3", hexf!"-0x1.2680735ce2cd8p-58", hexf!"0x1.4986a74cf4e57p-3",
    hexf!"-0x1.90559690b42e4p-57", hexf!"0x1.635c990ce0d36p-3", hexf!"0x1.91d29110b41aap-58",
    hexf!"0x1.7d4ec54fb5968p-3", hexf!"-0x1.ea90e2718278p-59", hexf!"0x1.975f5e0553158p-3",
    hexf!"-0x1.dc82ac14e3e1cp-61", hexf!"0x1.b1909efd8b762p-3", hexf!"-0x1.73a10fd13daafp-58",
    hexf!"0x1.cbe4ceb4b4cf2p-3", hexf!"-0x1.3a7ffbeabda0bp-57", hexf!"0x1.e65e3f27c9f2ap-3",
    hexf!"-0x1.db6627a24d523p-57", hexf!"0x1.007fa758626aep-2", hexf!"-0x1.45f97dd3099f6p-57",
    hexf!"0x1.0de53475f3b3cp-2", hexf!"-0x1.6293f68741816p-57", hexf!"0x1.1b6103d3597e9p-2",
    hexf!"-0x1.ab240d40633e9p-57", hexf!"0x1.28f459ecad74dp-2", hexf!"-0x1.de34d14e832ep-61",
    hexf!"0x1.36a08355c63dcp-2", hexf!"0x1.af540d9fb4926p-57", hexf!"0x1.4466d542bac92p-2",
    hexf!"0x1.da60fdbc82ac4p-57", hexf!"0x1.5248ae1701b17p-2", hexf!"-0x1.92a601170138ap-56",
    hexf!"0x1.604775fbb27dfp-2", hexf!"-0x1.7f1fca1d5d15bp-57", hexf!"0x1.6e649f7d78649p-2",
    hexf!"-0x1.4e223ea716c7bp-57", hexf!"0x1.7ca1a832d0f84p-2", hexf!"0x1.b24c824ac51fcp-56",
    hexf!"0x1.8b00196b3d022p-2", hexf!"0x1.4314cd132ba43p-57", hexf!"0x1.998188e816bfp-2",
    hexf!"-0x1.11f1e0817879ap-56", hexf!"0x1.a827999fcef32p-2", hexf!"-0x1.c3dea4dbad538p-57",
    hexf!"0x1.b6f3fc8c61e5bp-2", hexf!"0x1.60d1b780ee3ebp-57", hexf!"0x1.c5e87185e67b6p-2",
    hexf!"-0x1.ab5edb7dfa545p-59", hexf!"0x1.d506c82a2c8p-2", hexf!"-0x1.8e1437048b5bdp-57",
    hexf!"0x1.e450e0d273e7ap-2", hexf!"-0x1.06951c97b050fp-56", hexf!"0x1.f3c8ad985d9eep-2",
    hexf!"-0x1.14af9522ab518p-59", hexf!"0x1.01b819b5a7cf7p-1", hexf!"-0x1.aba0d7d97d1f2p-56",
    hexf!"0x1.09a4c59bd0d4dp-1", hexf!"0x1.095bc4ebc2c42p-59", hexf!"0x1.11ab7190834ecp-1",
    hexf!"0x1.798826fa27774p-55", hexf!"0x1.19cd3fe8e405dp-1", hexf!"0x1.008f6258fc98fp-55",
    hexf!"0x1.220b5ef047825p-1", hexf!"-0x1.462af7ceb7de6p-58", hexf!"0x1.2a6709a74f289p-1",
    hexf!"-0x1.1184dfd78b472p-56", hexf!"0x1.32e1889047ffdp-1", hexf!"0x1.9141876dc40c5p-56",
    hexf!"0x1.3b7c3289ed6f3p-1", hexf!"0x1.481c20189726cp-55", hexf!"0x1.44386db9ce5dbp-1",
    hexf!"0x1.2e851bd025441p-55", hexf!"0x1.4d17b087b265dp-1", hexf!"0x1.13ada9b8bc419p-56",
    hexf!"0x1.561b82ab7f99p-1", hexf!"-0x1.05b4c3c4cbee8p-55", hexf!"0x1.5f457e4f4812ep-1",
    hexf!"-0x1.5619249bd96f1p-55", hexf!"0x1.6897514751db6p-1", hexf!"-0x1.b0a0fbcafc671p-57",
    hexf!"0x1.7212be621be6dp-1", hexf!"-0x1.19ff2dc66da45p-55", hexf!"0x1.7bb99ed2990cfp-1",
    hexf!"0x1.1320449592d92p-55", hexf!"0x1.858de3b716571p-1", hexf!"-0x1.1fddcd2f3da8ep-55",
    hexf!"0x1.8f9197bf85eebp-1", hexf!"0x1.d44a42e35cc97p-57", hexf!"0x1.99c6e0f634394p-1",
    hexf!"-0x1.585a178b4a18dp-56", hexf!"0x1.a43002ae4285p-1", hexf!"0x1.f95a531b3a97p-57",
    hexf!"0x1.aecf5f9ba35a6p-1", hexf!"-0x1.96c2d43ca3392p-60", hexf!"0x1.b9a77c18c1af2p-1",
    hexf!"-0x1.a5bed94b05defp-57", hexf!"0x1.c4bb009e77983p-1", hexf!"0x1.54509d2bff511p-59",
    hexf!"0x1.d00cbc7384d2ep-1", hexf!"-0x1.b4c867cef300cp-57", hexf!"0x1.db9fa89953fcfp-1",
    hexf!"-0x1.ddfac663d6bc6p-62", hexf!"0x1.e776eafc91706p-1", hexf!"-0x1.a510683ff7cb6p-56",
    hexf!"0x1.f395d9f0e3c92p-1", hexf!"0x1.4fdcd8e4e871p-59", hexf!"0x1p+0",
    hexf!"0x0p+0", hexf!"0x1.065c900aaf2d8p+0", hexf!"-0x1.deec7fc9042adp-55",
    hexf!"0x1.0ce29d0883c99p+0", hexf!"-0x1.395ae45e0657dp-55", hexf!"0x1.139447e6a86eep+0",
    hexf!"0x1.332cf301a97f3p-55", hexf!"0x1.1a73d55278c4bp+0", hexf!"-0x1.6cc8c4b78213bp-55",
    hexf!"0x1.2183b0c4573ffp+0", hexf!"0x1.70a90841da57ap-55", hexf!"0x1.28c66fdaf8f09p+0",
    hexf!"-0x1.ba39bad450eep-57", hexf!"0x1.303ed61109e2p+0", hexf!"-0x1.8692946d9f93cp-55",
    hexf!"0x1.37efd8d87607ep+0", hexf!"0x1.3b711bf765b58p-57", hexf!"0x1.3fdca42847507p+0",
    hexf!"0x1.c21387985b081p-56", hexf!"0x1.48089f8bf42ccp+0", hexf!"-0x1.7ddb19d3d0efcp-55",
    hexf!"0x1.507773c537eadp+0", hexf!"-0x1.f5e354cf971f3p-56", hexf!"0x1.592d11142fa55p+0",
    hexf!"-0x1.00f0ad675330dp-56", hexf!"0x1.622db63c8ecc2p+0", hexf!"-0x1.2c93f50ab2c0ep-55",
    hexf!"0x1.6b7df862652p+0", hexf!"0x1.bec391adc37d5p-56", hexf!"0x1.7522cbdd428a8p+0",
    hexf!"-0x1.9686ddc9ffcf5p-57", hexf!"0x1.7f218e25a7461p+0", hexf!"-0x1.8d16529514246p-56",
    hexf!"0x1.89801106cc709p+0", hexf!"-0x1.092f51e9c2803p-55", hexf!"0x1.9444a7462122ap+0",
    hexf!"-0x1.07c06755404c4p-55", hexf!"0x1.9f7632fa9e871p+0", hexf!"0x1.02e0d43abc92bp-55",
    hexf!"0x1.ab1c35d8a74eap+0", hexf!"0x1.d0184e48af6f7p-58", hexf!"0x1.b73ee3c3ef16ap+0",
    hexf!"0x1.73be957380bc2p-56", hexf!"0x1.c3e738086bc0fp+0", hexf!"-0x1.02b6e26c84462p-56",
    hexf!"0x1.d11f0dae40609p+0", hexf!"0x1.25c4f3ffa6e1fp-58", hexf!"0x1.def13b73c1406p+0",
    hexf!"-0x1.e302db3c6823fp-58", hexf!"0x1.ed69b4153a45dp+0", hexf!"0x1.3207830326c0ep-56",
    hexf!"0x1.fc95abad6cf4ap+0", hexf!"-0x1.6308cee7927bfp-57", hexf!"0x1.0641e192ceab3p+1",
    hexf!"-0x1.0147ebf0df4c5p-56", hexf!"0x1.0ea21d716fbf7p+1", hexf!"-0x1.168533cc41d8bp-56",
    hexf!"0x1.17749711a6679p+1", hexf!"-0x1.52a0b0333e9c5p-57", hexf!"0x1.20c36c6a7f38ep+1",
    hexf!"0x1.8659eece35395p-57", hexf!"0x1.2a99f50fd4f4fp+1", hexf!"0x1.20fcad18cb36fp-55",
    hexf!"0x1.3504f333f9de6p+1", hexf!"-0x1.52afdbd5a8c74p-56", hexf!"0x1.4012ce2586a17p+1",
    hexf!"-0x1.9747a792907d7p-56", hexf!"0x1.4bd3d87fe065p+1", hexf!"0x1.90c59393b52c8p-56",
    hexf!"0x1.585aa4e1530fap+1", hexf!"0x1.af6934f13a3a8p-56", hexf!"0x1.65bc6cc825147p+1",
    hexf!"-0x1.8534dcab5ad3ep-59", hexf!"0x1.74118e4b6a7c8p+1", hexf!"-0x1.555aa8bfca9a1p-56",
    hexf!"0x1.837626d70fdb8p+1", hexf!"-0x1.56b3fee9ca72bp-58", hexf!"0x1.940ad30abc792p+1",
    hexf!"0x1.4b3fdd4fdc06cp-58", hexf!"0x1.a5f59e90600ddp+1", hexf!"0x1.285d367c55ddcp-57",
    hexf!"0x1.b9633283b6d14p+1", hexf!"-0x1.8712976f17a16p-59", hexf!"0x1.ce885653127e7p+1",
    hexf!"-0x1.abe8ab65d49fcp-60", hexf!"0x1.e5a3de972a377p+1", hexf!"0x1.cd9be81ad764bp-58",
    hexf!"0x1.ff01305ecd8dcp+1", hexf!"0x1.742c2922656fap-59", hexf!"0x1.0d7dc7cff4c9ep+2",
    hexf!"-0x1.7c842978bee09p-56", hexf!"0x1.1d0143e71565fp+2", hexf!"0x1.7bc7dea7c3c03p-57",
    hexf!"0x1.2e4ff1626b949p+2", hexf!"0x1.aefbe25b404e9p-59", hexf!"0x1.41bfee2424771p+2",
    hexf!"-0x1.4bcfaaa95cb2cp-60", hexf!"0x1.57be4eaa5e11bp+2", hexf!"0x1.0fe741e4ec679p-58",
    hexf!"0x1.70d751908c1b1p+2", hexf!"0x1.fe74a5b0ec709p-58", hexf!"0x1.8dc25c117782bp+2",
    hexf!"0x1.0ca1c19f710efp-58", hexf!"0x1.af73f4ca3310fp+2", hexf!"0x1.2867b40ba77d6p-58",
    hexf!"0x1.d7398d15e70dbp+2", hexf!"0x1.0fd4e0d4b1547p-57", hexf!"0x1.0372fb36b87e2p+3",
    hexf!"0x1.c16c9ecc1621dp-58", hexf!"0x1.208dbdae055efp+3", hexf!"0x1.6b81a36e75e8cp-58",
    hexf!"0x1.44e6c595afdccp+3", hexf!"-0x1.7c22045771848p-58", hexf!"0x1.7398c57f3f1adp+3",
    hexf!"0x1.970503be105cp-58", hexf!"0x1.b1d03c03d2f7fp+3", hexf!"-0x1.f299d010aead2p-60",
    hexf!"0x1.046e9fe60a77ep+4", hexf!"0x1.d2b61deff33ecp-58", hexf!"0x1.45affed201b55p+4",
    hexf!"0x1.0e84d9567203ap-64", hexf!"0x1.b267195b1ffaep+4", hexf!"-0x1.ad44b44b92653p-64",
    hexf!"0x1.45e2455e4aaa7p+5", hexf!"-0x1.296d577b5e21dp-60", hexf!"0x1.45eed6854ce99p+6",
    hexf!"0x1.2db53886013cap-63", hexf!"0x0.0p+0", hexf!"0x0.0p+0"]⟩

/-- Coefficients of a crude piecewise quadratic approximation of `atan`, used to find the
index `j` of the range reduction (`c`, rows of 3). -/
@[expose] public def c : Array UInt64 := #[
    419, 81, 0, 500, 81, 0, 582, 163, 0, 745, 163, 0,
    908, 326, 0, 1234, 326, 0, 1559, 651, 0, 2210, 650, 1,
    2860, 1299, 3, 4156, 1293, 4, 5444, 2569, 24, 7989, 2520, 32,
    10476, 4917, 168, 15224, 4576, 200, 19601, 8341, 838, 27105, 6648, 731,
    33036, 10210, 1998, 41266, 6292, 1117, 46469, 7926, 2048, 52375, 4038, 849,
    55587, 4591, 1291, 58906, 2172, 479, 60612, 2390, 688, 62325, 1107, 247,
    63192, 1207, 349, 64056, 556, 124, 64491, 605, 175, 64923, 278, 62,
    65141, 303, 88, 65358, 139, 31, 65467, 151, 44]

/-- Coefficients of the fast-path polynomial (`ch` of `cr_atan`). -/
@[expose] public def fastCh : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"-0x1.555555555552bp-2", hexf!"0x1.9999999069c2p-3",
    hexf!"-0x1.248d2c8444ac6p-3"]⟩

/-- Coefficients of the fast-path polynomial for `|x| < 0x1.b21c475e6362ap-8` (`ch2`). -/
@[expose] public def tinyCh : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-2", hexf!"0x1.99999999998c1p-3", hexf!"-0x1.249249176aecp-3",
    hexf!"0x1.c711fd121ae8p-4"]⟩

/-- Double-double coefficients of the accurate polynomial (`ch` of `as_atan_refine2`). -/
@[expose] public def refCh : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-2", hexf!"-0x1.5555555555555p-56", hexf!"0x1.999999999999ap-3",
    hexf!"-0x1.999999999bcb8p-57", hexf!"-0x1.2492492492492p-3", hexf!"-0x1.249242093c016p-57"]⟩

/-- Double coefficients of the tail of the accurate polynomial (`cl` of `as_atan_refine2`). -/
@[expose] public def refCl : FloatArray := ⟨#[
    hexf!"0x1.c71c71c71c71cp-4", hexf!"-0x1.745d1745d1265p-4", hexf!"0x1.3b13b115bcbc4p-4",
    hexf!"-0x1.1107c41ad3253p-4"]⟩

/-- Exceptional cases `{|x|, hi, lo}` (`db`). -/
@[expose] public def db : FloatArray := ⟨#[
    hexf!"0x1.0dc89a3b5501p-7", hexf!"0x1.0dc70ac228717p-7", hexf!"0x1p-61",
    hexf!"0x1.e3fb41d2d226p-8", hexf!"0x1.e3f9013a852f8p-8", hexf!"0x1p-62",
    hexf!"0x1.7ba49f739829fp-1", hexf!"0x1.46ac372243536p-1", hexf!"0x1p-109",
    hexf!"0x1.a933fe176b375p-3", hexf!"0x1.a33f32ac5ceb5p-3", hexf!"-0x1p-112",
    hexf!"0x1.bb04a79820063p-8", hexf!"0x1.bb02ed5c5e956p-8", hexf!"-0x1p-115",
    hexf!"0x1.cd30a9499618bp-8", hexf!"0x1.cd2eb65f92a46p-8", hexf!"-0x1p-112",
    hexf!"0x1.f44aa37b8e66bp-7", hexf!"0x1.f440b04187c87p-7", hexf!"-0x1p-112",
    hexf!"0x1.fd2ac95e57ef9p-8", hexf!"0x1.fd2829febc03ap-8", hexf!"-0x1p-112",
    hexf!"0x1.6419079bbf601p-6", hexf!"0x1.640aade8f5427p-6", hexf!"0x1p-114",
    hexf!"0x1.7ba49f739829fp-1", hexf!"0x1.46ac372243536p-1", hexf!"0x1p-110",
    hexf!"0x1.d768804487b07p-3", hexf!"0x1.cf5676f373ec1p-3", hexf!"-0x1p-110",
    hexf!"0x1.bb04a79820063p-8", hexf!"0x1.bb02ed5c5e956p-8", hexf!"-0x1p-115"]⟩

/-- Search of the exceptional cases, `none` if `ax = |x|` is not one. -/
@[expose] public def database (x ax : Float) : Option Float :=
  loop (db.size / 3)
where
  /-- Linear search, in the order of the C code. -/
  loop : Nat → Option Float
  | 0 => none
  | i + 1 =>
    let k := db.size / 3 - (i + 1)
    if ax == db[3 * k]! then
      some (CRMath.copySign db[3 * k + 1]! x + CRMath.copySign 1.0 x * db[3 * k + 2]!)
    else loop i

open DoubleDouble in
/-- Accurate path of `cr_atan`, near the fast-path approximation `a` (`as_atan_refine2`). -/
@[expose] public def refine (x a : Float) : Float :=
  let phi := (a.abs * hexf!"0x1.45f306dc9c883p6" + 256.5).toBits
  let i := ((phi >>> (52 - 8)) &&& 0xff).toNat
  let (h, hl) :=
    if i == 128 then
      let h := -1.0 / x
      (h, Float.fma h x 1.0 * h)
    else
      let ta := CRMath.copySign A[2 * i]! x
      let zta := x * ta
      let ztal := Float.fma x ta (-zta)
      let zmta := x - ta
      let v := 1.0 + zta
      let d := 1.0 - v
      let ev := ((d + zta) - ((d + v) - 1.0)) + ztal
      let r := 1.0 / v
      let rl := (Float.fma r (-v) 1.0 - ev * r) * r
      let h := r * zmta
      (h, Float.fma r zmta (-h) + rl * zmta)
  let (h2, h2l) := Asinh.mulDD h hl h hl
  let h4 := h2 * h2
  let (h3, h3l) := Asinh.mulDD h hl h2 h2l
  let fl := h2 * ((refCl[0]! + h2 * refCl[1]!) + h4 * (refCl[2]! + h2 * refCl[3]!))
  let (f, fl) := Asinh.polyDD h2 h2l refCh 3 fl
  let (f, fl) := Asinh.mulDD h3 h3l f fl
  let (ah, al, alo) :=
    if i == 0 then (h, f, fl)
    else
      let df := if i < 128 then CRMath.copySign 1.0 x * A[2 * i + 1]! else 0.0
      let id := CRMath.copySign i.toUInt64.toFloat x
      let ah := hexf!"0x1.921fb54442dp-7" * id
      let al := hexf!"0x1.8469898cc518p-55" * id
      let alo := hexf!"-0x1.fc8f8cbb5bf8p-104" * id
      let (al, alo) := Asinh.addDD al alo df 0.0
      let (al, alo) := Asinh.addDD al alo h hl
      let (al, alo) := Asinh.addDD al alo f fl
      (ah, al, alo)
  let (v0, v2) := fastTwoSum ah al
  let (v1, v2) := fastTwoSum v2 alo
  let t0 := v0.toBits
  let t1 := v1.toBits
  let mask : UInt64 := 0xfffffffffffff
  if ((t1 + 1) &&& mask) ≤ 2 ||
      ((t0 >>> 52) &&& (0x7ff : UInt64)) - ((t1 >>> 52) &&& 0x7ff) > 103 then
    match database x x.abs with
    | some r => r
    | none =>
      if t1 &&& mask == 0 then
        let t1 := if (v2.toBits ^^^ t1) >>> 63 != 0 then t1 - 1 else t1 + 1
        Float.ofBits t1 + v0
      else v1 + v0
  else v1 + v0

end CRMath.Atan

open CRMath CRMath.Atan in
/-- `atan x` in radians (in `[-π/2, π/2]` before rounding), correctly rounded to nearest even. Odd,
with `atan (±∞) = ±π/2` (rounded). Port of CORE-MATH's `cr_atan`. -/
@[expose] public def Float.crAtan (x : Float) : Float :=
  let ux := x.toBits
  let ax := ux &&& 0x7fffffffffffffff -- `|x|`
  if ax < 0x3f7b21c475e6362a then -- |x| < 0x1.b21c475e6362ap-8
    if ax == 0 then x
    else if ax < 0x3e40000000000000 then Float.fma (hexf!"-0x1p-54") x x -- |x| < 0x1p-27
    else
      let x2 := x * x
      let x3 := x * x2
      let x4 := x2 * x2
      let f := x3 * ((tinyCh[0]! + x2 * tinyCh[1]!) + x4 * (tinyCh[2]! + x2 * tinyCh[3]!))
      let epsp := f * hexf!"0x1.6p-50"
      let epsm := f * hexf!"0x1.6p-51"
      let ub := (f + epsp) + x
      let lb := (f - epsm) + x
      if ub == lb then ub else refine x ub
  else
    let r : Float ⊕ (Float × Float × Float) :=
      if ax > 0x4062ded8e34a9035 then -- |x| > 0x1.2ded8e34a9035p+7
        let ah := CRMath.copySign hexf!"0x1.921fb54442d18p+0" x
        let al := CRMath.copySign hexf!"0x1.1a62633145c07p-54" x
        if ax ≥ 0x434d02967c31cdb5 then -- |x| ≥ 0x1.d02967c31cdb5p+53
          .inl (if ax > (0x7ff : UInt64) <<< 52 then x + x else ah + al)
        else .inr (-1.0 / x, ah, al)
      else
        -- now `1 ≤ i ≤ 30`
        let i := ((ax >>> 51) - 2030).toNat
        let u := ux &&& 0x7ffffffffffff
        let ut := u >>> (51 - 16)
        let ut2 := (ut * ut) >>> 16
        let i := ((c[3 * i]! <<< 16) + ut * c[3 * i + 1]! - ut2 * c[3 * i + 2]!) >>> (16 + 9)
        let i := i.toNat
        let sgn := CRMath.copySign 1.0 x
        let ta := sgn * A[2 * i]!
        let id := sgn * i.toUInt64.toFloat
        let al := sgn * A[2 * i + 1]! + hexf!"0x1.8469898cc517p-55" * id
        .inr ((x - ta) / (1.0 + x * ta), hexf!"0x1.921fb54442dp-7" * id, al)
    match r with
    | .inl r => r
    | .inr (h, ah, al) =>
      let h2 := h * h
      let h4 := h2 * h2
      let f := (fastCh[0]! + h2 * fastCh[1]!) + h4 * (fastCh[2]! + h2 * fastCh[3]!)
      let al := Float.fma h f al
      let e := h * hexf!"0x1.f8p-51" -- `0x3.fp-52`
      let ub := (al + e) + ah
      let lb := (al - e) + ah
      if ub == lb then ub else refine x ub
