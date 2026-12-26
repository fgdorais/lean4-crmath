/-
Copyright (c) 2024-2025 Paul Zimmermann and Alexei Sibidanov. Lean port (c) 2026 François G.
Dorais. Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Util.TInt

/-!
# Correctly rounded `atan2` for `Float`

Port of CORE-MATH's `cr_atan2` (`src/binary64/atan2/atan2.c`, commit 97a2730) by Paul Zimmermann
and Alexei Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not
modeled. The accurate path uses the 192-bit arithmetic of `CRMath.TInt` (`tint.h`).
-/

namespace CRMath.Atan2

/-- `π` as a double-double: `piH + piL` (`PI_H`, `PI_L`). -/
@[expose] public def piH : Float := hexf!"0x1.921fb54442d18p+1"
@[inherit_doc piH, expose] public def piL : Float := hexf!"0x1.1a62633145c07p-53"

/-- `π / 2` as a double-double: `pi2H + pi2L` (`PI_OVER2_H`, `PI_OVER2_L`). -/
@[expose] public def pi2H : Float := hexf!"0x1.921fb54442d18p+0"
@[inherit_doc pi2H, expose] public def pi2L : Float := hexf!"0x1.1a62633145c07p-54"

/-- Numerator `P` of the rational approximation `z * P(z) / Q(z)` of `atan z` on `[0, 1]`. -/
@[expose] public def P : Array TInt := #[
    ⟨0x82703f8b53112eca, 0x71ce6279d467aa45, 0x19c9b28466b6fc0, -10, 0⟩,
    ⟨0xb3cf74b427d53e03, 0xee590b839e751890, 0xf2570b12bcb2381a, -8, 0⟩,
    ⟨0xb08498b17b88c39a, 0x11e37821d784d8fa, 0x2795b14b84b9d78c, -6, 0⟩,
    ⟨0xfd4baa7bb52b0d83, 0xb25425beb0a04dc3, 0x92008d9fb34b68ff, -5, 0⟩,
    ⟨0x96541948b85fb386, 0xe0b815ace425a859, 0xbeca17c69bb4f7a0, -3, 0⟩,
    ⟨0x96aaa5d4baffc590, 0xf23db783b6e4ce55, 0x2c54e054d3b69f7e, -2, 0⟩,
    ⟨0x83cd41b5fa862b11, 0xad8f9d6e3eb9d833, 0x4ef470d801fa03ca, -1, 0⟩,
    ⟨0xcbbc7752197cc106, 0xbc66cfb3edefa6e3, 0x568b2f9e4feb8910, -1, 0⟩,
    ⟨0x8cf8f7c585767042, 0xcd92a5b9ac13d8c8, 0x43bd4a023dbe04d, 0, 0⟩,
    ⟨0xafdc36d6b36139bf, 0x11df63474e3859d4, 0x42b30b2c089a2b6c, 0, 0⟩,
    ⟨0xc6f8fb1463822519, 0x2f9f04cf55c10377, 0x1c44675c6d483606, 0, 0⟩,
    ⟨0xcce79f10f754e315, 0x91ce47edcbc8a4ee, 0xb2a6f721ac656b42, 0, 0⟩,
    ⟨0xc090384dbd77132e, 0x1dfb4d9a1d595de7, 0xe506ca899a394f70, 0, 0⟩,
    ⟨0xa556ac9eee25e867, 0xd84dafa25141d203, 0xf1c7c2a5156b3ec3, 0, 0⟩,
    ⟨0x81bd2677ddfcbc38, 0x1df33f27dbb60939, 0xcb4c2c73286a6c29, 0, 0⟩,
    ⟨0xb9ed12169d72e8d9, 0xc81d95dcef13c227, 0x974b95796b93c332, -1, 0⟩,
    ⟨0xf2df6da875b666fa, 0xc29dd3a69c274c65, 0x83b9260976c8f0c5, -2, 0⟩,
    ⟨0x902d34d4db910ed8, 0x6f3ecddfd6af0a9f, 0x8e950d7e70a8e9b2, -2, 0⟩,
    ⟨0x9aefa41961ce1207, 0xacd0317666753751, 0x3eaf42a53fcc6534, -3, 0⟩,
    ⟨0x95db9977c5e6e263, 0x85367a63fab8a720, 0xfc2b63bd115998d8, -4, 0⟩,
    ⟨0x817cb6d8236d5f4d, 0x70c7815f28909d9b, 0xc54e97155d12158, -5, 0⟩,
    ⟨0xc5eec4228c352098, 0x789e56be1dee9b67, 0xba25bda81292ccc1, -7, 0⟩,
    ⟨0x840c38ccfcb5dc64, 0xb55a44095bf7f312, 0x6668b8792d4ecd08, -8, 0⟩,
    ⟨0x97074af7b286b19e, 0xc20aac21f3130f1d, 0x369e9fdbdd48528a, -10, 0⟩,
    ⟨0x9054011c32d4b7a5, 0xc68d3c5d525f4af4, 0xeeb3c98615dee188, -12, 0⟩,
    ⟨0xdddb4a2eaab2bb15, 0x753761a8f0e9aa8d, 0x3f20620cd3e075bb, -15, 0⟩,
    ⟨0x80ef9a1b3e59abe5, 0x18e6afe0651fdf49, 0xd1c0329e6a702d9d, -17, 0⟩,
    ⟨0xca16dd49cd30854c, 0xbad8ca379401027c, 0x1fc7f47985486f16, -21, 0⟩,
    ⟨0xa0ba01b8742ba801, 0xe6dc14a9516d7f04, 0x1f5303d878905d2f, -25, 0⟩,
    ⟨0x9c0440896ce6515c, 0xcf3470fa7f10ac3, 0xa9dc80682c111a9d, -59, 1⟩]

/-- Denominator `Q` of the rational approximation. -/
@[expose] public def Q : Array TInt := #[
    ⟨0x82703f8b53112eca, 0x71ce6279d467aa45, 0x19c9b28466b6fc0, -10, 0⟩,
    ⟨0xb3cf74b427d53e03, 0xee590b839e751890, 0xf2570b12bcb238cf, -8, 0⟩,
    ⟨0xb33c44af0d43c9e8, 0xf4426f84614701db, 0x979e49dc5b858442, -6, 0⟩,
    ⟨0x8264d256f0bf4d61, 0xee21431cc0f29764, 0xce0cc1b593ac9952, -4, 0⟩,
    ⟨0x9d97c4947687b2ee, 0xef4087c49dde5229, 0x742bc6e02bfb6df8, -3, 0⟩,
    ⟨0xa0f888dc7aab949e, 0xf623f19ac413db23, 0x854744a164f70ecd, -2, 0⟩,
    ⟨0x8fd9c7172ab0828e, 0x1a9f72fadafc3dfb, 0xaf96a180ea297178, -1, 0⟩,
    ⟨0xe38168b78a51ee15, 0x604a47815c8091eb, 0x9faaa42312e8eb30, -1, 0⟩,
    ⟨0xa164ccdbb65ee133, 0xe623433c5e086402, 0xcb228afd335a245f, 0, 0⟩,
    ⟨0xced0c0cbe44fac2f, 0xd7c2adfc7c5dda9e, 0xa22b4a311cf5a5b1, 0, 0⟩,
    ⟨0xf0e6660438c90371, 0x3dca1a0f58f0d943, 0x8a92b9de68c4488c, 0, 0⟩,
    ⟨0x8000000000000000, 0x0, 0x0, 1, 0⟩,
    ⟨0xf8ea68f9ad849103, 0xb257e4bfc606967f, 0x818fa2816928c4aa, 0, 0⟩,
    ⟨0xddc64eeee3506234, 0x47a33ea40a2b22e4, 0xa6a2c129ace2470a, 0, 0⟩,
    ⟨0xb52ddfba2d37c8e2, 0x24551a9b19fa064a, 0x3d78c68b54bc3850, 0, 0⟩,
    ⟨0x87ac113d26b683a1, 0x4e97756c38785b0b, 0xf75f0a4506931ba8, 0, 0⟩,
    ⟨0xba065070b900f3d5, 0xe49d8f9f238f1eeb, 0x6805d48d67f1dcd9, -1, 0⟩,
    ⟨0xe902d2a4bfc22441, 0x945cfe6c83a5b828, 0x519ebb457f8ccca0, -2, 0⟩,
    ⟨0x84e405c915f7769b, 0xfaaf34c3c51dd39, 0xa97fa0ae99382c93, -2, 0⟩,
    ⟨0x896da46c7e6cebb3, 0xe0afc0b6db3dbbf5, 0x61ccff6e78efff4, -3, 0⟩,
    ⟨0x801a0c1a0dfefc92, 0xf8e0a97902e08d47, 0x81898e0b7d8ef0bc, -4, 0⟩,
    ⟨0xd59d088930df07db, 0xa8cb00021849fbaf, 0xf80cc91aa0bddf89, -6, 0⟩,
    ⟨0x9db56a6984b77231, 0xcf7c2074e0480959, 0x3316ecaa6aa4604e, -7, 0⟩,
    ⟨0xcb7450d9d62d2e68, 0x9787b4265977d004, 0xba615cee00a841d7, -9, 0⟩,
    ⟨0xe12a52e02b64b23e, 0x97c9139a8ced716c, 0x70a176ad2b5f16d2, -11, 0⟩,
    ⟨0xd057b6d0900ed30d, 0x5e04bb17eb879a5e, 0x23ed135b60bea070, -13, 0⟩,
    ⟨0x9b1f1ca22fef7ae5, 0x19a687f0a4073eee, 0x5a9ccbc8c14578b, -15, 0⟩,
    ⟨0xaeba710f053aac3b, 0x30ea5d6fb116f775, 0x8a9bcfef5698f8f1, -18, 0⟩,
    ⟨0x84b9ada076cd007d, 0x13e55006073f76b1, 0x4cf4259968228f3e, -21, 0⟩,
    ⟨0xcca4b9046786937d, 0x233c1e691c127c1f, 0xf493e0b7a3de459a, -26, 0⟩]

/-- Special cases: `x` or `y` is zero, infinite or NaN (`as_atan2_special`). -/
@[expose] public def special (y0 x0 : Float) : Float :=
  let uy := y0.toBits
  let ux := x0.toBits
  let aiy := uy <<< 1
  let aix := ux <<< 1
  let inf : UInt64 := 0xffe0000000000000 -- `0x7ff <<< 53`
  if aiy ≥ inf || aix ≥ inf then -- NaN or ±∞
    if aiy > inf || aix > inf then y0 + x0
    else if aiy == inf && aix == inf then
      if ux >>> 63 == 0 then
        CRMath.copySign hexf!"0x1.921fb54442d18p-1" y0 + CRMath.copySign hexf!"0x1p-55" y0
      else CRMath.copySign hexf!"0x1.2d97c7f3321d2p+1" y0 + CRMath.copySign hexf!"0x1p-54" y0
    else if aix == inf then
      if x0 < 0.0 then CRMath.copySign piH y0 + CRMath.copySign piL y0 else CRMath.copySign 0.0 y0
    else CRMath.copySign pi2H y0 + CRMath.copySign pi2L y0
  else if aiy == 0 || aix == 0 then
    if aiy == 0 && aix == 0 then
      if ux == 0 then y0 else if uy == 0 then piH + piL else -piH - piL
    else if aiy == 0 then
      if x0 > 0.0 then y0 / x0 else if uy >>> 63 == 0 then piH + piL else -piH - piL
    else if y0 > 0.0 then pi2H + pi2L else -pi2H - pi2L
  else 0.0

/-- The 192-bit evaluation of `P` and `Q` by Horner's rule: `(P(z), Q(z))`. -/
@[expose] public def horner (z : TInt) : Nat → TInt → TInt → TInt × TInt
  | 0, p, q => (p, q)
  | i + 1, p, q => horner z i (TInt.add (TInt.mul p z) P[i]!) (TInt.add (TInt.mul q z) Q[i]!)

/-- Accurate path, using a type `[29, 29]` rational approximation of `atan z` on `[0, 1]` in
192-bit arithmetic (`atan2_accurate`). -/
@[expose] public def accurate (y x : Float) : Float :=
  let t := y / x
  if t == 0.0 then
    if x > 0.0 then t else if y > 0.0 then piH + piL else -piH - piL
  else
    -- for `|t| ≤ 0x1.d12ed0af1a27fp-27` and `t` exact, `atan t` rounds like `t`
    let small :=
      if Float.fma t x (-y) == 0.0 && x > 0.0 && t.abs ≤ hexf!"0x1.d12ed0af1a27fp-27" then
        y.abs ≥ hexf!"0x1p-915" ||
          Float.fma (t * hexf!"0x1p105") x (-y * hexf!"0x1p105") == 0.0
      else false
    if small then Float.fma t hexf!"-0x1p-54" t else
    let inv := y.abs > x.abs
    let z := if inv then TInt.divFloat x y else TInt.divFloat y x
    if !inv && x > 0.0 && z.ex ≤ -96 then
      let l := z.l - 2
      let m := z.m - (if l < 2 then 1 else 0)
      let h := z.h - (if m < 1 then 1 else 0)
      TInt.toFloat { z with h, m, l } 1 y x
    else
      let sz := z.sgn
      let z := { z with sgn := 0 }
      let (p, q) := horner z 29 P[29]! Q[29]!
      let p := TInt.mul p z
      let z := { TInt.div p q with sgn := sz }
      let (z, err) : TInt × UInt64 :=
        if inv then
          if z.sgn == 0 then (TInt.add TInt.pi2 { z with sgn := 1 }, 524)
          else ({ TInt.add TInt.pi2 z with sgn := 1 }, 524)
        else (z, 662)
      let (z, err) : TInt × UInt64 :=
        if x < 0.0 then
          if z.sgn == 0 then ({ TInt.add TInt.pi { z with sgn := 1 } with sgn := 1 }, 266)
          else (TInt.add TInt.pi z, 266)
        else (z, err)
      TInt.toFloat z err y x

/-- `tan (j / 64)` for `0 ≤ j ≤ 64` (`T2`). -/
@[expose] public def T2 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x1p-6", hexf!"0x1p-5", hexf!"0x1.8p-5", hexf!"0x1p-4",
    hexf!"0x1.4p-4", hexf!"0x1.8p-4", hexf!"0x1.cp-4", hexf!"0x1p-3", hexf!"0x1.2p-3",
    hexf!"0x1.4p-3", hexf!"0x1.6p-3", hexf!"0x1.8p-3", hexf!"0x1.ap-3", hexf!"0x1.cp-3",
    hexf!"0x1.ep-3", hexf!"0x1p-2", hexf!"0x1.1p-2", hexf!"0x1.2p-2", hexf!"0x1.3p-2",
    hexf!"0x1.4p-2", hexf!"0x1.5p-2", hexf!"0x1.6p-2", hexf!"0x1.7p-2", hexf!"0x1.8p-2",
    hexf!"0x1.9p-2", hexf!"0x1.ap-2", hexf!"0x1.bp-2", hexf!"0x1.cp-2", hexf!"0x1.dp-2",
    hexf!"0x1.ep-2", hexf!"0x1.fp-2", hexf!"0x1p-1", hexf!"0x1.08p-1", hexf!"0x1.1p-1",
    hexf!"0x1.18p-1", hexf!"0x1.2p-1", hexf!"0x1.28p-1", hexf!"0x1.3p-1", hexf!"0x1.38p-1",
    hexf!"0x1.4p-1", hexf!"0x1.48p-1", hexf!"0x1.5p-1", hexf!"0x1.58p-1", hexf!"0x1.6p-1",
    hexf!"0x1.68p-1", hexf!"0x1.7p-1", hexf!"0x1.78p-1", hexf!"0x1.8p-1", hexf!"0x1.88p-1",
    hexf!"0x1.9p-1", hexf!"0x1.98p-1", hexf!"0x1.ap-1", hexf!"0x1.a8p-1", hexf!"0x1.bp-1",
    hexf!"0x1.b8p-1", hexf!"0x1.cp-1", hexf!"0x1.c8p-1", hexf!"0x1.dp-1", hexf!"0x1.d8p-1",
    hexf!"0x1.ep-1", hexf!"0x1.e8p-1", hexf!"0x1.fp-1", hexf!"0x1.f8p-1", hexf!"0x1p+0"]⟩

/-- `atan (T2[j])` as `{lo, hi}` pairs (`f2`). -/
@[expose] public def f2 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"-0x1.95220c39d4dffp-53",
    hexf!"0x1.fff555bbb73p-7", hexf!"0x1.2542779d776dep-53", hexf!"0x1.ffd55bba976p-6",
    hexf!"-0x1.6061bbe3de53cp-53", hexf!"0x1.7fb818430da4p-5", hexf!"-0x1.639269b0da47ep-53",
    hexf!"0x1.ff55bb72cfep-5", hexf!"-0x1.4a7663af440f7p-55", hexf!"0x1.3f59f0e7c55ap-4",
    hexf!"0x1.d1824d59f9e13p-53", hexf!"0x1.7ee182602f1p-4", hexf!"0x1.bef71e5340b31p-55",
    hexf!"0x1.be39ebe6f07cp-4", hexf!"0x1.b8cb225e627dp-53", hexf!"0x1.fd5ba9aac2f6p-4",
    hexf!"0x1.b92de9bac94c2p-53", hexf!"0x1.1e1fafb04372p-3", hexf!"-0x1.d3cb89e62dafdp-54",
    hexf!"0x1.3d6eee8c6627p-3", hexf!"-0x1.882a55960087ap-53", hexf!"0x1.5c9811e3ec27p-3",
    hexf!"0x1.1347b0b4f881dp-54", hexf!"0x1.7b97b4bce5bp-3", hexf!"0x1.873d8079ed0d2p-53",
    hexf!"0x1.9a6a8e96c862p-3", hexf!"0x1.022f621a5c1cbp-54", hexf!"0x1.b90d7529260ap-3",
    hexf!"0x1.9c648d1534598p-53", hexf!"0x1.d77d5df20573p-3", hexf!"-0x1.4ea9238610a08p-54",
    hexf!"0x1.f5b75f92c80ep-3", hexf!"0x1.2c5c8e721970dp-53", hexf!"0x1.09dc597d8636p-2",
    hexf!"0x1.30ca4748b1bf9p-57", hexf!"0x1.18bf5a30bf178p-2", hexf!"-0x1.20ef9ba6dbf9p-53",
    hexf!"0x1.278372057ef48p-2", hexf!"0x1.e69c5abb498d2p-53", hexf!"0x1.362773707ebc8p-2",
    hexf!"0x1.a8a86f0ea9311p-54", hexf!"0x1.44aa436c2af08p-2", hexf!"0x1.db5336feef7fp-54",
    hexf!"0x1.530ad9951cd48p-2", hexf!"0x1.9636a3aa3b84p-54", hexf!"0x1.614840309cfep-2",
    hexf!"0x1.1ce2a8c848b74p-55", hexf!"0x1.6f61941e4defp-2", hexf!"-0x1.4b1bbd1ea6db3p-55",
    hexf!"0x1.7d5604b63b3f8p-2", hexf!"-0x1.4925e8b916e0bp-53", hexf!"0x1.8b24d394a1b28p-2",
    hexf!"0x1.9e6c988fd0a77p-56", hexf!"0x1.98cd5454d6b18p-2", hexf!"-0x1.a49bd836a17p-53",
    hexf!"0x1.a64eec3cc24p-2", hexf!"-0x1.ca3cf09c6b5f8p-53", hexf!"0x1.b3a911da65c7p-2",
    hexf!"-0x1.cc1ce70934c34p-56", hexf!"0x1.c0db4c94ec9fp-2", hexf!"0x1.2e982ddf3872ap-55",
    hexf!"0x1.cde53432c135p-2", hexf!"-0x1.2ea406ee84d0fp-55", hexf!"0x1.dac670561bb5p-2",
    hexf!"-0x1.de35847c81979p-53", hexf!"0x1.e77eb7f175a38p-2", hexf!"-0x1.a3992dc382a23p-57",
    hexf!"0x1.f40dd0b541418p-2", hexf!"-0x1.b32c949c9d593p-55", hexf!"0x1.0039c73c1a40cp-1",
    hexf!"-0x1.d5b495f6349e6p-56", hexf!"0x1.0657e94db30dp-1", hexf!"-0x1.f34582f6255fep-53",
    hexf!"0x1.0c6145b5b43dcp-1", hexf!"0x1.ed42511e3f11dp-54", hexf!"0x1.1255d9bfbd2a8p-1",
    hexf!"-0x1.1cef189ff9e7fp-54", hexf!"0x1.1835a88be7c14p-1", hexf!"-0x1.928df287a668fp-58",
    hexf!"0x1.1e00babdefeb4p-1", hexf!"-0x1.e3bde360c7ddbp-53", hexf!"0x1.23b71e2cc9e6cp-1",
    hexf!"0x1.bd86313ce4fdep-54", hexf!"0x1.2958e59308e3p-1", hexf!"-0x1.8e8a85803cc1dp-53",
    hexf!"0x1.2ee628406cbccp-1", hexf!"-0x1.77ef7641c777fp-54", hexf!"0x1.345f01cce37bcp-1",
    hexf!"0x1.b73ef3389d02fp-53", hexf!"0x1.39c391cd41718p-1", hexf!"0x1.ecf8b492644fp-56",
    hexf!"0x1.3f13fb89e96f4p-1", hexf!"0x1.c1125fd3810c7p-53", hexf!"0x1.445065b795b54p-1",
    hexf!"0x1.2483350fe548bp-53", hexf!"0x1.4978fa3269eep-1", hexf!"0x1.4a33dbeb3796cp-55",
    hexf!"0x1.4e8de5bb6ec04p-1", hexf!"-0x1.46edd2af69483p-53", hexf!"0x1.538f57b89062p-1",
    hexf!"-0x1.2bcb93b18b52ap-53", hexf!"0x1.587d81f732fbcp-1", hexf!"0x1.0028e4bc5e7cap-57",
    hexf!"0x1.5d58987169b18p-1", hexf!"0x1.ed487acaf1174p-53", hexf!"0x1.6220d115d7b8cp-1",
    hexf!"-0x1.2dd4dfd7d1777p-53", hexf!"0x1.66d663923e088p-1", hexf!"0x1.2bfe3cf3b9d79p-54",
    hexf!"0x1.6b798920b3d98p-1", hexf!"-0x1.8c34d25aadef6p-56", hexf!"0x1.700a7c5784634p-1",
    hexf!"-0x1.f426acf4d3bdbp-54", hexf!"0x1.748978fba8e1p-1", hexf!"-0x1.afe57dd9ff23p-53",
    hexf!"0x1.78f6bbd5d316p-1", hexf!"-0x1.54fbef0e862abp-54", hexf!"0x1.7d528289fa094p-1",
    hexf!"0x1.90227758b11bap-54", hexf!"0x1.819d0b7158a4cp-1", hexf!"0x1.16b66e7fc8b8cp-53",
    hexf!"0x1.85d69576cc2c4p-1", hexf!"-0x1.55b9a5e177a1bp-55", hexf!"0x1.89ff5ff57f1f8p-1",
    hexf!"0x1.c27cfaa9f7a14p-53", hexf!"0x1.8e17aa99cc05cp-1", hexf!"0x1.1a62633145c07p-55",
    hexf!"0x1.921fb54442d18p-1"]⟩

/-- Offsets by quadrant `4 * sign x + 2 * sign y + (|x| < |y|)`, as double-doubles (`O`). -/
@[expose] public def O : FloatArray := ⟨#[
    hexf!"0x0.0p+0", hexf!"0x0.0p+0", hexf!"0x1.921fb54442d18p+0",
    hexf!"0x1.1a62633145c07p-54", hexf!"0x0.0p+0", hexf!"0x0.0p+0",
    hexf!"-0x1.921fb54442d18p+0", hexf!"-0x1.1a62633145c07p-54", hexf!"0x1.921fb54442d18p+1",
    hexf!"0x1.1a62633145c07p-53", hexf!"0x1.921fb54442d18p+0", hexf!"0x1.1a62633145c07p-54",
    hexf!"-0x1.921fb54442d18p+1", hexf!"-0x1.1a62633145c07p-53", hexf!"-0x1.921fb54442d18p+0",
    hexf!"-0x1.1a62633145c07p-54"]⟩

/-- Coefficients of the fast-path polynomial (`b`). -/
@[expose] public def b : FloatArray := ⟨#[
    hexf!"-0x1.55555555554d2p-2", hexf!"0x1.999999860e1cap-3", hexf!"-0x1.248ad469844a1p-3"]⟩

/-- Coefficients of the second-step polynomial (`b2`). -/
@[expose] public def b2 : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-2", hexf!"0x1.999999999755ep-3", hexf!"-0x1.24924883596f8p-3",
    hexf!"0x1.c6f7d73531bc2p-4"]⟩

end CRMath.Atan2

open CRMath CRMath.Atan2 DoubleDouble in
/-- `atan2 y x`, the argument of `x + i y` in radians (in `[-π, π]` before rounding), correctly
rounded to nearest even. Zeros and infinities are handled as in C (C99 Annex F), for example
`atan2 (±0) (-0) = ±π`, `atan2 (±0) (+0) = ±0` and `atan2 ∞ (-∞) = 3π/4` (rounded). Port of
CORE-MATH's `cr_atan2`. -/
@[expose] public def Float.crAtan2 (y x : Float) : Float :=
  -- `x` and `y` are rebound below, as in the C code
  let y0 := y
  let x0 := x
  let uy := y0.toBits
  let ux := x0.toBits
  let aiy := uy &&& 0x7fffffffffffffff
  let aix := ux &&& 0x7fffffffffffffff
  if aiy == 0 || aiy ≥ (0x7ff : UInt64) <<< 52 then special y0 x0
  else if aix == 0 || aix ≥ (0x7ff : UInt64) <<< 52 then special y0 x0
  else
    let ax := x0.abs
    let ay := y0.abs
    let x := if ax < ay then ay else ax
    let y := if ax < ay then ax else ay
    let sy := uy >>> 63
    let sx := ux >>> 63
    let gt : UInt64 := if aix < aiy then 1 else 0
    let dxy := (aix - aiy) ^^^ (0 - gt)
    if dxy ≥ (53 : UInt64) <<< 52 then accurate y0 x0
    else
      -- `cs = copysign(1, sgn)` where `sgn = asgn[gt ^ sx ^ sy]`
      let cs := if gt ^^^ sx ^^^ sy == 0 then 1.0 else -1.0
      let kw := ((sx <<< 2) ||| (sy <<< 1) ||| gt).toNat
      let jj := (y / x + 2.0078125).toBits -- `2 + 1 / 128`
      let jt := ((jj >>> (52 - 7)) &&& 127).toNat
      let fh := f2[2 * jt + 1]! * cs + O[2 * kw]!
      let fl := f2[2 * jt]! * cs + O[2 * kw + 1]!
      let (x, y) :=
        if x < hexf!"0x1p-917" then (x * hexf!"0x1p917", y * hexf!"0x1p917") else (x, y)
      let (x, y) := if x > hexf!"0x1p1022" && jt != 0 then (x * 0.5, y * 0.5) else (x, y)
      let t0 := T2[jt]!
      let zn := Float.fma (-t0) x y
      let zd := Float.fma t0 y x
      let z := zn / zd
      let z2 := z * z
      let z := z * cs
      let dz := (z * z2) * (b[0]! + z2 * (b[1]! + z2 * b[2]!))
      let eps := z.abs * hexf!"0x1.051p-51" + hexf!"0x1p-90"
      let (rh, z) := fastTwoSum fh z
      let rl := (fl + dz) + z
      let lb := rh + (rl - eps)
      let ub := rh + (rl + eps)
      if lb != ub then
        let dh := y * t0
        let dl := Float.fma y t0 (-dh)
        let (dh, e) := fastTwoSum x dh
        let rdh := 1.0 / dh
        let dl := dl + e
        let nh := x * t0
        let nl := Float.fma x t0 (-nh)
        let dt := y - nh
        let y1 := dt + nh
        let (nh, nl) := if y1 == y then fastTwoSum dt (-nl) else fastTwoSum dt ((y - y1) - nl)
        let zh := nh * rdh
        let z2 := zh * zh
        let zl := rdh * (Float.fma dh (-zh) nh + (nl - (nh * rdh) * dl))
        let zl := zl + (zh * z2) * ((b2[0]! + z2 * b2[1]!) + (z2 * z2) * (b2[2]! + z2 * b2[3]!))
        let zh := zh * cs
        let zl := zl * cs
        let eps := hexf!"0x1.4p-50" * (zh.abs * z2 + hexf!"0x1p-51")
        let (fh, fl) := fastSum fh fl zh zl
        let lb := fh + (fl - eps)
        let ub := fh + (fl + eps)
        if lb != ub then accurate y0 x0 else ub
      else ub
