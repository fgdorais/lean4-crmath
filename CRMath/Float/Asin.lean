/-
Copyright (c) 2022-2026 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble

/-!
# Correctly rounded `asin` for `Float`

Port of CORE-MATH's `cr_asin` (`src/binary64/asin/asin.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The tables `s`, `c` and `ct` of the accurate path are shared with `Float.crAcos`.
-/

namespace CRMath.Asin

/-- Rows `cc[j]` (8 entries each, `0 ≤ j ≤ 32`): `asin x = x * (cc[j][0] + cc[j][1] +
t * P(t))` with `t = x² - j / 128`. -/
@[expose] public def cc : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"0x0.0p+0", hexf!"0x1.5555555555555p-3",
    hexf!"0x1.33333333333e4p-4", hexf!"0x1.6db6db6d31f82p-5", hexf!"0x1.f1c71f6889397p-6",
    hexf!"0x1.6e874b7045b46p-6", hexf!"0x1.1f753132271e2p-6", hexf!"0x1.0055a27e0d033p+0",
    hexf!"-0x1.d9ba10494c062p-54", hexf!"0x1.57c00cb5d6c4dp-3", hexf!"0x1.37881f5649a75p-4",
    hexf!"0x1.759af49d494ddp-5", hexf!"0x1.002e1864dda2ep-5", hexf!"0x1.7c2d5d468cdd9p-6",
    hexf!"0x1.292834c025357p-6", hexf!"0x1.00abe0c129e1ep+0", hexf!"0x1.7ceb0ee49d42ap-57",
    hexf!"0x1.5a3385d5c7ba5p-3", hexf!"0x1.3bf51056f6637p-4", hexf!"0x1.7dba76b124b37p-5",
    hexf!"0x1.07be4b02e94c4p-5", hexf!"0x1.8a6bb92513f01p-6", hexf!"0x1.36afd4c615aecp-6",
    hexf!"0x1.0102bcffd6acdp+0", hexf!"-0x1.c2294c65d2e86p-55", hexf!"0x1.5caff17351901p-3",
    hexf!"0x1.407abbc04feb3p-4", hexf!"0x1.86179b8005949p-5", hexf!"0x1.0f97520bd4e72p-5",
    hexf!"0x1.9950c5c89f3dfp-6", hexf!"0x1.44f2344e7b664p-6", hexf!"0x1.015a397cf0f1cp+0",
    hexf!"-0x1.eebd6ccfe3ee3p-55", hexf!"0x1.5f3581be7b08bp-3", hexf!"0x1.4519ddf1ae531p-4",
    hexf!"0x1.8eb4b6ee35e92p-5", hexf!"0x1.17bc85414cd46p-5", hexf!"0x1.a8e5895e3fcf9p-6",
    hexf!"0x1.53fafdc629400p-6", hexf!"0x1.01b2588811eebp+0", hexf!"0x1.7193e5d0a915fp-59",
    hexf!"0x1.61c46a67205d2p-3", hexf!"0x1.49d33a6eeae0bp-4", hexf!"0x1.979438563c014p-5",
    hexf!"0x1.20316ae977f05p-5", hexf!"0x1.b9339afb53aa4p-6", hexf!"0x1.63d6b02c42d0ap-6",
    hexf!"0x1.020b1c7df0575p+0", hexf!"-0x1.dd547e329c1e5p-55", hexf!"0x1.645ce0ab901bbp-3",
    hexf!"0x1.4ea79c34fc7a6p-4", hexf!"0x1.a0b8ac08940ecp-5", hexf!"0x1.28f9babd0629bp-5",
    hexf!"0x1.ca452cf90a55ep-6", hexf!"0x1.7492b016730efp-6", hexf!"0x1.026487c8c5d71p+0",
    hexf!"-0x1.5fd9b68dc3b6ep-54", hexf!"0x1.66ff1b67d5d70p-3", hexf!"0x1.5397d613373ebp-4",
    hexf!"0x1.aa24bce3aeb4ap-5", hexf!"0x1.3219610b150acp-5", hexf!"0x1.dc251825103f1p-6",
    hexf!"0x1.863d5a3932532p-6", hexf!"0x1.02be9ce0b87cdp+0", hexf!"0x1.e5d09da2e0f04p-56",
    hexf!"0x1.69ab5325bc359p-3", hexf!"0x1.58a4c3097aab3p-4", hexf!"0x1.b3db3605f46f2p-5",
    hexf!"0x1.3b94821742cabp-5", hexf!"0x1.eedee7da72a15p-6", hexf!"0x1.98e6179a3e9a0p-6",
    hexf!"0x1.03195e4c483f1p+0", hexf!"-0x1.5db10ad66eacbp-54", hexf!"0x1.6c61c22d908f0p-3",
    hexf!"0x1.5dcf46ab9f2cbp-4", hexf!"0x1.bddf049bb1f4dp-5", hexf!"0x1.456f7db6ac768p-5",
    hexf!"0x1.013f738bd7bb3p-5", hexf!"0x1.ac9d739783d21p-6", hexf!"0x1.0374cea0c0c9fp+0",
    hexf!"-0x1.917bff5241c76p-54", hexf!"0x1.6f22a497b2ec0p-3", hexf!"0x1.63184d8a79db5p-4",
    hexf!"0x1.c83339caf946ep-5", hexf!"0x1.4faef331019d4p-5", hexf!"0x1.0b8917547d678p-5",
    hexf!"0x1.c17533f147e1cp-6", hexf!"0x1.03d0f082afcc8p+0", hexf!"-0x1.018bbcddb49ebp-54",
    hexf!"0x1.71ee385efdf06p-3", hexf!"0x1.6880cda2d3885p-4", hexf!"0x1.d2db0cbfae54dp-5",
    hexf!"0x1.5a57c56b50c5ep-5", hexf!"0x1.16535a40098b2p-5", hexf!"0x1.d780730b8ebb8p-6",
    hexf!"0x1.042dc6a65ffbfp+0", hexf!"-0x1.c7ea28dce95d1p-55", hexf!"0x1.74c4bd7412f9ep-3",
    hexf!"0x1.6e09c6d2b72bcp-4", hexf!"0x1.ddd9dcda253dep-5", hexf!"0x1.656f1f62b5001p-5",
    hexf!"0x1.21a5ae2ac77eep-5", hexf!"0x1.eed3bca067f0ep-6", hexf!"0x1.048b53d05907bp+0",
    hexf!"0x1.634fffed6e2a6p-54", hexf!"0x1.77a675d1978bep-3", hexf!"0x1.73b4435583415p-4",
    hexf!"0x1.e9333402ebbf3p-5", hexf!"0x1.70fa78fd9f73fp-5", hexf!"0x1.2d8804d934fe1p-5",
    hexf!"0x1.03c29691a281cp-5", hexf!"0x1.04e99ad5e4bcdp+0", hexf!"-0x1.e97a72fe827e0p-54",
    hexf!"0x1.7a93a5917200cp-3", hexf!"0x1.7981584731c05p-4", hexf!"0x1.f4eac9268fae2p-5",
    hexf!"0x1.7cff9c3b19721p-5", hexf!"0x1.3a02d9c1e0145p-5", hexf!"0x1.10d64a0e56953p-5",
    hexf!"0x1.05489e9d99995p+0", hexf!"0x1.d177637ec6a2bp-55", hexf!"0x1.7d8c930314681p-3",
    hexf!"0x1.7f72262f532e4p-4", hexf!"0x1.0082416e39013p-4", hexf!"0x1.8984aac80ddf4p-5",
    hexf!"0x1.471f3caf18eb8p-5", hexf!"0x1.1eb1cce6dd570p-5", hexf!"0x1.05a8621feb16bp+0",
    hexf!"-0x1.e5b33b1407c5fp-56", hexf!"0x1.809186c2e57ddp-3", hexf!"0x1.8587d99442dc8p-4",
    hexf!"0x1.06c23d1dfcb7fp-4", hexf!"0x1.969024036dd22p-5", hexf!"0x1.54e6dd4d2af33p-5",
    hexf!"0x1.2d62f439f2a31p-5", hexf!"0x1.0608e867bff30p+0", hexf!"0x1.cbef5d8580027p-55",
    hexf!"0x1.83a2cbd2d8ba2p-3", hexf!"0x1.8bc3ab9724c6ep-4", hexf!"0x1.0d377ef1e0c39p-4",
    hexf!"0x1.a428eb7addf84p-5", hexf!"0x1.636417bc01ff2p-5", hexf!"0x1.3cf8acc7eb2a0p-5",
    hexf!"0x1.066a34930ec8dp+0", hexf!"-0x1.480f445fedad1p-54", hexf!"0x1.86c0afb447a74p-3",
    hexf!"0x1.9226e29948d9cp-4", hexf!"0x1.13e44a9b5a3a6p-4", hexf!"0x1.b2564fea8b3fep-5",
    hexf!"0x1.72a2023d92458p-5", hexf!"0x1.4d8313cec3485p-5", hexf!"0x1.06cc49d38146cp+0",
    hexf!"-0x1.b55394f4fc07bp-55", hexf!"0x1.89eb82831feedp-3", hexf!"0x1.98b2d2eb9bb23p-4",
    hexf!"0x1.1acb01e9ab414p-4", hexf!"0x1.c12012cbd00c6p-5", hexf!"0x1.82ac7c1d15c38p-5",
    hexf!"0x1.5f13925c6edcap-5", hexf!"0x1.072f2b6f1e601p+0", hexf!"-0x1.2dcbb05419970p-54",
    hexf!"0x1.8d2397127aebbp-3", hexf!"0x1.9f68df88da51dp-4", hexf!"0x1.21ee26a4f62a1p-4",
    hexf!"0x1.d08e707f7ae6fp-5", hexf!"0x1.93903dee3feb0p-5", hexf!"0x1.71bcfb5c57b59p-5",
    hexf!"0x1.0792dcc0fbd20p+0", hexf!"-0x1.5bf23ee4f9d54p-56", hexf!"0x1.9069430ab508ap-3",
    hexf!"0x1.a64a7adb4cd85p-4", hexf!"0x1.29505c8b48349p-4", hexf!"0x1.e0aa2921cfa60p-5",
    hexf!"0x1.a55aeb46f4322p-5", hexf!"0x1.8593acad3becep-5", hexf!"0x1.07f76139f761dp+0",
    hexf!"0x1.fa1046481bb82p-54", hexf!"0x1.93bcdf091cca6p-3", hexf!"0x1.ad59278edc42fp-4",
    hexf!"0x1.30f46b7261652p-4", hexf!"0x1.f17c8a17c843ep-5", hexf!"0x1.b81b2619e15b5p-5",
    hexf!"0x1.9aadb395f5ae4p-5", hexf!"0x1.085cbc61783c1p+0", hexf!"0x1.0a6e9efa20176p-54",
    hexf!"0x1.971ec6c1531e4p-3", hexf!"0x1.b496797068912p-4", hexf!"0x1.38dd419140184p-4",
    hexf!"0x1.0187bc3357bbbp-4", hexf!"0x1.cbe0a3dcafe26p-5", hexf!"0x1.b122f4fa499d0p-5",
    hexf!"0x1.08c2f1d638e4cp+0", hexf!"0x1.b47c159534a3dp-56", hexf!"0x1.9a8f592078624p-3",
    hexf!"0x1.bc04165b57ab2p-4", hexf!"0x1.410df5f4bed1dp-4", hexf!"0x1.0ab6bdf478c71p-4",
    hexf!"0x1.e0bc44a945c64p-5", hexf!"0x1.c90d59bcd5701p-5", hexf!"0x1.092a054f1a2fcp+0",
    hexf!"-0x1.2f657224e9830p-54", hexf!"0x1.9e0ef87243a2cp-3", hexf!"0x1.c3a3b7366a278p-4",
    hexf!"0x1.4989cb22e2175p-4", hexf!"0x1.1450e5ba7ad39p-4", hexf!"0x1.f6c02c8f0ef93p-5",
    hexf!"0x1.e288ffc8d182cp-5", hexf!"0x1.0991fa9bffbf4p+0", hexf!"-0x1.ca1140a1abbf4p-58",
    hexf!"0x1.a19e0a8823b80p-3", hexf!"0x1.cb772900f9c24p-4", hexf!"0x1.525431f0cbb2ep-4",
    hexf!"0x1.1e5c2d06804e1p-4", hexf!"0x1.06ffefa7aa6b8p-4", hexf!"0x1.fdb4704dca347p-5",
    hexf!"0x1.09fad5a6b68f9p+0", hexf!"0x1.aa1f06e92964ep-56", hexf!"0x1.a53cf8e28c50ep-3",
    hexf!"0x1.d3804df1de350p-4", hexf!"0x1.5b70cc8fa98dcp-4", hexf!"0x1.28def298c979bp-4",
    hexf!"0x1.13482f6347eebp-4", hexf!"0x1.0d586de48358cp-4", hexf!"0x1.0a649a73e61f2p+0",
    hexf!"0x1.74ac0d817e9c7p-55", hexf!"0x1.a8ec30dc93891p-3", hexf!"0x1.dbc11ea950625p-4",
    hexf!"0x1.64e371d5616d3p-4", hexf!"0x1.33e0023936249p-4", hexf!"0x1.204426263066ap-4",
    hexf!"0x1.1cd12e4629723p-4", hexf!"0x1.0acf4d240ccc4p+0", hexf!"0x1.da890f3b40bd3p-54",
    hexf!"0x1.acac23da07797p-3", hexf!"0x1.e43bab7741a98p-4", hexf!"0x1.6eb030c631819p-4",
    hexf!"0x1.3f669d2eb516ep-4", hexf!"0x1.2e0006ae505aep-4", hexf!"0x1.2d58204457c82p-4",
    hexf!"0x1.0b3af1f4880bbp+0", hexf!"0x1.f450fb78d32bap-56", hexf!"0x1.b07d4778263afp-3",
    hexf!"0x1.ecf21db7be0efp-4", hexf!"0x1.78db5465013e4p-4", hexf!"0x1.4b7a8376f0996p-4",
    hexf!"0x1.3c88f9f2ef221p-4", hexf!"0x1.3f02ad9eb9753p-4", hexf!"0x1.0ba78d40a9260p+0",
    hexf!"-0x1.57b07a441e242p-54", hexf!"0x1.b46015c126262p-3", hexf!"0x1.f5e6b94713f3dp-4",
    hexf!"0x1.836967d0afecfp-4", hexf!"0x1.5823fdd1707b9p-4", hexf!"0x1.4bed355269dc2p-4",
    hexf!"0x1.51e83065121cfp-4", hexf!"0x1.0c152382d7366p+0", hexf!"-0x1.ee6913347c2a6p-54",
    hexf!"0x1.b8550d62bfb6ep-3", hexf!"0x1.ff1bde0fa3cadp-4", hexf!"0x1.8e5f3ab550989p-4",
    hexf!"0x1.656be8b38ebafp-4", hexf!"0x1.5c3c13008a099p-4", hexf!"0x1.662225a1b4f77p-4"]⟩

/-- `±π / 2` as double-doubles, by the sign of `x` (`off`). -/
@[expose] public def off : FloatArray := ⟨#[
    hexf!"0x1.921fb54442d18p+0", hexf!"0x1.1a62633145c07p-54", hexf!"-0x1.921fb54442d18p+0",
    hexf!"-0x1.1a62633145c07p-54"]⟩

/-- `sin (π * j / 64)` for `0 ≤ j ≤ 32`, as `{lo, hi}` pairs (`s`). -/
@[expose] public def s : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"-0x1.912bd0d569a9p-61",
    hexf!"0x1.91f65f10dd814p-5", hexf!"-0x1.e2718d26ed688p-60", hexf!"0x1.917a6bc29b42cp-4",
    hexf!"0x1.13000a89a11ep-58", hexf!"0x1.2c8106e8e613ap-3", hexf!"-0x1.26d19b9ff8d82p-57",
    hexf!"0x1.8f8b83c69a60bp-3", hexf!"-0x1.42deef11da2c4p-57", hexf!"0x1.f19f97b215f1bp-3",
    hexf!"-0x1.5d28da2c4612dp-56", hexf!"0x1.294062ed59f06p-2", hexf!"-0x1.efdc0d58cf62p-62",
    hexf!"0x1.58f9a75ab1fddp-2", hexf!"-0x1.72cedd3d5a61p-57", hexf!"0x1.87de2a6aea963p-2",
    hexf!"0x1.5b362cb974183p-57", hexf!"0x1.b5d1009e15ccp-2", hexf!"0x1.e0d891d3c6841p-58",
    hexf!"0x1.e2b5d3806f63bp-2", hexf!"-0x1.a5a014347406cp-55", hexf!"0x1.073879922ffeep-1",
    hexf!"0x1.b25dd267f66p-55", hexf!"0x1.1c73b39ae68c8p-1", hexf!"-0x1.efcc626f74a6fp-57",
    hexf!"0x1.30ff7fce17035p-1", hexf!"0x1.8076a2cfdc6b3p-57", hexf!"0x1.44cf325091dd6p-1",
    hexf!"-0x1.75720992bfbb2p-55", hexf!"0x1.57d69348cecap-1", hexf!"-0x1.bdd3413b26456p-55",
    hexf!"0x1.6a09e667f3bcdp-1", hexf!"-0x1.0f537acdf0ad7p-56", hexf!"0x1.7b5df226aafafp-1",
    hexf!"-0x1.2c5e12ed1336dp-55", hexf!"0x1.8bc806b151741p-1", hexf!"-0x1.30ee286712474p-55",
    hexf!"0x1.9b3e047f38741p-1", hexf!"0x1.9f630e8b6dac8p-60", hexf!"0x1.a9b66290ea1a3p-1",
    hexf!"-0x1.bc69f324e6d61p-55", hexf!"0x1.b728345196e3ep-1", hexf!"-0x1.6e0b1757c8d07p-56",
    hexf!"0x1.c38b2f180bdb1p-1", hexf!"-0x1.e7b6bb5ab58aep-58", hexf!"0x1.ced7af43cc773p-1",
    hexf!"0x1.457e610231ac2p-56", hexf!"0x1.d906bcf328d46p-1", hexf!"-0x1.014c76c126527p-55",
    hexf!"0x1.e212104f686e5p-1", hexf!"0x1.760b1e2e3f81ep-55", hexf!"0x1.e9f4156c62ddap-1",
    hexf!"0x1.52c7adc6b4989p-56", hexf!"0x1.f0a7efb9230d7p-1", hexf!"0x1.562172a361fd3p-56",
    hexf!"0x1.f6297cff75cbp-1", hexf!"-0x1.7a0a8ca13571fp-55", hexf!"0x1.fa7557f08a517p-1",
    hexf!"-0x1.87df6378811c7p-55", hexf!"0x1.fd88da3d12526p-1", hexf!"-0x1.c57bc2e24aa15p-57",
    hexf!"0x1.ff621e3796d7ep-1", hexf!"0x0p+0", hexf!"0x1p+0"]⟩

/-- Double-double coefficients of the accurate odd polynomial for `asin` (`c`). -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"-0x1.fc2c76456515bp-108", hexf!"0x1.5555555555555p-3",
    hexf!"0x1.5555555623513p-57", hexf!"0x1.3333333333333p-4", hexf!"0x1.9997e3427441bp-59",
    hexf!"0x1.6db6db6db6db7p-5", hexf!"-0x1.cb95ff08658e6p-62", hexf!"0x1.f1c71c71c6d5bp-6",
    hexf!"0x1.b125bccdcc89ep-60"]⟩

/-- Double coefficients of the tail of the accurate polynomial (`ct`). -/
@[expose] public def ct : FloatArray := ⟨#[
    hexf!"0x1.6e8ba2ec8cb69p-6", hexf!"0x1.1c4ea7a15c997p-6", hexf!"0x1.ca8355d39bb67p-7"]⟩

/-- Exceptional cases `{|x|, hi, lo}` (`db`). -/
@[expose] public def db : FloatArray := ⟨#[
    hexf!"0x1.7137449123ef6p-26", hexf!"0x1.7137449123ef7p-26", hexf!"-0x1.fffffffffffffp-80",
    hexf!"0x1.d12ed0af1a27ep-26", hexf!"0x1.d12ed0af1a27fp-26", hexf!"-0x1.63676aa7969aap-134",
    hexf!"0x1.51c4b960778f5p-23", hexf!"0x1.51c4b9607790dp-23", hexf!"0x1.fffffffffffffp-77",
    hexf!"0x1.3cfc2a006a414p-22", hexf!"0x1.3cfc2a006a465p-22", hexf!"-0x1.1e68bc303367cp-131",
    hexf!"0x1.cbaa95dadb559p-22", hexf!"0x1.cbaa95dadb65p-22", hexf!"0x1.742593ef4c3d3p-128",
    hexf!"0x1.acd69f89ad8f1p-20", hexf!"0x1.acd69f89ae57ap-20", hexf!"0x1.b0ddfe3e29b3cp-126",
    hexf!"0x1.2bffffffc233bp-16", hexf!"0x1.2c00000006dddp-16", hexf!"-0x1.1c26f2054c23p-122",
    hexf!"0x1.ff0f3022b2e9dp-16", hexf!"0x1.ff0f3024065e7p-16", hexf!"-0x1.ffffffffffffep-70",
    hexf!"0x1.3217783d70d1dp-14", hexf!"0x1.32177841ffbefp-14", hexf!"-0x1.fffffffffffffp-68",
    hexf!"0x1.c373ff4aad79bp-14", hexf!"0x1.c373ff594d65bp-14", hexf!"-0x1.fffffffffffffp-68",
    hexf!"0x1.b3f28593cad2fp-9", hexf!"0x1.b3f2ba40dbc66p-9", hexf!"-0x1.27ca20c684481p-116",
    hexf!"0x1.e17b3f6bb5e6ep-7", hexf!"0x1.e17faefac7797p-7", hexf!"-0x1.15a1c95184d1bp-112",
    hexf!"0x1.41d60a76a82edp-6", hexf!"0x1.41db571d96126p-6", hexf!"-0x1.df34bcdacf353p-114",
    hexf!"0x1.921c0a0486537p-6", hexf!"0x1.9226605233224p-6", hexf!"-0x1.38e672f1696d5p-108",
    hexf!"0x1.9c360a8dd681ap-6", hexf!"0x1.9c412d62c144p-6", hexf!"0x1.1edd261167bafp-110",
    hexf!"0x1.d6315f7ee7e01p-6", hexf!"0x1.d641e6d5e769ap-6", hexf!"-0x1.af7dec023f5b9p-109",
    hexf!"0x1.ea6fdc56fc61ap-6", hexf!"0x1.ea829e3e988e5p-6", hexf!"-0x1.f358e90326f9ap-109",
    hexf!"0x1.2749dc4d19c6dp-5", hexf!"0x1.275a3d78c01ecp-5", hexf!"0x1.49ab71c17bd11p-110",
    hexf!"0x1.69768dc89bbp-5", hexf!"0x1.69949b3d51fb1p-5", hexf!"-0x1.14b91318650e8p-113",
    hexf!"0x1.a4816b2066707p-5", hexf!"0x1.a4b0bfb0454d5p-5", hexf!"0x1.fffffffffffffp-59",
    hexf!"0x1.d77b117f230d6p-5", hexf!"0x1.d7bdcd778049fp-5", hexf!"0x1.aafc31a59e093p-114",
    hexf!"0x1.fc7a07b2549aap-5", hexf!"0x1.fccdc252cad1fp-5", hexf!"-0x1.dc02fdac5159ap-109",
    hexf!"0x1.2df0542154f1bp-4", hexf!"0x1.2e36813a9874p-4", hexf!"-0x1.63abaa885a4dap-108",
    hexf!"0x1.51cf5db1b1956p-4", hexf!"0x1.5231b416ba885p-4", hexf!"-0x1.e1e3f45d0bec3p-108",
    hexf!"0x1.d0ef799001ba9p-3", hexf!"0x1.d5064e6fe82c5p-3", hexf!"-0x1.84b9ecb11e241p-109",
    hexf!"0x1.4a8e1a96e38e3p-2", hexf!"0x1.50954b7bbf87bp-2", hexf!"-0x1.b9f88cfb1ef42p-108",
    hexf!"0x1.ceee68154d1c9p-2", hexf!"0x1.e05b0e0a809bcp-2", hexf!"0x1.117d6aecd2594p-107",
    hexf!"0x1.da4e0e6c717a5p-2", hexf!"0x1.ed25c5eb8c916p-2", hexf!"-0x1.89e120e5744a5p-109",
    hexf!"0x1.e9950730c4696p-2", hexf!"0x1.fe767739d0f6dp-2", hexf!"0x1.16376667a73f3p-120"]⟩

/-- Correctly rounded results for the exceptional cases (`as_asin_database`). -/
@[expose] public def database (x f : Float) : Float :=
  loop (db.size / 3)
where
  /-- Linear search (the C code uses a binary search on the sorted table). -/
  loop : Nat → Float
  | 0 => f
  | i + 1 =>
    if db[3 * i]! == x.abs then
      if x > 0.0 then db[3 * i + 1]! + db[3 * i + 2]! else -db[3 * i + 1]! - db[3 * i + 2]!
    else loop i

open DoubleDouble in
/-- `asin x` near the approximation `phi` by an angle rotation (`as_asin_refine`). -/
@[expose] public def refine (x phi : Float) : Float :=
  let s2 := x * x
  let dx2 := Float.fma x x (-s2)
  let (c2h, c2l) := fastTwoSum 1.0 (-s2)
  let c2l := c2l - dx2
  let (c2h, c2l) := fastTwoSum c2h c2l
  let ch := c2h.sqrt
  let cl := (c2l - Float.fma ch ch (-c2h)) * (0.5 / ch)
  let (jf, j) := roundEvenInt (phi.abs * hexf!"0x1.45f306dc9c883p+4")
  let j := j.toUInt64.toNat
  let Ch := s[2 * (32 - j) + 1]!
  let Cl := s[2 * (32 - j)]!
  let Sh := s[2 * j + 1]!
  let Sl := s[2 * j]!
  let ax := x.abs
  let dsh := ax - Sh
  let dsl := -Sl
  let dch := ch - Ch
  let dcl := cl - Cl
  let magic := hexf!"0x1.8p-4"
  let Sc := Float.fma Sh dch magic - magic
  let dSc := Float.fma Sh dch (-Sc)
  let Cs := Float.fma Ch dsh magic - magic
  let dCs := Float.fma Ch dsh (-Cs)
  let v := Cs - Sc
  let dv := ((Ch * dsl + Cl * dsh) - (Sh * dcl + Sl * dch)) - (dSc - dCs)
  let (v, dv) := fastTwoSum v dv
  let sgn := Float.copySign 1.0 x
  let jt := jf * sgn
  let (v2, dv2) := mulDD v dv v dv
  let v := v * sgn
  let dv := dv * sgn
  let fl := v2 * (ct[0]! + v2 * (ct[1]! + v2 * ct[2]!))
  let (fh, fl) := polyDDL v2 dv2 c 5 fl
  let (fh, fl) := mulDD v dv fh fl
  -- `pih + pil + pis` approximates `π / 64`
  let ph := jt * hexf!"0x1.921fb54442dp-5"
  let pl := jt * hexf!"0x1.8469898cc518p-53"
  let ps := jt * hexf!"-0x1.fc8f8cbb5bf6cp-102"
  let (pl, ps) := fastSum fh fl pl ps
  let (ph, pl) := fastTwoSum ph pl
  let (pl, ps) := fastTwoSum pl ps
  let (ph, pl) := fastTwoSum ph pl
  let (pl, _) := fastTwoSum pl ps
  let tn := (ph.toBits &&& ((0x7ff : UInt64) <<< 52)) - ((53 : UInt64) <<< 52)
  let tl := pl.toBits &&& 0x7fffffffffffffff
  let gap := tn - tl
  let res := ph + pl
  if gap ≤ 2 || (gap >>> 52) > 47 then database x res else res

open DoubleDouble in
/-- The fast path of `cr_asin` after argument reduction: `f0 + (z + zl) * (cc[j][0] + cc[j][1] +
t * P(t))`, with error bound `eps`. -/
@[expose] public def fast (x f0h f0l z zl t : Float) (j : Nat) (eps : Float) : Float :=
  let b := 8 * j
  let t2 := t * t
  let d := t * ((cc[b + 2]! + t * cc[b + 3]!) +
    t2 * ((cc[b + 4]! + t * cc[b + 5]!) + t2 * (cc[b + 6]! + t * cc[b + 7]!)))
  let (fh, fl) := mulDD z zl cc[b]! (cc[b + 1]! + d)
  let (fh, fl) := fastSum f0h f0l fh fl
  let lb := fh + (fl - eps)
  let ub := fh + (fl + eps)
  if lb != ub then refine x lb else lb

end CRMath.Asin

open CRMath CRMath.Asin DoubleDouble in
/-- `asin x` in radians (in `[-π/2, π/2]` before rounding), correctly rounded to nearest even. Odd;
`asin x` is NaN for `|x| > 1`. Port of CORE-MATH's `cr_asin`. -/
@[expose] public def Float.crAsin (x : Float) : Float :=
  let ux := x.toBits
  let ax := ux <<< 1
  if ax > 0x7fc0000000000000 then -- |x| > 0.5
    let k := (ux >>> 63).toNat
    let f0h := off[2 * k]!
    let f0l := off[2 * k + 1]!
    if ax ≥ 0x7fe0000000000000 then -- |x| ≥ 1
      if ax == 0x7fe0000000000000 then f0h + f0l
      else if ax > 0xffe0000000000000 then x + x -- NaN
      else 0.0 / 0.0
    else
      -- `asin x = π / 2 - 2 * asin (√((1 - x) / 2))`
      let t := 2.0 - 2.0 * x.abs
      let (jd, j) := roundEvenInt (t * hexf!"0x1p5")
      let z := Float.copySign t.sqrt (-x)
      let zl := Float.fma z z (-t) * ((-0.5 / t) * z)
      let t := 0.25 * t - jd * hexf!"0x1p-7"
      let eps := (z * t).abs * hexf!"0x1.99p-52"
      fast x f0h f0l z zl t j.toUInt64.toNat eps
  else if ax < 0x7cae26e892247dec then -- |x| < 0x1.7137449123ef6p-26
    Float.fma hexf!"0x1p-55" x x
  else
    let t := x * x
    let (jd, j) := roundEvenInt (t * hexf!"0x1p7")
    let t := Float.fma x x (-hexf!"0x1p-7" * jd)
    let eps := (x * t).abs * hexf!"0x1.77p-52"
    fast x 0.0 0.0 x 0.0 t j.toUInt64.toNat eps
