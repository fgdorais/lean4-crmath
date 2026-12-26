/-
Copyright (c) 2026 Paul Zimmermann and Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Util.Bits
public import CRMath.Util.U128
import all Init.Data.FloatArray.Basic

/-!
# Correctly rounded `sin` for `Float`

Port of CORE-MATH's `cr_sin` (`src/binary64/sin/sin.c`, commit 97a2730) by Paul Zimmermann and
Alexei Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not
modeled. The tables and the argument reductions are shared with `Float.crCos` (`cos.c` has the
same tables and code). The C type `u128` is `CRMath.U128`.
-/

namespace CRMath.Sin

/-- `1 / (2π)` to 1280 bits: `_T[0] / 2 ^ 0 + _T[1] / 2 ^ 64 + ⋯` (`_T`). -/
@[expose] public def T : Array UInt64 := #[
    0x0000000000000000, 0x28be60db9391054a, 0x7f09d5f47d4d3770, 0x36d8a5664f10e410,
    0x7f9458eaf7aef158, 0x6dc91b8e909374b8, 0x01924bba82746487, 0x3f877ac72c4a69cf,
    0xba208d7d4baed121, 0x3a671c09ad17df90, 0x4e64758e60d4ce7d, 0x272117e2ef7e4a0e,
    0xc7fe25fff7816603, 0xfbcbc462d6829b47, 0xdb4d9fb3c9f2c26d, 0xd3d18fd9a797fa8b,
    0x5d49eeb1faf97c5e, 0xcf41ce7de294a4ba, 0x9afed7ec47e35742, 0x1580cc11bf1edaea]

/-- Odd polynomial for `sin (2π x / 8)` in fixed point (`PS`). -/
@[expose] public def PS : Array U128 := #[
    ⟨0xc90fdaa22168c234, 0xc4c6628b80dbed80⟩, ⟨0x14abbce625be52be, 0xabb8e5506ca45b03⟩,
    ⟨0x00a335e33bad570e, 0x044c54995bb97635⟩, ⟨0x0000000000000000, 0x000265a5999d06c4⟩]

/-- Even polynomial for `cos (2π x / 8)` in fixed point (`PC`). -/
@[expose] public def PC : Array U128 := #[
    ⟨0xffffffffffffffff, 0xffffffffffffffff⟩, ⟨0x4ef4f326f9177969, 0x2b71366cbcf0b096⟩,
    ⟨0x040f07c206d6b0ec, 0xd4c9076e3db78fed⟩, ⟨0x00155d3c7e3cbef9, 0xeec6962368fb7c41⟩,
    ⟨0x0000000000000000, 0x00003c3e845b5510⟩]

/-- `U1[j] = {sh, sl, ch, cl}`: `sin` and `cos` of `j π / 2 ^ 7` as double-doubles (`U1`). -/
@[expose] public def U1 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"0x1p+0",
    hexf!"0x0p+0", hexf!"0x1.92155f7a3667ep-6", hexf!"-0x1.b1d63091a013p-64",
    hexf!"0x1.ffd886084cd0dp-1", hexf!"-0x1.1354d4556e4cbp-55", hexf!"0x1.91f65f10dd814p-5",
    hexf!"-0x1.912bd0d569a9p-61", hexf!"0x1.ff621e3796d7ep-1", hexf!"-0x1.c57bc2e24aa15p-57",
    hexf!"0x1.2d52092ce19f6p-4", hexf!"-0x1.9a088a8bf6b2cp-59", hexf!"0x1.fe9cdad01883ap-1",
    hexf!"0x1.521ecd0c67e35p-57", hexf!"0x1.917a6bc29b42cp-4", hexf!"-0x1.e2718d26ed688p-60",
    hexf!"0x1.fd88da3d12526p-1", hexf!"-0x1.87df6378811c7p-55", hexf!"0x1.f564e56a9730ep-4",
    hexf!"0x1.a2704729ae56dp-59", hexf!"0x1.fc26470e19fd3p-1", hexf!"0x1.1ec8668ecaceep-55",
    hexf!"0x1.2c8106e8e613ap-3", hexf!"0x1.13000a89a11ep-58", hexf!"0x1.fa7557f08a517p-1",
    hexf!"-0x1.7a0a8ca13571fp-55", hexf!"0x1.5e214448b3fc6p-3", hexf!"0x1.531ff779ddac6p-57",
    hexf!"0x1.f8764fa714ba9p-1", hexf!"0x1.ab256778ffcb6p-56", hexf!"0x1.8f8b83c69a60bp-3",
    hexf!"-0x1.26d19b9ff8d82p-57", hexf!"0x1.f6297cff75cbp-1", hexf!"0x1.562172a361fd3p-56",
    hexf!"0x1.c0b826a7e4f63p-3", hexf!"-0x1.af1439e521935p-62", hexf!"0x1.f38f3ac64e589p-1",
    hexf!"-0x1.d7bafb51f72e6p-56", hexf!"0x1.f19f97b215f1bp-3", hexf!"-0x1.42deef11da2c4p-57",
    hexf!"0x1.f0a7efb9230d7p-1", hexf!"0x1.52c7adc6b4989p-56", hexf!"0x1.111d262b1f677p-2",
    hexf!"0x1.824c20ab7aa9ap-56", hexf!"0x1.ed740e7684963p-1", hexf!"0x1.e82c791f59cc2p-56",
    hexf!"0x1.294062ed59f06p-2", hexf!"-0x1.5d28da2c4612dp-56", hexf!"0x1.e9f4156c62ddap-1",
    hexf!"0x1.760b1e2e3f81ep-55", hexf!"0x1.4135c94176601p-2", hexf!"0x1.0c97c4afa2518p-56",
    hexf!"0x1.e6288ec48e112p-1", hexf!"-0x1.16b56f2847754p-57", hexf!"0x1.58f9a75ab1fddp-2",
    hexf!"-0x1.efdc0d58cf62p-62", hexf!"0x1.e212104f686e5p-1", hexf!"-0x1.014c76c126527p-55",
    hexf!"0x1.7088530fa459fp-2", hexf!"-0x1.44b19e0864c5dp-56", hexf!"0x1.ddb13b6ccc23cp-1",
    hexf!"0x1.83c37c6107db3p-55", hexf!"0x1.87de2a6aea963p-2", hexf!"-0x1.72cedd3d5a61p-57",
    hexf!"0x1.d906bcf328d46p-1", hexf!"0x1.457e610231ac2p-56", hexf!"0x1.9ef7943a8ed8ap-2",
    hexf!"0x1.6da81290bdbabp-57", hexf!"0x1.d4134d14dc93ap-1", hexf!"-0x1.4ef5295d25af2p-55",
    hexf!"0x1.b5d1009e15ccp-2", hexf!"0x1.5b362cb974183p-57", hexf!"0x1.ced7af43cc773p-1",
    hexf!"-0x1.e7b6bb5ab58aep-58", hexf!"0x1.cc66e9931c45ep-2", hexf!"0x1.6850e59c37f8fp-58",
    hexf!"0x1.c954b213411f5p-1", hexf!"-0x1.2fb761e946603p-58", hexf!"0x1.e2b5d3806f63bp-2",
    hexf!"0x1.e0d891d3c6841p-58", hexf!"0x1.c38b2f180bdb1p-1", hexf!"-0x1.6e0b1757c8d07p-56",
    hexf!"0x1.f8ba4dbf89abap-2", hexf!"-0x1.2ec1fc1b776b8p-60", hexf!"0x1.bd7c0ac6f952ap-1",
    hexf!"-0x1.825a732ac700ap-55", hexf!"0x1.073879922ffeep-1", hexf!"-0x1.a5a014347406cp-55",
    hexf!"0x1.b728345196e3ep-1", hexf!"-0x1.bc69f324e6d61p-55", hexf!"0x1.11eb3541b4b23p-1",
    hexf!"-0x1.ef23b69abe4f1p-55", hexf!"0x1.b090a581502p-1", hexf!"-0x1.926da300ffccep-55",
    hexf!"0x1.1c73b39ae68c8p-1", hexf!"0x1.b25dd267f66p-55", hexf!"0x1.a9b66290ea1a3p-1",
    hexf!"0x1.9f630e8b6dac8p-60", hexf!"0x1.26d054cdd12dfp-1", hexf!"-0x1.5da743ef3770cp-55",
    hexf!"0x1.a29a7a0462782p-1", hexf!"-0x1.128bb015df175p-56", hexf!"0x1.30ff7fce17035p-1",
    hexf!"-0x1.efcc626f74a6fp-57", hexf!"0x1.9b3e047f38741p-1", hexf!"-0x1.30ee286712474p-55",
    hexf!"0x1.3affa292050b9p-1", hexf!"0x1.e3e25e3954964p-56", hexf!"0x1.93a22499263fbp-1",
    hexf!"0x1.3d419a920df0bp-55", hexf!"0x1.44cf325091dd6p-1", hexf!"0x1.8076a2cfdc6b3p-57",
    hexf!"0x1.8bc806b151741p-1", hexf!"-0x1.2c5e12ed1336dp-55", hexf!"0x1.4e6cabbe3e5e9p-1",
    hexf!"0x1.3c293edceb327p-57", hexf!"0x1.83b0e0bff976ep-1", hexf!"-0x1.6f420f8ea3475p-56",
    hexf!"0x1.57d69348cecap-1", hexf!"-0x1.75720992bfbb2p-55", hexf!"0x1.7b5df226aafafp-1",
    hexf!"-0x1.0f537acdf0ad7p-56", hexf!"0x1.610b7551d2cdfp-1", hexf!"-0x1.251b352ff2a37p-56",
    hexf!"0x1.72d0837efff96p-1", hexf!"0x1.0d4ef0f1d915cp-55", hexf!"0x1.6a09e667f3bcdp-1",
    hexf!"-0x1.bdd3413b26456p-55", hexf!"0x1.6a09e667f3bcdp-1", hexf!"-0x1.bdd3413b26456p-55",
    hexf!"0x1.72d0837efff96p-1", hexf!"0x1.0d4ef0f1d915cp-55", hexf!"0x1.610b7551d2cdfp-1",
    hexf!"-0x1.251b352ff2a37p-56", hexf!"0x1.7b5df226aafafp-1", hexf!"-0x1.0f537acdf0ad7p-56",
    hexf!"0x1.57d69348cecap-1", hexf!"-0x1.75720992bfbb2p-55", hexf!"0x1.83b0e0bff976ep-1",
    hexf!"-0x1.6f420f8ea3475p-56", hexf!"0x1.4e6cabbe3e5e9p-1", hexf!"0x1.3c293edceb327p-57",
    hexf!"0x1.8bc806b151741p-1", hexf!"-0x1.2c5e12ed1336dp-55", hexf!"0x1.44cf325091dd6p-1",
    hexf!"0x1.8076a2cfdc6b3p-57", hexf!"0x1.93a22499263fbp-1", hexf!"0x1.3d419a920df0bp-55",
    hexf!"0x1.3affa292050b9p-1", hexf!"0x1.e3e25e3954964p-56", hexf!"0x1.9b3e047f38741p-1",
    hexf!"-0x1.30ee286712474p-55", hexf!"0x1.30ff7fce17035p-1", hexf!"-0x1.efcc626f74a6fp-57",
    hexf!"0x1.a29a7a0462782p-1", hexf!"-0x1.128bb015df175p-56", hexf!"0x1.26d054cdd12dfp-1",
    hexf!"-0x1.5da743ef3770cp-55", hexf!"0x1.a9b66290ea1a3p-1", hexf!"0x1.9f630e8b6dac8p-60",
    hexf!"0x1.1c73b39ae68c8p-1", hexf!"0x1.b25dd267f66p-55", hexf!"0x1.b090a581502p-1",
    hexf!"-0x1.926da300ffccep-55", hexf!"0x1.11eb3541b4b23p-1", hexf!"-0x1.ef23b69abe4f1p-55",
    hexf!"0x1.b728345196e3ep-1", hexf!"-0x1.bc69f324e6d61p-55", hexf!"0x1.073879922ffeep-1",
    hexf!"-0x1.a5a014347406cp-55", hexf!"0x1.bd7c0ac6f952ap-1", hexf!"-0x1.825a732ac700ap-55",
    hexf!"0x1.f8ba4dbf89abap-2", hexf!"-0x1.2ec1fc1b776b8p-60", hexf!"0x1.c38b2f180bdb1p-1",
    hexf!"-0x1.6e0b1757c8d07p-56", hexf!"0x1.e2b5d3806f63bp-2", hexf!"0x1.e0d891d3c6841p-58",
    hexf!"0x1.c954b213411f5p-1", hexf!"-0x1.2fb761e946603p-58", hexf!"0x1.cc66e9931c45ep-2",
    hexf!"0x1.6850e59c37f8fp-58", hexf!"0x1.ced7af43cc773p-1", hexf!"-0x1.e7b6bb5ab58aep-58",
    hexf!"0x1.b5d1009e15ccp-2", hexf!"0x1.5b362cb974183p-57", hexf!"0x1.d4134d14dc93ap-1",
    hexf!"-0x1.4ef5295d25af2p-55", hexf!"0x1.9ef7943a8ed8ap-2", hexf!"0x1.6da81290bdbabp-57",
    hexf!"0x1.d906bcf328d46p-1", hexf!"0x1.457e610231ac2p-56", hexf!"0x1.87de2a6aea963p-2",
    hexf!"-0x1.72cedd3d5a61p-57", hexf!"0x1.ddb13b6ccc23cp-1", hexf!"0x1.83c37c6107db3p-55",
    hexf!"0x1.7088530fa459fp-2", hexf!"-0x1.44b19e0864c5dp-56", hexf!"0x1.e212104f686e5p-1",
    hexf!"-0x1.014c76c126527p-55", hexf!"0x1.58f9a75ab1fddp-2", hexf!"-0x1.efdc0d58cf62p-62",
    hexf!"0x1.e6288ec48e112p-1", hexf!"-0x1.16b56f2847754p-57", hexf!"0x1.4135c94176601p-2",
    hexf!"0x1.0c97c4afa2518p-56", hexf!"0x1.e9f4156c62ddap-1", hexf!"0x1.760b1e2e3f81ep-55",
    hexf!"0x1.294062ed59f06p-2", hexf!"-0x1.5d28da2c4612dp-56", hexf!"0x1.ed740e7684963p-1",
    hexf!"0x1.e82c791f59cc2p-56", hexf!"0x1.111d262b1f677p-2", hexf!"0x1.824c20ab7aa9ap-56",
    hexf!"0x1.f0a7efb9230d7p-1", hexf!"0x1.52c7adc6b4989p-56", hexf!"0x1.f19f97b215f1bp-3",
    hexf!"-0x1.42deef11da2c4p-57", hexf!"0x1.f38f3ac64e589p-1", hexf!"-0x1.d7bafb51f72e6p-56",
    hexf!"0x1.c0b826a7e4f63p-3", hexf!"-0x1.af1439e521935p-62", hexf!"0x1.f6297cff75cbp-1",
    hexf!"0x1.562172a361fd3p-56", hexf!"0x1.8f8b83c69a60bp-3", hexf!"-0x1.26d19b9ff8d82p-57",
    hexf!"0x1.f8764fa714ba9p-1", hexf!"0x1.ab256778ffcb6p-56", hexf!"0x1.5e214448b3fc6p-3",
    hexf!"0x1.531ff779ddac6p-57", hexf!"0x1.fa7557f08a517p-1", hexf!"-0x1.7a0a8ca13571fp-55",
    hexf!"0x1.2c8106e8e613ap-3", hexf!"0x1.13000a89a11ep-58", hexf!"0x1.fc26470e19fd3p-1",
    hexf!"0x1.1ec8668ecaceep-55", hexf!"0x1.f564e56a9730ep-4", hexf!"0x1.a2704729ae56dp-59",
    hexf!"0x1.fd88da3d12526p-1", hexf!"-0x1.87df6378811c7p-55", hexf!"0x1.917a6bc29b42cp-4",
    hexf!"-0x1.e2718d26ed688p-60", hexf!"0x1.fe9cdad01883ap-1", hexf!"0x1.521ecd0c67e35p-57",
    hexf!"0x1.2d52092ce19f6p-4", hexf!"-0x1.9a088a8bf6b2cp-59", hexf!"0x1.ff621e3796d7ep-1",
    hexf!"-0x1.c57bc2e24aa15p-57", hexf!"0x1.91f65f10dd814p-5", hexf!"-0x1.912bd0d569a9p-61",
    hexf!"0x1.ffd886084cd0dp-1", hexf!"-0x1.1354d4556e4cbp-55", hexf!"0x1.92155f7a3667ep-6",
    hexf!"-0x1.b1d63091a013p-64", hexf!"0x1p+0", hexf!"0x0p+0",
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"0x1.ffd886084cd0dp-1",
    hexf!"-0x1.1354d4556e4cbp-55", hexf!"-0x1.92155f7a3667ep-6", hexf!"0x1.b1d63091a013p-64",
    hexf!"0x1.ff621e3796d7ep-1", hexf!"-0x1.c57bc2e24aa15p-57", hexf!"-0x1.91f65f10dd814p-5",
    hexf!"0x1.912bd0d569a9p-61", hexf!"0x1.fe9cdad01883ap-1", hexf!"0x1.521ecd0c67e35p-57",
    hexf!"-0x1.2d52092ce19f6p-4", hexf!"0x1.9a088a8bf6b2cp-59", hexf!"0x1.fd88da3d12526p-1",
    hexf!"-0x1.87df6378811c7p-55", hexf!"-0x1.917a6bc29b42cp-4", hexf!"0x1.e2718d26ed688p-60",
    hexf!"0x1.fc26470e19fd3p-1", hexf!"0x1.1ec8668ecaceep-55", hexf!"-0x1.f564e56a9730ep-4",
    hexf!"-0x1.a2704729ae56dp-59", hexf!"0x1.fa7557f08a517p-1", hexf!"-0x1.7a0a8ca13571fp-55",
    hexf!"-0x1.2c8106e8e613ap-3", hexf!"-0x1.13000a89a11ep-58", hexf!"0x1.f8764fa714ba9p-1",
    hexf!"0x1.ab256778ffcb6p-56", hexf!"-0x1.5e214448b3fc6p-3", hexf!"-0x1.531ff779ddac6p-57",
    hexf!"0x1.f6297cff75cbp-1", hexf!"0x1.562172a361fd3p-56", hexf!"-0x1.8f8b83c69a60bp-3",
    hexf!"0x1.26d19b9ff8d82p-57", hexf!"0x1.f38f3ac64e589p-1", hexf!"-0x1.d7bafb51f72e6p-56",
    hexf!"-0x1.c0b826a7e4f63p-3", hexf!"0x1.af1439e521935p-62", hexf!"0x1.f0a7efb9230d7p-1",
    hexf!"0x1.52c7adc6b4989p-56", hexf!"-0x1.f19f97b215f1bp-3", hexf!"0x1.42deef11da2c4p-57",
    hexf!"0x1.ed740e7684963p-1", hexf!"0x1.e82c791f59cc2p-56", hexf!"-0x1.111d262b1f677p-2",
    hexf!"-0x1.824c20ab7aa9ap-56", hexf!"0x1.e9f4156c62ddap-1", hexf!"0x1.760b1e2e3f81ep-55",
    hexf!"-0x1.294062ed59f06p-2", hexf!"0x1.5d28da2c4612dp-56", hexf!"0x1.e6288ec48e112p-1",
    hexf!"-0x1.16b56f2847754p-57", hexf!"-0x1.4135c94176601p-2", hexf!"-0x1.0c97c4afa2518p-56",
    hexf!"0x1.e212104f686e5p-1", hexf!"-0x1.014c76c126527p-55", hexf!"-0x1.58f9a75ab1fddp-2",
    hexf!"0x1.efdc0d58cf62p-62", hexf!"0x1.ddb13b6ccc23cp-1", hexf!"0x1.83c37c6107db3p-55",
    hexf!"-0x1.7088530fa459fp-2", hexf!"0x1.44b19e0864c5dp-56", hexf!"0x1.d906bcf328d46p-1",
    hexf!"0x1.457e610231ac2p-56", hexf!"-0x1.87de2a6aea963p-2", hexf!"0x1.72cedd3d5a61p-57",
    hexf!"0x1.d4134d14dc93ap-1", hexf!"-0x1.4ef5295d25af2p-55", hexf!"-0x1.9ef7943a8ed8ap-2",
    hexf!"-0x1.6da81290bdbabp-57", hexf!"0x1.ced7af43cc773p-1", hexf!"-0x1.e7b6bb5ab58aep-58",
    hexf!"-0x1.b5d1009e15ccp-2", hexf!"-0x1.5b362cb974183p-57", hexf!"0x1.c954b213411f5p-1",
    hexf!"-0x1.2fb761e946603p-58", hexf!"-0x1.cc66e9931c45ep-2", hexf!"-0x1.6850e59c37f8fp-58",
    hexf!"0x1.c38b2f180bdb1p-1", hexf!"-0x1.6e0b1757c8d07p-56", hexf!"-0x1.e2b5d3806f63bp-2",
    hexf!"-0x1.e0d891d3c6841p-58", hexf!"0x1.bd7c0ac6f952ap-1", hexf!"-0x1.825a732ac700ap-55",
    hexf!"-0x1.f8ba4dbf89abap-2", hexf!"0x1.2ec1fc1b776b8p-60", hexf!"0x1.b728345196e3ep-1",
    hexf!"-0x1.bc69f324e6d61p-55", hexf!"-0x1.073879922ffeep-1", hexf!"0x1.a5a014347406cp-55",
    hexf!"0x1.b090a581502p-1", hexf!"-0x1.926da300ffccep-55", hexf!"-0x1.11eb3541b4b23p-1",
    hexf!"0x1.ef23b69abe4f1p-55", hexf!"0x1.a9b66290ea1a3p-1", hexf!"0x1.9f630e8b6dac8p-60",
    hexf!"-0x1.1c73b39ae68c8p-1", hexf!"-0x1.b25dd267f66p-55", hexf!"0x1.a29a7a0462782p-1",
    hexf!"-0x1.128bb015df175p-56", hexf!"-0x1.26d054cdd12dfp-1", hexf!"0x1.5da743ef3770cp-55",
    hexf!"0x1.9b3e047f38741p-1", hexf!"-0x1.30ee286712474p-55", hexf!"-0x1.30ff7fce17035p-1",
    hexf!"0x1.efcc626f74a6fp-57", hexf!"0x1.93a22499263fbp-1", hexf!"0x1.3d419a920df0bp-55",
    hexf!"-0x1.3affa292050b9p-1", hexf!"-0x1.e3e25e3954964p-56", hexf!"0x1.8bc806b151741p-1",
    hexf!"-0x1.2c5e12ed1336dp-55", hexf!"-0x1.44cf325091dd6p-1", hexf!"-0x1.8076a2cfdc6b3p-57",
    hexf!"0x1.83b0e0bff976ep-1", hexf!"-0x1.6f420f8ea3475p-56", hexf!"-0x1.4e6cabbe3e5e9p-1",
    hexf!"-0x1.3c293edceb327p-57", hexf!"0x1.7b5df226aafafp-1", hexf!"-0x1.0f537acdf0ad7p-56",
    hexf!"-0x1.57d69348cecap-1", hexf!"0x1.75720992bfbb2p-55", hexf!"0x1.72d0837efff96p-1",
    hexf!"0x1.0d4ef0f1d915cp-55", hexf!"-0x1.610b7551d2cdfp-1", hexf!"0x1.251b352ff2a37p-56",
    hexf!"0x1.6a09e667f3bcdp-1", hexf!"-0x1.bdd3413b26456p-55", hexf!"-0x1.6a09e667f3bcdp-1",
    hexf!"0x1.bdd3413b26456p-55", hexf!"0x1.610b7551d2cdfp-1", hexf!"-0x1.251b352ff2a37p-56",
    hexf!"-0x1.72d0837efff96p-1", hexf!"-0x1.0d4ef0f1d915cp-55", hexf!"0x1.57d69348cecap-1",
    hexf!"-0x1.75720992bfbb2p-55", hexf!"-0x1.7b5df226aafafp-1", hexf!"0x1.0f537acdf0ad7p-56",
    hexf!"0x1.4e6cabbe3e5e9p-1", hexf!"0x1.3c293edceb327p-57", hexf!"-0x1.83b0e0bff976ep-1",
    hexf!"0x1.6f420f8ea3475p-56", hexf!"0x1.44cf325091dd6p-1", hexf!"0x1.8076a2cfdc6b3p-57",
    hexf!"-0x1.8bc806b151741p-1", hexf!"0x1.2c5e12ed1336dp-55", hexf!"0x1.3affa292050b9p-1",
    hexf!"0x1.e3e25e3954964p-56", hexf!"-0x1.93a22499263fbp-1", hexf!"-0x1.3d419a920df0bp-55",
    hexf!"0x1.30ff7fce17035p-1", hexf!"-0x1.efcc626f74a6fp-57", hexf!"-0x1.9b3e047f38741p-1",
    hexf!"0x1.30ee286712474p-55", hexf!"0x1.26d054cdd12dfp-1", hexf!"-0x1.5da743ef3770cp-55",
    hexf!"-0x1.a29a7a0462782p-1", hexf!"0x1.128bb015df175p-56", hexf!"0x1.1c73b39ae68c8p-1",
    hexf!"0x1.b25dd267f66p-55", hexf!"-0x1.a9b66290ea1a3p-1", hexf!"-0x1.9f630e8b6dac8p-60",
    hexf!"0x1.11eb3541b4b23p-1", hexf!"-0x1.ef23b69abe4f1p-55", hexf!"-0x1.b090a581502p-1",
    hexf!"0x1.926da300ffccep-55", hexf!"0x1.073879922ffeep-1", hexf!"-0x1.a5a014347406cp-55",
    hexf!"-0x1.b728345196e3ep-1", hexf!"0x1.bc69f324e6d61p-55", hexf!"0x1.f8ba4dbf89abap-2",
    hexf!"-0x1.2ec1fc1b776b8p-60", hexf!"-0x1.bd7c0ac6f952ap-1", hexf!"0x1.825a732ac700ap-55",
    hexf!"0x1.e2b5d3806f63bp-2", hexf!"0x1.e0d891d3c6841p-58", hexf!"-0x1.c38b2f180bdb1p-1",
    hexf!"0x1.6e0b1757c8d07p-56", hexf!"0x1.cc66e9931c45ep-2", hexf!"0x1.6850e59c37f8fp-58",
    hexf!"-0x1.c954b213411f5p-1", hexf!"0x1.2fb761e946603p-58", hexf!"0x1.b5d1009e15ccp-2",
    hexf!"0x1.5b362cb974183p-57", hexf!"-0x1.ced7af43cc773p-1", hexf!"0x1.e7b6bb5ab58aep-58",
    hexf!"0x1.9ef7943a8ed8ap-2", hexf!"0x1.6da81290bdbabp-57", hexf!"-0x1.d4134d14dc93ap-1",
    hexf!"0x1.4ef5295d25af2p-55", hexf!"0x1.87de2a6aea963p-2", hexf!"-0x1.72cedd3d5a61p-57",
    hexf!"-0x1.d906bcf328d46p-1", hexf!"-0x1.457e610231ac2p-56", hexf!"0x1.7088530fa459fp-2",
    hexf!"-0x1.44b19e0864c5dp-56", hexf!"-0x1.ddb13b6ccc23cp-1", hexf!"-0x1.83c37c6107db3p-55",
    hexf!"0x1.58f9a75ab1fddp-2", hexf!"-0x1.efdc0d58cf62p-62", hexf!"-0x1.e212104f686e5p-1",
    hexf!"0x1.014c76c126527p-55", hexf!"0x1.4135c94176601p-2", hexf!"0x1.0c97c4afa2518p-56",
    hexf!"-0x1.e6288ec48e112p-1", hexf!"0x1.16b56f2847754p-57", hexf!"0x1.294062ed59f06p-2",
    hexf!"-0x1.5d28da2c4612dp-56", hexf!"-0x1.e9f4156c62ddap-1", hexf!"-0x1.760b1e2e3f81ep-55",
    hexf!"0x1.111d262b1f677p-2", hexf!"0x1.824c20ab7aa9ap-56", hexf!"-0x1.ed740e7684963p-1",
    hexf!"-0x1.e82c791f59cc2p-56", hexf!"0x1.f19f97b215f1bp-3", hexf!"-0x1.42deef11da2c4p-57",
    hexf!"-0x1.f0a7efb9230d7p-1", hexf!"-0x1.52c7adc6b4989p-56", hexf!"0x1.c0b826a7e4f63p-3",
    hexf!"-0x1.af1439e521935p-62", hexf!"-0x1.f38f3ac64e589p-1", hexf!"0x1.d7bafb51f72e6p-56",
    hexf!"0x1.8f8b83c69a60bp-3", hexf!"-0x1.26d19b9ff8d82p-57", hexf!"-0x1.f6297cff75cbp-1",
    hexf!"-0x1.562172a361fd3p-56", hexf!"0x1.5e214448b3fc6p-3", hexf!"0x1.531ff779ddac6p-57",
    hexf!"-0x1.f8764fa714ba9p-1", hexf!"-0x1.ab256778ffcb6p-56", hexf!"0x1.2c8106e8e613ap-3",
    hexf!"0x1.13000a89a11ep-58", hexf!"-0x1.fa7557f08a517p-1", hexf!"0x1.7a0a8ca13571fp-55",
    hexf!"0x1.f564e56a9730ep-4", hexf!"0x1.a2704729ae56dp-59", hexf!"-0x1.fc26470e19fd3p-1",
    hexf!"-0x1.1ec8668ecaceep-55", hexf!"0x1.917a6bc29b42cp-4", hexf!"-0x1.e2718d26ed688p-60",
    hexf!"-0x1.fd88da3d12526p-1", hexf!"0x1.87df6378811c7p-55", hexf!"0x1.2d52092ce19f6p-4",
    hexf!"-0x1.9a088a8bf6b2cp-59", hexf!"-0x1.fe9cdad01883ap-1", hexf!"-0x1.521ecd0c67e35p-57",
    hexf!"0x1.91f65f10dd814p-5", hexf!"-0x1.912bd0d569a9p-61", hexf!"-0x1.ff621e3796d7ep-1",
    hexf!"0x1.c57bc2e24aa15p-57", hexf!"0x1.92155f7a3667ep-6", hexf!"-0x1.b1d63091a013p-64",
    hexf!"-0x1.ffd886084cd0dp-1", hexf!"0x1.1354d4556e4cbp-55"]⟩

/-- `U2[j] = {sh, sl, ch, cl}`: `sin` and `cos` of `j π / 2 ^ 14` as double-doubles (`U2`). -/
@[expose] public def U2 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"0x1p+0",
    hexf!"0x0p+0", hexf!"0x1.921fb51aeb57cp-13", hexf!"-0x1.a6e1d4916c435p-67",
    hexf!"0x1.ffffff621619cp-1", hexf!"-0x1.7507dbbbd8fe6p-55", hexf!"0x1.921fb49ee4ea6p-12",
    hexf!"0x1.e894d744a453ep-66", hexf!"0x1.fffffd8858675p-1", hexf!"-0x1.79f0e54748eabp-55",
    hexf!"0x1.2d97c6dc23a75p-11", hexf!"-0x1.1c27727253849p-66", hexf!"0x1.fffffa72c6e9dp-1",
    hexf!"0x1.ffa0e2a0e5c29p-56", hexf!"0x1.921fb2aecb36p-11", hexf!"0x1.876157e566b4cp-65",
    hexf!"0x1.fffff62161a34p-1", hexf!"-0x1.136dcb1f9b9c4p-57", hexf!"0x1.f6a79d8965ebap-11",
    hexf!"-0x1.a2a951670a396p-65", hexf!"0x1.fffff09428963p-1", hexf!"0x1.2f505fba9c0bp-55",
    hexf!"0x1.2d97c396f8497p-10", hexf!"-0x1.45cb4cc3d0fb1p-66", hexf!"0x1.ffffe9cb1bc62p-1",
    hexf!"0x1.0fe9fa3478ec9p-56", hexf!"0x1.5fdbb7af33fbbp-10", hexf!"0x1.c0c37a5d5101dp-65",
    hexf!"0x1.ffffe1c63b373p-1", hexf!"0x1.a50f155e87e56p-55", hexf!"0x1.921faaee6472ep-10",
    hexf!"-0x1.ee52e284a9df8p-64", hexf!"0x1.ffffd88586ee6p-1", hexf!"0x1.1af64f173ae5bp-55",
    hexf!"0x1.c4639d358815ap-10", hexf!"0x1.0ffa0e86b4dccp-69", hexf!"0x1.ffffce08fef16p-1",
    hexf!"0x1.92e420a03bf59p-58", hexf!"0x1.f6a78e659d4b6p-10", hexf!"0x1.cb8a9b355ac8p-64",
    hexf!"0x1.ffffc250a346ap-1", hexf!"0x1.d099c02280c58p-56", hexf!"0x1.1475bf2fd13e2p-9",
    hexf!"-0x1.4ae6ded9797ccp-63", hexf!"0x1.ffffb55c73f56p-1", hexf!"0x1.ee2ae1596963ap-55",
    hexf!"0x1.2d97b6824b087p-9", hexf!"-0x1.9dae69dd4f97fp-63", hexf!"0x1.ffffa72c7105bp-1",
    hexf!"-0x1.564ec4a452371p-55", hexf!"0x1.46b9ad1abb397p-9", hexf!"-0x1.ac1b1950e9dc6p-64",
    hexf!"0x1.ffff97c09a803p-1", hexf!"-0x1.961ec991858f1p-56", hexf!"0x1.5fdba2e9a1066p-9",
    hexf!"0x1.f1ed8abaaa608p-64", hexf!"0x1.ffff8718f06e7p-1", hexf!"0x1.793938ee3fc9ap-57",
    hexf!"0x1.78fd97df7ba51p-9", hexf!"-0x1.2f2580c9ba856p-63", hexf!"0x1.ffff753572dacp-1",
    hexf!"-0x1.5df4d689b3227p-57", hexf!"0x1.921f8becca4bap-9", hexf!"0x1.2ba407bcab5b2p-63",
    hexf!"0x1.ffff621621d02p-1", hexf!"-0x1.6acfcebc82813p-56", hexf!"0x1.ab417f020c31p-9",
    hexf!"0x1.7fb6c9ae3781ap-65", hexf!"0x1.ffff4dbafd5a6p-1", hexf!"-0x1.d017de84ebc3fp-55",
    hexf!"0x1.c463710fc08c9p-9", hexf!"-0x1.f621bbef801cfp-64", hexf!"0x1.ffff38240586p-1",
    hexf!"-0x1.f949383d834ep-61", hexf!"0x1.dd85620666965p-9", hexf!"0x1.5a1a4ecd8345ap-65",
    hexf!"0x1.ffff21513a606p-1", hexf!"0x1.ee48b39cc31cfp-56", hexf!"0x1.f6a751d67d871p-9",
    hexf!"-0x1.66bdef183ff59p-63", hexf!"0x1.ffff09429bf7ap-1", hexf!"-0x1.cabd3ded13a63p-55",
    hexf!"0x1.07e4a038424c1p-8", hexf!"0x1.7e6886ed9bec7p-63", hexf!"0x1.fffeeff82a5a7p-1",
    hexf!"0x1.6efc1cf23e273p-55", hexf!"0x1.147596e27d81fp-8", hexf!"-0x1.bbfe9edba714ap-62",
    hexf!"0x1.fffed571e5989p-1", hexf!"0x1.151c0e15503cfp-55", hexf!"0x1.21068ce230028p-8",
    hexf!"0x1.6ce44ca79798dp-63", hexf!"0x1.fffeb9afcdc25p-1", hexf!"0x1.32c5af9456b9fp-57",
    hexf!"0x1.2d97822f996bcp-8", hexf!"0x1.3e5a15ed6aa3ep-62", hexf!"0x1.fffe9cb1e2e8dp-1",
    hexf!"-0x1.10f44663fd601p-55", hexf!"0x1.3a2876c2f95cp-8", hexf!"0x1.03f5805a36f7ep-63",
    hexf!"0x1.fffe7e78251dep-1", hexf!"0x1.89b8834c8800cp-55", hexf!"0x1.46b96a948f72p-8",
    hexf!"-0x1.3fbff884c87dap-65", hexf!"0x1.fffe5f0294744p-1", hexf!"0x1.5e809bdc855fcp-55",
    hexf!"0x1.534a5d9c9b4dp-8", hexf!"-0x1.8653d3b3f3bf5p-62", hexf!"0x1.fffe3e5130ff5p-1",
    hexf!"0x1.8d94f3d6ca2d6p-57", hexf!"0x1.5fdb4fd35c8cbp-8", hexf!"-0x1.4b73d73e9b437p-62",
    hexf!"0x1.fffe1c63fad33p-1", hexf!"0x1.429d08eb02c47p-55", hexf!"0x1.6c6c413112d15p-8",
    hexf!"-0x1.c66913985b2a8p-63", hexf!"0x1.fffdf93af204ep-1", hexf!"-0x1.4ade22d9f9483p-56",
    hexf!"0x1.78fd31adfdbbap-8", hexf!"-0x1.03bf7bee2893dp-64", hexf!"0x1.fffdd4d616aap-1",
    hexf!"-0x1.422710e8c8595p-55", hexf!"0x1.858e21425cecfp-8", hexf!"-0x1.5af2befb31c3cp-63",
    hexf!"0x1.fffdaf3568d9p-1", hexf!"0x1.99c62dc3a22acp-58", hexf!"0x1.921f0fe670071p-8",
    hexf!"0x1.ab967fe6b7a9bp-64", hexf!"0x1.fffd8858e8a92p-1", hexf!"0x1.359c71883bcf7p-55",
    hexf!"0x1.9eaffd9276ac8p-8", hexf!"-0x1.558e4e5ccafc7p-62", hexf!"0x1.fffd604096326p-1",
    hexf!"-0x1.7d6bdd1c1f436p-60", hexf!"0x1.ab40ea3eb0803p-8", hexf!"-0x1.7fe2a8e15f257p-67",
    hexf!"0x1.fffd36ec718d7p-1", hexf!"-0x1.5c59ffcfba7e4p-56", hexf!"0x1.b7d1d5e35d25dp-8",
    hexf!"0x1.9cfe67f192cd7p-62", hexf!"0x1.fffd0c5c7ad3dp-1", hexf!"-0x1.19d99906d21e9p-55",
    hexf!"0x1.c462c078bc41bp-8", hexf!"0x1.9f6db9a6ada3cp-62", hexf!"0x1.fffce090b21fcp-1",
    hexf!"-0x1.0389138f7e5efp-55", hexf!"0x1.d0f3a9f70d78cp-8", hexf!"-0x1.a08e48b732df4p-65",
    hexf!"0x1.fffcb389178c4p-1", hexf!"0x1.2883b1fe7d578p-56", hexf!"0x1.dd84925690709p-8",
    hexf!"-0x1.0441c939bd6dap-62", hexf!"0x1.fffc8545ab352p-1", hexf!"0x1.61157c68f984bp-55",
    hexf!"0x1.ea15798f84cf7p-8", hexf!"-0x1.bd41d0fe0c595p-62", hexf!"0x1.fffc55c66d36fp-1",
    hexf!"-0x1.ab98d6fcf9cd6p-58", hexf!"0x1.f6a65f9a2a3c6p-8", hexf!"-0x1.de8c48783f3aep-62",
    hexf!"0x1.fffc250b5daefp-1", hexf!"-0x1.13b48657081cdp-55", hexf!"0x1.019ba237602f9p-7",
    hexf!"-0x1.2479c7145927dp-61", hexf!"0x1.fffbf3147cbb3p-1", hexf!"-0x1.6a078c1216e21p-55",
    hexf!"0x1.07e41402c3701p-7", hexf!"-0x1.93e58a2a04d27p-67", hexf!"0x1.fffbbfe1ca7a8p-1",
    hexf!"-0x1.698b82e41cfaep-56", hexf!"0x1.0e2c852b5eb46p-7", hexf!"-0x1.9b8495e4ec41dp-61",
    hexf!"0x1.fffb8b73470c8p-1", hexf!"-0x1.bc4e4be396442p-55", hexf!"0x1.1474f5ad51d17p-7",
    hexf!"-0x1.a0fb850f9330dp-62", hexf!"0x1.fffb55c8f2917p-1", hexf!"0x1.6af540576eb51p-55",
    hexf!"0x1.1abd6584bc9cbp-7", hexf!"0x1.21b927d9670ccp-61", hexf!"0x1.fffb1ee2cd2a9p-1",
    hexf!"-0x1.3ee83959a5f1dp-56", hexf!"0x1.2105d4adbeecp-7", hexf!"0x1.4e6ed5742dcf7p-61",
    hexf!"0x1.fffae6c0d6f9ap-1", hexf!"-0x1.102fd2cb5b72p-56", hexf!"0x1.274e43247895ap-7",
    hexf!"-0x1.46ca3539434eap-63", hexf!"0x1.fffaad6310214p-1", hexf!"0x1.b8629443a759ap-55",
    hexf!"0x1.2d96b0e509703p-7", hexf!"-0x1.1e9131ff52dc9p-63", hexf!"0x1.fffa72c978c4fp-1",
    hexf!"-0x1.22cb000328f91p-55", hexf!"0x1.33df1deb9152dp-7", hexf!"0x1.f5fb935dbf892p-62",
    hexf!"0x1.fffa36f41108bp-1", hexf!"0x1.55d1c829905c6p-57", hexf!"0x1.3a278a3430152p-7",
    hexf!"-0x1.2c26d82855518p-63", hexf!"0x1.fff9f9e2d9118p-1", hexf!"0x1.102f90f3495ep-57",
    hexf!"0x1.406ff5bb058f1p-7", hexf!"0x1.6e66ff4bcd327p-61", hexf!"0x1.fff9bb95d105p-1",
    hexf!"0x1.7fb680db05f83p-55", hexf!"0x1.46b8607c31993p-7", hexf!"0x1.91d1ac2a2ced6p-61",
    hexf!"0x1.fff97c0cf909bp-1", hexf!"-0x1.b418b1f88cf02p-57", hexf!"0x1.4d00ca73d40c8p-7",
    hexf!"-0x1.fae7469c8dbd1p-61", hexf!"0x1.fff93b485146bp-1", hexf!"-0x1.43e02406fb373p-55",
    hexf!"0x1.5349339e0cc25p-7", hexf!"-0x1.ec016ea8e8f27p-64", hexf!"0x1.fff8f947d9e3fp-1",
    hexf!"-0x1.2cefd02ebe75cp-59", hexf!"0x1.59919bf6fb94bp-7", hexf!"-0x1.1ca7261e51e18p-62",
    hexf!"0x1.fff8b60b930a3p-1", hexf!"0x1.97dbe1fdcab9p-56", hexf!"0x1.5fda037ac05e1p-7",
    hexf!"-0x1.ff59bf4b574eep-61", hexf!"0x1.fff871937ce2fp-1", hexf!"-0x1.38dae49f0be32p-57",
    hexf!"0x1.66226a257af95p-7", hexf!"0x1.3cd7a66dfafc8p-61", hexf!"0x1.fff82bdf97986p-1",
    hexf!"-0x1.507b1e2913e3bp-57", hexf!"0x1.6c6acff34b421p-7", hexf!"0x1.b03798bbe7197p-63",
    hexf!"0x1.fff7e4efe3558p-1", hexf!"0x1.ebe425d873a16p-57", hexf!"0x1.72b334e051144p-7",
    hexf!"0x1.caf2df425ef35p-62", hexf!"0x1.fff79cc460462p-1", hexf!"-0x1.6c8d94412b92ap-55",
    hexf!"0x1.78fb98e8ac4c8p-7", hexf!"-0x1.555202816f3a5p-61", hexf!"0x1.fff7535d0e96bp-1",
    hexf!"-0x1.c5727ff41299bp-56", hexf!"0x1.7f43fc087cc7dp-7", hexf!"0x1.00a2a3a85d253p-61",
    hexf!"0x1.fff708b9ee748p-1", hexf!"-0x1.7ff8f5cefe85ap-60", hexf!"0x1.858c5e3be264p-7",
    hexf!"-0x1.ee9c7105192d8p-62", hexf!"0x1.fff6bcdb000dap-1", hexf!"-0x1.65348e4f5cd16p-57",
    hexf!"0x1.8bd4bf7efcff3p-7", hexf!"0x1.66640846e6109p-63", hexf!"0x1.fff66fc04390dp-1",
    hexf!"0x1.77f5704f2756cp-55", hexf!"0x1.921d1fcdec784p-7", hexf!"0x1.9878ebe836d9dp-61",
    hexf!"0x1.fff62169b92dbp-1", hexf!"0x1.5dda3c81fbd0dp-55", hexf!"0x1.98657f24d0aeap-7",
    hexf!"0x1.11d4d1d1806d2p-61", hexf!"0x1.fff5d1d761149p-1", hexf!"0x1.e7b86f31e2875p-63",
    hexf!"0x1.9eaddd7fc9825p-7", hexf!"-0x1.5adb5adfd3669p-62", hexf!"0x1.fff581093b768p-1",
    hexf!"-0x1.3eeee9513ae4cp-55", hexf!"0x1.a4f63adaf6d3ep-7", hexf!"-0x1.f838d8dd726dcp-64",
    hexf!"0x1.fff52eff48855p-1", hexf!"-0x1.514532e82de3fp-57", hexf!"0x1.ab3e973278849p-7",
    hexf!"0x1.35b145a18353cp-61", hexf!"0x1.fff4dbb98873ap-1", hexf!"0x1.857663dc92252p-55",
    hexf!"0x1.b186f2826e765p-7", hexf!"-0x1.6b3b32921e88cp-61", hexf!"0x1.fff48737fb74ep-1",
    hexf!"-0x1.d462b0c1681e7p-58", hexf!"0x1.b7cf4cc6f88b8p-7", hexf!"-0x1.32c6a4623533p-62",
    hexf!"0x1.fff4317aa1bd2p-1", hexf!"-0x1.6a0039355b637p-55", hexf!"0x1.be17a5fc36a75p-7",
    hexf!"0x1.c404548edfc51p-63", hexf!"0x1.fff3da817b814p-1", hexf!"-0x1.2b464e14730cp-55",
    hexf!"0x1.c45ffe1e48ad9p-7", hexf!"0x1.4060e4bd32e79p-63", hexf!"0x1.fff3824c88f6fp-1",
    hexf!"-0x1.ed820f3fe698p-55", hexf!"0x1.caa855294e82bp-7", hexf!"0x1.eca8fa79834dep-66",
    hexf!"0x1.fff328dbca549p-1", hexf!"-0x1.6ca1af321dc1cp-55", hexf!"0x1.d0f0ab19680bdp-7",
    hexf!"-0x1.e9c612f8a4102p-64", hexf!"0x1.fff2ce2f3fd15p-1", hexf!"-0x1.62ccf8bdb122fp-56",
    hexf!"0x1.d738ffeab52ecp-7", hexf!"-0x1.c110bc5257c8cp-62", hexf!"0x1.fff27246e9a52p-1",
    hexf!"-0x1.16d6346f3f55fp-59", hexf!"0x1.dd81539955d2p-7", hexf!"-0x1.eaf6d880c7f01p-61",
    hexf!"0x1.fff21522c808bp-1", hexf!"0x1.a190e2d2eaf6ep-56", hexf!"0x1.e3c9a62169dcbp-7",
    hexf!"0x1.6666333e35e32p-61", hexf!"0x1.fff1b6c2db358p-1", hexf!"-0x1.f4664a9ad833cp-56",
    hexf!"0x1.ea11f77f1136ep-7", hexf!"-0x1.7a617506aacb8p-62", hexf!"0x1.fff157272365bp-1",
    hexf!"0x1.44ef64386476p-57", hexf!"0x1.f05a47ae6bc91p-7", hexf!"-0x1.0935bb936be66p-64",
    hexf!"0x1.fff0f64fa0d45p-1", hexf!"-0x1.ac9acb9bb8d2dp-56", hexf!"0x1.f6a296ab997cbp-7",
    hexf!"-0x1.f2943d8fe7033p-61", hexf!"0x1.fff0943c53bd1p-1", hexf!"-0x1.47399f361d158p-55",
    hexf!"0x1.fceae472ba3bcp-7", hexf!"-0x1.3a08b1804396p-64", hexf!"0x1.fff030ed3c5c7p-1",
    hexf!"-0x1.2504b1dc047e8p-55", hexf!"0x1.0199987ff6f89p-6", hexf!"0x1.8daccef2e2556p-60",
    hexf!"0x1.ffefcc625aefbp-1", hexf!"0x1.fbb0dd6af1603p-59", hexf!"0x1.04bdbe27aa444p-6",
    hexf!"0x1.0c87a06c6956dp-60", hexf!"0x1.ffef669bafb4ep-1", hexf!"-0x1.b5a4e5318177bp-58",
    hexf!"0x1.07e1e32e86f72p-6", hexf!"-0x1.f40145dde0463p-60", hexf!"0x1.ffeeff993aeacp-1",
    hexf!"-0x1.99db334be163bp-58", hexf!"0x1.0b0607929d07ap-6", hexf!"0x1.f989b780d54e7p-61",
    hexf!"0x1.ffee975afcd0ep-1", hexf!"-0x1.2df82b9320ecdp-55", hexf!"0x1.0e2a2b51fc6cep-6",
    hexf!"-0x1.2ca118aaa212fp-61", hexf!"0x1.ffee2de0f5a78p-1", hexf!"0x1.9daa217acc1bp-58",
    hexf!"0x1.114e4e6ab51e2p-6", hexf!"0x1.10d53d5e0ffc5p-62", hexf!"0x1.ffedc32b25afcp-1",
    hexf!"-0x1.bb89d7b0d4487p-64", hexf!"0x1.147270dad7133p-6", hexf!"0x1.8769e00e018p-63",
    hexf!"0x1.ffed57398d2b7p-1", hexf!"-0x1.0bb0db6384cf3p-55", hexf!"0x1.179692a072443p-6",
    hexf!"0x1.d40c977f2fe27p-60", hexf!"0x1.ffecea0c2c5d2p-1", hexf!"-0x1.7a22a10e4cb4fp-55",
    hexf!"0x1.1abab3b996a9dp-6", hexf!"-0x1.e21a2ef2391d3p-60", hexf!"0x1.ffec7ba303882p-1",
    hexf!"0x1.b209ec7100e1ap-56", hexf!"0x1.1dded424543cep-6", hexf!"0x1.2ecdb3d03a70bp-61",
    hexf!"0x1.ffec0bfe12f0ap-1", hexf!"0x1.8b1483b4090edp-56", hexf!"0x1.2102f3debaf6fp-6",
    hexf!"-0x1.45a1ea37e10eap-62", hexf!"0x1.ffeb9b1d5adb7p-1", hexf!"0x1.d5b363c2f437p-55",
    hexf!"0x1.242712e6dad1cp-6", hexf!"0x1.0317d8ce1d1b9p-60", hexf!"0x1.ffeb2900db8e4p-1",
    hexf!"0x1.18f6a66301d6p-57", hexf!"0x1.274b313ac3c7ap-6", hexf!"0x1.b29e49acf7e7ep-60",
    hexf!"0x1.ffeab5a8954f6p-1", hexf!"0x1.0652cfe4cebfap-55", hexf!"0x1.2a6f4ed885d35p-6",
    hexf!"-0x1.5a8a13d8f9966p-60", hexf!"0x1.ffea41148866p-1", hexf!"0x1.b77e2735c69f9p-55",
    hexf!"0x1.2d936bbe30efdp-6", hexf!"0x1.b5f91ee371d64p-61", hexf!"0x1.ffe9cb44b51a1p-1",
    hexf!"0x1.5b43366df667p-56", hexf!"0x1.30b787e9d518dp-6", hexf!"0x1.b620c940df42ap-60",
    hexf!"0x1.ffe954391bb43p-1", hexf!"0x1.ddd5377beef1ap-56", hexf!"0x1.33dba359824a6p-6",
    hexf!"-0x1.6c4020b5f32a8p-61", hexf!"0x1.ffe8dbf1bc7dep-1", hexf!"-0x1.cc391831cbcdp-55",
    hexf!"0x1.36ffbe0b4880ep-6", hexf!"0x1.4b88026f4e07bp-61", hexf!"0x1.ffe8626e97c13p-1",
    hexf!"0x1.cdb27525fcaf7p-56", hexf!"0x1.3a23d7fd37b96p-6", hexf!"-0x1.dd9e849a0a5d5p-60",
    hexf!"0x1.ffe7e7afadc94p-1", hexf!"-0x1.db1225b06b02cp-55", hexf!"0x1.3d47f12d5ff12p-6",
    hexf!"0x1.add51eab25dd4p-60", hexf!"0x1.ffe76bb4fee1ap-1", hexf!"-0x1.0c43dae9e89c6p-57",
    hexf!"0x1.406c0999d1263p-6", hexf!"-0x1.cf7cbeea1ddcfp-61", hexf!"0x1.ffe6ee7e8b56ep-1",
    hexf!"0x1.7ecac48a7b7bcp-58", hexf!"0x1.439021409b56cp-6", hexf!"0x1.81352c74c7ae2p-62",
    hexf!"0x1.ffe6700c53764p-1", hexf!"-0x1.4f502302afd49p-55", hexf!"0x1.46b4381fce81bp-6",
    hexf!"0x1.ff9f89fb65be3p-60", hexf!"0x1.ffe5f05e578dbp-1", hexf!"-0x1.b71f7469ecc13p-56",
    hexf!"0x1.49d84e357aa66p-6", hexf!"-0x1.9143373e36698p-61", hexf!"0x1.ffe56f7497ecp-1",
    hexf!"-0x1.ddf92a8d40b3p-55", hexf!"0x1.4cfc637fafc48p-6", hexf!"-0x1.a3541bb15d5bap-60",
    hexf!"0x1.ffe4ed4f14e0ap-1", hexf!"0x1.e48478b2f0ba1p-56", hexf!"0x1.502077fc7ddc5p-6",
    hexf!"0x1.25236a8347d96p-60", hexf!"0x1.ffe469edcebbfp-1", hexf!"0x1.8fc7557d6bc53p-55",
    hexf!"0x1.53448ba9f4eebp-6", hexf!"0x1.e6adde30ec695p-61", hexf!"0x1.ffe3e550c5cfp-1",
    hexf!"-0x1.58fb3ae72192ep-55", hexf!"0x1.56689e8624fcep-6", hexf!"-0x1.b967a2d3ee5b3p-61",
    hexf!"0x1.ffe35f77fa6b8p-1", hexf!"-0x1.a7661b121429ap-57", hexf!"0x1.598cb08f1e089p-6",
    hexf!"0x1.56f9c34c216b4p-60", hexf!"0x1.ffe2d8636ce41p-1", hexf!"0x1.b4243168ab5a4p-57",
    hexf!"0x1.5cb0c1c2f0142p-6", hexf!"0x1.c2c42ac4d436cp-60", hexf!"0x1.ffe250131d8cp-1",
    hexf!"0x1.ed2d09d5789d3p-55", hexf!"0x1.5fd4d21fab226p-6", hexf!"-0x1.0c0a91c37851cp-61",
    hexf!"0x1.ffe1c6870cb77p-1", hexf!"0x1.89aa14768323ep-55", hexf!"0x1.62f8e1a35f369p-6",
    hexf!"-0x1.44ab93e20133fp-60", hexf!"0x1.ffe13bbf3abb3p-1", hexf!"0x1.6721eee289b1dp-55",
    hexf!"0x1.661cf04c1c548p-6", hexf!"0x1.3d6cc7ce6ff57p-60", hexf!"0x1.ffe0afbba7ecep-1",
    hexf!"0x1.6ecd981464044p-57", hexf!"0x1.6940fe17f280bp-6", hexf!"-0x1.84bf8988cc42p-60",
    hexf!"0x1.ffe0227c54a2dp-1", hexf!"0x1.eeed1d70e13e2p-55", hexf!"0x1.6c650b04f1bfep-6",
    hexf!"0x1.53e382471fa0cp-69", hexf!"0x1.ffdf940141344p-1", hexf!"-0x1.a63fc248c2dacp-55",
    hexf!"0x1.6f8917112a179p-6", hexf!"0x1.b6de0ad6e9445p-60", hexf!"0x1.ffdf044a6df8fp-1",
    hexf!"-0x1.798cfb498d8b1p-55", hexf!"0x1.72ad223aab8ddp-6", hexf!"-0x1.cf17a0ad13b4ap-60",
    hexf!"0x1.ffde7357db499p-1", hexf!"0x1.09337deb3ff5ap-59", hexf!"0x1.75d12c7f8629p-6",
    hexf!"-0x1.07d8473495aaep-60", hexf!"0x1.ffdde129897f9p-1", hexf!"0x1.44e8786dedb6bp-55",
    hexf!"0x1.78f535ddc9f04p-6", hexf!"0x1.b194ad9b1aa97p-61", hexf!"0x1.ffdd4dbf78f52p-1",
    hexf!"0x1.216679a26323dp-55", hexf!"0x1.7c193e5386eb4p-6", hexf!"0x1.725118c2860e7p-63",
    hexf!"0x1.ffdcb919aa053p-1", hexf!"-0x1.55c1ce37ae6f6p-56", hexf!"0x1.7f3d45decd222p-6",
    hexf!"0x1.2fe8cfe80809dp-60", hexf!"0x1.ffdc23381d0b6p-1", hexf!"0x1.00d15f9603fedp-57",
    hexf!"0x1.82614c7dac9dbp-6", hexf!"0x1.e95f011ac18c6p-63", hexf!"0x1.ffdb8c1ad2643p-1",
    hexf!"0x1.e79471744a0cbp-56", hexf!"0x1.8585522e35674p-6", hexf!"-0x1.d5a766c5894c1p-60",
    hexf!"0x1.ffdaf3c1ca6cep-1", hexf!"-0x1.9c0f0834fa422p-56", hexf!"0x1.88a956ee7788ap-6",
    hexf!"0x1.19dfbd12ff726p-61", hexf!"0x1.ffda5a2d05835p-1", hexf!"0x1.6dbc405ff8e25p-55",
    hexf!"0x1.8bcd5abc830c7p-6", hexf!"-0x1.f7d609f14a311p-60", hexf!"0x1.ffd9bf5c84066p-1",
    hexf!"-0x1.35167a6ce828dp-55", hexf!"0x1.8ef15d9667fdap-6", hexf!"-0x1.668dc9ba82a7p-60",
    hexf!"0x1.ffd9235046557p-1", hexf!"-0x1.c3c6e16616fb2p-56"]⟩

/-- `sin (π i / 2 ^ 6)` in fixed point, for `0 ≤ i ≤ 32` (`S1u`). -/
@[expose] public def S1u : Array U128 := #[
    ⟨0x0000000000000000, 0x0000000000000000⟩, ⟨0x0c8fb2f886ec09f3, 0x76a17954b2b7c517⟩,
    ⟨0x1917a6bc29b42be1, 0xd8e72d912977ee71⟩, ⟨0x259020dd1cc27444, 0xc002a2684781f080⟩,
    ⟨0x31f17078d34c156c, 0x9732300393f33614⟩, ⟨0x3e33f2f642be355e, 0x90887712e9dc9663⟩,
    ⟨0x4a5018bb567c16a2, 0xd725d3b9ed35fbaa⟩, ⟨0x563e69d6ac7f73f8, 0x408fca9cc277fc1f⟩,
    ⟨0x61f78a9abaa58b46, 0x98916152cf7eee1c⟩, ⟨0x6d744027857300ad, 0x9b165cba0c171818⟩,
    ⟨0x78ad74e01bd8ec78, 0x362474f1a105878f⟩, ⟨0x839c3cc917ff6cb4, 0xbfd79717f2880abf⟩,
    ⟨0x8e39d9cd73464364, 0xbba4cfecbff54867⟩, ⟨0x987fbfe70b81a708, 0x19cec845ac87a5c6⟩,
    ⟨0xa267992848eeb0c0, 0x3b5167ee359a234e⟩, ⟨0xabeb49a46764fd15, 0x1becda8089c1a94c⟩,
    ⟨0xb504f333f9de6484, 0x597d89b3754abe9f⟩, ⟨0xbdaef913557d76f0, 0xac85320f528d6d5d⟩,
    ⟨0xc5e40358a8ba05a7, 0x43da25d99267326b⟩, ⟨0xcd9f023f9c3a059e, 0x23af31db7179a4aa⟩,
    ⟨0xd4db3148750d1819, 0xf630e8b6dac83e69⟩, ⟨0xdb941a28cb71ec87, 0x2c19b63253da43fc⟩,
    ⟨0xe1c5978c05ed8691, 0xf4e8a8372f8c5810⟩, ⟨0xe76bd7a1e63b9786, 0x125129529d48a92f⟩,
    ⟨0xec835e79946a3145, 0x7e610231ac1d6181⟩, ⟨0xf1090827b43725fd, 0x67127db35b287316⟩,
    ⟨0xf4fa0ab6316ed2ec, 0x163c5c7f03b718c5⟩, ⟨0xf853f7dc9186b952, 0xc7adc6b4988891bb⟩,
    ⟨0xfb14be7fbae58156, 0x2172a361fd2a722f⟩, ⟨0xfd3aabf84528b50b, 0xeae6bd951c1dabbe⟩,
    ⟨0xfec46d1e89292cf0, 0x41390efdc726e9ef⟩, ⟨0xffb10f1bcb6bef1d, 0x421e8edaaf59453e⟩,
    ⟨0xffffffffffffffff, 0xffffffffffffffff⟩]

/-- `sin (π i / 2 ^ 12)` in fixed point, for `0 ≤ i < 64` (`S2u`). -/
@[expose] public def S2u : Array U128 := #[
    ⟨0x0000000000000000, 0x0000000000000000⟩, ⟨0x003243f655d966c0, 0xc3b0abf2b35a62f8⟩,
    ⟨0x006487eabb991cb6, 0x11ad1d7b5620834a⟩, ⟨0x0096cbdb41258434, 0xc4a32c4560d01e70⟩,
    ⟨0x00c90fc5f66525d2, 0x57480f7956b64707⟩, ⟨0x00fb53a8eb3ec385, 0x328421cf8014d698⟩,
    ⟨0x012d97822f996bc4, 0xf96857b5aa8f6208⟩, ⟨0x015fdb4fd35c8caa, 0xd230a30592f25049⟩,
    ⟨0x01921f0fe6700711, 0xab967fe6b7a9b037⟩, ⟨0x01c462c078bc41b6, 0x7db6e69ab68f0d10⟩,
    ⟨0x01f6a65f9a2a3c58, 0x85cede1f0314607b⟩, ⟨0x0228e9eb5aa3a2d9, 0x7c11ebc1b33cafb5⟩,
    ⟨0x025b2d61ca12e05d, 0xc2dd9c015a46e767⟩, ⟨0x028d70c0f863326c, 0x8e8d6151676ae94d⟩,
    ⟨0x02bfb406f580bc10, 0x053205a54588f0ab⟩, ⟨0x02f1f731d15898f5, 0x556febf4862da970⟩,
    ⟨0x03243a3f9bd8f08c, 0xc3c75f41b6ce7aa8⟩, ⟨0x03567d2e64f10929, 0xad8a2d0c1a9e3a8c⟩,
    ⟨0x0388bffc3c915b22, 0x80c1c97a65cf2291⟩, ⟨0x03bb02a732aba3f0, 0xa8493bf9c07f7765⟩,
    ⟨0x03ed452d5732f950, 0x6b5e1380c7e6bddb⟩, ⟨0x041f878cba1bdc60, 0xbfeba221fb9d05be⟩,
    ⟨0x0451c9c36b5c4cc3, 0x0ed3c01c030008bb⟩, ⟨0x04840bcf7aebdbba, 0xe97857207bc589da⟩,
    ⟨0x04b64daef8c3bf4d, 0xafc8f71b8eb233ee⟩, ⟨0x04e88f5ff4dee562, 0x2617b65f5a2a8f5a⟩,
    ⟨0x051ad0e07f3a06df, 0xf9f89fb65be2a455⟩, ⟨0x054d122ea7d3bacf, 0x356ef187634a531d⟩,
    ⟨0x057f53487eac8977, 0x9fab71e43d71e2b7⟩, ⟨0x05b1942c13c6ff80, 0x0a9f1c1238fd05d5⟩,
    ⟨0x05e3d4d77727c10d, 0x8ca56cd8d54b97f0⟩, ⟨0x06161548b8d59ce2, 0xa58993a76b3f4ffe⟩,
    ⟨0x0648557de8d99f7e, 0x4e29cf6e5fed0679⟩, ⟨0x067a9575173f263a, 0xf1fc3edb7a0f1757⟩,
    ⟨0x06acd52c5413f26d, 0x51b86c83422cbab4⟩, ⟨0x06df14a1af683c83, 0x4e68e062eb177e2d⟩,
    ⟨0x071153d3394ec722, 0x9c28010f1c93a252⟩, ⟨0x074392bf01dcf247, 0x5bcb8fd41cb1096f⟩,
    ⟨0x0775d163192ace62, 0x9ac20c033d7f5cc3⟩, ⟨0x07a80fbd8f532f78, 0xb8654aa824578975⟩,
    ⟨0x07da4dcc7473c03f, 0xb00590e675e4e556⟩, ⟨0x080c8b8dd8ad153d, 0x46f0804dae5f13ba⟩,
    ⟨0x083ec8ffcc22bfe5, 0x1db725856ff8c284⟩, ⟨0x087106205efb61b6, 0xa3f67ad05a5be69e⟩,
    ⟨0x08a342eda160bf5a, 0xede5b1068d174bea⟩, ⟨0x08d57f65a37fd3c2, 0x6aed92d34c17df54⟩,
    ⟨0x0907bb867588e342, 0x7c8c5732d89e910b⟩, ⟨0x0939f74e27af8eb2, 0xecc93966728e412d⟩,
    ⟨0x096c32baca2ae68b, 0x437b2dd49d5fca3c⟩, ⟨0x099e6dca6d357dff, 0xf9a60c93317892c4⟩,
    ⟨0x09d0a87b210d7e1f, 0x8a318ba775fd7b04⟩, ⟨0x0a02e2caf5f4b8ef, 0x5f3d645e787b94f2⟩,
    ⟨0x0a351cb7fc30bc88, 0x9b56007d16d4ad5a⟩, ⟨0x0a675640440ae634, 0xbdcd0d6bb4b9cd3e⟩,
    ⟨0x0a998f61ddd0758a, 0x217954ed6093c44c⟩, ⟨0x0acbc81ad9d29f88, 0x55213c653bfb79b7⟩,
    ⟨0x0afe00694866a1b4, 0x4cd34d2751c2e1da⟩, ⟨0x0b30384b39e5d534, 0x6b7029d39efd7682⟩,
    ⟨0x0b626fbebeadc1ec, 0x63a95642f565102f⟩, ⟨0x0b94a6c1e7203198, 0xefb8391d83d6da18⟩,
    ⟨0x0bc6dd52c3a342eb, 0x5f10bfca3d646401⟩, ⟨0x0bf9136f64a17ca4, 0xf9530f050886d756⟩,
    ⟨0x0c2b4915da89e0b2, 0x35bfac0f965612e2⟩, ⟨0x0c5d7e4435cfff45, 0xc6718c1dfd2aa612⟩]

/-- `cos (π i / 2 ^ 12)` in fixed point, for `0 ≤ i < 64` (`C2u`). -/
@[expose] public def C2u : Array U128 := #[
    ⟨0xffffffffffffffff, 0xffffffffffffffff⟩, ⟨0xfffffb10b0d19f76, 0x491a703231e0a12e⟩,
    ⟨0xffffec42c3773235, 0xec9e2e75cb525f2c⟩, ⟨0xffffd3963882d553, 0x6276b75b91de105e⟩,
    ⟨0xffffb10b10e80e95, 0x3031437d7eccb9df⟩, ⟨0xffff84a14dfbcc6a, 0x858425d8b397dee6⟩,
    ⟨0xffff4e58f17465de, 0x177338053fd93920⟩, ⟨0xffff0e31fd699a85, 0x3a11d60588d8b96e⟩,
    ⟨0xfffec42c7454926b, 0x38e310779edfec68⟩, ⟨0xfffe7048590fddf8, 0xedd8e1034213f22b⟩,
    ⟨0xfffe1285aed775d8, 0x96f351efc65556cf⟩, ⟨0xfffdaae47948bad5, 0xea80aedd6a19710f⟩,
    ⟨0xfffd3964bc6275ba, 0x69fff9ae0dedb047⟩, ⟨0xfffcbe067c84d725, 0xf3a703b987eca44a⟩,
    ⟨0xfffc38c9be717763, 0x928db07a0e70ba36⟩, ⟨0xfffba9ae874b563a, 0x8d800bed6653dcba⟩,
    ⟨0xfffb10b4dc96dabb, 0xb47903f7a19f8ee2⟩, ⟨0xfffa6ddcc439d30a, 0xecc7b9244a48eb19⟩,
    ⟨0xfff9c126447b7424, 0xfbe18032d0016082⟩, ⟨0xfff90a91640459a1, 0x90e2d2eaf6da4d1e⟩,
    ⟨0xfff84a1e29de8571, 0x8cc193c5d508e13f⟩, ⟨0xfff77fcc9d755f99, 0x89332d07a713477e⟩,
    ⟨0xfff6ab9cc695b5e8, 0x9e4938f661aa140c⟩, ⟨0xfff5cd8ead6dbbab, 0x66c785e86dfbb75f⟩,
    ⟨0xfff4e5a25a8d095b, 0x43366df666fd54ff⟩, ⟨0xfff3f3d7d6e49c49, 0xdbb49f29fa872a83⟩,
    ⟨0xfff2f82f2bc6d648, 0xe08b96133ecce0bd⟩, ⟨0xfff1f2a862e77d4e, 0x098a31bcda3def20⟩,
    ⟨0xfff0e343865bbb13, 0x5428ed0647c9e5d1⟩, ⟨0xffefca00a09a1cb3, 0x807b6e7a4a723dae⟩,
    ⟨0xffeea6dfbc7a9242, 0xccf344c647917821⟩, ⟨0xffed79e0e5366e63, 0xf0f7cb05bde024f1⟩,
    ⟨0xffec4304266865d9, 0x5657552366961732⟩, ⟨0xffeb02498c0c8f12, 0x9195e99fbca2f10a⟩,
    ⟨0xffe9b7b1228061b6, 0x191df31aaa6f7f45⟩, ⟨0xffe8633af682b627, 0x3b57790bf77b6b2d⟩,
    ⟨0xffe704e71533c508, 0x53aa9423bb0adc21⟩, ⟨0xffe59cb58c1526b9, 0x3e71f7d99688082a⟩,
    ⟨0xffe42aa66909d2d2, 0x0be28fbec7cfb8a6⟩, ⟨0xffe2aeb9ba561f99, 0xf1ed54343fe7be24⟩,
    ⟨0xffe128ef8e9fc17a, 0x7d209f32d42d864e⟩, ⟨0xffdf9947f4edca6f, 0x008e6ee05573d420⟩,
    ⟨0xffddffc2fca8a970, 0x44bd28b8d85b530a⟩, ⟨0xffdc5c60b59a29dc, 0x75a8951fc304b914⟩,
    ⟨0xffdaaf212fed72db, 0x4fd8f038449ec436⟩, ⟨0xffd8f8047c2f06be, 0x8c9611f0b1d8f023⟩,
    ⟨0xffd7370aab4cc25e, 0x8d3cd437dc7fa9d2⟩, ⟨0xffd56c33ce95dc73, 0x45bd035edb0a65f5⟩,
    ⟨0xffd3977ff7bae4e9, 0x664649b4d541b9c5⟩, ⟨0xffd1b8ef38cdc433, 0xc42aac754bedcfde⟩,
    ⟨0xffcfd081a441ba99, 0x01fd552bf146b4a6⟩, ⟨0xffcdde374ceb5f7d, 0x76f487bb853a6989⟩,
    ⟨0xffcbe2104600a0a9, 0x5595ca3f421ae09c⟩, ⟨0xffc9dc0ca318c18b, 0x11b369083a7a62e5⟩,
    ⟨0xffc7cc2c782c5a76, 0x05c2a6019679e41f⟩, ⟨0xffc5b26fd99557dd, 0x579207cfe424dcb7⟩,
    ⟨0xffc38ed6dc0ef98b, 0x1c676208aa3be545⟩, ⟨0xffc1616194b5d1d3, 0xbc8d54e81d94f831⟩,
    ⟨0xffbf2a101907c4c5, 0x965827f33d906c7c⟩, ⟨0xffbce8e27ee40754, 0xe0aa07fcb29eef39⟩,
    ⟨0xffba9dd8dc8b1e83, 0xccfed60a91097c48⟩, ⟨0xffb848f3489ede86, 0xe907d9a298ab1feb⟩,
    ⟨0xffb5ea31da2269e5, 0xbfdfce09aea7ac02⟩, ⟨0xffb38194a87a3097, 0xbadfe70a1ef51116⟩]

/-- `-π / 2 ^ 13` as a double-double: `pih + pil`. -/
@[expose] public def pih : Float := hexf!"-0x1.921fb54442d18p-13"
@[inherit_doc pih, expose] public def pil : Float := hexf!"-0x1.1a62633145c07p-67"

/-- Row `i % 2 ^ 7` of `U1` or `U2`. -/
@[expose, inline] public def row (t : FloatArray) (h : t.size = 512) (i : UInt64) :
    Float × Float × Float × Float :=
  let j := (4 * (i &&& 0x7f)).toNat
  have hj : j + 3 < t.size := by
    have : i.toNat &&& 127 ≤ 127 := Nat.and_le_right
    simp only [j, h, UInt64.toNat_mul, UInt64.toNat_and, UInt64.reduceToNat]
    omega
  (t[j], t[j + 1], t[j + 2], t[j + 3])

public theorem size_U1 : U1.size = 512 := by decide +kernel
public theorem size_U2 : U2.size = 512 := by decide +kernel

/-- `sin (2π r)` in fixed point from `u = 8 r`, `u2 ≈ u²`, `u2h = ⌊u2 / 2 ^ 64⌋` and `u4 ≈ u⁴`
(`evalPS`). -/
@[expose, inline] public def evalPS (u u2 : U128) (u2h : UInt64) (u4 : U128) : U128 :=
  let sh := PS[2]! - U128.mul64 PS[3]!.lo u2h
  let sh := sh.mulHigh u4
  let s := PS[1]!.mulHigh u2
  let s := PS[0]! - s
  let s := s + sh
  s.mulHigh u

/-- `cos (2π r)` in fixed point (`evalPC`). -/
@[expose, inline] public def evalPC (u2 : U128) (u2h : UInt64) (u4 : U128) : U128 :=
  let sh := PC[3]! - U128.mul64 u2h PC[4]!.lo
  let sh := PC[2]! - sh.mulHigh u2
  let s := PC[1]!.mulHigh u2
  let s := PC[0]! - s
  s + sh.mulHigh u4

/-- Payne–Hanek reduction for `2 ^ 31 ≤ x`: `(r, k)` with `x / (2π) mod 1 ≈ k / 2 ^ 15 + r`
(`reduce_large`). -/
@[expose, inline] public def reduceLarge (x : Float) : Float × UInt64 :=
  let u := x.toBits
  let e := (u >>> 52) &&& 0x7ff
  let m := (1 : UInt64) <<< 52 ||| (u &&& 0xfffffffffffff)
  let i := ((e - 1011) >>> 6).toNat
  let f := (e - 1011) &&& 0x3f
  let V0 := if f == 0 then T[i]! else (T[i]! <<< f) ||| (T[i + 1]! >>> (64 - f))
  let V1 := if f == 0 then T[i + 1]! else (T[i + 1]! <<< f) ||| (T[i + 2]! >>> (64 - f))
  let u := U128.mulLow ⟨V0, V1⟩ m
  -- round to nearest
  let u := u + ⟨(1 : UInt64) <<< 48, (129 : UInt64) <<< 52⟩
  let t := (u.hi <<< 15 ||| u.lo >>> 49) >>> 11
  (t.toFloat * hexf!"0x1p-68" - hexf!"0x1p-16", u.hi >>> 49)

/-- Reduction for the accurate path, for `2 ^ -27 ≤ x`: `(k, r, neg)` with
`x / (2π) mod 1 ≈ k / 2 ^ 13 + (-1) ^ neg * r / 2 ^ 128` (`reduce_large_acc`). -/
@[expose, inline] public def reduceLargeAcc (x : Float) : UInt64 × U128 × Bool :=
  let u := x.toBits
  let e := (u >>> 52) &&& 0x7ff
  let m := (1 : UInt64) <<< 52 ||| (u &&& 0xfffffffffffff)
  -- `i` is one more than in the C code, where it can be `-1`
  let i := ((e - 947) >>> 6).toNat
  let f := (e - 947) &&& 0x3f
  let V0 := if i == 0 then 0 else T[i - 1]!
  let V1 := T[i]!
  let V2 := T[i + 1]!
  let V3 := T[i + 2]!
  let W0 := if f == 0 then V0 else (V0 <<< f) ||| (V1 >>> (64 - f))
  let W1 := if f == 0 then V1 else (V1 <<< f) ||| (V2 >>> (64 - f))
  let W2 := if f == 0 then V2 else (V2 <<< f) ||| (V3 >>> (64 - f))
  let u := (U128.mulLow ⟨W0, W1⟩ m).add64 (UInt64.mulHi m W2)
  let k := u.hi >>> (64 - 13)
  let u : U128 := ⟨u.hi &&& 0x7ffffffffffff, u.lo⟩
  if u.hi >>> 50 != 0 then ((k + 1) &&& 0x1fff, ⟨(1 : UInt64) <<< 51, 0⟩ - u, true)
  else (k, u, false)

/-- Rounds `(-1) ^ s * r / 2 ^ 128` to `Float`, for `r` neither zero nor tiny (`u128_tod`). -/
@[expose, inline] public def u128ToFloat (r : U128) (s : Bool) : Float :=
  let sh := 63 - log2u64 r.hi
  let h := (r >>> (75 - sh)).lo
  let rbit := (r >>> (74 - sh)).lo &&& 1
  let v := Float.ofBits ((if s then hexf!"-0x1p-53" else hexf!"0x1p-53").toBits - (sh <<< 52))
  let a := h.toFloat * v
  let b := (if rbit == 0 then hexf!"0x1.8p-2" else hexf!"0x1.8p-1") * v
  a + b

/-- The fixed-point values `|sin z|` and `cos z` for `z = π k' / 2 ^ 12`, with `k = 2 ^ 12 s +
2 ^ 6 i1 + i2` (the common part of `sin_large_accurate` and `cos_large_accurate`). -/
@[expose, inline] public def sinCosK (i1 i2 : Nat) : U128 × U128 :=
  let s1 := if i1 ≤ 32 then S1u[i1]! else S1u[64 - i1]!
  let c1 := if i1 ≤ 32 then S1u[32 - i1]! else S1u[i1 - 32]!
  let s1u := s1.mulHigh C2u[i2]!
  let t := c1.mulHigh S2u[i2]!
  let s1u := if i1 < 32 then s1u + t else s1u - t
  let c1u := c1.mulHigh C2u[i2]!
  let t := s1.mulHigh S2u[i2]!
  let c1u := if i1 < 32 then c1u - t else c1u + t
  (s1u, c1u)

/-- Accurate path for `2 ^ -16 ≤ |x|` (`sin_large_accurate`). -/
@[expose] public def largeAccurate (x : Float) : Float :=
  let (k, r, neg) := reduceLargeAcc x
  let r := r <<< (3 : UInt64)
  let u2 := r.mulHigh r
  let u4 := u2.mulHigh u2
  let u2h := u2.hi
  let sbit := (x ≤ 0.0) != (k >>> 12 != 0)
  let i1 := ((k >>> 6) &&& 0x3f).toNat
  let i2 := (k &&& 0x3f).toNat
  let (s1u, c1u) := sinCosK i1 i2
  let Sr := evalPS r u2 u2h u4
  let Cr := evalPC u2 u2h u4
  let s1u := s1u.mulHigh Cr
  let c1u := c1u.mulHigh Sr
  if (i1 < 32) != neg then u128ToFloat (s1u + c1u) sbit
  else if s1u.lt c1u then u128ToFloat (c1u - s1u) !sbit
  else u128ToFloat (s1u - c1u) sbit

/-- Accurate path for `|x| < 2 ^ -16` (`sin_small_accurate`). -/
@[expose] public def smallAccurate (x : Float) : Float :=
  let c0 := hexf!"-0x1.5555555555555p-3"
  let c1 := hexf!"-0x1.55554b00de7e8p-57"
  let c2 := hexf!"0x1.111111110848p-7"
  let x2h := x * x
  let x2l := Float.fma x x (-x2h)
  let h := c2 * x2h
  let h := h + c1
  let (h, l) := DoubleDouble.fastTwoSum c0 h
  let (h, l) := DoubleDouble.mulDD h l x2h x2l
  let (h, l) := DoubleDouble.mulDD h l x 0.0
  let (h, t) := DoubleDouble.fastTwoSum x h
  let l := l + t
  h + l

/-- `sin (π j / 2 ^ 14)` as a double-double and `cos (π j / 2 ^ 14)` as a double, for `j` taken
modulo `2 ^ 14` (`Sh + Sl` and `Ch` of the fast paths). -/
@[expose, inline] public def sinCosJ (j : UInt64) : Float × Float × Float :=
  let (sh1, sl1, ch1, cl1) := row U1 size_U1 (j >>> 7)
  let (sh2, sl2, ch2, cl2) := row U2 size_U2 j
  let (s1h, s1l) := DoubleDouble.mulDD sh1 sl1 ch2 cl2
  let (s2h, s2l) := DoubleDouble.mulDD sh2 sl2 ch1 cl1
  let (Sh, Sl) := DoubleDouble.fastSum s1h s1l s2h s2l
  let Ch := ch1 * ch2 - sh1 * sh2
  (Sh, Sl, Ch)

/-- `(-1) ^ sbit`, for `sbit` equal to `0` or `1`, without a branch (`Sgn`). -/
@[expose, inline] public def sgn (sbit : UInt64) : Float :=
  Float.ofBits ((0x3ff0000000000000 : UInt64) ||| (sbit <<< 63))

/-- Fast path for `2 ^ -26 ≤ |x| < 2 ^ 31` (`cr_sin_moderate`). -/
@[expose] public def moderate (x : Float) (sbit : UInt64) : Float :=
  let ax := x.abs
  let (k, j) := DoubleDouble.roundEvenInt (hexf!"0x1.45f306dc9c883p+12" * ax)
  let rh := Float.fma k pih ax
  let rl := k * pil
  let r := rh + rl
  let r2 := r * r
  let j := j.toUInt64
  let sbit := sbit ^^^ ((j >>> 14) &&& 1)
  let (Sh, Sl, Ch) := sinCosJ j
  let sh := r * (1.0 - hexf!"0x1.55555553068fp-3" * r2)
  let ch := r2 * (-0.5 + hexf!"0x1.55555553bfd3p-5" * r2)
  let s := sgn sbit
  let fh := s * Sh
  let fl := s * ((Sl + Sh * ch) + Ch * sh)
  let eps := hexf!"0x1.dep-64"
  let lb := fh + (fl - eps)
  let ub := fh + (fl + eps)
  if ub == lb then lb
  else if x.abs < hexf!"0x1p-16" then smallAccurate x
  else largeAccurate x

/-- Fast path for `2 ^ 31 ≤ |x|` (`cr_sin_large`). -/
@[expose] public def large (x : Float) : Float :=
  let ax := x.abs
  let (r, j) := reduceLarge ax
  let r2 := r * r
  let sbit := (x.toBits >>> 63) ^^^ (j >>> 14)
  let (Sh, Sl, Ch) := sinCosJ j
  let sh := r * (hexf!"0x1.921fb54442d18p2" - hexf!"0x1.4abbcdb6b26d1p5" * r2)
  let ch := r2 * (hexf!"-0x1.3bd3cc9be45dep4" + hexf!"0x1.03c1eee483083p6" * r2)
  let s := sgn sbit
  let fh := s * Sh
  let fl := s * ((Sl + Sh * ch) + Ch * sh)
  let eps := hexf!"0x1.01p-63"
  let lb := fh + (fl - eps)
  let ub := fh + (fl + eps)
  if lb == ub then lb else largeAccurate x

end CRMath.Sin

open CRMath CRMath.Sin in
/-- `sin x` (`x` in radians), correctly rounded to nearest even. Odd; `sin (±∞)` is NaN. Port of
CORE-MATH's `cr_sin`. -/
@[expose] public def Float.crSin (x : Float) : Float :=
  let u := x.toBits
  let e := (u >>> 52) &&& 0x7ff
  if e < 0x3ff - 26 then -- |x| < 2^-26
    if u <<< 1 == 0 then x else Float.fma x hexf!"-0x1p-54" x
  else if e < 0x3ff + 31 then moderate x (u >>> 63) -- |x| < 2^31
  else if e == 0x7ff then 0.0 / 0.0 -- NaN or ±∞
  else large x
