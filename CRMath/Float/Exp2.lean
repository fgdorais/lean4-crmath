/-
Copyright (c) 2023-2026 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.DoubleDouble

/-!
# Correctly rounded `exp2` for `Float`

Port of CORE-MATH's `cr_exp2` (`src/binary64/exp2/exp2.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
-/

namespace CRMath.Exp2
open DoubleDouble

/-- Exceptional inputs, sorted by encoding, whose results get a final correction (`db`). -/
@[expose] public def db : Array UInt64 := #[
    (hexf!"0x1.e4596526bf94dp-10").toBits, (hexf!"0x1.e76049073067fp-10").toBits,
    (hexf!"0x1.755aa6fa428cdp-9").toBits, (hexf!"0x1.79015ce2843d7p-9").toBits,
    (hexf!"0x1.f99afefa30d65p-8").toBits, (hexf!"0x1.8d040898b73f5p-6").toBits,
    (hexf!"0x1.673a7779d5293p-4").toBits, (hexf!"0x1.8859f5e252908p-4").toBits,
    (hexf!"0x1.fa18dfad6e466p-4").toBits, (hexf!"0x1.6c4175ea0c6e1p-3").toBits,
    (hexf!"0x1.926961243babap-3").toBits, (hexf!"0x1.3e34fa6ab969ep-1").toBits,
    (hexf!"0x1.b32a6c92d1185p-1").toBits, (hexf!"0x1.9f1a7d355cb4fp+0").toBits,
    (hexf!"-0x1.43c1cea9bd4d9p-13").toBits, (hexf!"-0x1.77970470a37edp-13").toBits,
    (hexf!"-0x1.7d44c7c8229a6p-13").toBits, (hexf!"-0x1.95a914543eab7p-12").toBits,
    (hexf!"-0x1.99be01d01064ap-12").toBits, (hexf!"-0x1.13f898b1e4f28p-11").toBits,
    (hexf!"-0x1.68e7a49000b1cp-11").toBits, (hexf!"-0x1.86d2a6e5e8368p-11").toBits,
    (hexf!"-0x1.120d3bdfb6ed8p-10").toBits, (hexf!"-0x1.3ec814d260d02p-10").toBits,
    (hexf!"-0x1.47b667916c4b2p-9").toBits, (hexf!"-0x1.899e0474ba2d5p-9").toBits,
    (hexf!"-0x1.ba84c6ebfb038p-9").toBits, (hexf!"-0x1.111bc29ccdbb1p-8").toBits,
    (hexf!"-0x1.1fb57e1996e26p-8").toBits, (hexf!"-0x1.72e40977492c3p-8").toBits,
    (hexf!"-0x1.ebf8cf367fcb8p-8").toBits, (hexf!"-0x1.07f812303f10ap-7").toBits,
    (hexf!"-0x1.234ada2403885p-6").toBits, (hexf!"-0x1.35dd739305031p-6").toBits,
    (hexf!"-0x1.526ce079b05a5p-5").toBits, (hexf!"-0x1.3ea95a5c16e4ap-4").toBits,
    (hexf!"-0x1.33564db4bb9ecp-3").toBits, (hexf!"-0x1.d4854d9f87fcap-3").toBits,
    (hexf!"-0x1.fe89353e31cbfp-3").toBits, (hexf!"-0x1.83960b2a8d2c4p-2").toBits,
    (hexf!"-0x1.e242801b45d0dp-2").toBits, (hexf!"-0x1.cef4c143b5adfp-1").toBits,
    (hexf!"-0x1.60e582caa34b1p+0").toBits]

/-- `t0[i] ≈ 2 ^ (i / 64)` as (low, high) pairs. -/
@[expose] public def t0 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x1p+0", hexf!"-0x1.19083535b085ep-56",
    hexf!"0x1.02c9a3e778061p+0", hexf!"0x1.d73e2a475b466p-55", hexf!"0x1.059b0d3158574p+0",
    hexf!"0x1.186be4bb285p-57", hexf!"0x1.0874518759bc8p+0", hexf!"0x1.8a62e4adc610ap-54",
    hexf!"0x1.0b5586cf9890fp+0", hexf!"0x1.03a1727c57b52p-59", hexf!"0x1.0e3ec32d3d1a2p+0",
    hexf!"-0x1.6c51039449b3ap-54", hexf!"0x1.11301d0125b51p+0", hexf!"-0x1.32fbf9af1369ep-54",
    hexf!"0x1.1429aaea92dep+0", hexf!"-0x1.19041b9d78a76p-55", hexf!"0x1.172b83c7d517bp+0",
    hexf!"0x1.e5b4c7b4968e4p-55", hexf!"0x1.1a35beb6fcb75p+0", hexf!"0x1.e016e00a2643cp-54",
    hexf!"0x1.1d4873168b9aap+0", hexf!"0x1.dc775814a8494p-55", hexf!"0x1.2063b88628cd6p+0",
    hexf!"0x1.9b07eb6c70572p-54", hexf!"0x1.2387a6e756238p+0", hexf!"0x1.2bd339940e9dap-55",
    hexf!"0x1.26b4565e27cddp+0", hexf!"0x1.612e8afad1256p-55", hexf!"0x1.29e9df51fdee1p+0",
    hexf!"0x1.0024754db41d4p-54", hexf!"0x1.2d285a6e4030bp+0", hexf!"0x1.6f46ad23182e4p-55",
    hexf!"0x1.306fe0a31b715p+0", hexf!"0x1.32721843659a6p-54", hexf!"0x1.33c08b26416ffp+0",
    hexf!"-0x1.63aeabf42eae2p-54", hexf!"0x1.371a7373aa9cbp+0", hexf!"-0x1.5e436d661f5e2p-56",
    hexf!"0x1.3a7db34e59ff7p+0", hexf!"0x1.ada0911f09ebcp-55", hexf!"0x1.3dea64c123422p+0",
    hexf!"-0x1.ef3691c309278p-58", hexf!"0x1.4160a21f72e2ap+0", hexf!"0x1.89b7a04ef80dp-59",
    hexf!"0x1.44e086061892dp+0", hexf!"0x1.3c1a3b69062fp-56", hexf!"0x1.486a2b5c13cdp+0",
    hexf!"0x1.d4397afec42e2p-56", hexf!"0x1.4bfdad5362a27p+0", hexf!"-0x1.4b309d25957e4p-54",
    hexf!"0x1.4f9b2769d2ca7p+0", hexf!"-0x1.07abe1db13cacp-55", hexf!"0x1.5342b569d4f82p+0",
    hexf!"0x1.9bb2c011d93acp-54", hexf!"0x1.56f4736b527dap+0", hexf!"0x1.6324c054647acp-54",
    hexf!"0x1.5ab07dd485429p+0", hexf!"0x1.ba6f93080e65ep-54", hexf!"0x1.5e76f15ad2148p+0",
    hexf!"-0x1.383c17e40b496p-54", hexf!"0x1.6247eb03a5585p+0", hexf!"-0x1.bb60987591c34p-54",
    hexf!"0x1.6623882552225p+0", hexf!"-0x1.bdd3413b26456p-54", hexf!"0x1.6a09e667f3bcdp+0",
    hexf!"-0x1.bbe3a683c88aap-57", hexf!"0x1.6dfb23c651a2fp+0", hexf!"-0x1.16e4786887a9ap-55",
    hexf!"0x1.71f75e8ec5f74p+0", hexf!"-0x1.0245957316dd4p-54", hexf!"0x1.75feb564267c9p+0",
    hexf!"-0x1.41577ee04993p-55", hexf!"0x1.7a11473eb0187p+0", hexf!"0x1.05d02ba15797ep-56",
    hexf!"0x1.7e2f336cf4e62p+0", hexf!"-0x1.d4c1dd41532d8p-54", hexf!"0x1.82589994cce13p+0",
    hexf!"-0x1.fc6f89bd4f6bap-54", hexf!"0x1.868d99b4492edp+0", hexf!"0x1.6e9f156864b26p-54",
    hexf!"0x1.8ace5422aa0dbp+0", hexf!"0x1.5cc13a2e3976cp-55", hexf!"0x1.8f1ae99157736p+0",
    hexf!"-0x1.75fc781b57ebcp-57", hexf!"0x1.93737b0cdc5e5p+0", hexf!"-0x1.d185b7c1b85dp-54",
    hexf!"0x1.97d829fde4e5p+0", hexf!"0x1.c7c46b071f2bep-56", hexf!"0x1.9c49182a3f09p+0",
    hexf!"-0x1.359495d1cd532p-54", hexf!"0x1.a0c667b5de565p+0", hexf!"-0x1.d2f6edb8d41e2p-54",
    hexf!"0x1.a5503b23e255dp+0", hexf!"0x1.0fac90ef7fd32p-54", hexf!"0x1.a9e6b5579fdbfp+0",
    hexf!"0x1.7a1cd345dcc82p-54", hexf!"0x1.ae89f995ad3adp+0", hexf!"-0x1.2805e3084d708p-57",
    hexf!"0x1.b33a2b84f15fbp+0", hexf!"-0x1.5584f7e54ac3ap-56", hexf!"0x1.b7f76f2fb5e47p+0",
    hexf!"0x1.23dd07a2d9e84p-55", hexf!"0x1.bcc1e904bc1d2p+0", hexf!"0x1.11065895048dep-55",
    hexf!"0x1.c199bdd85529cp+0", hexf!"0x1.2884dff483cacp-54", hexf!"0x1.c67f12e57d14bp+0",
    hexf!"0x1.503cbd1e949dcp-56", hexf!"0x1.cb720dcef9069p+0", hexf!"-0x1.cbc3743797a9cp-54",
    hexf!"0x1.d072d4a07897cp+0", hexf!"0x1.2ed02d75b3706p-55", hexf!"0x1.d5818dcfba487p+0",
    hexf!"0x1.c2300696db532p-54", hexf!"0x1.da9e603db3285p+0", hexf!"-0x1.1a5cd4f184b5cp-54",
    hexf!"0x1.dfc97337b9b5fp+0", hexf!"0x1.39e8980a9cc9p-55", hexf!"0x1.e502ee78b3ff6p+0",
    hexf!"-0x1.e9c23179c2894p-54", hexf!"0x1.ea4afa2a490dap+0", hexf!"0x1.dc7f486a4b6bp-54",
    hexf!"0x1.efa1bee615a27p+0", hexf!"0x1.9d3e12dd8a18ap-54", hexf!"0x1.f50765b6e454p+0",
    hexf!"0x1.74853f3a5931ep-55", hexf!"0x1.fa7c1819e90d8p+0"]⟩

/-- `t1[i] ≈ 2 ^ (i / 4096)` as (low, high) pairs. -/
@[expose] public def t1 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x1p+0", hexf!"0x1.ae8e38c59c72ap-54",
    hexf!"0x1.000b175effdc7p+0", hexf!"-0x1.7b5d0d58ea8f4p-58", hexf!"0x1.00162f3904052p+0",
    hexf!"0x1.4115cb6b16a8ep-54", hexf!"0x1.0021478e11ce6p+0", hexf!"-0x1.d7c96f201bb2ep-55",
    hexf!"0x1.002c605e2e8cfp+0", hexf!"0x1.84711d4c35eap-54", hexf!"0x1.003779a95f959p+0",
    hexf!"-0x1.0484245243778p-55", hexf!"0x1.0042936faa3d8p+0", hexf!"-0x1.4b237da2025fap-54",
    hexf!"0x1.004dadb113dap+0", hexf!"-0x1.5e00e62d6b30ep-56", hexf!"0x1.0058c86da1c0ap+0",
    hexf!"0x1.a1d6cedbb948p-54", hexf!"0x1.0063e3a559473p+0", hexf!"-0x1.4acf197a00142p-54",
    hexf!"0x1.006eff583fc3dp+0", hexf!"-0x1.eaf2ea42391a6p-57", hexf!"0x1.007a1b865a8cap+0",
    hexf!"0x1.da93f90835f76p-56", hexf!"0x1.0085382faef83p+0", hexf!"-0x1.6a79084ab093cp-55",
    hexf!"0x1.00905554425d4p+0", hexf!"0x1.86364f8fbe8f8p-54", hexf!"0x1.009b72f41a12bp+0",
    hexf!"-0x1.82e8e14e3110ep-55", hexf!"0x1.00a6910f3b6fdp+0", hexf!"-0x1.4f6b2a7609f72p-55",
    hexf!"0x1.00b1afa5abcbfp+0", hexf!"-0x1.e1a258ea8f71ap-56", hexf!"0x1.00bcceb7707ecp+0",
    hexf!"0x1.4362ca5bc26f2p-56", hexf!"0x1.00c7ee448ee02p+0", hexf!"0x1.095a56c919d02p-54",
    hexf!"0x1.00d30e4d0c483p+0", hexf!"-0x1.406ac4e81a646p-57", hexf!"0x1.00de2ed0ee0f5p+0",
    hexf!"0x1.b5a6902767e08p-54", hexf!"0x1.00e94fd0398ep+0", hexf!"-0x1.91b206085932p-54",
    hexf!"0x1.00f4714af41d3p+0", hexf!"0x1.427068ab22306p-55", hexf!"0x1.00ff93412315cp+0",
    hexf!"0x1.c1d0660524e08p-54", hexf!"0x1.010ab5b2cbd11p+0", hexf!"-0x1.e7bdfb3204be8p-54",
    hexf!"0x1.0115d89ff3a8bp+0", hexf!"0x1.843aa8b9cbbc6p-55", hexf!"0x1.0120fc089ff63p+0",
    hexf!"-0x1.34104ee7edae8p-56", hexf!"0x1.012c1fecd613bp+0", hexf!"-0x1.2b6aeb6176892p-56",
    hexf!"0x1.0137444c9b5b5p+0", hexf!"0x1.a8cd33b8a1bb2p-56", hexf!"0x1.01426927f5278p+0",
    hexf!"0x1.2edc08e5da99ap-56", hexf!"0x1.014d8e7ee8d2fp+0", hexf!"0x1.57ba2dc7e0c72p-55",
    hexf!"0x1.0158b4517bb88p+0", hexf!"0x1.b61299ab8cdb8p-54", hexf!"0x1.0163da9fb3335p+0",
    hexf!"-0x1.90565902c5f44p-54", hexf!"0x1.016f0169949edp+0", hexf!"0x1.70fc41c5c2d54p-55",
    hexf!"0x1.017a28af25567p+0", hexf!"0x1.4b9a6e145d76cp-54", hexf!"0x1.018550706ab62p+0",
    hexf!"-0x1.008eff5142bfap-56", hexf!"0x1.019078ad6a19fp+0", hexf!"-0x1.77669f033c7dep-54",
    hexf!"0x1.019ba16628de2p+0", hexf!"-0x1.09bb78eeead0ap-54", hexf!"0x1.01a6ca9aac5f3p+0",
    hexf!"0x1.371231477ece6p-54", hexf!"0x1.01b1f44af9f9ep+0", hexf!"0x1.5e7626621eb5ap-56",
    hexf!"0x1.01bd1e77170b4p+0", hexf!"-0x1.bc72b100828a4p-54", hexf!"0x1.01c8491f08f08p+0",
    hexf!"-0x1.ce39cbbab8bbep-57", hexf!"0x1.01d37442d507p+0", hexf!"0x1.16996709da2e2p-55",
    hexf!"0x1.01de9fe280ac8p+0", hexf!"-0x1.c11f5239bf536p-55", hexf!"0x1.01e9cbfe113efp+0",
    hexf!"0x1.e1d4eb5edc6b4p-55", hexf!"0x1.01f4f8958c1c6p+0", hexf!"-0x1.afb99946ee3fp-54",
    hexf!"0x1.020025a8f6a35p+0", hexf!"-0x1.8f06d8a148a32p-54", hexf!"0x1.020b533856324p+0",
    hexf!"-0x1.2bf310fc54eb6p-55", hexf!"0x1.02168143b0281p+0", hexf!"-0x1.c95a035eb4176p-54",
    hexf!"0x1.0221afcb09e3ep+0", hexf!"-0x1.491793e46834cp-54", hexf!"0x1.022cdece68c4fp+0",
    hexf!"-0x1.3e8d0d9c4909p-56", hexf!"0x1.02380e4dd22adp+0", hexf!"-0x1.314aa16278aa4p-54",
    hexf!"0x1.02433e494b755p+0", hexf!"0x1.48daf888e965p-55", hexf!"0x1.024e6ec0da046p+0",
    hexf!"0x1.56dc8046821f4p-55", hexf!"0x1.02599fb483385p+0", hexf!"0x1.45b42356b9d46p-54",
    hexf!"0x1.0264d1244c719p+0", hexf!"-0x1.082ef51b61d7ep-56", hexf!"0x1.027003103b10ep+0",
    hexf!"0x1.2106ed0920a34p-56", hexf!"0x1.027b357854772p+0", hexf!"-0x1.fd4cf26ea5d0ep-54",
    hexf!"0x1.0286685c9e059p+0", hexf!"-0x1.09f8775e78084p-54", hexf!"0x1.02919bbd1d1d8p+0",
    hexf!"0x1.64cbba902ca28p-58", hexf!"0x1.029ccf99d720ap+0", hexf!"0x1.4383ef231d206p-54",
    hexf!"0x1.02a803f2d170dp+0", hexf!"0x1.4a47a505b3a46p-54", hexf!"0x1.02b338c811703p+0",
    hexf!"0x1.e47120223468p-54", hexf!"0x1.02be6e199c811p+0"]⟩

/-- Double-double coefficients of the accurate path. -/
@[expose] public def cd : FloatArray := ⟨#[
    hexf!"0x1.62e42fefa39efp-13", hexf!"0x1.abc9e3b39873ep-68", hexf!"0x1.ebfbdff82c58fp-27",
    hexf!"-0x1.5e43a53e4495p-81", hexf!"0x1.c6b08d704a0cp-41", hexf!"-0x1.d3a15710d3d83p-95",
    hexf!"0x1.3b2ab6fba4e77p-55", hexf!"0x1.4dd5d2a5e025ap-110", hexf!"0x1.5d87fe7a66459p-70",
    hexf!"-0x1.dc47e47beb9ddp-124", hexf!"0x1.430912f9fb79dp-85", hexf!"-0x1.4fcd51fcb764p-139"]⟩

/-- Coefficients of the fast path. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.62e42fefa39efp-13", hexf!"0x1.ebfbdff82c58fp-27", hexf!"0x1.c6b08d73b3e01p-41",
    hexf!"0x1.3b2ab6fdda001p-55"]⟩

/-- Final correction for the exceptional inputs (`as_exp2_database`). -/
@[expose] public def database (x f : Float) : Float :=
  match db.idxOf? x.toBits with
  | none => f
  | some m =>
    let m := m.toUInt64
    let s2 : UInt64 := if m >>> 5 == 0 then 0x3b216fbd5fd7665f else 0x34c797
    let k : UInt64 := 8677191773140
    let p := (s2 >>> ((m * 2) &&& 63)) &&& 3
    let jf := f.toBits
    let dy := Float.ofBits (((0x3c90 : UInt64) ||| ((k >>> m) <<< 15)) <<< 48)
    if ((jf - 1) &&& 3) == p then Float.ofBits (jf - 1) + dy
    else if (jf &&& 3) == p then f + dy
    else if ((jf + 1) &&& 3) == p then Float.ofBits (jf + 1) + dy
    else f

/-- Horner evaluation of a polynomial with double-double coefficients at a double point, with
the additions as in the C code (`polydd` in `exp2.c`). -/
@[expose, inline] public def poly (x : Float) (c : FloatArray) (n : Nat) : Float × Float :=
  loop (n - 1) c[2 * (n - 1)]! c[2 * (n - 1) + 1]!
where
  /-- Horner loop over coefficients `i - 1, …, 0`. -/
  loop : Nat → Float → Float → Float × Float
  | 0, ch, cl => (ch, cl)
  | i + 1, ch, cl =>
    let (ch, cl) := mulDDD ch cl x
    let th := ch + c[2 * i]!
    let tl := (c[2 * i]! - th) + ch
    loop i th (cl + (tl + c[2 * i + 1]!))

/-- Clears the sign and exponent fields (`as_todenormal`). -/
@[expose, inline] public def toDenormal (x : Float) : Float :=
  Float.ofBits (x.toBits &&& 0x000fffffffffffff)

/-- Range reduction: `(z, k, ie, th, tl)` with `k = round (4096 * x)`, `z = 4096 * x - k`,
`ie = k / 4096` and `th + tl ≈ 2 ^ ((k % 4096) / 4096)`. -/
@[expose, inline] public def reduce (x : Float) : Float × Int64 × Int64 × Float × Float :=
  let sx := 4096.0 * x
  let (fx, k) := roundEvenInt sx
  let i1 := (k &&& 0x3f).toUInt64.toNat
  let i0 := ((k >>> 6) &&& 0x3f).toUInt64.toNat
  let (th, tl) := mulDD t0[2 * i0 + 1]! t0[2 * i0]! t1[2 * i1 + 1]! t1[2 * i1]!
  (sx - fx, k, k >>> 12, th, tl)

/-- Accurate path (`as_exp2_accurate`). -/
@[expose] public def accurate (x : Float) : Float :=
  let iu := x.toBits
  let (z, k, ie, th, tl) := reduce x
  let (fh, fl) := poly z cd 6
  let (fh, fl) := mulDDD fh fl z
  if iu ≤ 0xc08ff00000000000 then -- x ≥ -1022
    if hexf!"-0x1.71547652b82fep-54" ≤ x && x ≤ hexf!"0x1.71547652b82fdp-53" then
      Float.fma x 0.5 1.0
    else
      let (fh, fl) :=
        if k &&& 0xfff == 0 then -- 4096 * x rounds to 4096 * integer
          let (fh, e) := fastTwoSum th fh
          let (fl, e) := fastTwoSum e fl
          let lu := fl.toBits
          let fl :=
            if lu &&& 0x000fffffffffffff == 0 then -- fl is a power of 2
              let d := ((lu ^^^ e.toBits).toInt64 >>> 63) * 2 + 1
              Float.ofBits (lu + d.toUInt64)
            else fl
          (fh, fl)
        else
          let (fh, fl) := mulDD fh fl th tl
          fastSum th tl fh fl
      let (fh, fl) := fastTwoSum fh fl
      let d := (fl.toBits + 2) &&& 0x000fffffffffffff
      ldexp (if d ≤ 2 then database x fh else fh) ie
  else
    let (fh, fl) := mulDD fh fl th tl
    let (fh, fl) := fastSum th tl fh fl
    let (fh, e) := fastTwoSum (Float.ofBits ((1 - ie).toUInt64 <<< 52)) fh
    toDenormal (fh + (fl + e))

end CRMath.Exp2

open CRMath CRMath.Exp2 DoubleDouble in
/-- `2 ^ x`, correctly rounded to nearest even. `exp2 (-∞) = +0` and `exp2 ∞ = ∞`. Port of
CORE-MATH's `cr_exp2`. -/
@[expose] public def Float.crExp2 (x : Float) : Float :=
  let iu := x.toBits
  let ax := iu <<< 1
  if ax == 0 then 1.0
  else if ax > 0xffe0000000000000 then x + x -- NaN
  else if ax == 0xffe0000000000000 then if iu >>> 63 != 0 then 0.0 else x -- ±∞
  else if ax ≥ 0x8120000000000000 && iu >>> 63 == 0 then hexf!"0x1p1023" * x -- x ≥ 1024
  else if iu ≥ 0xc090cc0000000000 then hexf!"0x1p-1022" * hexf!"0x1p-1022" -- x ≤ -1075
  else if ax ≤ 0x792e2a8eca5705fc then
    1.0 + Float.ofBits ((0x3c90000000000000 : UInt64) ||| (iu &&& 0x8000000000000000)) -- ±2^-54
  else
  let m := iu <<< 12
  let ex := (ax >>> 53) - 0x3ff
  let frac := (ex >>> 63) ||| (m <<< (ex &&& 63))
  let (z, _, ie, th, tl) := reduce x
  let z2 := z * z
  let fl := (th * z) * ((c[0]! + z * c[1]!) + z2 * (c[2]! + z * c[3]!)) + tl
  let eps := hexf!"0x1.fdp-63"
  if iu ≤ 0xc08ff00000000000 then -- x ≥ -1022
    if frac != 0 then
      let ub := th + (fl + eps)
      let lb := th + (fl - eps)
      if ub != lb then accurate x else ldexp lb ie
    else ldexp th ie
  else -- subnormal results
    let (fh, e) := fastTwoSum (Float.ofBits ((1 - ie).toUInt64 <<< 52)) th
    let fl := fl + e
    if frac != 0 then
      let ub := fh + (fl + eps)
      let lb := fh + (fl - eps)
      if ub != lb then accurate x else toDenormal lb
    else toDenormal fh
