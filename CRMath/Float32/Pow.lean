/-
Copyright (c) 2022-2026 Alexei Sibidanov and Paul Zimmermann. Lean port (c) 2026 François G.
Dorais. Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import CRMath.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble

/-!
# Correctly rounded `pow` for `Float32`

Port of CORE-MATH's `cr_powf` (`src/binary32/pow/powf.c`, commit 97a2730) by Alexei Sibidanov
and Paul Zimmermann. Only round-to-nearest-even is supported, and errno/exception flags are not
modeled. Lean has no signaling NaNs, so `pow 1 sNaN` and `pow sNaN 0` are `1` here (C returns
NaN).
-/

namespace CRMath.Powf

/-- `ix[j] ≈ 1 / (1 + j / 32)` (`ix`). -/
@[expose] public def ix : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.f07c1f07cp-1", hexf!"0x1.e1e1e1e1ep-1",
    hexf!"0x1.d41d41d42p-1", hexf!"0x1.c71c71c72p-1", hexf!"0x1.bacf914c2p-1",
    hexf!"0x1.af286bca2p-1", hexf!"0x1.a41a41a42p-1", hexf!"0x1.99999999ap-1",
    hexf!"0x1.8f9c18f9cp-1", hexf!"0x1.861861862p-1", hexf!"0x1.7d05f417dp-1",
    hexf!"0x1.745d1745dp-1", hexf!"0x1.6c16c16c1p-1", hexf!"0x1.642c8590bp-1",
    hexf!"0x1.5c9882b93p-1", hexf!"0x1.555555555p-1", hexf!"0x1.4e5e0a72fp-1",
    hexf!"0x1.47ae147aep-1", hexf!"0x1.414141414p-1", hexf!"0x1.3b13b13b1p-1",
    hexf!"0x1.3521cfb2bp-1", hexf!"0x1.2f684bda1p-1", hexf!"0x1.29e4129e4p-1",
    hexf!"0x1.249249249p-1", hexf!"0x1.1f7047dc1p-1", hexf!"0x1.1a7b9611ap-1",
    hexf!"0x1.15b1e5f75p-1", hexf!"0x1.111111111p-1", hexf!"0x1.0c9714fbdp-1",
    hexf!"0x1.084210842p-1", hexf!"0x1.041041041p-1", hexf!"0x1p-1"]⟩

/-- `lix[j] = {h, l}` with `h + l ≈ -log2 ix[j]`, offset by `-1` for `j > 13` (`lix`). -/
@[expose] public def lix : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"-0x1.6cp-5",
    hexf!"0x1.4b229b87f3f89p-15", hexf!"-0x1.66p-4", hexf!"-0x1.fb7d654235799p-15",
    hexf!"-0x1.08p-3", hexf!"-0x1.8b119b2c9c87bp-12", hexf!"-0x1.5cp-3",
    hexf!"-0x1.a39fa6533294dp-19", hexf!"-0x1.acp-3", hexf!"-0x1.ebc5b663dd4b8p-12",
    hexf!"-0x1.fcp-3", hexf!"0x1.f4a37fe0fa46fp-14", hexf!"-0x1.24p-2",
    hexf!"-0x1.01eac33103e6bp-12", hexf!"-0x1.4ap-2", hexf!"0x1.61ed0d15725ep-12",
    hexf!"-0x1.6ep-2", hexf!"-0x1.10e6ceb499ba9p-13", hexf!"-0x1.92p-2",
    hexf!"0x1.115db8ada837dp-12", hexf!"-0x1.b4p-2", hexf!"-0x1.fafdce266d7aep-12",
    hexf!"-0x1.d6p-2", hexf!"-0x1.d4f80cd19906fp-12", hexf!"-0x1.f8p-2",
    hexf!"0x1.5ea5ccd0a7396p-12", hexf!"0x1.e8p-2", hexf!"-0x1.0500d67fe62ebp-13",
    hexf!"0x1.c8p-2", hexf!"0x1.9dc2d41aa4626p-14", hexf!"0x1.a8p-2",
    hexf!"0x1.ff2e2ff321344p-11", hexf!"0x1.8ap-2", hexf!"0x1.130157f4c3a3ep-11",
    hexf!"0x1.6cp-2", hexf!"0x1.61ed0cad929ccp-11", hexf!"0x1.5p-2",
    hexf!"-0x1.2089a632d7949p-11", hexf!"0x1.32p-2", hexf!"0x1.7fdc6dfb2d21ap-11",
    hexf!"0x1.16p-2", hexf!"0x1.380a6c36088f3p-11", hexf!"0x1.f6p-3",
    hexf!"-0x1.3ab7dc7ba81acp-18", hexf!"0x1.cp-3", hexf!"-0x1.cc2c0061ef1a2p-14",
    hexf!"0x1.8ap-3", hexf!"0x1.130157c97bbep-12", hexf!"0x1.56p-3",
    hexf!"0x1.ee14ff34c4128p-14", hexf!"0x1.22p-3", hexf!"0x1.b5b854c4fde69p-12",
    hexf!"0x1.ep-4", hexf!"0x1.635d1df7cb0b5p-13", hexf!"0x1.7ep-4",
    hexf!"-0x1.3f6d2636c101ep-13", hexf!"0x1.1cp-4", hexf!"-0x1.33567f1b193a4p-14",
    hexf!"0x1.78p-5", hexf!"-0x1.8d66c5313a71dp-14", hexf!"0x1.74p-6",
    hexf!"0x1.f7430ee200ep-17", hexf!"0x0p+0", hexf!"0x0p+0"]⟩

/-- Polynomial for `log2 (1 + z) / z` in the fast path (`c`). -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.71547652b82fep+0", hexf!"-0x1.71547652b82fep-1", hexf!"0x1.ec709dc3a2d0bp-2",
    hexf!"-0x1.71547652bc4a9p-2", hexf!"0x1.2776c441b72ep-2", hexf!"-0x1.ec709bdf453ecp-3",
    hexf!"0x1.a6406efd4b877p-3", hexf!"-0x1.717d824a520f7p-3"]⟩

/-- Polynomial for `(2 ^ (h / 16) - 1) / h` in the fast path (`ce`). -/
@[expose] public def ce : FloatArray := ⟨#[
    hexf!"0x1.62e42fefa398bp-5", hexf!"0x1.ebfbdff84555ap-11", hexf!"0x1.c6b08d4ad86d3p-17",
    hexf!"0x1.3b2ad1b1716a2p-23", hexf!"0x1.5d7472718ce9dp-30", hexf!"0x1.4a1d7f457ac56p-37"]⟩

/-- `tb[j] = 2 ^ (j / 16)` (`tb`). -/
@[expose] public def tb : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.0b5586cf9890fp+0", hexf!"0x1.172b83c7d517bp+0",
    hexf!"0x1.2387a6e756238p+0", hexf!"0x1.306fe0a31b715p+0", hexf!"0x1.3dea64c123422p+0",
    hexf!"0x1.4bfdad5362a27p+0", hexf!"0x1.5ab07dd485429p+0", hexf!"0x1.6a09e667f3bcdp+0",
    hexf!"0x1.7a11473eb0187p+0", hexf!"0x1.8ace5422aa0dbp+0", hexf!"0x1.9c49182a3f09p+0",
    hexf!"0x1.ae89f995ad3adp+0", hexf!"0x1.c199bdd85529cp+0", hexf!"0x1.d5818dcfba487p+0",
    hexf!"0x1.ea4afa2a490dap+0"]⟩

/-- Double-double odd polynomial for `log2 ((1 + z) / (1 - z)) / z` in the accurate path (`ch`). -/
@[expose] public def ch : FloatArray := ⟨#[
    hexf!"0x1.71547652b82fep+1", hexf!"0x1.777d0ffda2b89p-55", hexf!"0x1.ec709dc3a03fdp-1",
    hexf!"0x1.d27f04ff73b3ap-55", hexf!"0x1.2776c50ef9bfep-1", hexf!"0x1.e4b514251d0ecp-55",
    hexf!"0x1.a61762a7aded9p-2", hexf!"0x1.de632dc7f6998p-57", hexf!"0x1.484b13d7c02aep-2",
    hexf!"0x1.a320ec342ddb3p-56", hexf!"0x1.0c9a84993fd48p-2", hexf!"-0x1.e6425ce9a74a4p-57",
    hexf!"0x1.c68f568d8beafp-3", hexf!"-0x1.03a175487feabp-57", hexf!"0x1.89f3b14657dfbp-3",
    hexf!"0x1.f04a3acf0bcf7p-57", hexf!"0x1.5b9ad2f2d12ap-3", hexf!"-0x1.68fdff6815a6fp-58",
    hexf!"0x1.3702165b88acbp-3", hexf!"0x1.45b052ace6c8ep-60", hexf!"0x1.1998f60f2f005p-3",
    hexf!"-0x1.79a94f62fb524p-57", hexf!"0x1.f9bc428e30809p-4", hexf!"-0x1.51f063387e47p-59",
    hexf!"0x1.1ac0ab871296ap-3", hexf!"0x1.2ba6a2e1a625bp-57"]⟩

/-- Double-double polynomial for `2 ^ x` in the accurate path (`ce`). -/
@[expose] public def ceAcc : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.f7d70599926c4p-98", hexf!"0x1.62e42fefa39efp-1",
    hexf!"0x1.abc9e3b39856bp-56", hexf!"0x1.ebfbdff82c58fp-3", hexf!"-0x1.5e43a540c283dp-57",
    hexf!"0x1.c6b08d704a0cp-5", hexf!"-0x1.d3316277451e6p-59", hexf!"0x1.3b2ab6fba4e77p-7",
    hexf!"0x1.4e66003ba7f85p-62", hexf!"0x1.5d87fe78a6731p-10", hexf!"0x1.07183d46a9697p-66",
    hexf!"0x1.430912f86c787p-13", hexf!"0x1.bc81afca4c93p-67", hexf!"0x1.ffcbfc588b0c7p-17",
    hexf!"-0x1.e63f6f0116f4cp-71", hexf!"0x1.62c0223a5c826p-20", hexf!"-0x1.30542d98ea4a5p-74",
    hexf!"0x1.b5253d395e7c6p-24", hexf!"-0x1.9285a132ce05ep-80", hexf!"0x1.e4cf5158b7b01p-28",
    hexf!"-0x1.9ac1facae1b88p-83", hexf!"0x1.e8cac7351a7a8p-32", hexf!"-0x1.4fb82adebd76bp-91",
    hexf!"0x1.c3bd65182746dp-36", hexf!"0x1.84ad0689d30ep-91", hexf!"0x1.8161931d765c3p-40",
    hexf!"-0x1.254c6535279cep-95", hexf!"0x1.314943a26c9e2p-44", hexf!"-0x1.f4f2fdc14fb82p-98",
    hexf!"0x1.c36e53b459602p-49", hexf!"0x1.f0d06a5a63c41p-103", hexf!"0x1.397637b3876a4p-53",
    hexf!"-0x1.5632c551ae458p-107", hexf!"0x1.98fbfefdddb51p-58", hexf!"-0x1.fd134923d52b4p-115"]⟩

/-- Product of two double-doubles (`muldd` of `powf.c`). -/
@[expose, inline] public def mulDD (xh xl ch cl : Float) : Float × Float :=
  let ahlh := ch * xl
  let alhh := cl * xh
  let ahhh := ch * xh
  let ahhl := Float.fma ch xh (-ahhh)
  let ahhl := ahhl + (alhh + ahlh)
  let h := ahhh + ahhl
  (h, (ahhh - h) + ahhl)

/-- Product of a double-double and a double (`mulddd` of `powf.c`). -/
@[expose, inline] public def mulDDD (xh xl ch : Float) : Float × Float :=
  let ahlh := ch * xl
  let ahhh := ch * xh
  let ahhl := Float.fma ch xh (-ahhh)
  let ahhl := ahhl + ahlh
  let h := ahhh + ahhl
  (h, (ahhh - h) + ahhl)

/-- Horner evaluation of a double-double polynomial of degree `n - 1` (`polydd` of `powf.c`). -/
@[expose] public def polyDD (xh xl : Float) (n : Nat) (c : FloatArray) : Float × Float :=
  loop (n - 1) c[2 * (n - 1)]! c[2 * (n - 1) + 1]!
where
  /-- Horner loop over coefficients `i - 1, …, 0`. -/
  loop : Nat → Float → Float → Float × Float
  | 0, ch, cl => (ch, cl)
  | i + 1, ch, cl =>
    let (ch, cl) := mulDD xh xl ch cl
    let th := ch + c[2 * i]!
    let tl := (c[2 * i]! - th) + ch
    loop i th (cl + (tl + c[2 * i + 1]!))

/-- Whether `y` is an integer (`isint`). -/
@[expose] public def isInt (y : Float32) : Bool :=
  let u := y.toBits
  let ey : Int32 := ((u >>> 23) &&& 0xff).toInt32 - 127
  let s := ey + 9
  if ey ≥ 0 then s ≥ 32 || u <<< s.toUInt32 == 0 else u <<< 1 == 0

/-- Whether `y` is an odd integer (`isodd`). -/
@[expose] public def isOdd (y : Float32) : Bool :=
  let u := y.toBits
  let ey : Int32 := ((u >>> 23) &&& 0xff).toInt32 - 127
  let s := ey + 9
  if ey < 0 then false
  else if s < 32 then u <<< s.toUInt32 == 0 && (u >>> (32 - s).toUInt32) &&& 1 != 0
  else s == 32 && u &&& 1 != 0

/-- `xmax[n]` is the largest odd `m` with `m ^ n < 2 ^ 24` (`xmax` in `is_exact`). -/
@[expose] public def xmax : Array UInt32 := #[0, 0xffffff, 4095, 255, 63, 27, 15, 9, 7, 5, 5, 3,
  3, 3, 3, 3]

/-- Number of trailing zeros of a nonzero `UInt32` (`__builtin_ctz`). -/
@[expose] public def ctz (m : UInt32) : UInt32 := (m &&& (0 - m)).toNat.log2.toUInt32

/-- Odd significand `m` and exponent `e` with `|x| = m 2 ^ e`, for nonzero `x`. -/
@[expose] public def oddSig (x : Float32) : UInt32 × Int32 :=
  let u := x.toBits
  let m := u &&& 0x7fffff
  let e : Int32 := ((u <<< 1) >>> 24).toInt32 - 0x96
  let (m, e) := if e ≥ -149 then (m ||| 0x800000, e) else (m, e + 1)
  let t := ctz m
  (m >>> t, e + t.toInt32)

/-- Number of significant bits of a nonzero `UInt32` (`32 - __builtin_clz`). -/
@[expose, inline] public def bitLen (m : UInt32) : Int32 := (m.toNat.log2 + 1).toInt32

/-- Whether `x ^ y` is exactly representable, for finite nonzero `x ≠ ±1` and finite `y ∉ {0, 1}`
(`is_exact`). -/
@[expose] public def isExact (x y : Float32) : Bool :=
  let v := x.toBits
  let w := y.toBits
  if v <<< 1 != 0x7f000000 && w <<< 16 != 0 then false
  else if v <<< 1 == 0x7f000000 then true
  else if y ≥ 0 && isInt y then
    let (m, e) := oddSig x
    if y == 0 || y == 1 then true
    else if m == 1 then
      let ye := y * narrow (e.toFloat)
      ye ≥ -149 && ye < 128
    else if y < 0 || 15 < y then false
    else
      -- `2 ≤ y ≤ 15` is an integer here
      let yi := (DoubleDouble.roundEvenInt (widen y)).2.toNatClampNeg
      if m > xmax[yi]! then false
      else
        let ez := e * yi.toInt32 + bitLen m
        if ez ≤ -149 || 128 < ez then false else e * yi.toInt32 ≥ -149
  else
    let (n, f) := oddSig y
    let (m, e) := oddSig x
    if y < 0 then
      if m != 1 then false
      else
        let ez? : Option Int32 :=
          if f ≥ 0 then
            some ((if e ≥ 0 then 0 - (e <<< f) else (0 - e) <<< f) * n.toInt32)
          else if (0 - f).toUInt32 > ctz e.toUInt32 then none
          else some (((0 - e) >>> (0 - f)) * n.toInt32)
        match ez? with
        | none => false
        | some ez => -149 ≤ ez && ez < 128
    else
      -- `y > 0` is not an integer, so `f < 0`
      match loop (0 - f).toNatClampNeg m e with
      | none => false
      | some (m, e) =>
        if m > 1 && (15 < n || m > xmax[n.toNat]!) then false
        else
          let my := (List.range (n.toNat - 1)).foldl (fun acc _ => acc * m) m
          -- `my = m ^ n` (`n ≥ 1`)
          let en := e * n.toInt32
          en ≥ -149 && en + bitLen my ≤ 128
where
  /-- Takes `k` square roots of `m 2 ^ e`, failing unless each one is exact. -/
  loop : Nat → UInt32 → Int32 → Option (UInt32 × Int32)
  | 0, m, e => some (m, e)
  | k + 1, m, e =>
    if e &&& 1 != 0 then none
    else
      let s := m.toNat.sqrt
      if s * s != m.toNat then none else loop k s.toUInt32 (e / 2)

/-- Accurate path (`as_powf_accurate2`). -/
@[expose] public def accurate (x0 y0 : Float32) (exact : Bool) : Float32 :=
  let y := widen y0
  let u := (widen x0).toBits
  let e : Int64 := ((u >>> 52) &&& 0x7ff).toInt64 - 0x3ff
  let xsgn := u >>> 63 != 0
  let t := u &&& 0xfffffffffffff
  let k := t > 0x6a09e667f3bcd
  let e := if k then e + 1 else e
  let x := Float.ofBits (t ||| ((0x3ff : UInt64) <<< 52))
  let o := if k then hexf!"0x1p1" else hexf!"0x1p0"
  let xm := x - o
  let xp := x + o
  let zh := xm / xp
  let zl := Float.fma zh (-xp) xm / xp
  let (z2h, z2l) := mulDD zh zl zh zl
  let (z2h, z2l) := polyDD z2h z2l 13 ch
  let (zh, zl) := mulDD zh zl z2h z2l
  let (zh, zl) := mulDDD zh zl y
  let ey := e.toFloat * y
  let eh := ey + zh
  let el := ((ey - eh) + zh) + zl
  let (ee, ei) := DoubleDouble.roundEvenInt eh
  let eh := eh - ee
  let (eh, el) := polyDD eh el 18 ceAcc
  let r := Float.ofBits ((0x3ff + ei).toUInt64 <<< 52)
  let lh := eh.toBits
  let eh :=
    if ((!exact && lh &&& 0xfffffff == 0) || (exact && (lh + 1) &&& 0xfffffff ≤ 2)) &&
        el.abs > hexf!"0x1p-91" then
      Float.ofBits (if el < hexf!"0x0p0" then lh - 1 else lh + 1)
    else eh
  let eh := eh * r
  let eh := if xsgn && isOdd y0 then -eh else eh
  narrow eh

/-- Main path for finite `x ≠ 0, ±1` and finite `y ∉ {0, 1}`; `xsgn` says that `x < 0`. -/
@[expose] public def main (x0 y0 : Float32) (xsgn : Bool) : Float32 :=
  let u := (widen x0).toBits
  let m := u &&& 0xfffffffffffff
  let e : Int64 := ((u >>> 52) &&& 0x7ff).toInt64 - 0x3ff
  let j := ((m + ((1 : UInt64) <<< 46)) >>> 47).toNat
  let e := if j > 13 then e + 1 else e
  let xd := Float.ofBits (m ||| ((0x3ff : UInt64) <<< 52))
  let z := Float.fma xd ix[j]! hexf!"-0x1p0"
  let z2 := z * z
  let z4 := z2 * z2
  let c6 := c[6]! + z * c[7]!
  let c4 := c[4]! + z * c[5]!
  let c2 := c[2]! + z * c[3]!
  let c0 := c[0]! + z * c[1]!
  let c0 := c0 + z2 * c2
  let c4 := c4 + z2 * c6
  let c0 := c0 + z4 * c4
  let l := z * c0 - lix[2 * j + 1]!
  let y := widen y0 * hexf!"0x1p4"
  let zt := (e.toFloat - lix[2 * j]!) * y
  let z := l * y + zt
  if z > hexf!"0x1p11" then
    if isOdd y0 then CRMath.copySign32 hexf32!"0x1p127" x0 * hexf32!"0x1p127"
    else hexf32!"0x1p127" * hexf32!"0x1p127"
  else if z < hexf!"-0x1.2cp11" then
    if isOdd y0 then CRMath.copySign32 hexf32!"0x1p-126" x0 * hexf32!"0x1p-126"
    else hexf32!"0x1p-126" * hexf32!"0x1p-126"
  else if z.abs < hexf!"0x1p-26" then narrow (hexf!"0x1p0" + z)
  else
    -- `ia = ⌊z⌋`
    let (ia, il) := DoubleDouble.roundEvenInt z
    -- branch-free `if ia > z then (ia - 1, il - 1)`: `z - ia` is exact, and negative iff `ia > z`
    let d := (z - ia).toBits >>> 63
    let ia := ia - d.toFloat
    let il := il - d.toInt64
    let h := Float.fma l y (zt - ia)
    let jl := il &&& 0xf
    let el := (il - jl) >>> 4
    let s := tb[jl.toUInt64.toNat]! * Float.ofBits ((el + 0x3ff).toUInt64 <<< 52)
    let h2 := h * h
    let c0 := ce[0]! + h * ce[1]!
    let c2 := ce[2]! + h * ce[3]!
    let c4 := ce[4]! + h * ce[5]!
    let c0 := c0 + h2 * (c2 + h2 * c4)
    let w := s * h
    let rr := s + w * c0
    let off : UInt64 := 468
    if (rr.toBits + off) &&& 0xfffffff ≤ 2 * off then accurate x0 y0 (isExact x0 y0)
    else narrow (if xsgn && isOdd y0 then -rr else rr)

end CRMath.Powf

open CRMath CRMath.Powf in
/-- `x ^ y`, correctly rounded to nearest even. Special cases are those of C (C99 Annex F):
`pow x (±0) = 1` and `pow 1 y = 1` for all `x` and `y`, NaN included; `pow (-1) (±∞) = 1`; `pow x y`
is NaN for negative `x` and finite non-integer `y`; `pow (±0) y` is `±∞` for a negative odd integer
`y` and `∞` for other negative `y`. Port of CORE-MATH's `cr_powf`. -/
@[expose] public def Float32.crPow (x y : Float32) : Float32 :=
  let tx := (widen x).toBits
  let ty := (widen y).toBits
  let inf2 : UInt64 := (0x7ff : UInt64) <<< 53
  if tx <<< 1 == (0x3ff : UInt64) <<< 53 then -- x = ±1
    if tx >>> 63 != 0 then
      if ty <<< 1 > inf2 then y + y
      else if isInt y then (if isOdd y then x else -x)
      else (x - x) / (x - x)
    else x
  else if ty <<< 1 == 0 then 1.0 -- y = ±0
  else if ty == (0x3ff : UInt64) <<< 52 then x -- y = 1
  else if ty <<< 1 ≥ inf2 then -- y = ±∞ or NaN
    if tx <<< 1 > inf2 then x + y
    else if ty <<< 1 == inf2 then
      if (tx <<< 1 < (0x3ff : UInt64) <<< 53) != (ty >>> 63 != 0) then 0.0 else 1.0 / 0.0
    else x + y
  else if tx ≥ (0x7ff : UInt64) <<< 52 && (tx <<< 1 == inf2) then -- x = ±∞
    let x := if isOdd y then x else x.abs
    if ty >>> 63 != 0 then 1 / x else x
  else if tx ≥ (0x7ff : UInt64) <<< 52 && (tx <<< 1 > inf2) then x + x -- x = NaN
  else
    let xsgn := tx > (0x7ff : UInt64) <<< 52
    if xsgn && !isInt y && tx <<< 1 != 0 then (x - x) / (x - x)
    else if tx <<< 1 == 0 then -- x = ±0
      if ty >>> 63 != 0 then (if isOdd y then 1.0 / CRMath.copySign32 0.0 x else 1.0 / 0.0)
      else if isOdd y then CRMath.copySign32 1.0 x * 0.0 else 0.0
    else main x y xsgn
