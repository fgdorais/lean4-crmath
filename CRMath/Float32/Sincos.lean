/-
Copyright (c) 2024-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Float32.Sin

/-!
# Correctly rounded `sincos` for `Float32`

Port of CORE-MATH's `cr_sincosf` (`src/binary32/sincos/sincosf.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The argument reductions, the polynomials `a` and `b` and the table `tb` are those of
`Float32.crSin` (`sincosf.c` has the same code). The C function stores its two results through
pointers; here they are returned as a pair. `Float32.crSincos` is inlined, so that a caller that
uses the two results directly doesn't allocate the pair.
-/

namespace CRMath.Sincosf

/-- Exceptional cases `{|x|, sh, sl, ch, cl}` of `cr_sincosf` (`st` of `as_sincosf_database`). -/
@[expose] public def st : Array (UInt32 × Float32 × Float32 × Float32 × Float32) := #[
    (0x46199998, hexf32!"-0x1.63f4bap-2", hexf32!"-0x1p-27",
      hexf32!"-0x1.e01216p-1", hexf32!"-0x1p-26"),
    (0x3f3adc51, hexf32!"0x1.55688ap-1", hexf32!"-0x1p-26",
      hexf32!"0x1.7d8e1ep-1", hexf32!"0x1p-26"),
    (0x3fa7832a, hexf32!"0x1.ee836cp-1", hexf32!"-0x1p-26",
      hexf32!"0x1.09558p-2", hexf32!"-0x1p-27"),
    (0x4116cbe4, hexf32!"-0x1.99bc5ap-26", hexf32!"-0x1p-51",
      hexf32!"-0x1p+0", hexf32!"0x1p-25"),
    (0x4096cbe4, hexf32!"-0x1p+0", hexf32!"0x1p-25",
      hexf32!"0x1.99bc5cp-27", hexf32!"-0x1p-52"),
    (0x5922aa80, hexf32!"-0x1.b0ea44p-1", hexf32!"0x1p-26",
      hexf32!"0x1.115d7ep-1", hexf32!"-0x1p-26"),
    (0x5aa4542c, hexf32!"0x1.beac8cp-1", hexf32!"0x1p-26",
      hexf32!"0x1.f48148p-2", hexf32!"0x1p-27"),
    (0x5f18b878, hexf32!"0x1.5ac1eep-4", hexf32!"-0x1p-30",
      hexf32!"0x1.fe2976p-1", hexf32!"0x1p-26"),
    (0x6115cb11, hexf32!"-0x1.f983c2p-3", hexf32!"0x1p-28",
      hexf32!"0x1.f0285ep-1", hexf32!"-0x1p-26")]

/-- Correctly rounded results for the exceptional cases, else `s` and `c` rounded to binary32
(`as_sincosf_database`). -/
@[expose] public def database (x : Float32) (s c : Float) : Float32 × Float32 :=
  let ax := x.toBits &&& 0x7fffffff
  match st.find? (·.1 == ax) with
  | some (_, sh, sl, ch, cl) => (Sinf.addSign x sh sl, ch + cl)
  | none => (narrow s, narrow c)

/-- `cr_sincosf` for `|x| > 2 ^ 26`, NaN and infinities (`as_sincosf_big`). -/
@[expose] public def big (x : Float32) : Float32 × Float32 :=
  let u := x.toBits
  let ax := u <<< 1
  if ax ≥ 0xff000000 then -- NaN or ±∞
    if ax <<< 8 != 0 then (x + x, x + x) else (0.0 / 0.0, 0.0 / 0.0)
  else
    let (z, ia) := Sinf.rbig u 124
    let z2 := z * z
    let (aa, bb) := Sinf.ab z2
    let bb := bb * z
    let s0 := Sinf.tb[(ia &&& 31).toNat]!
    let c0 := Sinf.tb[((ia + 8) &&& 31).toNat]!
    let s := s0 + z * (aa * c0 - bb * s0)
    let c := c0 - z * (aa * s0 + bb * c0)
    let tail := (c.toBits + 6) &&& 0xfffffff
    if tail ≤ 12 then database x s c else (narrow s, narrow c)

/-- The two results from the reduced argument `z` and the table index `ia` (the last part of
`cr_sincosf`). -/
@[expose, inline] public def finish (z : Float) (ia : UInt32) : Float32 × Float32 :=
  let z2 := z * z
  let (aa, bb) := Sinf.ab z2
  let aa := aa * z
  let bb := bb * z2
  let s0 := Sinf.tb[(ia &&& 31).toNat]!
  let c0 := Sinf.tb[((ia + 8) &&& 31).toNat]!
  (narrow (s0 + (aa * c0 - bb * s0)), narrow (c0 - (aa * s0 + bb * c0)))

end CRMath.Sincosf

open CRMath CRMath.Sincosf in
/-- `(sin x, cos x)` (`x` in radians), each correctly rounded to nearest even: the same results as
`x.crSin` and `x.crCos`, with a single argument reduction. `±0` gives `(±0, 1)`; both results are
NaN at `±∞`. Port of CORE-MATH's `cr_sincosf`. -/
@[expose, inline] public def Float32.crSincos (x : Float32) : Float32 × Float32 :=
  let ax := x.toBits <<< 1
  if ax < 0x822d97c8 then -- |x| < 0x1.2d97c8p+3
    if ax < 0x73000000 then -- |x| < 0x1p-12
      if ax < 0x66000000 then -- |x| < 0x1p-25
        if ax == 0 then (x, 1.0) else (Float32.fma (-x) x.abs x, 1.0 - hexf32!"0x1p-25")
      else ((hexf32!"-0x1.555556p-3" * x) * (x * x) + x, (-0.5 * x) * x + 1.0)
    else if ax == 0x812d97c8 then database x 0.0 0.0
    else
      let (z, ia) := Sinf.rltl0 (widen x)
      finish z ia
  else if ax > 0x99000000 then big x -- |x| > 0x1p+26
  else if ax == 0x8c333330 then database x 0.0 0.0
  else
    let (z, ia) := Sinf.rltl (widen x)
    finish z ia
