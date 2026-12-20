/-
Copyright (c) 2023 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Float32.Asinh

/-!
# Correctly rounded `acosh` for `Float32`

Port of CORE-MATH's `cr_acoshf` (`src/binary32/acosh/acoshf.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.
The logarithm step and its tables are the same as in `cr_asinhf`, so they are taken from
`CRMath.Asinhf`.
-/

namespace CRMath.Acoshf

/-- Coefficients for `1 < x ≤ 0x1.33b646p+0`, in `z = x - 1`. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"-0x1.555555555491ep-4", hexf!"0x1.333333319c2p-6", hexf!"-0x1.6db6da26e5e0ep-8",
    hexf!"0x1.f1c698b7100cep-10", hexf!"-0x1.6e7ca9e152dc2p-11", hexf!"0x1.1b4cf187158bdp-12",
    hexf!"-0x1.b5137f11a88e5p-14", hexf!"0x1.056c6c57152b2p-15"]⟩

end CRMath.Acoshf

open CRMath CRMath.Acoshf in
/-- `acosh x`, correctly rounded to nearest even. `acosh 1 = +0`, `acosh ∞ = ∞`, and `acosh x` is
NaN for `x < 1`. Port of CORE-MATH's `cr_acoshf`. -/
@[expose] public def Float32.crAcosh (x : Float32) : Float32 :=
  let tu := x.toBits
  if tu ≤ 0x3f800000 || tu ≥ 0x7f800000 then -- `as_special`
    if tu == 0x3f800000 then 0.0
    else if tu <<< 1 > 0xff000000 then x + x -- NaN
    else if tu == 0x7f800000 then x -- +∞
    else 0.0 / 0.0
  else if tu ≤ 0x3f99db23 then -- x ≤ 0x1.33b646p+0
    let z := widen (x - 1.0)
    let a := (2.0 * z).sqrt
    let z2 := z * z
    let z4 := z2 * z2
    let f := ((c[0]! + z * c[1]!) + z2 * (c[2]! + z * c[3]!)) +
      z4 * ((c[4]! + z * c[5]!) + z2 * (c[6]! + z * c[7]!))
    narrow (a + (a * z) * f)
  else
    let xd := widen x
    let x2 := xd * xd
    narrow (Asinhf.logPart (xd + (x2 - 1.0).sqrt))
