/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


/-!
# Conversion helpers

The `Float32` ↔ `Float` conversions are `widen` and `narrow`. They are core's casts, which have a
logical model and compile to the C casts.
-/

namespace CRMath

/-- Exact conversion from `Float32` to `Float`. -/
@[expose, inline]
public def widen (x : Float32) : Float := x.toFloat

/-- Conversion from `Float` to `Float32`, rounding to nearest with ties to even. -/
@[expose, inline]
public def narrow (x : Float) : Float32 := x.toFloat32

/-- Special values of the logarithms on `Float32`: `±0 ↦ -∞`, `+∞ ↦ +∞`, NaN ↦ NaN, and
negative ↦ NaN (`as_special` in CORE-MATH's `logf`, `log2f` and `log10f`). -/
@[expose] public def logSpecial32 (x : Float32) : Float32 :=
  let ux := x.toBits
  let ax := ux <<< 1
  if ax == 0 then -1.0 / 0.0
  else if ux == 0x7f800000 then x
  else if ax > 0xff000000 then x + x
  else 0.0 / 0.0

end CRMath
