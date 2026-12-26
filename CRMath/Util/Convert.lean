/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Batteries.Data.Float.Bits
public import Batteries.Data.Float.Convert

/-!
# Conversion helpers

The `Float32` ↔ `Float` conversions are `widen` and `narrow`. Their logical models are
`Float32.toFloatExact` and `Float.toFloat32RN` from Batteries, which, unlike core's casts, unfold in
the kernel. Those work bit by bit, which makes them several times slower than a C cast, so the
compiled code uses core's `Float32.toFloat` and `Float.toFloat32` (the C casts) instead.

The two agree on every input: both are the IEEE 754 `convertFormat` operations with rounding to
nearest, ties to even, and they differ only in the payload of a NaN result, which `toBits` does not
expose because it maps every NaN to the canonical one.

This module is internal to CRMath and not part of its API. Its declarations are public only so that
the kernel can unfold the `cr*` functions, and they may change in any release.
-/

namespace CRMath

/-- Exact conversion from `Float32` to `Float`. Its logical model is `Float32.toFloatExact`, and it
compiles to the C cast `(double)x`. -/
@[expose, implemented_by Float32.toFloat]
public def widen (x : Float32) : Float := x.toFloatExact

/-- Conversion from `Float` to `Float32`, rounding to nearest with ties to even. Its logical model
is `Float.toFloat32RN`, and it compiles to the C cast `(float)x`. -/
@[expose, implemented_by Float.toFloat32]
public def narrow (x : Float) : Float32 := x.toFloat32RN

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
