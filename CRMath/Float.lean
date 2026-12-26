/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRMath.Float.Acos
public import CRMath.Float.Acosh
public import CRMath.Float.Asin
public import CRMath.Float.Asinh
public import CRMath.Float.Atan
public import CRMath.Float.Atan2
public import CRMath.Float.Atanh
public import CRMath.Float.Cbrt
public import CRMath.Float.Cos
public import CRMath.Float.Cosh
public import CRMath.Float.Exp
public import CRMath.Float.Exp2
public import CRMath.Float.Expm1
public import CRMath.Float.Hypot
public import CRMath.Float.Log
public import CRMath.Float.Log10
public import CRMath.Float.Log1p
public import CRMath.Float.Log2
public import CRMath.Float.Pow
public import CRMath.Float.Sin
public import CRMath.Float.Sincos
public import CRMath.Float.Sinh
public import CRMath.Float.Tan
public import CRMath.Float.Tanh

/-!
# Correctly rounded functions for `Float`

Imports every `Float.cr*` function. Use `CRMath` to import both `Float` and `Float32`.

Only the `Float.cr*` functions are API. The imported modules also contain tables and helpers, in
the `CRMath` namespace, which are internal and may change in any release.
-/
