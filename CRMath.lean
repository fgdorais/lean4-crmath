/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRMath.Float
public import CRMath.Float32

/-!
# CRMath

Correctly rounded elementary functions for `Float` and `Float32`, ported from CORE-MATH: `Float.cr*`
and `Float32.cr*`, such as `Float.crExp` and `Float32.crAtan2`. Use `CRMath.Float` or
`CRMath.Float32` to import the functions of one type only. See the README for the list of functions
and how they are tested.

Only the `Float.cr*` and `Float32.cr*` functions are API. The modules `CRMath.Util.*` and all
declarations in the `CRMath` namespace are internal: they are public only so that the kernel can
unfold the functions, and they may change in any release.
-/
