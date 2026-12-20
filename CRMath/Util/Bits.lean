/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Bit helpers

Core's `UInt32.log2` compiles to a loop with one iteration per bit, which is far slower than the
`__builtin_clz` of the C code. `log2u32` computes the same value in five branch-free steps.
-/

namespace CRMath

/-- `⌊log₂ x⌋` for `x ≠ 0`, and `0` for `x = 0`; the same as `UInt32.log2`, in five steps. -/
@[expose, inline] public def log2u32 (x : UInt32) : UInt32 :=
  let r1 : UInt32 := if x ≥ 0x10000 then 16 else 0
  let x := x >>> r1
  let r2 : UInt32 := if x ≥ 0x100 then 8 else 0
  let x := x >>> r2
  let r3 : UInt32 := if x ≥ 0x10 then 4 else 0
  let x := x >>> r3
  let r4 : UInt32 := if x ≥ 4 then 2 else 0
  let x := x >>> r4
  let r5 : UInt32 := if x ≥ 2 then 1 else 0
  r1 + r2 + r3 + r4 + r5

end CRMath
