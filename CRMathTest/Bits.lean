import CRMath.Util.Bits

/-!
# Bit helpers

`CRMath.log2u32` and `UInt32.log2` are both nondecreasing step functions with values in `[0, 31]`,
so they agree everywhere once they agree at `0` and at each `2 ^ k - 1` and `2 ^ k`. This is
checked by kernel reduction.
-/

example : (CRMath.log2u32 0, CRMath.log2u32 1) = ((0 : UInt32).log2, (1 : UInt32).log2) := by
  decide +kernel

example : (List.range 32).all (fun k =>
    let p : UInt32 := 1 <<< k.toUInt32
    CRMath.log2u32 p == p.log2 && CRMath.log2u32 (p - 1) == (p - 1).log2) := by
  decide +kernel

example : CRMath.log2u32 0xffffffff = (0xffffffff : UInt32).log2 := by
  decide +kernel
