import CRMath.Util.Bits

/-!
# Bit helpers

`CRMath.log2u32` and `UInt32.log2` are both nondecreasing step functions with values in `[0, 31]`,
so they agree everywhere once they agree at `0` and at each `2 ^ k - 1` and `2 ^ k`. This is
checked by kernel reduction. The same goes for `CRMath.log2u64` and `UInt64.log2`, with values in
`[0, 63]`.
-/

example : (CRMath.log2u32 0, CRMath.log2u32 1) = ((0 : UInt32).log2, (1 : UInt32).log2) := by
  decide +kernel

example : (List.range 32).all (fun k =>
    let p : UInt32 := 1 <<< k.toUInt32
    CRMath.log2u32 p == p.log2 && CRMath.log2u32 (p - 1) == (p - 1).log2) := by
  decide +kernel

example : CRMath.log2u32 0xffffffff = (0xffffffff : UInt32).log2 := by
  decide +kernel

example : (CRMath.log2u64 0, CRMath.log2u64 1) = ((0 : UInt64).log2, (1 : UInt64).log2) := by
  decide +kernel

example : (List.range 64).all (fun k =>
    let p : UInt64 := 1 <<< k.toUInt64
    CRMath.log2u64 p == p.log2 && CRMath.log2u64 (p - 1) == (p - 1).log2) := by
  decide +kernel

example : CRMath.log2u64 0xffffffffffffffff = (0xffffffffffffffff : UInt64).log2 := by
  decide +kernel
