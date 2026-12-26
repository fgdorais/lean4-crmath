import CRMath.Util.U128

/-!
# 128-bit integers

Each operation of `CRMath.U128` is compared with the same operation on `Nat`, by kernel reduction, on
all pairs from a list of words near the 32-bit and 64-bit boundaries plus some random ones.
-/

namespace CRMathTest.U128

open CRMath

/-- Words with carries and borrows at the 32-bit and 64-bit boundaries, and random words. -/
def words : List UInt64 :=
  [0, 1, 0xffffffff, 0x100000000, 0x8000000000000000, 0xffffffff00000001, 0xffffffffffffffff,
   0x9e3779b97f4a7c15, 0x28be60db9391054a]

/-- Pairs of `words`. -/
def values : List U128 := words.flatMap fun h => words.map fun l => ⟨h, l⟩

/-- Fewer values, for the tests on pairs of `U128`s. -/
def some : List U128 := values.zipIdx.filterMap fun (a, i) => if i % 4 == 0 then .some a else none

/-- `f` holds on all pairs from `some`. -/
def onPairs (f : U128 → U128 → Bool) : Bool := some.all fun a => some.all fun b => f a b

example : words.all (fun a => words.all fun b =>
    (UInt64.mulHi a b).toNat == a.toNat * b.toNat / 2 ^ 64 &&
    (U128.mul64 a b).toNat == a.toNat * b.toNat) := by
  decide +kernel

example : words.all (fun a => words.all fun b => words.all fun c =>
    (U128.mulAdd64 a b c).toNat == a.toNat * b.toNat + c.toNat) := by
  decide +kernel

example : values.all (fun a => (U128.ofNat a.toNat).toNat == a.toNat &&
    a.toNat == a.hi.toNat * 2 ^ 64 + a.lo.toNat) := by
  decide +kernel

example : onPairs (fun a b => (a + b).toNat == (a.toNat + b.toNat) % 2 ^ 128) := by
  decide +kernel

example : onPairs (fun a b => (a - b).toNat == (a.toNat + 2 ^ 128 - b.toNat) % 2 ^ 128) := by
  decide +kernel

example : onPairs (fun a b => a.lt b == decide (a.toNat < b.toNat)) := by
  decide +kernel

example : onPairs (fun a b => (a.mulHigh b).toNat ==
    a.hi.toNat * b.hi.toNat + a.hi.toNat * b.lo.toNat / 2 ^ 64 +
      a.lo.toNat * b.hi.toNat / 2 ^ 64) := by
  decide +kernel

example : values.all (fun a => words.all fun b =>
    (a.add64 b).toNat == (a.toNat + b.toNat) % 2 ^ 128 &&
    (a.mulLow b).toNat == a.toNat * b.toNat % 2 ^ 128) := by
  decide +kernel

example : some.all (fun a => (List.range 128).all fun n =>
    (a <<< n.toUInt64).toNat == a.toNat * 2 ^ n % 2 ^ 128 &&
    (a >>> n.toUInt64).toNat == a.toNat / 2 ^ n) := by
  decide +kernel

end CRMathTest.U128
