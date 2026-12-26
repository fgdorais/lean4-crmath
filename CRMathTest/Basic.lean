import CRMath

/-!
# Test helpers
-/

namespace CRMathTest

/-- `true` if `f` maps each `(x, y)` pair of bit patterns as expected (NaNs match any NaN). -/
def check64 (f : Float → Float) (cases : Array (UInt64 × UInt64)) : Bool :=
  cases.all fun (x, y) =>
    let r := f (Float.ofBits x)
    r.toBits == y || (r.isNaN && (Float.ofBits y).isNaN)

/-- `true` if `f` maps each `(x, y)` pair of bit patterns as expected (NaNs match any NaN). -/
def check32 (f : Float32 → Float32) (cases : Array (UInt32 × UInt32)) : Bool :=
  cases.all fun (x, y) =>
    let r := f (Float32.ofBits x)
    r.toBits == y || (r.isNaN && (Float32.ofBits y).isNaN)

/-- `true` if `f` maps each `(x, y, z)` triple of bit patterns as expected (NaNs match any NaN). -/
def check64₂ (f : Float → Float → Float) (cases : Array (UInt64 × UInt64 × UInt64)) :
    Bool :=
  cases.all fun (x, y, z) =>
    let r := f (Float.ofBits x) (Float.ofBits y)
    r.toBits == z || (r.isNaN && (Float.ofBits z).isNaN)

/-- `true` if `f` maps each `(x, y, z)` triple of bit patterns as expected (NaNs match any NaN). -/
def check32₂ (f : Float32 → Float32 → Float32) (cases : Array (UInt32 × UInt32 × UInt32)) :
    Bool :=
  cases.all fun (x, y, z) =>
    let r := f (Float32.ofBits x) (Float32.ofBits y)
    r.toBits == z || (r.isNaN && (Float32.ofBits z).isNaN)

/-- `true` if `f` maps each `x` to the pair `(y, z)`, for `(x, y, z)` in `cases` (bit patterns; NaNs
match any NaN). -/
def checkPair64 (f : Float → Float × Float) (cases : Array (UInt64 × UInt64 × UInt64)) : Bool :=
  check64 (fun x => (f x).1) (cases.map fun (x, y, _) => (x, y)) &&
    check64 (fun x => (f x).2) (cases.map fun (x, _, z) => (x, z))

/-- `true` if `f` maps each `x` to the pair `(y, z)`, for `(x, y, z)` in `cases` (bit patterns; NaNs
match any NaN). -/
def checkPair32 (f : Float32 → Float32 × Float32) (cases : Array (UInt32 × UInt32 × UInt32)) :
    Bool :=
  check32 (fun x => (f x).1) (cases.map fun (x, y, _) => (x, y)) &&
    check32 (fun x => (f x).2) (cases.map fun (x, _, z) => (x, z))

end CRMathTest
