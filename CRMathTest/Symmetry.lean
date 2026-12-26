import CRMathTest.Basic
import CRMathTest.Sin
import CRMathTest.Tan
import CRMathTest.Sincos
import CRMathTest.Asin
import CRMathTest.Atan
import CRMathTest.Sinh
import CRMathTest.Tanh
import CRMathTest.Asinh
import CRMathTest.Atanh
import CRMathTest.Cbrt
import CRMathTest.Cos
import CRMathTest.Cosh
import CRMathTest.Atan2
import CRMathTest.Hypot

/-!
# Symmetry tests

Correct rounding to nearest even commutes with negation, so the ports of odd functions must be odd
and the ports of even functions must be even, bit for bit. These tests check that on the inputs of
the other test files, which include CORE-MATH's hard-to-round cases. They need no reference values.
For the same reason, `crSincos` must agree with `crSin` and `crCos`.
-/

namespace CRMathTest.Symmetry

/-- `true` if the results `a` and `b` agree bit for bit, or are both NaN. -/
def same64 (a b : Float) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

/-- `true` if the results `a` and `b` agree bit for bit, or are both NaN. -/
def same32 (a b : Float32) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

/-- `f (-x) = -f x` on the inputs of `cases`. -/
def odd64 (f : Float → Float) (cases : Array (UInt64 × UInt64)) : Bool :=
  cases.all fun (x, _) => let x := Float.ofBits x; same64 (f (-x)) (-f x)

/-- `f (-x) = -f x` on the inputs of `cases`. -/
def odd32 (f : Float32 → Float32) (cases : Array (UInt32 × UInt32)) : Bool :=
  cases.all fun (x, _) => let x := Float32.ofBits x; same32 (f (-x)) (-f x)

/-- `f (-x) = f x` on the inputs of `cases`. -/
def even64 (f : Float → Float) (cases : Array (UInt64 × UInt64)) : Bool :=
  cases.all fun (x, _) => let x := Float.ofBits x; same64 (f (-x)) (f x)

/-- `f (-x) = f x` on the inputs of `cases`. -/
def even32 (f : Float32 → Float32) (cases : Array (UInt32 × UInt32)) : Bool :=
  cases.all fun (x, _) => let x := Float32.ofBits x; same32 (f (-x)) (f x)

#guard odd64 Float.crSin Sin.cases64
#guard odd32 Float32.crSin Sin.cases32
#guard odd64 Float.crTan Tan.cases64
#guard odd32 Float32.crTan Tan.cases32
#guard odd64 Float.crAsin Asin.cases64
#guard odd32 Float32.crAsin Asin.cases32
#guard odd64 Float.crAtan Atan.cases64
#guard odd32 Float32.crAtan Atan.cases32
#guard odd64 Float.crSinh Sinh.cases64
#guard odd32 Float32.crSinh Sinh.cases32
#guard odd64 Float.crTanh Tanh.cases64
#guard odd32 Float32.crTanh Tanh.cases32
#guard odd64 Float.crAsinh Asinh.cases64
#guard odd32 Float32.crAsinh Asinh.cases32
#guard odd64 Float.crAtanh Atanh.cases64
#guard odd32 Float32.crAtanh Atanh.cases32
#guard odd64 Float.crCbrt Cbrt.cases64
#guard odd32 Float32.crCbrt Cbrt.cases32
#guard even64 Float.crCos Cos.cases64
#guard even32 Float32.crCos Cos.cases32
#guard even64 Float.crCosh Cosh.cases64
#guard even32 Float32.crCosh Cosh.cases32

/-! `atan2 (-y) x = -atan2 y x`. -/

#guard Atan2.cases64.all fun (y, x, _) =>
  let y := Float.ofBits y; let x := Float.ofBits x
  same64 (Float.crAtan2 (-y) x) (-Float.crAtan2 y x)
#guard Atan2.cases32.all fun (y, x, _) =>
  let y := Float32.ofBits y; let x := Float32.ofBits x
  same32 (Float32.crAtan2 (-y) x) (-Float32.crAtan2 y x)

/-! `hypot` is even in each argument and symmetric. -/

#guard Hypot.cases64.all fun (x, y, _) =>
  let x := Float.ofBits x; let y := Float.ofBits y; let h := Float.crHypot x y
  same64 (Float.crHypot (-x) y) h && same64 (Float.crHypot x (-y)) h && same64 (Float.crHypot y x) h
#guard Hypot.cases32.all fun (x, y, _) =>
  let x := Float32.ofBits x; let y := Float32.ofBits y; let h := Float32.crHypot x y
  same32 (Float32.crHypot (-x) y) h && same32 (Float32.crHypot x (-y)) h &&
    same32 (Float32.crHypot y x) h

#guard odd64 (fun x => x.crSincos.1) Sin.cases64
#guard odd32 (fun x => x.crSincos.1) Sin.cases32
#guard even64 (fun x => x.crSincos.2) Cos.cases64
#guard even32 (fun x => x.crSincos.2) Cos.cases32

/-- `crSincos` agrees with `crSin` and `crCos` on `x`. -/
def sincos64 (x : Float) : Bool :=
  let (s, c) := x.crSincos
  same64 s x.crSin && same64 c x.crCos

/-- `crSincos` agrees with `crSin` and `crCos` on `x`. -/
def sincos32 (x : Float32) : Bool :=
  let (s, c) := x.crSincos
  same32 s x.crSin && same32 c x.crCos

#guard (Sin.cases64 ++ Cos.cases64 ++ Tan.cases64).all fun (x, _) => sincos64 (.ofBits x)
#guard (Sin.cases32 ++ Cos.cases32 ++ Tan.cases32).all fun (x, _) => sincos32 (.ofBits x)
#guard Sincos.cases64.all fun (x, _) => sincos64 (.ofBits x)
#guard Sincos.cases32.all fun (x, _) => sincos32 (.ofBits x)

end CRMathTest.Symmetry
