import CRMathTest.Basic
import CRMathTest.Expm1
import CRMathTest.Log1p
import CRMathTest.Hypot
import CRMathTest.Exp
import CRMathTest.Exp2
import CRMathTest.Cbrt
import CRMathTest.Log
import CRMathTest.Log2
import CRMathTest.Log10
import CRMathTest.Sinh
import CRMathTest.Cosh
import CRMathTest.Tanh
import CRMathTest.Asinh
import CRMathTest.Acosh
import CRMathTest.Atanh
import CRMathTest.Asin
import CRMathTest.Acos
import CRMathTest.Atan
import CRMathTest.Atan2
import CRMathTest.Sin
import CRMathTest.Cos
import CRMathTest.Tan
import CRMathTest.Sincos
import CRMathTest.Pow
import CRMathTest.Special
import CRMathTest.Symmetry
import CRMathTest.Bits
import CRMathTest.U128

/-!
# CRMath tests

Built by CI: sampled comparisons with CORE-MATH's C code (or, for `crExpm1`, with mpmath), kernel
reductions on the fast and accurate paths, special values and symmetries. The full checks are
`scripts/check.sh` and `scripts/check_vectors.sh`; see the README.
-/
