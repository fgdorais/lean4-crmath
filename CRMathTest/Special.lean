import CRMath

/-!
# Special values

IEEE 754 special cases (infinities, signed zeros, NaN, domain boundaries), checked by kernel
reduction. A NaN result is checked as any NaN, since Lean canonicalizes NaNs.
-/

/-! ## `Float` -/

example : (Float.crExp (.ofBits 0x7FF0000000000000)).toBits = 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crExp (.ofBits 0xFFF0000000000000)).toBits = 0x0000000000000000 := by
  decide +kernel
example : (Float.crExpm1 (.ofBits 0xFFF0000000000000)).toBits = 0xBFF0000000000000 := by
  decide +kernel
example : (Float.crExp2 (.ofBits 0xFFF0000000000000)).toBits = 0x0000000000000000 := by
  decide +kernel
example : (Float.crLog (.ofBits 0x0000000000000000)).toBits = 0xFFF0000000000000 := by
  decide +kernel
example : (Float.crLog (.ofBits 0x8000000000000000)).toBits = 0xFFF0000000000000 := by
  decide +kernel
example : (Float.crLog (.ofBits 0xBFF0000000000000)).toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crLog2 (.ofBits 0x7FF0000000000000)).toBits = 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crLog10 (.ofBits 0x3FF0000000000000)).toBits = 0x0000000000000000 := by
  decide +kernel
example : (Float.crLog1p (.ofBits 0xBFF0000000000000)).toBits = 0xFFF0000000000000 := by
  decide +kernel
example : (Float.crCbrt (.ofBits 0xFFF0000000000000)).toBits = 0xFFF0000000000000 := by
  decide +kernel
example : (Float.crSin (.ofBits 0x8000000000000000)).toBits = 0x8000000000000000 := by
  decide +kernel
example : (Float.crSin (.ofBits 0x7FF0000000000000)).toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crCos (.ofBits 0xFFF0000000000000)).toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crSincos (.ofBits 0x8000000000000000)).1.toBits = 0x8000000000000000 := by
  decide +kernel
example : (Float.crSincos (.ofBits 0x8000000000000000)).2.toBits = 0x3FF0000000000000 := by
  decide +kernel
example : (Float.crSincos (.ofBits 0xFFF0000000000000)).1.toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crSincos (.ofBits 0xFFF0000000000000)).2.toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crTan (.ofBits 0x7FF0000000000000)).toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crAsin (.ofBits 0x4000000000000000)).toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crAcos (.ofBits 0xBFF0000000000000)).toBits = 0x400921FB54442D18 := by
  decide +kernel
example : (Float.crAtan (.ofBits 0x7FF0000000000000)).toBits = 0x3FF921FB54442D18 := by
  decide +kernel
example : (Float.crAtan2 (.ofBits 0x0000000000000000) (.ofBits 0x8000000000000000)).toBits =
    0x400921FB54442D18 := by
  decide +kernel
example : (Float.crAtan2 (.ofBits 0x8000000000000000) (.ofBits 0x8000000000000000)).toBits =
    0xC00921FB54442D18 := by
  decide +kernel
example : (Float.crSinh (.ofBits 0xFFF0000000000000)).toBits = 0xFFF0000000000000 := by
  decide +kernel
example : (Float.crCosh (.ofBits 0xFFF0000000000000)).toBits = 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crTanh (.ofBits 0x7FF0000000000000)).toBits = 0x3FF0000000000000 := by
  decide +kernel
example : (Float.crAsinh (.ofBits 0xFFF0000000000000)).toBits = 0xFFF0000000000000 := by
  decide +kernel
example : (Float.crAcosh (.ofBits 0x3FF0000000000000)).toBits = 0x0000000000000000 := by
  decide +kernel
example : (Float.crAcosh (.ofBits 0x3FE0000000000000)).toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crAtanh (.ofBits 0x3FF0000000000000)).toBits = 0x7FF0000000000000 := by
  decide +kernel
example : (Float.crAtanh (.ofBits 0xBFF0000000000000)).toBits = 0xFFF0000000000000 := by
  decide +kernel
example : (Float.crHypot (.ofBits 0x7FF0000000000000) (.ofBits 0x7FF8000000000000)).toBits =
    0x7FF0000000000000 := by
  decide +kernel
example : (Float.crHypot (.ofBits 0x7FF8000000000000) (.ofBits 0xFFF0000000000000)).toBits =
    0x7FF0000000000000 := by
  decide +kernel
example : (Float.crPow (.ofBits 0x7FF8000000000000) (.ofBits 0x0000000000000000)).toBits =
    0x3FF0000000000000 := by
  decide +kernel
example : (Float.crPow (.ofBits 0x3FF0000000000000) (.ofBits 0x7FF8000000000000)).toBits =
    0x3FF0000000000000 := by
  decide +kernel
example : (Float.crPow (.ofBits 0xBFF0000000000000) (.ofBits 0xFFF0000000000000)).toBits =
    0x3FF0000000000000 := by
  decide +kernel
example : (Float.crPow (.ofBits 0x8000000000000000) (.ofBits 0xC008000000000000)).toBits =
    0xFFF0000000000000 := by
  decide +kernel
example : (Float.crPow (.ofBits 0xC000000000000000) (.ofBits 0x3FE0000000000000)).toBits
    &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 := by
  decide +kernel

/-! ## `Float32` -/

example : (Float32.crExp (.ofBits 0x7F800000)).toBits = 0x7F800000 := by decide +kernel
example : (Float32.crExp (.ofBits 0xFF800000)).toBits = 0x00000000 := by decide +kernel
example : (Float32.crExpm1 (.ofBits 0xFF800000)).toBits = 0xBF800000 := by decide +kernel
example : (Float32.crExp2 (.ofBits 0xFF800000)).toBits = 0x00000000 := by decide +kernel
example : (Float32.crLog (.ofBits 0x00000000)).toBits = 0xFF800000 := by decide +kernel
example : (Float32.crLog (.ofBits 0x80000000)).toBits = 0xFF800000 := by decide +kernel
example : (Float32.crLog (.ofBits 0xBF800000)).toBits &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
example : (Float32.crLog2 (.ofBits 0x7F800000)).toBits = 0x7F800000 := by decide +kernel
example : (Float32.crLog10 (.ofBits 0x3F800000)).toBits = 0x00000000 := by decide +kernel
example : (Float32.crLog1p (.ofBits 0xBF800000)).toBits = 0xFF800000 := by decide +kernel
example : (Float32.crCbrt (.ofBits 0xFF800000)).toBits = 0xFF800000 := by decide +kernel
example : (Float32.crSin (.ofBits 0x80000000)).toBits = 0x80000000 := by decide +kernel
example : (Float32.crSin (.ofBits 0x7F800000)).toBits &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
example : (Float32.crCos (.ofBits 0xFF800000)).toBits &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
example : (Float32.crSincos (.ofBits 0x80000000)).1.toBits = 0x80000000 := by decide +kernel
example : (Float32.crSincos (.ofBits 0x80000000)).2.toBits = 0x3F800000 := by decide +kernel
example : (Float32.crSincos (.ofBits 0xFF800000)).1.toBits &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
example : (Float32.crSincos (.ofBits 0xFF800000)).2.toBits &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
example : (Float32.crTan (.ofBits 0x7F800000)).toBits &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
example : (Float32.crAsin (.ofBits 0x40000000)).toBits &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
example : (Float32.crAcos (.ofBits 0xBF800000)).toBits = 0x40490FDB := by decide +kernel
example : (Float32.crAtan (.ofBits 0x7F800000)).toBits = 0x3FC90FDB := by decide +kernel
example : (Float32.crAtan2 (.ofBits 0x00000000) (.ofBits 0x80000000)).toBits = 0x40490FDB := by
  decide +kernel
example : (Float32.crAtan2 (.ofBits 0x80000000) (.ofBits 0x80000000)).toBits = 0xC0490FDB := by
  decide +kernel
example : (Float32.crSinh (.ofBits 0xFF800000)).toBits = 0xFF800000 := by decide +kernel
example : (Float32.crCosh (.ofBits 0xFF800000)).toBits = 0x7F800000 := by decide +kernel
example : (Float32.crTanh (.ofBits 0x7F800000)).toBits = 0x3F800000 := by decide +kernel
example : (Float32.crAsinh (.ofBits 0xFF800000)).toBits = 0xFF800000 := by decide +kernel
example : (Float32.crAcosh (.ofBits 0x3F800000)).toBits = 0x00000000 := by decide +kernel
example : (Float32.crAcosh (.ofBits 0x3F000000)).toBits &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
example : (Float32.crAtanh (.ofBits 0x3F800000)).toBits = 0x7F800000 := by decide +kernel
example : (Float32.crAtanh (.ofBits 0xBF800000)).toBits = 0xFF800000 := by decide +kernel
example : (Float32.crHypot (.ofBits 0x7F800000) (.ofBits 0x7FC00000)).toBits = 0x7F800000 := by
  decide +kernel
example : (Float32.crHypot (.ofBits 0x7FC00000) (.ofBits 0xFF800000)).toBits = 0x7F800000 := by
  decide +kernel
example : (Float32.crPow (.ofBits 0x7FC00000) (.ofBits 0x00000000)).toBits = 0x3F800000 := by
  decide +kernel
example : (Float32.crPow (.ofBits 0x3F800000) (.ofBits 0x7FC00000)).toBits = 0x3F800000 := by
  decide +kernel
example : (Float32.crPow (.ofBits 0xBF800000) (.ofBits 0xFF800000)).toBits = 0x3F800000 := by
  decide +kernel
example : (Float32.crPow (.ofBits 0x80000000) (.ofBits 0xC0400000)).toBits = 0xFF800000 := by
  decide +kernel
example : (Float32.crPow (.ofBits 0xC0000000) (.ofBits 0x3F000000)).toBits
    &&& 0x7FFFFFFF > 0x7F800000 := by
  decide +kernel
