/-
Copyright (c) 2022-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert

/-!
# Correctly rounded `hypot` for `Float32`

Port of CORE-MATH's `cr_hypotf` (`src/binary32/hypot/hypotf.c`, commit 97a2730) by Alexei
Sibidanov and Paul Zimmermann. Only round-to-nearest-even is supported, and errno/exception flags
are not modeled. Lean has no signaling NaNs, so `hypot ±∞ sNaN` is `+∞` here (C returns NaN).
-/

open CRMath in
/-- `√(x ^ 2 + y ^ 2)`, correctly rounded to nearest even, without undue overflow or underflow.
`hypot x y = ∞` when `x` or `y` is infinite, even if the other is NaN. Port of CORE-MATH's
`cr_hypotf`. -/
@[expose] public def Float32.crHypot (x y : Float32) : Float32 :=
  let ax := x.abs
  let ay := y.abs
  let tx := ax.toBits
  let ty := ay.toBits
  if tx ≥ 0x7f800000 || ty ≥ 0x7f800000 then -- NaN or ∞
    if tx == 0x7f800000 then ax
    else if ty == 0x7f800000 then ay
    else ax + ay
  else
  let (big, small) := if tx ≥ ty then (ax, ay) else (ay, ax)
  let xd := widen big
  let yd := widen small
  let x2 := xd * xd
  let y2 := yd * yd
  let r2 := x2 + y2
  if yd < xd * hexf!"0x1.fffffep-13" then Float32.fma hexf32!"0x1p-13" small big
  else
  let r := r2.sqrt
  let tu := r.toBits
  let c := narrow r
  if tu > 0x47efffffe0000000 then c -- r > 0x1.fffffep+127
  else if ((tu + 1) &&& 0xfffffff) > 2 then c
  else
  let cd := widen c
  if (cd * cd - x2) - y2 == 0.0 then c
  else
  let ir2 := 0.5 / r2
  let dr2 := (x2 - r2) + y2
  let rs := r * ir2
  let dz := dr2 - Float.fma r r (-r2)
  let dr := rs * dz
  let rh := r + dr
  let rl := dr + (r - rh)
  let tu := rh.toBits
  let tu :=
    if tu &&& 0xfffffff == 0 then
      if rl > 0.0 then tu + 1 else if rl < 0.0 then tu - 1 else tu
    else tu
  narrow (Float.ofBits tu)
