/-
Copyright (c) 2021-2022 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.DoubleDouble

/-!
# Correctly rounded `cbrt` for `Float`

Port of CORE-MATH's `cr_cbrt` (`src/binary64/cbrt/cbrt.c`, commit 97a2730) by Alexei Sibidanov.
Only round-to-nearest-even is supported, and exception flags are not modeled.
-/

namespace CRMath.Cbrt
open DoubleDouble

/-- `1`, `2 ^ (1/3)` and `2 ^ (2/3)`. -/
@[expose] public def escale : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"0x1.428a2f98d728bp+0", hexf!"0x1.965fea53d6e3dp+0"]⟩

/-- Coefficients of a cubic approximation of `z ^ (1/3)` on `[1, 2]`. -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"0x1.1b0babccfef9cp-1", hexf!"0x1.2c9a3e94d1da5p-1", hexf!"-0x1.4dc30b1a1ddbap-3",
    hexf!"0x1.7a8d3e4ec9b07p-6"]⟩

/-- Scale factors `±2 ^ -k` for the reciprocal. -/
@[expose] public def rsc : FloatArray := ⟨#[
    hexf!"0x1.0000000000000p+0", hexf!"-0x1.0000000000000p+0", hexf!"0x1.0000000000000p-1",
    hexf!"-0x1.0000000000000p-1", hexf!"0x1.0000000000000p-2", hexf!"-0x1.0000000000000p-2"]⟩

/-- `1/3` and `2/9`. -/
@[expose, inline] public def u0 : Float := hexf!"0x1.5555555555555p-2"
@[expose, inline] public def u1 : Float := hexf!"0x1.c71c71c71c71cp-3"

/-- One step of the linear Newton iteration: returns `(y1, dy)` with `y1 + dy ≈ zz ^ (1/3)`. -/
@[expose, inline] public def newton (y zz rr : Float) : Float × Float :=
  let y2 := y * y
  let y2l := Float.fma y y (-y2)
  let y3 := y2 * y
  let y3l := Float.fma y y2 (-y3) + y * y2l
  let h := ((y3 - zz) + y3l) * rr
  let dy := h * (y * u0)
  let y1 := y - dy
  (y1, (y - y1) - dy)

end CRMath.Cbrt

open CRMath CRMath.Cbrt DoubleDouble in
/-- `∛x`, correctly rounded to nearest even. Odd, so `-0` and `-∞` give `-0` and `-∞`. Port of
CORE-MATH's `cr_cbrt`. -/
@[expose] public def Float.crCbrt (x : Float) : Float :=
  let hx := x.toBits
  let mant := hx &&& 0x000fffffffffffff
  let sign := hx >>> 63
  let e := ((hx >>> 52) &&& 0x7ff).toUInt32
  let ix := hx &&& 0x7fffffffffffffff
  if ((e + 1) &&& 0x7ff) < 2 && (e == 0x7ff || ix == 0) then x + x -- ±0, ±∞, NaN
  else
  let (mant, e) := -- normalize subnormals
    if e == 0 then
      let nz := 63 - ix.toNat.log2.toUInt64 - 11
      ((mant <<< nz) &&& 0x000fffffffffffff, e - (nz.toUInt32 - 1))
    else (mant, e)
  let e := e + 3072
  let z1 := mant ||| 0x3ff0000000000000
  let et := e / 3
  let it := e % 3
  let zz := Float.ofBits ((z1 + (it.toUInt64 <<< 52)) ||| (sign <<< 63))
  let cvt2 := Float.ofBits (escale[it.toNat]!.toBits ||| (sign <<< 63))
  let z := Float.ofBits z1
  let r := 1 / z
  let rr := r * rsc[((it.toUInt64 <<< 1) ||| sign).toNat]!
  let z2 := z * z
  let c0 := c[0]! + z * c[1]!
  let c2 := c[2]! + z * c[3]!
  let y := c0 + z2 * c2
  let y2 := y * y
  let h := y2 * (y * r) - 1
  let y := y - (h * y) * (u0 - u1 * h)
  let y := y * cvt2
  let (y1, dy) := newton y zz rr
  let off := hexf!"0x1p-53"
  let near (dy : Float) (eps : Float) : Bool :=
    let ady := dy.abs
    (ady - off).abs < eps || (ady - (hexf!"0x1p-52" + off)).abs < eps
  let (y1, dy) :=
    if near dy hexf!"0x1p-75" then
      let (y1, dy) := newton y1 zz rr
      if near dy hexf!"0x1p-98" then
        let azz := zz.abs
        let sgn (v : Float) : Float := Float.ofBits (v.toBits ||| (zz.toBits &&& 0x8000000000000000))
        if azz == hexf!"0x1.9b78223aa307cp+1" then (sgn hexf!"0x1.79d15d0e8d59cp+0", dy)
        else if azz == hexf!"0x1.a202bfc89ddffp+2" then (sgn hexf!"0x1.de87aa837820fp+0", dy)
        else (y1, dy)
      else (y1, dy)
    else (y1, dy)
  let c3 := y1.toBits + ((et - 342 - 1023).toUInt64 <<< 52)
  let m0 := (c3 <<< 30).toInt64
  let m1 := m0 >>> 63
  if (m0 ^^^ m1).toUInt64 ≤ 0x40000000 then
    let c4 := Float.ofBits ((y1.toBits + 0x8000) &&& 0xffffffffffff0000)
    if ((c4 - y1) - dy).abs < hexf!"0x1p-60" || zz.abs == 1.0 then
      Float.ofBits ((c3 + 0x8000) &&& 0xffffffffffff0000)
    else Float.ofBits c3
  else Float.ofBits c3
