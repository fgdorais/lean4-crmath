/-
Copyright (c) 2023-2025 Alexei Sibidanov. Lean port (c) 2026 François G. Dorais.
Released under the MIT license; see the file LICENSE-CORE-MATH.
-/
module

meta import Batteries.Util.HexFloat
public import CRMath.Util.Convert
public import CRMath.Util.DoubleDouble
public import CRMath.Float.Sinh

/-!
# Correctly rounded `asinh` for `Float`

Port of CORE-MATH's `cr_asinh` (`src/binary64/asinh/asinh.c`, commit 97a2730) by Alexei
Sibidanov. Only round-to-nearest-even is supported, and errno/exception flags are not modeled.

The logarithm tables (`B`, `r1`, `r2`, `l1`, `l2`, `c`) and the tables of the refinement step
(`t1` to `t4`, `LL` and its polynomial) are shared with `Float.crAcosh` and, in part,
`Float.crAtanh`, which have the same tables in their C sources.
-/

namespace CRMath.Asinh

open DoubleDouble

/-- Sum of two double-doubles (`adddd` of `asinh.c`). -/
@[expose, inline] public def addDD (xh xl ch cl : Float) : Float × Float :=
  let s := xh + ch
  let d := s - xh
  (s, ((ch - d) + (xh + (d - s))) + (xl + cl))

/-- Product of two double-doubles, renormalized (`muldd_acc`). -/
@[expose, inline] public def mulDD (xh xl ch cl : Float) : Float × Float :=
  let ahlh := ch * xl
  let alhh := cl * xh
  let ahhh := ch * xh
  let ahhl := Float.fma ch xh (-ahhh) + (alhh + ahlh)
  let h := ahhh + ahhl
  (h, (ahhh - h) + ahhl)

/-- Product of a double-double and a double, renormalized (`mulddd`). -/
@[expose, inline] public def mulDDD (xh xl ch : Float) : Float × Float :=
  let ahlh := ch * xl
  let ahhh := ch * xh
  let ahhl := Float.fma ch xh (-ahhh) + ahlh
  let h := ahhh + ahhl
  (h, (ahhh - h) + ahhl)

/-- Horner evaluation of a polynomial with `n ≥ 1` double-double coefficients `(c[2i], c[2i+1])`
(high part first) at a double-double point, with an extra low part `l` added to the leading
coefficient (`polydd` of `asinh.c`). -/
@[expose, inline] public def polyDD (xh xl : Float) (c : FloatArray) (n : Nat) (l : Float) :
    Float × Float :=
  let ch := c[2 * (n - 1)]! + l
  loop (n - 1) ch (((c[2 * (n - 1)]! - ch) + l) + c[2 * (n - 1) + 1]!)
where
  /-- Horner loop over coefficients `i - 1, …, 0`. -/
  loop : Nat → Float → Float → Float × Float
  | 0, ch, cl => (ch, cl)
  | i + 1, ch, cl =>
    let (ch, cl) := mulDD xh xl ch cl
    let th := ch + c[2 * i]!
    let tl := (c[2 * i]! - th) + ch
    loop i th (cl + (tl + c[2 * i + 1]!))

/-- Coefficients of `as_asinh_zero` (pairs `(high, low)`) for degrees 3 to 25. -/
@[expose] public def zeroCh : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-3", hexf!"-0x1.5555555555555p-57", hexf!"0x1.3333333333333p-4",
    hexf!"0x1.99999999949dfp-59", hexf!"-0x1.6db6db6db6db7p-5", hexf!"0x1.2492496091b0cp-60",
    hexf!"0x1.f1c71c71c71c7p-6", hexf!"0x1.c71a35cfa0671p-62", hexf!"-0x1.6e8ba2e8ba2e9p-6",
    hexf!"0x1.17f937248cf81p-60", hexf!"0x1.1c4ec4ec4ec4fp-6", hexf!"-0x1.74e3c1dfd4c3dp-60",
    hexf!"-0x1.c999999999977p-7", hexf!"-0x1.38e7a467ecc55p-61", hexf!"0x1.7a87878786c7ep-7",
    hexf!"0x1.a83c7bace55ebp-61", hexf!"-0x1.3fde50d764083p-7", hexf!"-0x1.d024df7fa0542p-61",
    hexf!"0x1.12ef3ceae4d12p-7", hexf!"-0x1.ba9c13deb261fp-61", hexf!"-0x1.df3bd104aa267p-8",
    hexf!"-0x1.546da9bc5b32ap-62", hexf!"0x1.a685fc5de7a04p-8", hexf!"0x1.40d284a1d67f9p-62"]⟩

/-- Coefficients of `as_asinh_zero` for degrees 27 to 35. -/
@[expose] public def zeroCl : FloatArray := ⟨#[
    hexf!"-0x1.7828d553ec8p-8", hexf!"0x1.51712f7bee368p-8", hexf!"-0x1.2e6d98527bcc6p-8",
    hexf!"0x1.0095da47b392cp-8", hexf!"-0x1.3b92d6368192cp-9"]⟩

/-- Accurate path for small `|x|` (`as_asinh_zero`), given `x2h + x2l = x ^ 2`. -/
@[expose] public def zero (x x2h x2l : Float) : Float :=
  let y2 := x2h * (zeroCl[0]! + x2h * (zeroCl[1]! + x2h * (zeroCl[2]! + x2h * (zeroCl[3]! +
    x2h * zeroCl[4]!))))
  let (y1, y2) := polyDD x2h x2l zeroCh 12 y2
  let (y1, y2) := mulDD y1 y2 x2h x2l
  let (y1, y2) := mulDDD y1 y2 x
  let (y0, y1) := fastTwoSum x y1
  let (y1, y2) := fastTwoSum y1 y2
  y0 + Sinh.nudge y1 y2

/-- `B[i].c0`: constant terms of a piecewise linear approximation of `log2` on `[1, 2]`. -/
@[expose] public def bc0 : Array UInt64 := #[
    301, 7189, 13383, 18923, 23845, 28184, 31969, 35231, 37996, 40288,
    42129, 43542, 44546, 45160, 45399, 45281, 44821, 44032, 42929, 41522,
    39825, 37848, 35602, 33097, 30341, 27345, 24115, 20661, 16989, 13107,
    9022, 4740]

/-- `B[i].c1`: slopes of a piecewise linear approximation of `log2` on `[1, 2]`. -/
@[expose] public def bc1 : Array Int64 := #[
    27565, 24786, 22167, 19696, 17361, 15150, 13054, 11064, 9173, 7372,
    5657, 4020, 2457, 962, -468, -1838, -3151, -4412, -5622, -6786,
    -7905, -8982, -10020, -11020, -11985, -12916, -13816, -14685, -15526, -16339,
    -17126, -17889]

/-- `r1[i]`: 20-bit approximations of `2 ^ (-i / 32)`. -/
@[expose] public def r1 : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.f5076p-1", hexf!"0x1.ea4bp-1", hexf!"0x1.dfc98p-1",
    hexf!"0x1.d5818p-1", hexf!"0x1.cb72p-1", hexf!"0x1.c199cp-1", hexf!"0x1.b7f76p-1",
    hexf!"0x1.ae8ap-1", hexf!"0x1.a5504p-1", hexf!"0x1.9c492p-1", hexf!"0x1.93738p-1",
    hexf!"0x1.8ace6p-1", hexf!"0x1.8258ap-1", hexf!"0x1.7a114p-1", hexf!"0x1.71f76p-1",
    hexf!"0x1.6a09ep-1", hexf!"0x1.6247ep-1", hexf!"0x1.5ab08p-1", hexf!"0x1.5342cp-1",
    hexf!"0x1.4bfdap-1", hexf!"0x1.44e08p-1", hexf!"0x1.3dea6p-1", hexf!"0x1.371a8p-1",
    hexf!"0x1.306fep-1", hexf!"0x1.29e9ep-1", hexf!"0x1.2387ap-1", hexf!"0x1.1d488p-1",
    hexf!"0x1.172b8p-1", hexf!"0x1.11302p-1", hexf!"0x1.0b558p-1", hexf!"0x1.059bp-1",
    hexf!"0x1p-1"]⟩

/-- `r2[i]`: 20-bit approximations of `2 ^ (-i / 1024)`. -/
@[expose] public def r2 : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.ffa74p-1", hexf!"0x1.ff4eap-1", hexf!"0x1.fef62p-1",
    hexf!"0x1.fe9dap-1", hexf!"0x1.fe452p-1", hexf!"0x1.fdeccp-1", hexf!"0x1.fd946p-1",
    hexf!"0x1.fd3c2p-1", hexf!"0x1.fce3ep-1", hexf!"0x1.fc8bcp-1", hexf!"0x1.fc33ap-1",
    hexf!"0x1.fbdbap-1", hexf!"0x1.fb83ap-1", hexf!"0x1.fb2bcp-1", hexf!"0x1.fad3ep-1",
    hexf!"0x1.fa7c2p-1", hexf!"0x1.fa246p-1", hexf!"0x1.f9ccap-1", hexf!"0x1.f975p-1",
    hexf!"0x1.f91d8p-1", hexf!"0x1.f8c6p-1", hexf!"0x1.f86e8p-1", hexf!"0x1.f8172p-1",
    hexf!"0x1.f7bfep-1", hexf!"0x1.f768ap-1", hexf!"0x1.f7116p-1", hexf!"0x1.f6ba4p-1",
    hexf!"0x1.f6632p-1", hexf!"0x1.f60c2p-1", hexf!"0x1.f5b52p-1", hexf!"0x1.f55e4p-1",
    hexf!"0x1.f5076p-1"]⟩

/-- `log (1 / r1[i])` as pairs `(low, high)`. -/
@[expose] public def l1 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"-0x1.269e2038315b3p-46",
    hexf!"0x1.62e4eacd4p-6", hexf!"-0x1.3f2558bddfc47p-45", hexf!"0x1.62e3ce7218p-5",
    hexf!"0x1.07ea13c34efb5p-45", hexf!"0x1.0a2ab6d3ecp-4", hexf!"0x1.8f3e77084d3bap-44",
    hexf!"0x1.62e4a86d8cp-4", hexf!"-0x1.8d92a005f1a7ep-46", hexf!"0x1.bb9db7062cp-4",
    hexf!"0x1.58239e799bfe5p-44", hexf!"0x1.0a2b1a22ccp-3", hexf!"-0x1.a93fcf5f593b7p-44",
    hexf!"0x1.3687f0a298p-3", hexf!"-0x1.db4cac32fd2b5p-46", hexf!"0x1.62e4116b64p-3",
    hexf!"-0x1.0e65a92ee0f3bp-46", hexf!"0x1.8f409e4df6p-3", hexf!"-0x1.8261383d475f1p-44",
    hexf!"0x1.bb9d15001cp-3", hexf!"-0x1.359886207513bp-44", hexf!"0x1.e7f9a8c94p-3",
    hexf!"0x1.811f87496ceb7p-44", hexf!"0x1.0a2b052ddbp-2", hexf!"0x1.4991ec6cb435cp-44",
    hexf!"0x1.205955ef73p-2", hexf!"-0x1.4581abfeb8927p-44", hexf!"0x1.3687bd9121p-2",
    hexf!"0x1.cab48f6942703p-44", hexf!"0x1.4cb5e8f2b5p-2", hexf!"-0x1.df2c452fde132p-47",
    hexf!"0x1.62e4420e2p-2", hexf!"0x1.6109f4fdb74bdp-45", hexf!"0x1.791292c46ap-2",
    hexf!"-0x1.6b95fbdac7696p-44", hexf!"0x1.8f40af84e7p-2", hexf!"0x1.7394fa880cbdap-46",
    hexf!"0x1.a56ed8f865p-2", hexf!"-0x1.50b06a94eccabp-46", hexf!"0x1.bb9d6505b4p-2",
    hexf!"-0x1.be2abf0b38989p-44", hexf!"0x1.d1cb91e728p-2", hexf!"-0x1.7d6bf1e34da04p-44",
    hexf!"0x1.e7f9d139e2p-2", hexf!"-0x1.423c1e14de6edp-44", hexf!"0x1.fe27db9b0ep-2",
    hexf!"0x1.c46f1a0efbbc2p-44", hexf!"0x1.0a2b25060a8p-1", hexf!"0x1.834fe4e3e6018p-45",
    hexf!"0x1.154244482ap-1", hexf!"0x1.6a03d0f02b65p-46", hexf!"0x1.20597312988p-1",
    hexf!"0x1.d437056526f3p-44", hexf!"0x1.2b707145dep-1", hexf!"-0x1.a0233728405c5p-45",
    hexf!"0x1.3687b0e0b28p-1", hexf!"-0x1.4dbdda10d2bf1p-45", hexf!"0x1.419ec5d3f68p-1",
    hexf!"0x1.f7d0a25d154f2p-44", hexf!"0x1.4cb5f9fc02p-1", hexf!"0x1.15ede4d803b18p-44",
    hexf!"0x1.57cd28421a8p-1", hexf!"0x1.ef35793c7673p-45", hexf!"0x1.62e42fefa38p-1"]⟩

/-- `log (1 / r2[i])` as pairs `(low, high)`. -/
@[expose] public def l2 : FloatArray := ⟨#[
    hexf!"0x0p+0", hexf!"0x0p+0", hexf!"0x1.5abdac3638e99p-44",
    hexf!"0x1.631ec81ep-11", hexf!"-0x1.16b8be9bbe239p-45", hexf!"0x1.62fd8127p-10",
    hexf!"-0x1.364c6315542ebp-44", hexf!"0x1.0a2520508p-9", hexf!"0x1.734abe459c9p-45",
    hexf!"0x1.62dadc1dp-9", hexf!"0x1.0cf8a761431bfp-44", hexf!"0x1.bb9ff94dp-9",
    hexf!"0x1.da2718eb78708p-45", hexf!"0x1.0a2a2def8p-8", hexf!"0x1.34ada62c59b93p-44",
    hexf!"0x1.368c0fae4p-8", hexf!"0x1.d09ab376682d4p-44", hexf!"0x1.62e58e4f8p-8",
    hexf!"-0x1.3cb7b94329211p-45", hexf!"0x1.8f46bd28cp-8", hexf!"-0x1.eec5c297c41dp-45",
    hexf!"0x1.bb9f8312p-8", hexf!"-0x1.6411b9395d15p-44", hexf!"0x1.e7fff8f3p-8",
    hexf!"-0x1.1c0e59a43053cp-44", hexf!"0x1.0a2c0006ep-7", hexf!"0x1.6506596e077b6p-46",
    hexf!"0x1.205bdb6fp-7", hexf!"0x1.e256bce6faa27p-44", hexf!"0x1.36877c86ep-7",
    hexf!"0x1.bd42467b0c8d1p-51", hexf!"0x1.4cb6f5578p-7", hexf!"-0x1.c4f92132ff0fp-44",
    hexf!"0x1.62e230e8cp-7", hexf!"-0x1.80be08bfab39p-44", hexf!"0x1.7911440f6p-7",
    hexf!"-0x1.f0b1319ceb1f7p-44", hexf!"0x1.8f443020ap-7", hexf!"0x1.a65fcfb8de99bp-45",
    hexf!"0x1.a572dbef4p-7", hexf!"0x1.4233885d3779cp-46", hexf!"0x1.bb9d449a6p-7",
    hexf!"0x1.f46a59e646edbp-44", hexf!"0x1.d1cb8491cp-7", hexf!"-0x1.c3d2f11c11446p-44",
    hexf!"0x1.e7fd9d2aap-7", hexf!"0x1.7763f78a1e0ccp-45", hexf!"0x1.fe2b6f978p-7",
    hexf!"0x1.b4c37fc60c043p-44", hexf!"0x1.0a2a7c7a5p-6", hexf!"-0x1.5b8a822859be3p-46",
    hexf!"0x1.15412ca86p-6", hexf!"-0x1.f2d8c9fc064p-44", hexf!"0x1.2059c9005p-6",
    hexf!"-0x1.e80e79c20378dp-44", hexf!"0x1.2b703f49bp-6", hexf!"0x1.68256e4329bdbp-44",
    hexf!"0x1.3688a1a8dp-6", hexf!"0x1.7e9741da248c3p-44", hexf!"0x1.419edc7bap-6",
    hexf!"0x1.e330dccce602bp-45", hexf!"0x1.4cb7034fap-6", hexf!"0x1.2f32b5d18eefbp-49",
    hexf!"0x1.57cd01187p-6", hexf!"-0x1.269e2038315b3p-46", hexf!"0x1.62e4eacd4p-6"]⟩

/-- Coefficients of `log (1 + dx) - dx` (from degree 2). -/
@[expose] public def c : FloatArray := ⟨#[
    hexf!"-0x1p-1", hexf!"0x1.555555555553p-2", hexf!"-0x1.fffffffffffap-3",
    hexf!"0x1.99999e33a6366p-3", hexf!"-0x1.555559ef9525fp-3"]⟩

/-- Fast logarithm step shared by `cr_asinh` and `cr_acosh`: for `t` the bits of a positive
`Float` with its exponent field cleared, returns `dx`, `f`, `l1[i1][1] + l2[i2][1]`, `l1[i1][0]`
and `l2[i2][0]`, where `log (1 + t / 2 ^ 52) ≈ dx + f + l1[i1] + l2[i2]`. -/
@[expose, inline] public def logFast (t : UInt64) : Float × Float × Float × Float × Float :=
  let i := (t >>> 47).toNat
  let d := (t &&& 0x7fffffffffff).toInt64
  let j := (t + (bc0[i]! <<< 33) + (bc1[i]! * (d >>> 16)).toUInt64) >>> 42
  let tf := Float.ofBits (t ||| ((0x3ff : UInt64) <<< 52))
  let i1 := (j >>> 5).toNat
  let i2 := (j &&& 0x1f).toNat
  let r := r1[i1]! * r2[i2]!
  let dx := Float.fma r tf (-1.0)
  let dx2 := dx * dx
  let f := dx2 * ((c[0]! + dx * c[1]!) + dx2 * ((c[2]! + dx * c[3]!) + dx2 * c[4]!))
  (dx, f, l1[2 * i1 + 1]! + l2[2 * i2 + 1]!, l1[2 * i1]!, l2[2 * i2]!)

/-- Exceptional cases `(|x|, high, low)`. -/
@[expose] public def db : FloatArray := ⟨#[
    hexf!"0x1.00f9476450863p-2", hexf!"0x1.fcb35067f343cp-3", hexf!"0x1p-57",
    hexf!"0x1.1f0a79315b287p-2", hexf!"0x1.1b68aae88febap-2", hexf!"0x1p-56",
    hexf!"0x1.2b9618ff7acb7p-2", hexf!"0x1.27781d9aa4e25p-2", hexf!"-0x1p-56",
    hexf!"0x1.389ef683f3aa7p-2", hexf!"0x1.33f52db6df1afp-2", hexf!"0x1p-56",
    hexf!"0x1.3b07e0c779ddap-2", hexf!"0x1.364303e1ad8f6p-2", hexf!"0x1p-56",
    hexf!"0x1.48441df33b6d3p-2", hexf!"0x1.42e385800f0a4p-2", hexf!"0x1p-56",
    hexf!"0x1.687bd068c1c1ep-2", hexf!"0x1.616cc75d49226p-2", hexf!"-0x1p-56",
    hexf!"0x1.8740c4453a056p-2", hexf!"0x1.7e4f2ad132a1dp-2", hexf!"0x1p-56",
    hexf!"0x1.891acda11167ep-2", hexf!"0x1.8009d924a3ffdp-2", hexf!"0x1p-56",
    hexf!"0x1.bafc3479fc9ccp-2", hexf!"0x1.ae3773250e7d2p-2", hexf!"0x1p-56",
    hexf!"0x1.c59869f17b483p-2", hexf!"0x1.b7efa91915c95p-2", hexf!"0x1p-56",
    hexf!"0x1.c8be879787986p-2", hexf!"0x1.bad0485e0fe0ap-2", hexf!"-0x1p-56",
    hexf!"0x1.e73b46abb01e1p-2", hexf!"0x1.d68039861ab53p-2", hexf!"0x1p-56",
    hexf!"0x1.ed6236da268bp-2", hexf!"0x1.dc0cb8f638126p-2", hexf!"0x1p-56",
    hexf!"0x1.f399ebafc1951p-2", hexf!"0x1.e1a4f519fab77p-2", hexf!"-0x1p-56",
    hexf!"0x1.f70975ab0d471p-2", hexf!"0x1.e4bae8bcd6ea6p-2", hexf!"0x1p-56",
    hexf!"0x1.fbdd4a37760b7p-2", hexf!"0x1.e90f16eb88c09p-2", hexf!"0x1p-56",
    hexf!"0x1.fee72efb4bfddp-2", hexf!"0x1.ebc791a88bed8p-2", hexf!"0x1p-56",
    hexf!"0x1.02339d6bdb741p-1", hexf!"0x1.f0b2264e34555p-2", hexf!"0x1p-56",
    hexf!"0x1.09e7c831b1a23p-1", hexf!"0x1.fe694c3c89138p-2", hexf!"0x1p-56",
    hexf!"0x1.16d32c862fc3bp-1", hexf!"0x1.0a9c9334066dbp-1", hexf!"-0x1p-55",
    hexf!"0x1.857954132083dp-1", hexf!"0x1.67425fe575c88p-1", hexf!"-0x1p-55",
    hexf!"0x1.8a5c3b60f7e11p-1", hexf!"0x1.6b23ad4415a17p-1", hexf!"-0x1p-55",
    hexf!"0x1.9740eb419dd04p-1", hexf!"0x1.754ab7535d47dp-1", hexf!"0x1p-55",
    hexf!"0x1.a16d9cc06011ap-1", hexf!"0x1.7d3755d851062p-1", hexf!"-0x1p-55",
    hexf!"0x1.bb635be2213d1p-1", hexf!"0x1.91167cae3cfa9p-1", hexf!"0x1p-55",
    hexf!"0x1.d4b21ebf542fp-1", hexf!"0x1.a3fc7e4dd47d1p-1", hexf!"-0x1p-55",
    hexf!"0x1.7b8516ffd2406p+0", hexf!"0x1.2f5d3b178914ap+0", hexf!"0x1p-54",
    hexf!"0x1.9295b9116e2e2p+0", hexf!"0x1.3bffa8863976p+0", hexf!"0x1p-54",
    hexf!"0x1.fedc65e32714p+0", hexf!"0x1.710f91e844f9bp+0", hexf!"0x1p-54",
    hexf!"0x1.57e377b3f0b4bp+1", hexf!"0x1.b6e2c73f41415p+0", hexf!"0x1p-54",
    hexf!"0x1.6056b06a21918p+3", hexf!"0x1.8c0a26d055288p+1", hexf!"0x1p-53",
    hexf!"0x1.843e1b5e5979cp+4", hexf!"0x1.f0f978201eb84p+1", hexf!"0x1p-53",
    hexf!"0x1.fee8f69c4cd25p+10", hexf!"0x1.0a19aebb51e9p+3", hexf!"-0x1p-51",
    hexf!"0x1.0fbc6c02b1c9p+24", hexf!"0x1.16369cd53bb69p+4", hexf!"0x1p-50"]⟩

/-- Correction for the exceptional cases (`as_asinh_database`). -/
@[expose] public def database (x f : Float) : Float :=
  loop (db.size / 3)
where
  /-- Linear search (the C code uses a binary search on the sorted table). -/
  loop : Nat → Float
  | 0 => f
  | i + 1 =>
    if db[3 * i]! == x.abs then
      let sgn := Float.copySign 1.0 x
      sgn * db[3 * i + 1]! + sgn * db[3 * i + 2]!
    else loop i

/-- `t1[i]`: 26-bit approximations of `2 ^ (-i / 2 ^ 4)`. -/
@[expose] public def t1 : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.ea4afap-1", hexf!"0x1.d5818ep-1", hexf!"0x1.c199bep-1",
    hexf!"0x1.ae89f98p-1", hexf!"0x1.9c4918p-1", hexf!"0x1.8ace54p-1", hexf!"0x1.7a1147p-1",
    hexf!"0x1.6a09e68p-1", hexf!"0x1.5ab07ep-1", hexf!"0x1.4bfdad8p-1", hexf!"0x1.3dea65p-1",
    hexf!"0x1.306fe08p-1", hexf!"0x1.2387a7p-1", hexf!"0x1.172b84p-1", hexf!"0x1.0b5587p-1",
    hexf!"0x1p-1"]⟩

/-- `t2[i]`: 26-bit approximations of `2 ^ (-i / 2 ^ 8)`. -/
@[expose] public def t2 : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.fe9d968p-1", hexf!"0x1.fd3c228p-1", hexf!"0x1.fbdba38p-1",
    hexf!"0x1.fa7c18p-1", hexf!"0x1.f91d8p-1", hexf!"0x1.f7bfdbp-1", hexf!"0x1.f663278p-1",
    hexf!"0x1.f507658p-1", hexf!"0x1.f3ac948p-1", hexf!"0x1.f252b38p-1", hexf!"0x1.f0f9c2p-1",
    hexf!"0x1.efa1bfp-1", hexf!"0x1.ee4aaap-1", hexf!"0x1.ecf483p-1", hexf!"0x1.eb9f488p-1"]⟩

/-- `t3[i]`: 26-bit approximations of `2 ^ (-i / 2 ^ 12)`. -/
@[expose] public def t3 : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.ffe9d2p-1", hexf!"0x1.ffd3a58p-1", hexf!"0x1.ffbd798p-1",
    hexf!"0x1.ffa74e8p-1", hexf!"0x1.ff91248p-1", hexf!"0x1.ff7afb8p-1", hexf!"0x1.ff64d38p-1",
    hexf!"0x1.ff4eac8p-1", hexf!"0x1.ff38868p-1", hexf!"0x1.ff22618p-1", hexf!"0x1.ff0c3dp-1",
    hexf!"0x1.fef61ap-1", hexf!"0x1.fedff78p-1", hexf!"0x1.fec9d68p-1", hexf!"0x1.feb3b6p-1"]⟩

/-- `t4[i]`: 26-bit approximations of `2 ^ (-i / 2 ^ 16)`. -/
@[expose] public def t4 : FloatArray := ⟨#[
    hexf!"0x1p+0", hexf!"0x1.fffe9dp-1", hexf!"0x1.fffd3ap-1", hexf!"0x1.fffbd78p-1",
    hexf!"0x1.fffa748p-1", hexf!"0x1.fff9118p-1", hexf!"0x1.fff7ae8p-1", hexf!"0x1.fff64cp-1",
    hexf!"0x1.fff4e9p-1", hexf!"0x1.fff386p-1", hexf!"0x1.fff2238p-1", hexf!"0x1.fff0c08p-1",
    hexf!"0x1.ffef5d8p-1", hexf!"0x1.ffedfa8p-1", hexf!"0x1.ffec98p-1", hexf!"0x1.ffeb35p-1"]⟩

/-- `LL[k][i]`: triple-double approximations of `-log (t_{k+1}[i]) / 2`, flattened (entry
`LL[k][i][m]` is `LL[51 * k + 3 * i + m]`). -/
@[expose] public def LL : FloatArray := ⟨#[
    hexf!"0x0.0p+0", hexf!"0x0.0p+0", hexf!"0x0.0p+0",
    hexf!"0x1.62e432b240000p-6", hexf!"-0x1.745af34bb54b8p-42", hexf!"-0x1.17e3ec05cde70p-97",
    hexf!"0x1.62e42e4a80000p-5", hexf!"0x1.111a4eadf3120p-44", hexf!"0x1.cff3027abb119p-93",
    hexf!"0x1.0a2b233f10000p-4", hexf!"-0x1.88ac4ec78af80p-42", hexf!"0x1.4fa087ca75dfdp-93",
    hexf!"0x1.62e43056c0000p-4", hexf!"0x1.6bd65e8b0b700p-46", hexf!"-0x1.b18e160362c24p-95",
    hexf!"0x1.bb9d3cbd60000p-4", hexf!"0x1.de14aa55ec2b0p-42", hexf!"-0x1.c6ac3f1862a6bp-94",
    hexf!"0x1.0a2b244da0000p-3", hexf!"0x1.94def487fea70p-42", hexf!"-0x1.dead1a4581acfp-94",
    hexf!"0x1.3687aa9b78000p-3", hexf!"0x1.9cec9a50db220p-43", hexf!"0x1.34a70684f8e0ep-93",
    hexf!"0x1.62e42faba0000p-3", hexf!"-0x1.d69047a3aeb00p-44", hexf!"-0x1.4e061f79144e2p-95",
    hexf!"0x1.8f40b56d28000p-3", hexf!"0x1.de7d755fd2e20p-42", hexf!"0x1.bdc7ecf001489p-94",
    hexf!"0x1.bb9d3b61f0000p-3", hexf!"0x1.c14f1445b1200p-46", hexf!"0x1.a1d78cbdc5b58p-93",
    hexf!"0x1.e7f9c11f08000p-3", hexf!"-0x1.6e3e0000dae70p-43", hexf!"0x1.6a4559fadde98p-94",
    hexf!"0x1.0a2b242ec4000p-2", hexf!"0x1.bb7cf852a5fe8p-42", hexf!"0x1.a6aef11ee43bdp-93",
    hexf!"0x1.205966c764000p-2", hexf!"0x1.ad3a5f2142940p-45", hexf!"0x1.5cc344fa10652p-93",
    hexf!"0x1.3687a98aac000p-2", hexf!"0x1.1623671842f00p-45", hexf!"-0x1.0b428fe1f9e43p-94",
    hexf!"0x1.4cb5ec93f4000p-2", hexf!"0x1.3d50980ea5130p-42", hexf!"0x1.67f0ea083b1c4p-93",
    hexf!"0x1.62e42fefa4000p-2", hexf!"-0x1.8432a1b0e2640p-44", hexf!"0x1.803f2f6af40f3p-93",
    hexf!"0x0.0p+0", hexf!"0x0.0p+0", hexf!"0x0.0p+0",
    hexf!"0x1.62e462b400000p-10", hexf!"0x1.061d003b97318p-42", hexf!"0x1.d7faee66a2e1ep-93",
    hexf!"0x1.62e44c9200000p-9", hexf!"0x1.95a7bff5e2390p-42", hexf!"-0x1.f7e788a871350p-95",
    hexf!"0x1.0a2b1e3300000p-8", hexf!"0x1.2a3a1a65aa3a0p-43", hexf!"-0x1.54599c9605442p-93",
    hexf!"0x1.62e4367c00000p-8", hexf!"-0x1.4a995b6d9ddc0p-45", hexf!"-0x1.56bb79b254f33p-100",
    hexf!"0x1.bb9d449a00000p-8", hexf!"0x1.8a119c42e9bc0p-42", hexf!"-0x1.8ecf7d8d661f1p-93",
    hexf!"0x1.0a2b1f1900000p-7", hexf!"0x1.8863771bd10a8p-42", hexf!"0x1.e9731de7f0155p-94",
    hexf!"0x1.3687ad1100000p-7", hexf!"0x1.e026a347ca1c8p-42", hexf!"0x1.fadc62522444dp-97",
    hexf!"0x1.62e436f280000p-7", hexf!"0x1.25b84f71b70b8p-42", hexf!"-0x1.fcb3f98612d27p-96",
    hexf!"0x1.8f40b7b380000p-7", hexf!"-0x1.62a0a4fd47580p-43", hexf!"0x1.3cb3c35d9f6a1p-93",
    hexf!"0x1.bb9d3abb00000p-7", hexf!"-0x1.0ec48f94d7860p-42", hexf!"-0x1.6b47d410e4cc7p-93",
    hexf!"0x1.e7f9bb2300000p-7", hexf!"0x1.e4415cbc97a00p-43", hexf!"-0x1.3729fdb677231p-93",
    hexf!"0x1.0a2b224780000p-6", hexf!"-0x1.cb73f4505b030p-42", hexf!"-0x1.1b3b3a3bc370ap-93",
    hexf!"0x1.2059691e80000p-6", hexf!"-0x1.abcc3412f2640p-43", hexf!"-0x1.fe6e998e48673p-95",
    hexf!"0x1.3687a76800000p-6", hexf!"-0x1.43901e5c97a90p-42", hexf!"0x1.b54cdd52a5d88p-96",
    hexf!"0x1.4cb5eb5d80000p-6", hexf!"-0x1.8f106f00f13b8p-42", hexf!"-0x1.8f793f5fce148p-93",
    hexf!"0x1.62e432b240000p-6", hexf!"-0x1.745af34bb54b8p-42", hexf!"-0x1.17e3ec05cde70p-97",
    hexf!"0x0.0p+0", hexf!"0x0.0p+0", hexf!"0x0.0p+0",
    hexf!"0x1.62e7b00000000p-14", hexf!"-0x1.868625640a680p-44", hexf!"-0x1.34bf0db910f65p-93",
    hexf!"0x1.62e35f6000000p-13", hexf!"-0x1.2ee3d96b696a0p-43", hexf!"0x1.a2948cd558655p-94",
    hexf!"0x1.0a2b4b2000000p-12", hexf!"0x1.53edbcf116500p-47", hexf!"-0x1.cfc26ccf6d0e4p-97",
    hexf!"0x1.62e4be1000000p-12", hexf!"0x1.783e334614000p-52", hexf!"-0x1.04b96da30e63ap-93",
    hexf!"0x1.bb9e085000000p-12", hexf!"-0x1.60785f20acb20p-43", hexf!"-0x1.f33369bf7dff1p-96",
    hexf!"0x1.0a2b94d000000p-11", hexf!"0x1.fd4b3a2733530p-42", hexf!"-0x1.685a35575eff1p-96",
    hexf!"0x1.368810f800000p-11", hexf!"0x1.7ded26dc81300p-47", hexf!"-0x1.4c4d1abca79bfp-96",
    hexf!"0x1.62e4787800000p-11", hexf!"0x1.7d2bee9a1f630p-42", hexf!"0x1.860233b7ad130p-93",
    hexf!"0x1.8f40cb4800000p-11", hexf!"-0x1.af034eaf471c0p-42", hexf!"0x1.ae748822d57b7p-94",
    hexf!"0x1.bb9d094000000p-11", hexf!"-0x1.7a223013a20f0p-42", hexf!"-0x1.1e499087075b6p-93",
    hexf!"0x1.e7fa32c800000p-11", hexf!"-0x1.b2e67b1b59bd0p-43", hexf!"-0x1.54a41eda30fa6p-93",
    hexf!"0x1.0a2b237000000p-10", hexf!"-0x1.7ad97ff4ac7a0p-44", hexf!"0x1.f932da91371ddp-93",
    hexf!"0x1.2059a33800000p-10", hexf!"-0x1.96422d90df400p-44", hexf!"-0x1.90800fbbf2ed3p-94",
    hexf!"0x1.3687982400000p-10", hexf!"0x1.0f90540018120p-44", hexf!"0x1.9567e01e48f9ap-93",
    hexf!"0x1.4cb602c000000p-10", hexf!"-0x1.0d709a5ec0b50p-43", hexf!"0x1.253dfd44635d2p-94",
    hexf!"0x1.62e462b400000p-10", hexf!"0x1.061d003b97318p-42", hexf!"0x1.d7faee66a2e1ep-93",
    hexf!"0x0.0p+0", hexf!"0x0.0p+0", hexf!"0x0.0p+0",
    hexf!"0x1.63007c0000000p-18", hexf!"-0x1.db0e38e5aaaa0p-43", hexf!"0x1.259a7b94815b9p-93",
    hexf!"0x1.6300f60000000p-17", hexf!"0x1.2b1c755804380p-44", hexf!"0x1.78cabba01e3e4p-93",
    hexf!"0x1.0a21150000000p-16", hexf!"-0x1.5ff2237307590p-42", hexf!"0x1.8074feacfe49dp-95",
    hexf!"0x1.62e1ec0000000p-16", hexf!"-0x1.85d6f6487ce40p-45", hexf!"0x1.05485074b9276p-93",
    hexf!"0x1.bba3010000000p-16", hexf!"-0x1.af5d58a7c9210p-43", hexf!"-0x1.30a8c0fd2ff5fp-93",
    hexf!"0x1.0a32298000000p-15", hexf!"0x1.590faa0883bd0p-43", hexf!"0x1.95e9bda999947p-93",
    hexf!"0x1.3682f10000000p-15", hexf!"0x1.f0224376efaf8p-42", hexf!"-0x1.5843c0db50d10p-93",
    hexf!"0x1.62e3d80000000p-15", hexf!"-0x1.142c13daed4a0p-43", hexf!"0x1.c68a61183ce87p-93",
    hexf!"0x1.8f44dd8000000p-15", hexf!"-0x1.aa489f3999310p-43", hexf!"0x1.11c5c376854eap-94",
    hexf!"0x1.bb96010000000p-15", hexf!"0x1.9904d8b6a3638p-42", hexf!"0x1.8c89554493c8fp-93",
    hexf!"0x1.e7f7440000000p-15", hexf!"0x1.5785ddbe7cba8p-42", hexf!"0x1.e7ff3cde7d70cp-94",
    hexf!"0x1.0a2c530000000p-14", hexf!"-0x1.6d9e8780d0d50p-43", hexf!"0x1.ad9c178106693p-94",
    hexf!"0x1.205d134000000p-14", hexf!"-0x1.214a2e893fcc0p-43", hexf!"0x1.548a9500c9822p-93",
    hexf!"0x1.3685e28000000p-14", hexf!"0x1.e235886461030p-43", hexf!"0x1.2a97b26da2d88p-94",
    hexf!"0x1.4cb6c18000000p-14", hexf!"0x1.2b7cfcea9e0d8p-42", hexf!"-0x1.5095048a6b824p-93",
    hexf!"0x1.62e7b00000000p-14", hexf!"-0x1.868625640a680p-44", hexf!"-0x1.34bf0db910f65p-93"]⟩

/-- Coefficients of the refinement polynomial (pairs `(high, low)`). -/
@[expose] public def refCh : FloatArray := ⟨#[
    hexf!"0x1p-1", hexf!"0x1.24b67ee516e3bp-111", hexf!"-0x1p-2",
    hexf!"-0x1.932ce43199a8dp-110", hexf!"0x1.5555555555555p-3", hexf!"0x1.55540c15cf91fp-57"]⟩

/-- Low-order coefficients of the refinement polynomial. -/
@[expose] public def refCl : FloatArray := ⟨#[
    hexf!"-0x1p-3", hexf!"0x1.9999999a0754fp-4", hexf!"-0x1.55555555c3157p-4"]⟩

/-- Table part of the refinement step shared by `as_asinh_refine` and `as_acosh_refine`: given
`a ≈ log2 z` and `z = 2 ^ e * tf` with `1 ≤ tf < 2`, returns `th + tl = t1 t2 t3 t4` (exactly),
`L[0..2]`, and `ed * log 2 / 2` as `(el0, el1, el2)`. -/
@[expose, inline] public def refineTables (a ed : Float) :
    (Float × Float) × (Float × Float × Float) × (Float × Float × Float) :=
  let v := (a - ed) + hexf!"0x1.00008p+0"
  let i := (v.toBits - ((0x3ff : UInt64) <<< 52)) >>> 36
  let i1 := ((i >>> 12) &&& 0x1f).toNat
  let i2 := ((i >>> 8) &&& 0xf).toNat
  let i3 := ((i >>> 4) &&& 0xf).toNat
  let i4 := (i &&& 0xf).toNat
  let el2 := hexf!"-0x1.9ff0342542fc3p-91" * ed
  let el1 := hexf!"0x1.ef35793c768p-46" * ed
  let el0 := hexf!"0x1.62e42fefa38p-2" * ed
  let ll (m : Nat) : Float :=
    (LL[3 * i1 + m]! + LL[51 + 3 * i2 + m]!) + (LL[102 + 3 * i3 + m]! + LL[153 + 3 * i4 + m]!)
  let t12 := t1[i1]! * t2[i2]!
  let t34 := t3[i3]! * t4[i4]!
  let th := t12 * t34
  ((th, Float.fma t12 t34 (-th)), (ll 0 + el0, ll 1, ll 2), (el0, el1, el2))

/-- Accurate path (`as_asinh_refine`): `zh + zl ≈ |x| + sqrt (x ^ 2 + 1)` (or half of it when
`zl = 0`), and `a ≈ log2 (zh + zl)`. -/
@[expose] public def refine (x zh zl a : Float) : Float :=
  let tz := zh.toBits
  let e : Int64 := (tz >>> 52).toInt64 - 0x3ff + (if zl == 0.0 then 1 else 0)
  let tf := Float.ofBits ((tz &&& (0xfffffffffffff : UInt64)) ||| ((0x3ff : UInt64) <<< 52))
  let ed := e.toFloat
  let ((th, tl), (l0, l1, l2), (_, el1, el2)) := refineTables a ed
  let dh := th * tf
  let dl := Float.fma th tf (-dh)
  let sh := tl * tf
  let sl := Float.fma tl tf (-sh)
  let (xh, xl) := fastTwoSum (dh - 1.0) dl
  let xl := if zl != 0.0 then
      xl + th * Float.ofBits (zl.toBits - (e <<< 52).toUInt64)
    else xl
  let (xh, xl) := addDD xh xl sh sl
  let sl := xh * (refCl[0]! + xh * (refCl[1]! + xh * refCl[2]!))
  let (sh, sl) := polyDD xh xl refCh 3 sl
  let (sh, sl) := mulDD xh xl sh sl
  let (sh, sl) := addDD sh sl el1 el2
  let (sh, sl) := addDD sh sl l1 l2
  let (v0, v2) := fastTwoSum l0 sh
  let (v1, v2) := fastTwoSum v2 sl
  let (v0, v1) := fastTwoSum v0 v1
  let (v1, v2) := fastTwoSum v1 v2
  let s2 := Float.copySign 2.0 x
  let v0 := v0 * s2
  let v1 := Sinh.nudge (v1 * s2) (v2 * s2)
  let t := v1.toBits
  let er := (t + 41) &&& (0xfffffffffffff : UInt64)
  let b0 : UInt64 := v0.toBits
  let de := ((b0 >>> 52) &&& (0x7ff : UInt64)) - ((t >>> 52) &&& (0x7ff : UInt64))
  let res := v0 + v1
  if de > 99 || er < 80 then database x res else res

/-- Coefficients for `0x1.ap-26 ≤ |x| < 0x1p-12`. -/
@[expose] public def cs2 : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-3", hexf!"0x1.3333327c57c6p-4"]⟩

/-- Coefficients for `0x1p-12 ≤ |x| < 0x1.3p-6`. -/
@[expose] public def cs3 : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-3", hexf!"0x1.333333332f2ffp-4", hexf!"-0x1.6db6d9a665159p-5",
    hexf!"0x1.f186866d775fp-6"]⟩

/-- Coefficients for `0x1.3p-6 ≤ |x| < 0x1.bp-4`. -/
@[expose] public def cs4 : FloatArray := ⟨#[
    hexf!"-0x1.5555555555555p-3", hexf!"0x1.333333333331p-4", hexf!"-0x1.6db6db6da466cp-5",
    hexf!"0x1.f1c71c2ea7be4p-6", hexf!"-0x1.6e8b651b09d72p-6", hexf!"0x1.1c309fc0e69c2p-6",
    hexf!"-0x1.bab7833c1ep-7"]⟩

end CRMath.Asinh

open CRMath CRMath.Asinh in
/-- `asinh x`, correctly rounded to nearest even. Odd, with `asinh (±∞) = ±∞`. Port of CORE-MATH's
`cr_asinh`. -/
@[expose] public def Float.crAsinh (x : Float) : Float :=
  let ax := x.abs
  let u := ax.toBits
  if u < 0x3fbb000000000000 then -- |x| < 0x1.bp-4
    if u < 0x3e57137449123ef7 then -- |x| < 0x1.7137449123ef7p-26
      if u == 0 then x else Float.fma hexf!"-0x1p-60" x x
    else
      let x2h := x * x
      let x2l := Float.fma x x (-x2h)
      let x3h := x2h * x
      let sl :=
        if u < 0x3f93000000000000 then -- |x| < 0x1.3p-6
          if u < 0x3f30000000000000 then -- |x| < 0x1p-12
            if u < 0x3e5a000000000000 then x3h * hexf!"-0x1.5555555555555p-3" -- |x| < 0x1.ap-26
            else x3h * (cs2[0]! + x2h * cs2[1]!)
          else x3h * (cs3[0]! + x2h * (cs3[1]! + x2h * (cs3[2]! + x2h * cs3[3]!)))
        else -- 0x1.3p-6 ≤ |x| < 0x1.bp-4
          let c1 := cs4[1]! + x2h * cs4[2]!
          let c3 := cs4[3]! + x2h * cs4[4]!
          let c5 := cs4[5]! + x2h * cs4[6]!
          let x4 := x2h * x2h
          x3h * (cs4[0]! + x2h * (c1 + x4 * (c3 + x4 * c5)))
      let eps := hexf!"0x1.79p-53" * x3h
      let lb := x + (sl - eps)
      let ub := x + (sl + eps)
      if lb == ub then lb else zero x x2h x2l
  else if u ≥ 0x7ff0000000000000 then x + x -- ±∞ or NaN
  else
    let (x2h, x2l, ah, al, off) : Float × Float × Float × Float × UInt64 :=
      if u < 0x4190000000000000 then -- |x| < 0x1p+26
        let x2h := x * x
        let x2l := Float.fma x x (-x2h)
        let (th, tl) :=
          if u < 0x3ff0000000000000 then DoubleDouble.fastTwoSum 1.0 x2h
          else DoubleDouble.fastTwoSum x2h 1.0
        let tl := tl + x2l
        let ah := th.sqrt
        let rs := 0.5 / th
        let al := (tl - Float.fma ah ah (-th)) * (rs * ah)
        let (ah, tl) := DoubleDouble.fastTwoSum ah ax
        (x2h, x2l, ah, al + tl, 0x3ff)
      else if u < 0x4330000000000000 then (0, 0, 2.0 * ax, 0.5 / ax, 0x3ff) -- |x| < 0x1p+52
      else (0, 0, ax, 0, 0x3fe)
    let t := ah.toBits
    let ed := ((t >>> 52).toInt64 - off.toInt64).toFloat
    let (dx, f, lh, l1lo, l2lo) := logFast (t &&& 0xfffffffffffff)
    let lh := hexf!"0x1.62e42fefa38p-1" * ed + lh
    let ll := ((((hexf!"0x1.ef35793c7673p-45" * ed + l1lo) + l2lo) + al / ah) + f) + dx
    let sgn := Float.copySign 1.0 x
    let lh := lh * sgn
    let ll := ll * sgn
    let eps := hexf!"0x1.80df744ce99c7p-63" -- 1.63e-19
    let lb := lh + (ll - eps)
    let ub := lh + (ll + eps)
    if lb == ub then lb
    else if ax < hexf!"0x1p-2" then zero x x2h x2l
    else refine x ah al (hexf!"0x1.71547652b82fep+0" * lb.abs)
