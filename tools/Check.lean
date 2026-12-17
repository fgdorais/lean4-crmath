import CRMath

/-!
# `crmath-check`

Compares the ports with reference results. See `scripts/check.sh`.

* `crmath-check vec F FILE`: checks the `Float` function `F` on TestFloat-style lines `x y flags`
  (hexadecimal bit patterns; a binary function reads `x y z flags`).
* `crmath-check vec32 F FILE`: the same for `Float32`.
* `crmath-check bits F`: reads `Float` inputs (one or two hex bit patterns per line) from stdin
  and prints the results.
* `crmath-check hash32 F A B`: prints a hash of the `Float32` results for each block of `2 ^ 20`
  inputs with index in `[A, B)` (4096 blocks in all); `native/hash32.c` prints the same hashes.
* `crmath-check bench N`: times each function on `N` inputs.
-/

/-- Unary `Float` functions by name. -/
def unary64 : List (String × (Float → Float)) :=
  [("expm1", Float.crExpm1), ("log1p", Float.crLog1p), ("cbrt", Float.crCbrt), ("exp", Float.crExp),
   ("exp2", Float.crExp2), ("log", Float.crLog), ("log2", Float.crLog2),
   ("log10", Float.crLog10), ("sinh", Float.crSinh),
   ("cosh", Float.crCosh), ("tanh", Float.crTanh),
   ("asinh", Float.crAsinh), ("acosh", Float.crAcosh),
   ("atanh", Float.crAtanh), ("asin", Float.crAsin), ("acos", Float.crAcos),
   ("atan", Float.crAtan),
   ("sin", Float.crSin), ("cos", Float.crCos), ("tan", Float.crTan)]

/-- Binary `Float` functions by name. -/
def binary64 : List (String × (Float → Float → Float)) :=
  [("hypot", Float.crHypot), ("atan2", Float.crAtan2), ("pow", Float.crPow)]

/-- Binary `Float32` functions by name. -/
def binary32 : List (String × (Float32 → Float32 → Float32)) :=
  [("hypot", Float32.crHypot), ("atan2", Float32.crAtan2), ("pow", Float32.crPow)]

/-- Unary `Float32` functions by name. -/
def unary32 : List (String × (Float32 → Float32)) :=
  [("expm1", Float32.crExpm1), ("log1p", Float32.crLog1p), ("cbrt", Float32.crCbrt),
   ("exp", Float32.crExp), ("exp2", Float32.crExp2), ("log", Float32.crLog),
   ("log2", Float32.crLog2), ("log10", Float32.crLog10), ("sinh", Float32.crSinh),
   ("cosh", Float32.crCosh), ("tanh", Float32.crTanh), ("asinh", Float32.crAsinh),
   ("acosh", Float32.crAcosh), ("atanh", Float32.crAtanh), ("asin", Float32.crAsin),
   ("acos", Float32.crAcos), ("atan", Float32.crAtan), ("sin", Float32.crSin),
   ("cos", Float32.crCos), ("tan", Float32.crTan)]

def hexVal (s : String) : UInt64 :=
  s.foldl (init := 0) fun n c =>
    n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87).toUInt64

def hexN (w : Nat) (n : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 n.toNat)
  String.ofList (List.replicate (w - s.length) '0') ++ s

def isNaN64 (b : UInt64) : Bool := b &&& 0x7fffffffffffffff > 0x7ff0000000000000
def isNaN32 (b : UInt64) : Bool := b &&& 0x7fffffff > 0x7f800000

def find {α} (fs : List (String × α)) (name : String) : IO α :=
  match fs.lookup name with
  | some f => pure f
  | none => throw <| .userError s!"unknown function {name}"

/-- Checks `f` on the lines of `path`; `f` maps the input fields to the result bits. -/
def vecWith (path : String) (arity : Nat) (isNaN : UInt64 → Bool) (w : Nat)
    (f : List UInt64 → UInt64) : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for line in (← IO.FS.lines path) do
    let fields := (line.splitOn " ").filter (· ≠ "")
    if fields.length ≤ arity then continue
    n := n + 1
    let args := (fields.take arity).map hexVal
    let e := hexVal fields[arity]!
    let r := f args
    unless r == e || (isNaN r && isNaN e) do
      bad := bad + 1
      if bad ≤ 20 then IO.println s!"MISMATCH {line}: got {hexN w r}"
  IO.println s!"{n} cases, {bad} mismatches"
  return if bad == 0 then 0 else 1

partial def bits (f : List UInt64 → UInt64) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return
    let args := ((line.trimAscii.toString.splitOn " ").filter (· ≠ "")).map hexVal
    stdout.putStrLn (hexN 16 (f args))
    loop
  loop
  return 0

/-- Hash of the results of `f` on inputs `blk * 2 ^ 20 + i`; NaNs canonicalized. -/
def blockHash32 (f : Float32 → Float32) (blk : UInt32) : UInt64 := Id.run do
  let mut h : UInt64 := 0
  for i in [0:1 <<< 20] do
    let x := (blk <<< 20) + i.toUInt32
    let r := (f (Float32.ofBits x)).toBits
    let r := if r &&& 0x7fffffff > 0x7f800000 then 0x7fc00000 else r
    h := h * (0x100000001b3 : UInt64) + (r.toUInt64 ^^^ (x.toUInt64 <<< 32))
  return h

/-- Tight benchmark loop over `n` pseudo-random inputs in `[lo, hi]`. -/
@[specialize] def benchLoop (f : Float → Float) (lo hi : Float) :
    Nat → UInt64 → Float → Float
  | 0, _, acc => acc
  | n + 1, st, acc =>
    let st := st * 6364136223846793005 + 1442695040888963407
    let x := (st >>> 11).toFloat * 1.1102230246251565e-16 * (hi - lo) + lo
    benchLoop f lo hi n st (acc + f x)

def timeIt (name : String) (n : Nat) (lo hi : Float) (f : Float → Float) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let acc := benchLoop f lo hi n 0x9e3779b97f4a7c15 0
  let t1 ← IO.monoNanosNow
  IO.println s!"{name}: {(t1 - t0).toFloat / n.toFloat} ns/call (acc {acc})"

def bench (n : Nat) : IO UInt32 := do
  timeIt "loop overhead" n (-40) 40 id
  timeIt "Float.crExpm1 [-40, 40]" n (-40) 40 Float.crExpm1
  timeIt "Float32.crExpm1 [-40, 40]" n (-40) 40 (fun x => (Float32.crExpm1 x.toFloat32).toFloat)
  timeIt "Float.crLog1p [-0.9, 100]" n (-0.9) 100 Float.crLog1p
  timeIt "Float32.crLog1p [-0.9, 100]" n (-0.9) 100 (fun x => (Float32.crLog1p x.toFloat32).toFloat)
  return 0

def main : List String → IO UInt32
  | ["vec", name, p] => do
    match unary64.lookup name with
    | some f => vecWith p 1 isNaN64 16 fun a => (f (Float.ofBits a[0]!)).toBits
    | none =>
      let f ← find binary64 name
      vecWith p 2 isNaN64 16 fun a => (f (Float.ofBits a[0]!) (Float.ofBits a[1]!)).toBits
  | ["vec32", name, p] => do
    match unary32.lookup name with
    | some f => vecWith p 1 isNaN32 8 fun a => (f (Float32.ofBits a[0]!.toUInt32)).toBits.toUInt64
    | none =>
      let f ← find binary32 name
      vecWith p 2 isNaN32 8 fun a =>
        (f (Float32.ofBits a[0]!.toUInt32) (Float32.ofBits a[1]!.toUInt32)).toBits.toUInt64
  | ["bits", name] => do
    match unary64.lookup name with
    | some f => bits fun a => (f (Float.ofBits a[0]!)).toBits
    | none =>
      let f ← find binary64 name
      bits fun a => (f (Float.ofBits a[0]!) (Float.ofBits a[1]!)).toBits
  | ["bits32", name] => do
    let f ← find binary32 name
    bits fun a =>
      (f (Float32.ofBits a[0]!.toUInt32) (Float32.ofBits a[1]!.toUInt32)).toBits.toUInt64
  | ["hash32", name, a, b] => do
    let f ← find unary32 name
    for blk in [a.toNat!:b.toNat!] do
      IO.println s!"{blk} {blockHash32 f blk.toUInt32}"
    return 0
  | ["bench", n] => bench n.toNat!
  | _ => do
    IO.println "usage: crmath-check (vec F FILE | vec32 F FILE | bits F | hash32 F A B | bench N)"
    return 2
