import CRMath

def hexVal (s : String) : UInt64 :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else (c.toLower.toNat - 87)).toUInt64) 0

def hex16 (n : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 n.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def isNaNBits (b : UInt64) : Bool := b &&& 0x7fffffffffffffff > 0x7ff0000000000000

/-- `check-vec`: lines "x y flags" in TestFloat format; prints mismatches. -/
def vec (path : String) : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for line in (← IO.FS.lines path) do
    match line.splitOn " " with
    | x :: y :: _ =>
      n := n + 1
      let r := (Float.ofBits (hexVal x)).crExpm1.toBits
      let e := hexVal y
      unless r == e || (isNaNBits r && isNaNBits e) do
        bad := bad + 1
        if bad ≤ 20 then IO.println s!"MISMATCH x={x} got={hex16 r} want={y}"
    | _ => pure ()
  IO.println s!"{n} cases, {bad} mismatches"
  return if bad == 0 then 0 else 1

/-- `bits`: reads hex inputs from stdin, prints hex results. -/
partial def bits : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return
    let x := hexVal (line.trimAscii.toString)
    stdout.putStrLn (hex16 (Float.ofBits x).crExpm1.toBits)
    loop
  loop
  return 0

/-- Tight benchmark loop over `n` pseudo-random inputs in `[-40, 40]`. -/
@[specialize] def benchLoop (f : Float → Float) : Nat → UInt64 → Float → Float
  | 0, _, acc => acc
  | n + 1, st, acc =>
    let st := st * 6364136223846793005 + 1442695040888963407
    let x := (st >>> 11).toFloat * 1.1102230246251565e-16 * 80.0 - 40.0
    benchLoop f n st (acc + f x)

def timeIt (name : String) (n : Nat) (f : Float → Float) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let acc := benchLoop f n 0x9e3779b97f4a7c15 0
  let t1 ← IO.monoNanosNow
  IO.println s!"{name}: {(t1 - t0).toFloat / n.toFloat} ns/call (acc {acc})"

def bench (n : Nat) : IO UInt32 := do
  timeIt "identity" n id
  timeIt "libm exp x - 1" n (fun x => x.exp - 1)
  timeIt "crExpm1" n Float.crExpm1
  timeIt "Float32 libm expm1 via exp" n (fun x => (x.toFloat32.exp - 1).toFloat)
  timeIt "Float32.crExpm1" n (fun x => (Float32.crExpm1 x.toFloat32).toFloat)
  return 0

/-- Hash of `crExpm1` results for inputs `blk * 2^20 + i`; NaNs canonicalized. -/
def blockHash32 (blk : UInt32) : UInt64 := Id.run do
  let mut h : UInt64 := 0
  for i in [0:1 <<< 20] do
    let x := (blk <<< 20) + i.toUInt32
    let r := (Float32.ofBits x).crExpm1.toBits
    let r := if r &&& 0x7fffffff > 0x7f800000 then 0x7fc00000 else r
    h := h * (0x100000001b3 : UInt64) + (r.toUInt64 ^^^ (x.toUInt64 <<< 32))
  return h

/-- `hash32 a b`: prints block hashes for blocks `a ≤ blk < b` (4096 blocks in all). -/
def hash32 (a b : Nat) : IO UInt32 := do
  for blk in [a:b] do
    IO.println s!"{blk} {blockHash32 blk.toUInt32}"
  return 0

def vec32 (path : String) : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for line in (← IO.FS.lines path) do
    match line.splitOn " " with
    | x :: y :: _ =>
      n := n + 1
      let r := (Float32.ofBits (hexVal x).toUInt32).crExpm1.toBits
      let e := (hexVal y).toUInt32
      let nan (b : UInt32) := b &&& 0x7fffffff > 0x7f800000
      unless r == e || (nan r && nan e) do
        bad := bad + 1
        if bad ≤ 20 then IO.println s!"MISMATCH x={x} got={r} want={y}"
    | _ => pure ()
  IO.println s!"{n} cases, {bad} mismatches"
  return if bad == 0 then 0 else 1

def main : List String → IO UInt32
  | ["vec", p] => vec p
  | ["bits"] => bits
  | ["vec32", p] => vec32 p
  | ["hash32", a, b] => hash32 a.toNat! b.toNat!
  | ["bench", n] => bench n.toNat!
  | _ => do IO.println "usage: check (vec FILE | bits | bench N)"; return 2
