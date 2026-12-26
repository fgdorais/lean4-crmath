#!/usr/bin/env bash
# Compares the ports with CORE-MATH's C code (vendored in native/core-math), bit for bit except
# NaN payloads (Lean canonicalizes NaNs):
#  - unary Float functions: CORE-MATH's hard-to-round cases plus 5M random inputs;
#  - unary Float32 functions: all 2^32 inputs, compared by block hashes;
#  - binary functions: the hard cases plus millions of random pairs (for pow, pairs whose power
#    stays in range, bases near 1 and exact powers);
#  - the mpmath test vectors in test/vectors;
#  - the compiled Float32 <-> Float conversions against their logical models.
# Usage: scripts/check.sh [FUNCTION...]   (default: all functions and the conversions).
# Needs a C compiler and python3.
set -euo pipefail
JOBS=${JOBS:-$(nproc)}
FUNCS=("$@")
[ ${#FUNCS[@]} -eq 0 ] && FUNCS=(expm1 log1p hypot exp exp2 log log2 log10 cbrt
  sinh cosh tanh asinh acosh atanh asin acos atan atan2 sin cos tan sincos pow)
lake build crmath-check
make -s -C native
CHECK=.lake/build/bin/crmath-check
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

if [ $# -eq 0 ]; then # only in a full run
echo "== Float32 <-> Float conversions (compiled casts vs logical models, $JOBS jobs)"
per=$(( (4096 + JOBS - 1) / JOBS ))
for ((k = 0; k < JOBS; k++)); do
  a=$((k * per)); b=$(( (k + 1) * per < 4096 ? (k + 1) * per : 4096 ))
  $CHECK conv $a $b > "$TMP/conv.$k" &
done
fail=0
for ((k = 0; k < JOBS; k++)); do wait -n || fail=1; done
cat "$TMP"/conv.*
[ $fail = 0 ] || { echo "conversion MISMATCH"; exit 1; }
fi

# compare W INPUTS C_OUT LEAN_OUT [K]: mismatches other than NaN against NaN, for K results per line
compare() {
  paste -d' ' "$2" "$3" "$4" | python3 -c '
import sys
w = int(sys.argv[1]); k = int(sys.argv[2])
mask = (1 << (w - 1)) - 1; inf = 0x7ff << 52 if w == 64 else 0xff << 23
n = bad = 0
for line in sys.stdin:
    f = line.split(); n += 1
    x, r = f[:-2*k], [int(t, 16) for t in f[-2*k:]]
    cs, ls = r[:k], r[k:]
    if any(c != l and not ((c & mask) > inf and (l & mask) > inf) for c, l in zip(cs, ls)):
        bad += 1
        if bad <= 10: print("MISMATCH", *x, "C:", *map("%X".__mod__, cs), "Lean:", *map("%X".__mod__, ls))
print(f"{n} inputs, {bad} mismatches")
sys.exit(bad > 0)' "$1" "${5:-1}"
}

range_of() {
  case $1 in
    expm1) echo "-50 720" ;;
    log1p) echo "-1 1000" ;;
    exp) echo "-746 710" ;;
    exp2) echo "-1076 1025" ;;
    log | log2 | log10) echo "0.99 1.01" ;;
    sinh | cosh) echo "-720 720" ;;
    tanh) echo "-20 20" ;;
    acosh) echo "1 1000" ;;
    atanh | asin | acos) echo "-1 1" ;;
    *) echo "-1000 1000" ;;
  esac
}

for f in "${FUNCS[@]}"; do
  echo "== $f"
  for w in 64 32; do
    v=test/vectors/f${w}_$f.txt.gz
    if [ -f "$v" ]; then
      zcat "$v" > "$TMP/v"
      if [ $w = 64 ]; then $CHECK vec $f "$TMP/v"; else $CHECK vec32 $f "$TMP/v"; fi
    fi
  done
  if [ "$f" != hypot ] && [ "$f" != atan2 ] && [ "$f" != pow ]; then
    echo "Float: hard cases + random inputs"
    python3 scripts/gen_inputs64.py native/core-math/binary64/$f/$f.wc $(range_of $f) > "$TMP/in"
    native/ref64-$f < "$TMP/in" > "$TMP/c"
    $CHECK bits $f < "$TMP/in" > "$TMP/l"
    k=1; [ "$f" = sincos ] && k=2 # number of results
    compare 64 "$TMP/in" "$TMP/c" "$TMP/l" $k
    echo "Float32: all 2^32 inputs ($JOBS jobs)"
    per=$(( (4096 + JOBS - 1) / JOBS ))
    for ((k = 0; k < JOBS; k++)); do
      a=$((k * per)); b=$(( (k + 1) * per < 4096 ? (k + 1) * per : 4096 ))
      $CHECK hash32 $f $a $b > "$TMP/l32.$k" &
      native/hash32-$f $a $b > "$TMP/c32.$k" &
    done
    wait
    for ((k = 0; k < JOBS; k++)); do cat "$TMP/l32.$k"; done > "$TMP/l32"
    for ((k = 0; k < JOBS; k++)); do cat "$TMP/c32.$k"; done > "$TMP/c32"
    if cmp -s "$TMP/l32" "$TMP/c32"; then echo "all 2^32 inputs identical"
    else echo "MISMATCH in blocks:"; diff "$TMP/l32" "$TMP/c32" | grep '^<' | head; exit 1; fi
  else
    echo "Float: hard cases + random pairs"
    if [ "$f" = pow ]; then
      python3 scripts/gen_inputs_pow.py 64 native/core-math/binary64/pow/pow.wc > "$TMP/in"
    else
      python3 scripts/gen_inputs64_2.py native/core-math/binary64/$f/$f.wc > "$TMP/in"
    fi
    native/ref64-$f < "$TMP/in" > "$TMP/c"
    $CHECK bits $f < "$TMP/in" > "$TMP/l"
    compare 64 "$TMP/in" "$TMP/c" "$TMP/l"
    echo "Float32: random pairs"
    wc32=native/core-math/binary32/$f/${f}f.wc
    [ -f "$wc32" ] || wc32=
    if [ "$f" = pow ]; then
      python3 scripts/gen_inputs_pow.py 32 native/core-math/binary32/pow/powf.wc > "$TMP/in"
    else
      python3 scripts/gen_inputs32_2.py 2000000 $wc32 > "$TMP/in"
    fi
    native/ref32-$f < "$TMP/in" > "$TMP/c"
    $CHECK bits32 $f < "$TMP/in" > "$TMP/l"
    compare 32 "$TMP/in" "$TMP/c" "$TMP/l"
  fi
done
