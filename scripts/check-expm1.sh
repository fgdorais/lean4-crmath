#!/usr/bin/env bash
# Compares Float.crExpm1 and Float32.crExpm1 with CORE-MATH's C code:
#  - Float: all hard-to-round cases in expm1.wc plus 5M random inputs, bit for bit
#    (NaN payloads excepted: Lean canonicalizes NaNs);
#  - Float32: all 2^32 inputs, compared by block hashes.
# Needs a C compiler and python3. Run from the repository root.
set -euo pipefail
JOBS=${JOBS:-$(nproc)}
lake build crmath-check
make -s -C native
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

echo "== Float: test vectors"
zcat test/vectors/f64_expm1.txt.gz > "$TMP/v64"
.lake/build/bin/crmath-check vec "$TMP/v64"
zcat test/vectors/f32_expm1.txt.gz > "$TMP/v32"
.lake/build/bin/crmath-check vec32 "$TMP/v32"

echo "== Float: hard cases + random inputs against CORE-MATH"
python3 scripts/gen_inputs64.py native/core-math/binary64/expm1/expm1.wc -50 720 > "$TMP/in"
native/ref64-expm1 < "$TMP/in" > "$TMP/c"
.lake/build/bin/crmath-check bits < "$TMP/in" | tr a-f A-F > "$TMP/l"
paste "$TMP/in" "$TMP/c" "$TMP/l" | awk '
  function nan(b) { return (substr(b,1,3) == "7FF" || substr(b,1,3) == "FFF") && substr(b,4) != "0000000000000" }
  { n++ } $2 != $3 && !(nan($2) && nan($3)) { bad++; if (bad <= 10) print "MISMATCH", $0 }
  END { printf "%d inputs, %d mismatches\n", n, bad; exit bad > 0 }'

echo "== Float32: exhaustive against CORE-MATH ($JOBS jobs)"
per=$(( (4096 + JOBS - 1) / JOBS ))
for ((k = 0; k < JOBS; k++)); do
  a=$((k * per)); b=$(( (k + 1) * per < 4096 ? (k + 1) * per : 4096 ))
  .lake/build/bin/crmath-check hash32 $a $b > "$TMP/l32.$k" &
  native/hash32-expm1 $a $b > "$TMP/c32.$k" &
done
wait
for ((k = 0; k < JOBS; k++)); do cat "$TMP/l32.$k"; done > "$TMP/l32"
for ((k = 0; k < JOBS; k++)); do cat "$TMP/c32.$k"; done > "$TMP/c32"
if cmp -s "$TMP/l32" "$TMP/c32"; then
  echo "all 2^32 inputs identical"
else
  echo "MISMATCH in blocks:"; diff "$TMP/l32" "$TMP/c32" | grep '^<' | head
  exit 1
fi
