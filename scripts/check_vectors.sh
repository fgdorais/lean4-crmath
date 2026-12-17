#!/usr/bin/env bash
# Checks the ports against the mpmath test vectors in test/vectors, which are independent of
# CORE-MATH's code (see test/vectors/gen.py). Needs no C compiler and takes a few seconds.
# Usage: scripts/check_vectors.sh [FUNCTION...]   (default: all)
set -euo pipefail
lake build crmath-check
CHECK=.lake/build/bin/crmath-check
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
FUNCS=("$@")
[ ${#FUNCS[@]} -eq 0 ] && FUNCS=($(ls test/vectors | sed -n 's/^f64_\(.*\)\.txt\.gz$/\1/p'))
status=0
for f in "${FUNCS[@]}"; do
  for w in 64 32; do
    v=test/vectors/f${w}_$f.txt.gz
    [ -f "$v" ] || continue
    zcat "$v" > "$TMP/v"
    printf '%-6s %-8s ' "f$w" "$f"
    if [ $w = 64 ]; then $CHECK vec $f "$TMP/v" || status=1
    else $CHECK vec32 $f "$TMP/v" || status=1; fi
  done
done
exit $status
