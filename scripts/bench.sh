#!/usr/bin/env bash
# Times every function in Lean (`crmath-check bench`) and in CORE-MATH's C code (`native/bench`)
# on the same pseudo-random inputs, keeps the fastest of RUNS runs of N calls, and writes the
# comparison table to BENCHMARKS.md. Run it on an otherwise idle machine.
# Usage: scripts/bench.sh [N] [RUNS]   (defaults: 10000000 calls, 5 runs). Needs a C compiler.
set -euo pipefail
N=${1:-10000000}
RUNS=${2:-5}
lake build crmath-check
make -s -C native bench
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

# best CMD...: runs CMD RUNS times and prints `name min-ns` for each function
best() {
  for ((i = 0; i < RUNS; i++)); do "$@"; done |
    awk '{ if (!($1 in m) || $2 < m[$1]) m[$1] = $2 } END { for (k in m) print k, m[k] }' | sort
}
best .lake/build/bin/crmath-check bench "$N" > "$TMP/lean"
best native/bench "$N" > "$TMP/c"

cpu=$(grep -m1 'model name' /proc/cpuinfo 2>/dev/null | sed 's/.*: //' || true)
[ -n "$cpu" ] || cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m)
cc=$(${CC:-cc} --version | head -1)
lean=$(lake env lean --version | sed -n 's/.*version \([^,]*\),.*/\1/p')
commit=$(git rev-parse --short HEAD)

{
  cat <<HEADER
# Benchmarks

Time per call in nanoseconds of each function in this library (Lean) and in CORE-MATH's C code (C),
and their ratio, on the same $N pseudo-random inputs; the fastest of $RUNS runs. The inputs are
uniform in the ranges listed in \`bench\` in \`tools/Check.lean\` (for example \`[-20, 20]\` for
\`expm1\` and \`[0.1, 10] × [-20, 20]\` for \`pow\`). The loops add up the results, so these are
throughput timings, and "none" is the cost of the loop itself.

Regenerate this file with \`scripts/bench.sh\` on an idle machine. Timings vary between machines and,
by up to about 30%, between builds on the same machine.

- Measured at commit \`$commit\`
- Lean: $lean
- C compiler: $cc, with \`-O2\`
- CPU: $cpu
- Date: $(date -u +%Y-%m-%d)

HEADER
  for t in 32 64; do
    if [ $t = 32 ]; then echo "## \`Float32\`"; else echo "## \`Float\`"; fi
    echo
    echo "| Function | Lean (ns) | C (ns) | Lean / C |"
    echo "|---|---:|---:|---:|"
    join "$TMP/lean" "$TMP/c" | awk -v p="f$t." '
      index($1, p) == 1 {
        f = substr($1, length(p) + 1)
        line = sprintf("| %s | %.1f | %.1f | %.1f |", f, $2, $3, $2 / $3)
        if (f == "none") none = line; else print line
      }
      END { print none }'
    echo
  done
} > BENCHMARKS.md
echo "wrote BENCHMARKS.md"
