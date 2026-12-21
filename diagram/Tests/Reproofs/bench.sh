#!/usr/bin/env bash
# Benchmark the conventional re-proofs against their Mathlib baselines (C2, PLAN §11.1 item 6).
#
# Usage (from `diagram/`, after `lake build Tests`):
#   Tests/Reproofs/bench.sh [RUNS] [CASE...]
# e.g. `Tests/Reproofs/bench.sh 3` or `Tests/Reproofs/bench.sh 5 R6MulAntipode R7AntipodeComul`.
#
# For every case `Tests/Reproofs/<CASE>.lean` and its baseline `Tests/MathlibProofs/<CASE>.lean`,
# each file is elaborated RUNS times with `trace.profiler`, and the time of every
# `elaborating proof of <decl>` node (tactic execution + term sharing + kernel check of that
# declaration, as reported by Lean) is recorded.  Theorems are paired by their last name
# component; the table shows the minimum over the runs (the machine is shared, so the minimum is
# the most stable statistic), and the median in brackets.
set -euo pipefail
cd "$(dirname "$0")/../.."
RUNS=${1:-3}
shift || true
if [ $# -gt 0 ]; then CASES=("$@"); else
  CASES=()
  for f in Tests/Reproofs/*.lean; do CASES+=("$(basename "$f" .lean)"); done
fi
RAW=$(mktemp /var/tmp/diagram-bench.XXXXXX)
for c in "${CASES[@]}"; do
  for kind in Reproofs MathlibProofs; do
    f=Tests/$kind/$c.lean
    [ -f "$f" ] || continue
    for _ in $(seq "$RUNS"); do
      T=$(mktemp -d /var/tmp/diagram-bench-tmp.XXXXXX)
      TMPDIR=$T lake lean "$f" -- -Dtrace.profiler=true -Dtrace.profiler.threshold=1 2>&1 \
        | grep -E '^\[Elab\.async\] \[[0-9.]+\] .*elaborating proof of ' \
        | sed -E "s/^\[Elab\.async\] \[([0-9.]+)\] .*elaborating proof of (.*)$/$c $kind \2 \1/" \
        >> "$RAW" || true
      rm -r "$T"
    done
  done
done
python3 -I - "$RAW" <<'PY'
import sys, statistics, collections
rows = collections.defaultdict(list)
for line in open(sys.argv[1]):
    c, kind, name, t = line.split()
    rows[(c, kind, name.split('.')[-1])].append(float(t))
def fmt(ts): return f"{min(ts):6.3f} [{statistics.median(ts):6.3f}]" if ts else " " * 15
cases = sorted({(c, n) for (c, k, n) in rows if k == "Reproofs"})
print(f"| case | theorem | re-proof s | baseline s | ratio |")
print(f"|---|---|---:|---:|---:|")
for c, n in cases:
    r = rows.get((c, "Reproofs", n), []); b = rows.get((c, "MathlibProofs", n), [])
    ratio = f"{min(r)/min(b):5.2f}" if r and b and min(b) > 0 else "—"
    print(f"| {c} | {n} | {fmt(r)} | {fmt(b) if b else '—'} | {ratio} |")
PY
rm "$RAW"
