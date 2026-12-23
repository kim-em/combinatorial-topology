#!/usr/bin/env bash
# Measure the provisional performance gates of PLAN §11.2 on the 30-coupon fixtures.
#
# Usage (from `diagram/`):  ../scripts/bench-gates.sh [RUNS]
#
# Prints the machine, the Lean pin, the size of the committed frontend bundle and, for RUNS fresh `lean` processes each (default 5):
#   * imports: elaborating a file with only the fixtures' imports (the cold start of a process);
#   * replay:  headless replay of Tests/Bench/Coupons.lean (the 30-coupon proofs and the refuted
#              goal), wall time and peak resident memory;
# then one run of bench/Gates.lean, which reports in-process times (first call, and p50/p95 over
# 30 warm runs) of the scene, the selection previews and `decide`, the proof sizes and the peak
# memory of that process.  Times are wall-clock on whatever else the machine is running: record
# the load average with them.  Nothing here asserts a budget.
#
# Uses `lake lean` (see scripts/replay.sh) and a private TMPDIR (leanprover/lean4#17238).
set -euo pipefail
RUNS=${1:-5}
scratch=$(mktemp -d "${RUNNER_TEMP:-/var/tmp}/bench-gates.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
export TMPDIR="$scratch"

echo "## Machine"
echo "cpu: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ *//'), $(nproc) threads"
echo "memory: $(awk '/MemTotal/ {printf "%.0f GiB", $2 / 1048576}' /proc/meminfo)"
echo "lean: $(cat lean-toolchain)"
echo "commit: $(git rev-parse --short HEAD)"
echo "LEAN_NUM_THREADS: ${LEAN_NUM_THREADS:-unset}"
echo "load average: $(cut -d' ' -f1-3 /proc/loadavg)"
echo "frontend bundle: $(wc -c <widget/dist/diagramPanel.js) bytes, $(gzip -9 -c widget/dist/diagramPanel.js | wc -c) gzip -9"

lake build DiagramWidget Tests.Bench.Coupons >"$scratch/build.log" 2>&1 \
  || { cat "$scratch/build.log"; exit 1; }

imports="$scratch/Imports.lean"
grep '^import' Tests/Bench/Coupons.lean >"$imports"

run() { # label file
  /usr/bin/time -f "%e %M" -o "$scratch/time" lake lean "$2" >"$scratch/out" 2>&1 \
    || { cat "$scratch/out"; exit 1; }
  read -r secs kb <"$scratch/time"
  echo "$1 $secs $kb"
}

echo
echo "## Fresh processes ($RUNS runs each): wall s, peak RSS MiB"
for _ in $(seq "$RUNS"); do run imports "$imports"; done >"$scratch/imports"
for _ in $(seq "$RUNS"); do run replay Tests/Bench/Coupons.lean; done >"$scratch/replay"
python3 -I - "$scratch/imports" "$scratch/replay" <<'PY'
import sys, statistics
for path in sys.argv[1:]:
    rows = [l.split() for l in open(path)]
    ts = sorted(float(r[1]) for r in rows); ms = [int(r[2]) / 1024 for r in rows]
    print(f"{rows[0][0]}: min {ts[0]:.2f} s, median {statistics.median(ts):.2f} s, "
          f"max {ts[-1]:.2f} s; peak RSS {max(ms):.0f} MiB")
PY

echo
echo "## In-process (bench/Gates.lean)"
lake lean bench/Gates.lean 2>&1 | grep -E '^(scene|select|close|decide|proof|memory) '
echo "load average after: $(cut -d' ' -f1-3 /proc/loadavg)"
