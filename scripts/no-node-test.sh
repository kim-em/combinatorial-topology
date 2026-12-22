#!/usr/bin/env bash
# PLAN §9.3 item 5, scripted: a fresh downstream Lake project that requires `diagram` by path
# builds with no Node, npm or npx on PATH, and the editor bundle is read from the `.olean`.
#
#   scripts/no-node-test.sh [WORKDIR]     # from anywhere; after `lake build DiagramWidget` in diagram/
#
# The downstream project reuses diagram/.lake/packages (symlinked), so Mathlib is neither cloned
# nor rebuilt; `lake exe cache get` still runs, as a downstream user would run it.  WORKDIR
# (default: a new directory under $TMPDIR or /var/tmp) is left in place for inspection.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
DIAG=$ROOT/diagram
WORK=${1:-$(mktemp -d "${TMPDIR:-/var/tmp}/no-node.XXXXXX")}
mkdir -p "$WORK/.lake/packages" "$WORK/Downstream"

# A PATH with Lean (elan's lake), git and curl, and no Node.
LAKE_DIR=$(dirname "$(command -v lake)")
export PATH="$LAKE_DIR:/usr/bin:/bin"
for t in node npm npx; do
  if command -v "$t" >/dev/null; then
    echo "no-node-test: '$t' is still on PATH ($(command -v "$t"))" >&2; exit 1
  fi
done
echo "no-node-test: PATH=$PATH (no node, npm or npx)"

cp "$DIAG/lean-toolchain" "$WORK/lean-toolchain"
cat > "$WORK/lakefile.toml" <<TOML
name = "downstream"
defaultTargets = ["Downstream"]

[[require]]
name = "diagram"
path = "$DIAG"

[[lean_lib]]
name = "Downstream"
TOML
for p in "$DIAG"/.lake/packages/*; do
  ln -sfn "$p" "$WORK/.lake/packages/$(basename "$p")"
done
cat > "$WORK/Downstream.lean" <<'LEAN'
import Downstream.Check
LEAN
cat > "$WORK/Downstream/Check.lean" <<'LEAN'
import Diagram.Widget

/-! The editor panel's bundle is embedded in the `.olean` of `Diagram.Widget.Panel`. -/

open Lean in
#eval show IO Unit from do
  let js := Diagram.Widget.DiagramPanel.javascript
  unless js.length > 10000 do throw <| IO.userError s!"bundle too short: {js.length}"
  for s in ["rpcPrepareEdit", "rpcSuggest", "rpcProofSteps"] do
    unless (js.splitOn s).length > 1 do throw <| IO.userError s!"bundle lacks {s}"
  IO.println s!"no-node-test: the embedded bundle has {js.length} characters"
LEAN

cd "$WORK"
lake exe cache get
lake build 2>&1 | tee "$WORK/build.log"
grep -q 'no-node-test: the embedded bundle has' "$WORK/build.log" || {
  echo "no-node-test: the bundle check did not run" >&2; exit 1; }
echo "no-node-test: passed in $WORK"
