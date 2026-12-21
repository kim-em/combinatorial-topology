#!/usr/bin/env bash
# Headless replay (PLAN §11.1 item 5): elaborate each given Lean file in a fresh `lean`
# process after building only its imports. Run from the package directory, e.g.
#   cd diagram && ../scripts/replay.sh Tests/Reproofs/*.lean
#
# Uses `lake lean <file>`, not `lake env lean <file>`: with the Lake artifact cache enabled
# (LAKE_ARTIFACT_CACHE=true), reused modules may have no .olean under .lake/build, so a bare
# `lake env lean` fails to find imports; `lake lean` builds the imports and passes their
# artifact locations to `lean` directly. See docs/Conventions.md §1.
# Fails on any error, and on any `sorry` warning. Each `lean` call leaks a file into $TMPDIR
# (leanprover/lean4#17238), so use a private TMPDIR and remove it afterwards.
set -euo pipefail
[ "$#" -gt 0 ] || { echo "usage: replay.sh FILE.lean..." >&2; exit 2; }
scratch=$(mktemp -d "${RUNNER_TEMP:-/var/tmp}/replay.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
status=0
for f in "$@"; do
  start=$SECONDS
  if TMPDIR="$scratch" lake lean "$f" >"$scratch/log" 2>&1; then
    if grep -q "declaration uses 'sorry'" "$scratch/log"; then
      echo "replay: FAIL $f (uses sorry)"; cat "$scratch/log"; status=1; continue
    fi
    echo "replay: ok   $f ($((SECONDS - start))s)"
  else
    echo "replay: FAIL $f"; cat "$scratch/log"; status=1
  fi
done
exit $status
