#!/usr/bin/env python3
"""Generate `Fixtures/manifest.json`, the test-corpus index of PLAN §11.2.

Sources: every `Fixtures/**/<id>.json` (schema `diagram-fixture/1`), and the benchmark
baselines in `diagram/Tests/MathlibProofs/manifest.json` (R0's `r0-mathlib-baselines/1`, which
stays the authority for locations, metrics, timing and authorship). Entry schema:
`Fixtures/README.md`, "Manifest". Regenerate after changing either source:
    python3 scripts/gen-fixture-manifest.py          # write
    python3 scripts/gen-fixture-manifest.py --check  # CI: fail if stale
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "Fixtures" / "manifest.json"
R0 = ROOT / "diagram" / "Tests" / "MathlibProofs" / "manifest.json"


def canonical_hash(obj) -> str:
    data = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return "sha256:" + hashlib.sha256(data.encode("utf-8")).hexdigest()


def rel(p: Path) -> str:
    return p.relative_to(ROOT).as_posix()


def reproof_for(baseline: str) -> str | None:
    cand = ROOT / "diagram" / "Tests" / "Reproofs" / Path(baseline).name
    return rel(cand) if cand.exists() else None


def fixture_entries() -> list[dict]:
    out = []
    for path in sorted((ROOT / "Fixtures").rglob("*.json")):
        if path == OUT:
            continue
        fx = json.loads(path.read_text(encoding="utf-8"))
        out.append({
            "id": fx["id"],
            "kind": "fixture",
            "file": rel(path),
            "schema": fx["schema"],
            "origin": fx["origin"]["kind"],
            "reuse": fx["origin"].get("reuse"),
            "signature": fx["signature"]["name"],
            "signatureHash": fx.get("signatureHash") or canonical_hash(fx["signature"]),
            "dimension": fx["dimension"],
            "data": sorted(v["kind"] for v in fx["views"].values()),
            "expected": [x["judgment"] for x in fx["expected"]],
            "expectedFailures": sorted({x["error"] for x in fx["expectedFailures"]}),
            "proofFile": fx.get("proofFile"),
            "screenshots": fx.get("screenshots", []),
        })
    return out


def benchmark_entries() -> list[dict]:
    r0 = json.loads(R0.read_text(encoding="utf-8"))
    out = []
    for e in r0["entries"]:
        base = e["baseline"]["file"]
        out.append({
            "id": f"{e['id']}:{e['mathlib_declaration']}",
            "kind": "benchmark",
            "file": rel(R0),
            "schema": r0["schema"],
            "origin": "mathlib",
            "reuse": "Apache-2.0 (Mathlib); statements and proofs copied with attribution",
            "source": {"declaration": e["mathlib_declaration"], "file": e["source"]["file"],
                       "revision": e["source"]["revision"], "lines": e["source"]["decl_lines"]},
            "signature": None,
            "signatureHash": None,
            "dimension": 2,
            "data": [],
            "expected": ["InterpEq"],
            "expectedFailures": [],
            "denylist": e["id"] if e["id"] in r0.get("denylists", {}) else None,
            "baseline": base,
            "proofFile": reproof_for(base),
            "screenshots": [],
        })
    for d in r0.get("derived", []):
        out.append({
            "id": d["id"],
            "kind": "benchmark",
            "file": rel(R0),
            "schema": r0["schema"],
            "origin": "derived",
            "reuse": "repository licence",
            "source": None,
            "signature": None,
            "signatureHash": None,
            "dimension": 2,
            "data": [],
            "expected": ["InterpEq"],
            "expectedFailures": [],
            "denylist": d["id"] if d["id"] in r0.get("denylists", {}) else None,
            "baseline": d["file"],
            "proofFile": reproof_for(d["file"]),
            "screenshots": [],
        })
    return out


def build() -> str:
    r0 = json.loads(R0.read_text(encoding="utf-8"))
    manifest = {
        "schema": "diagram-fixture-manifest/1",
        "generatedBy": "scripts/gen-fixture-manifest.py",
        "mathlib": r0["mathlib_revision"],
        "lean": r0["lean"],
        "entries": fixture_entries() + benchmark_entries(),
    }
    return json.dumps(manifest, ensure_ascii=False, indent=1) + "\n"


def main(argv: list[str]) -> int:
    text = build()
    if argv == ["--check"]:
        if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
            print("gen-fixture-manifest: Fixtures/manifest.json is stale; "
                  "run python3 scripts/gen-fixture-manifest.py", file=sys.stderr)
            return 1
        print("gen-fixture-manifest: Fixtures/manifest.json is up to date")
        return 0
    OUT.write_text(text, encoding="utf-8")
    print(f"gen-fixture-manifest: wrote {rel(OUT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
