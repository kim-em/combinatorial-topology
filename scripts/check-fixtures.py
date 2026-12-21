#!/usr/bin/env python3
"""Validate fixtures against the `diagram-fixture/1` schema (Fixtures/README.md).

Checks required fields, generator references, zigzag index arithmetic (k singular and k + 1
regular heights), monotone in-range leg maps with one port per source point, 1-based
consecutive layers, and that every judgment and error code is in the frozen vocabulary of
docs/Conventions.md (§§8-9; error codes are read from its table).
Usage: check-fixtures.py [FILE.json ...]   (default: Fixtures/**/*.json, plus the paths in
Fixtures/manifest.json)
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCHEMA = "diagram-fixture/1"
REQUIRED = ["schema", "id", "title", "conventions", "origin", "signature", "dimension",
            "views", "denotation", "expected", "expectedFailures"]
JUDGMENTS = {"WellFormed", "WellTyped", "Normal", "StructEq", "LabelIso", "Equiv", "Cell",
             "InterpEq"}
OUTCOMES = {"witness", "refutation", "inconclusive"}
REASONS = {"unsupported", "ambiguous", "cutoff", "cancelled"}
VIEW_KINDS = {"zigzag/1", "dense/1", "layered/1"}


def error_codes() -> set[str]:
    text = (ROOT / "docs" / "Conventions.md").read_text(encoding="utf-8")
    section = text.split("## 9. Error vocabulary", 1)[1].split("\n## ", 1)[0]
    return set(re.findall(r"^\| `([a-z]+/[a-z<>-]+)` \|", section, re.MULTILINE))


def check(path: Path, codes: set[str]) -> list[str]:
    errs: list[str] = []
    e = errs.append
    try:
        fx = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as ex:
        return [f"invalid JSON: {ex}"]
    for k in REQUIRED:
        if k not in fx:
            e(f"missing field {k!r}")
    if fx.get("schema") != SCHEMA:
        e(f"schema must be {SCHEMA!r}")
    if fx.get("id") != path.stem:
        e(f"id {fx.get('id')!r} must equal the file stem {path.stem!r}")

    gens = {g["name"]: g for g in fx.get("signature", {}).get("generators", [])}
    for g in gens.values():
        for b in g.get("source", []) + g.get("target", []):
            if b not in gens:
                e(f"generator {g['name']}: unknown boundary generator {b!r}")
            elif gens[b]["dim"] != g["dim"] - 1:
                e(f"generator {g['name']}: boundary {b!r} has the wrong dimension")

    def ports_of(name: str) -> set[str]:
        g = gens.get(name, {})
        return ({f"{name}.in {i + 1}" for i in range(len(g.get("source", [])))} |
                {f"{name}.out {i + 1}" for i in range(len(g.get("target", [])))})

    for vname, v in fx.get("views", {}).items():
        kind = v.get("kind")
        if kind not in VIEW_KINDS:
            e(f"view {vname}: unknown kind {kind!r}")
            continue
        if kind in ("zigzag/1", "dense/1"):
            k = v.get("length")
            if not isinstance(k, int) or k < 0:
                e(f"view {vname}: length must be a natural number")
                continue
            if len(v.get("regular", [])) != k + 1 or len(v.get("singular", [])) != k:
                e(f"view {vname}: a length-{k} zigzag has {k + 1} regular and {k} singular heights")
        if kind == "dense/1":
            reg, sing = v["regular"], v["singular"]
            for leg in v.get("legs", []):
                src, tgt = leg["from"], leg["to"]
                i, j = int(src[1:]), int(tgt[1:])
                if src[0] != "r" or tgt[0] != "s" or j not in (i, i - 1):
                    e(f"view {vname}: leg {src}->{tgt} must go from regular i to singular i or i-1")
                    continue
                n_src, n_tgt = len(reg[i]["singular"]), len(sing[j]["singular"])
                m = leg["map"]
                if len(m) != n_src or any(not 0 <= x < n_tgt for x in m):
                    e(f"view {vname}: leg {src}->{tgt} map out of range")
                if any(a > b for a, b in zip(m, m[1:])):
                    e(f"view {vname}: leg {src}->{tgt} map is not monotone")
                if len(leg.get("ports", [])) != n_src:
                    e(f"view {vname}: leg {src}->{tgt} needs one port per source point")
                for p in leg.get("ports", []):
                    if p.split(".")[0] in gens and p not in ports_of(p.split(".")[0]):
                        e(f"view {vname}: unknown port {p!r}")
        if kind == "layered/1":
            idx = [layer["index"] for layer in v.get("layers", [])]
            if idx != list(range(1, len(idx) + 1)):
                e(f"view {vname}: layers must be numbered 1..n consecutively")
            for layer in v.get("layers", []):
                if layer["atom"] not in gens:
                    e(f"view {vname}: layer {layer['index']}: unknown atom {layer['atom']!r}")

    for x in fx.get("expected", []):
        if x.get("judgment") not in JUDGMENTS:
            e(f"expected: unknown judgment {x.get('judgment')!r}")
        if x.get("outcome") not in OUTCOMES:
            e(f"expected: unknown outcome {x.get('outcome')!r}")
        if x.get("outcome") == "inconclusive" and x.get("reason") not in REASONS:
            e(f"expected: inconclusive outcome needs a reason in {sorted(REASONS)}")
    for x in fx.get("expectedFailures", []):
        c = x.get("error", "")
        if c not in codes and not (c.startswith("unsupported/") and "unsupported/<feature>" in codes):
            e(f"expectedFailures: error code {c!r} is not in docs/Conventions.md §9")
    for key in ("proofFile",):
        if fx.get(key) and not (ROOT / fx[key]).exists():
            e(f"{key} {fx[key]!r} does not exist")
    if (f := fx.get("denotation", {}).get("file")) and not (ROOT / f).exists():
        e(f"denotation file {f!r} does not exist")
    return errs


def main(argv: list[str]) -> int:
    manifest = ROOT / "Fixtures" / "manifest.json"
    files = [Path(a).resolve() for a in argv] or sorted(
        p for p in (ROOT / "Fixtures").rglob("*.json") if p != manifest)
    codes = error_codes()
    if not codes:
        print("check-fixtures: no error codes found in docs/Conventions.md", file=sys.stderr)
        return 1
    bad = 0
    for f in files:
        for msg in check(f, codes):
            print(f"check-fixtures: {f}: {msg}", file=sys.stderr)
            bad += 1
    if not argv and manifest.exists():
        for ent in json.loads(manifest.read_text(encoding="utf-8"))["entries"]:
            for key in ("file", "baseline", "proofFile"):
                if ent.get(key) and not (ROOT / ent[key]).exists():
                    print(f"check-fixtures: manifest entry {ent['id']}: {key} {ent[key]!r} "
                          "does not exist", file=sys.stderr)
                    bad += 1
    if bad:
        return 1
    print(f"check-fixtures: ok ({len(files)} fixture(s), {len(codes)} error codes)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
