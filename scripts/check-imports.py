#!/usr/bin/env python3
"""Static package-graph guard for the `diagram` and `fct` Lake packages.

Checks, without building anything (see docs/Conventions.md, "Package boundaries"):

1. `diagram` (the Mathlib-only package) requires no Tau Ceti, no `fct`, and nothing else
   outside its approved dependency set, in `lakefile.toml` and in `lake-manifest.json`.
2. No package in either manifest is a reference clone: Wei's truss-transfer-thesis (`Truss`),
   qinz1yang/differential-geometry (`DifferentialGeometry`), homotopy.io / homotopy-rs /
   homotopy-core, or any path dependency into `../repos/`.
3. Both manifests pin the same revision of every package they share (in particular Mathlib),
   so one Mathlib build serves both.
4. No `.lean` source in `diagram/` imports `TauCeti`, `FCT` or a reference-clone root, and no
   `.lean` source in either package imports a reference-clone root.

The compiled import closure is checked separately by `scripts/Audit.lean`.
Exit status: 0 on success, 1 on any violation.
"""

from __future__ import annotations

import json
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Packages `diagram` may depend on: Mathlib and its own transitive dependencies.
DIAGRAM_ALLOWED = {
    "mathlib", "plausible", "LeanSearchClient", "importGraph", "proofwidgets",
    "aesop", "Qq", "batteries", "Cli",
}
# Module prefixes that must never be imported by (or live in) the Mathlib-only package.
# `Diagram.TauCeti` (module tree `DiagramTauCeti`) and `Diagram.Comparison` belong to `fct`.
DIAGRAM_FORBIDDEN = {"TauCeti", "FCT", "DocRoles", "Diagram.TauCeti", "DiagramTauCeti",
                     "Diagram.Comparison"}
# Reference clones (PLAN §2.1 keys W, Q, H): never a dependency of any build.
REFERENCE_NAMES = {"Truss", "DifferentialGeometry", "homotopy", "homotopy-rs", "homotopy-core"}
REFERENCE_URL = re.compile(
    r"truss-transfer|wei-yuhang|differential-geometry|qinz1yang|homotopy-io|homotopy-rs|"
    r"homotopy-core|homotopy-webclient|zrho/", re.IGNORECASE)
REFERENCE_ROOTS = {"Truss", "DifferentialGeometry"}

IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][\w.'«»]*)", re.MULTILINE)

errors: list[str] = []


def err(msg: str) -> None:
    errors.append(msg)


def load_manifest(pkg: str) -> dict | None:
    path = ROOT / pkg / "lake-manifest.json"
    if not path.exists():
        err(f"{pkg}: missing lake-manifest.json (run `lake update` in {pkg}/ and commit it)")
        return None
    return json.loads(path.read_text())


def check_reference_free(pkg: str, manifest: dict) -> None:
    for p in manifest.get("packages", []):
        name, url, d = p.get("name", ""), p.get("url", "") or "", p.get("dir", "") or ""
        if name in REFERENCE_NAMES or REFERENCE_URL.search(url):
            err(f"{pkg}: manifest depends on reference clone {name!r} ({url})")
        if p.get("type") == "path" and ("repos/" in d or REFERENCE_URL.search(d)):
            err(f"{pkg}: manifest has path dependency into the reference clones: {d}")


def check_lakefile(pkg: str, allowed: set[str] | None) -> None:
    cfg = tomllib.loads((ROOT / pkg / "lakefile.toml").read_text())
    for req in cfg.get("require", []):
        name = req.get("name", "")
        where = req.get("git", "") or req.get("path", "") or ""
        if name in REFERENCE_NAMES or REFERENCE_URL.search(where) or "repos/" in where:
            err(f"{pkg}/lakefile.toml: requires reference clone {name!r} ({where})")
        if allowed is not None and name not in allowed:
            err(f"{pkg}/lakefile.toml: Mathlib-only package requires {name!r}")


def lean_sources(pkg: str):
    base = ROOT / pkg
    for path in sorted(base.rglob("*.lean")):
        rel = path.relative_to(base)
        if rel.parts and rel.parts[0] == ".lake":
            continue
        yield path


def has_prefix(module: str, prefixes: set[str]) -> bool:
    return any(module == p or module.startswith(p + ".") for p in prefixes)


def check_sources(pkg: str, forbidden: set[str]) -> None:
    for path in lean_sources(pkg):
        mod = ".".join(path.relative_to(ROOT / pkg).with_suffix("").parts)
        if has_prefix(mod, forbidden):
            err(f"{path.relative_to(ROOT)}: module {mod} does not belong in {pkg}/")
        text = path.read_text(encoding="utf-8")
        for m in IMPORT_RE.finditer(text):
            if has_prefix(m.group(1), forbidden):
                line = text.count("\n", 0, m.start()) + 1
                err(f"{path.relative_to(ROOT)}:{line}: forbidden import {m.group(1)}")


def main() -> int:
    diagram = load_manifest("diagram")
    fct = load_manifest("fct")

    check_lakefile("diagram", DIAGRAM_ALLOWED)
    check_lakefile("fct", None)

    if diagram is not None:
        check_reference_free("diagram", diagram)
        for p in diagram.get("packages", []):
            if p.get("name") not in DIAGRAM_ALLOWED:
                err(f"diagram: manifest contains non-Mathlib package {p.get('name')!r}")
    if fct is not None:
        check_reference_free("fct", fct)
    if diagram is not None and fct is not None:
        drevs = {p["name"]: p.get("rev") for p in diagram["packages"]}
        frevs = {p["name"]: p.get("rev") for p in fct["packages"]}
        if "mathlib" not in drevs or "mathlib" not in frevs:
            err("mathlib missing from a manifest")
        for name in sorted(set(drevs) & set(frevs)):
            if drevs[name] != frevs[name]:
                err(f"pin mismatch for {name}: diagram {drevs[name]} vs fct {frevs[name]}")
        missing = DIAGRAM_ALLOWED & set(drevs) - set(frevs)
        if missing:
            err(f"fct manifest lacks packages pinned by diagram: {sorted(missing)}")
        if "diagram" not in frevs:
            err("fct manifest does not list the diagram path dependency")

    check_sources("diagram", DIAGRAM_FORBIDDEN | REFERENCE_ROOTS)
    check_sources("fct", REFERENCE_ROOTS)

    if errors:
        for e in errors:
            print(f"check-imports: {e}", file=sys.stderr)
        print(f"check-imports: {len(errors)} violation(s)", file=sys.stderr)
        return 1
    mathlib = next(p["rev"] for p in diagram["packages"] if p["name"] == "mathlib")
    print(f"check-imports: ok (diagram is Mathlib-only; shared Mathlib pin {mathlib[:12]}; "
          "no reference-clone dependencies)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
