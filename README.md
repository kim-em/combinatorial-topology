# Diagram / FCT

Implementation of `docs/PLAN.md`.

- `diagram/` — Lake package `diagram`: Mathlib-only (`Diagram.Core`, `Theory`, `Conventional`, `Tactic`, `Widget`), plus `Tests/`.
- `fct/` — Lake package `fct`: depends on `diagram` and Tau Ceti (`FCT.Truss`, `FCT.Geometry`, `FCT.Surfaces`, `Diagram.Comparison`, `Diagram.TauCeti`).

Both pin Lean `v4.38.0-rc2` and the Mathlib revision used by Tau Ceti `main`, so one Mathlib build serves both.
Reference sources (Wei's repo, homotopy-rs, differential-geometry) live in `../repos/` and are never dependencies.

Conventions, grammar and fixtures: `docs/Conventions.md`, `docs/Syntax.md`, `Fixtures/README.md`.

Checks (all run in CI, `.github/workflows/ci.yml`):

```bash
python3 scripts/check-imports.py      # package graph: diagram Mathlib-only, one Mathlib pin, no reference clones
python3 scripts/check-fixtures.py     # fixture schema
(cd diagram && python3 -I Tests/MathlibProofs/tools/compare_metrics.py --check)  # docs/ProofComparison.md
cd diagram && lake exe cache get && LAKE_RESTORE_ARTIFACTS=true lake build Diagram DiagramWidget Tests
../scripts/replay.sh Tests/Reproofs/*.lean Tests/Fixtures/*.lean Tests/Demos/*.lean   # headless replay (`lake lean`)
lake env lean --run ../scripts/Audit.lean --roots Diagram,Tests --modules Diagram \
  --pending ../scripts/module-system-pending.txt \
  --forbid TauCeti,FCT,DocRoles,Diagram.TauCeti,Diagram.Comparison --ns Diagram
cd ../fct && lake exe cache get \
  && lake cache get --package=TauCeti --service=TauCetiProject-TauCeti-shared --max-revs=1 --mappings-only \
  && LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build FCT
lake env lean --run ../scripts/Audit.lean --roots FCT --modules FCT \
  --pending ../scripts/module-system-pending.txt --ns FCT
```
