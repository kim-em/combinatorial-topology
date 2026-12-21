# Diagram / FCT

Implementation of `docs/PLAN.md`.

- `diagram/` — Lake package `diagram`: Mathlib-only (`Diagram.Core`, `Theory`, `Conventional`, `Tactic`, `Widget`), plus `Tests/`.
- `fct/` — Lake package `fct`: depends on `diagram` and Tau Ceti (`FCT.Truss`, `FCT.Geometry`, `FCT.Surfaces`, `Diagram.Comparison`, `Diagram.TauCeti`).

Both pin Lean `v4.38.0-rc2` and the Mathlib revision used by Tau Ceti `main`, so one Mathlib build serves both.
Reference sources (Wei's repo, homotopy-rs, differential-geometry) live in `../repos/` and are never dependencies.
