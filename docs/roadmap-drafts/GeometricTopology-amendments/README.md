# Proposed amendments to existing roadmaps (for human review)

This directory is not a roadmap. Each `A*.patch` is a `git diff` against TauCetiRoadmap `origin/main`
`1871f3adfe78` (Tau Ceti pin `f98bd9c3c208`, Mathlib `9a422c5b432b`, Lean `v4.37.0-rc1`), to be applied
with `git apply` from the root of a TauCetiRoadmap checkout. Every patch applies on its own to that
commit (`git apply --check` passed for each). Agents do not open issues or pull requests in
TauCetiRoadmap; the owner files these. See [`../SUBMITTING.md`](../SUBMITTING.md) for the order and
the commands.

| Patch | Target | Kind | Fingerprint record |
|---|---|---|---|
| `A0.patch` | GeometricTopology §1.6, §2.1: name the pinned declarations that already prove required items (compact comparison on normed spaces, PL boundaries, PL inverses, `IsLocallyFlat.comp`, topological collar theorem); §2.1 keeps Brown's Theorem 1 in local-flatness form as a target | editorial | included: `goals/fingerprint-changes/GeometricTopology-pl-locally-flat-pinned.toml` |
| `A1.patch` | new GeometricTopology §11.1a: finite polyhedra, projections (including dimension drops), general position | new section | none needed |
| `A2.patch` | new GeometricTopology §1.6a: PL collars, marked control, gluing with supplied collars | new section | none needed |
| `A3.patch` | new GeometricTopology §2.1a: PL link-pair invariance, PL local flatness iff standard link pair | new section | none needed |
| `A4.patch` | new AlgebraicTopology §7.3a (signed Euler valuation) and GeometricTopology §1.7.1a (surface disc test) | new sections | none needed |
| `A5.patch` | new GeometricTopology §11.3a: smoothings of compact PL 4-manifolds via Hirsch–Mazur obstruction theory | new section | none needed |
| `A6.patch` | new GeometricTopology §2.2a: PL Schoenflies in dimensions 2 and 3 | new section | none needed |

Checks run with all seven applied together with the three new roadmaps: `check_sections.py --all`
reports the same counts as `origin/main` with only the new roadmaps (16 CYCLE, 691 UNRESOLVED,
pre-existing), so no cycle or unresolved citation is introduced; `check_sections.py --strict` on
GeometricTopology, AlgebraicTopology, Poincare3D and the new roadmaps reports only the
pre-existing `TypeAHeckeAlgebras §H2` citation; `check_fingerprint_changes.py --base origin/main`
reports 2 editorial, 0 unclassified with the A0 record.

Notes for review.

- **A0** is classified editorial because every item it moves into "The pin has" was already
  required by the section and is proved by the named declaration at the roadmap's Tau Ceti pin
  `f98bd9c3c208`. A reviewer may read the move as dropping requirements; the record file states
  the reasoning. The PL local collar charts (`Geometry/Manifold/PLGroupoid/Collar.lean`) exist on
  Tau Ceti `main` but not at the roadmap's pin, so A0 does not cite them.
- **A6** cites §2.1a, so file it with or after A3.
- **A2** overlaps the smooth collar and gluing project of intention #285 only in spirit (it is PL,
  and gluing takes collars as data); check the intention is cleared first.
- **A5** is research-scale: the Hirsch–Mazur obstruction theory has no supplier in Tau Ceti.
  Dimensions at most three are already GeometricTopology §11.2.1 and Poincare3D §14.2, so A5 is
  written for dimension four only. Its *Needs* omits Poincare3D §14.2, which would close a cycle
  through Poincare3D's citation of GeometricTopology Layer 11.
- The fingerprint values in A0's record were computed against `1871f3adfe78`; if GeometricTopology
  §1.6 or §2.1 changes on `main` first, rerun `check_fingerprint_changes.py` and replace them.
