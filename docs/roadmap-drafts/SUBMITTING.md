# Submitting the roadmap drafts

Everything here goes to **TauCetiProject/TauCetiRoadmap** (`main`), one pull request per item, opened
by the owner. No agent opens issues or pull requests there. The drafts were checked against
TauCetiRoadmap `origin/main` `1871f3adfe78`, whose `lake-manifest.json` pins Tau Ceti `f98bd9c3c208`,
Mathlib `9a422c5b432b` and Lean `v4.37.0-rc1`. If `main` has moved, rerun the checks in step 3 below
before pushing.

## Recommended order

| # | PR | Files | Depends on |
|---|---|---|---|
| 1 | GeometricTopology editorial refresh (A0) | `GeometricTopology-amendments/A0.patch` (README + fingerprint record) | — |
| 2 | GeometricTopology §11.1a (A1) | `A1.patch` | — |
| 3 | New roadmap **RegularCellComplexes** | `RegularCellComplexes/{README.md,metadata.toml,Suggested.lean}` → `TauCetiRoadmap/RegularCellComplexes/` | — |
| 4 | New roadmap **FiniteStratifications** | `FiniteStratifications/*` → `TauCetiRoadmap/FiniteStratifications/` | #3 merged (its *Needs* cite RegularCellComplexes §2.1); or put #3 and #4 in one PR |
| 5 | New roadmap **Trusses** | `Trusses/*` → `TauCetiRoadmap/Trusses/` | — (scope needs your approval first, PLAN §4C) |
| 6 | GeometricTopology §2.1a (A3) | `A3.patch` | #2 |
| 7 | GeometricTopology §2.2a (A6) | `A6.patch` | #6 |
| 8 | AlgebraicTopology §7.3a + GeometricTopology §1.7.1a (A4) | `A4.patch` | #2 |
| 9 | GeometricTopology §1.6a (A2) | `A2.patch` | #2; clear intention #285 first |
| 10 | GeometricTopology §11.3a (A5) | `A5.patch` | decide first: research-scale, no supplier for Hirsch–Mazur theory |

Items 1, 2, 3 and 5 are independent and can be opened together. A patch that depends on an unmerged
one still applies on its own; only its citation would dangle until the other lands.

## Steps for each PR

1. **Fork and branch** (once: `gh repo fork TauCetiProject/TauCetiRoadmap --clone=false`):

   ```bash
   git -C ~/TauCetiRoadmap fetch origin
   git -C ~/TauCetiRoadmap worktree add ~/tcr-<name> -b <name> origin/main
   cd ~/tcr-<name>
   ```

2. **Add the files.**
   - New roadmap: `cp -r <drafts>/RegularCellComplexes TauCetiRoadmap/` (all three files). Do not
     touch `README.md`'s roadmap list, the issue templates or `TauCetiRoadmap.lean`; the sync bot
     regenerates them.
   - Amendment: `git apply <drafts>/GeometricTopology-amendments/A1.patch`. A0 also creates
     `goals/fingerprint-changes/GeometricTopology-pl-locally-flat-pinned.toml`.

   Here `<drafts>` is `docs/roadmap-drafts` of kim-em/combinatorial-topology.

3. **Check.**

   ```bash
   python3 .github/scripts/check_roadmap_topics.py
   python3 .github/scripts/roadmap_ids.py
   python3 .github/scripts/check_sections.py --strict --roadmap <Name>   # expect only pre-existing findings
   python3 .github/scripts/check_fingerprint_changes.py --base origin/main  # A0: 2 editorial; others: none
   ```

   For a new roadmap, build its `Suggested.lean` with the Tau Ceti cache (README "Building"):

   ```bash
   lake exe cache get
   lake cache get --package=TauCeti --service=tauceti-public --repo=TauCetiProject/TauCeti \
     --mappings-only --max-revs=20
   LEAN_NUM_THREADS=16 lake build TauCetiRoadmap.RegularCellComplexes.Suggested
   ```

   At `1871f3adfe78` all three build (`Build completed successfully`; only `declaration uses
   'sorry'` warnings). Delete the worktree afterwards; its `.lake` is about 10 GB apparent size.

4. **Open the PR.**

   ```bash
   git add -A && git commit -m "RegularCellComplexes: new roadmap"
   git push -u <your-fork> <name>
   gh pr create -R TauCetiProject/TauCetiRoadmap --base main --head <you>:<name> \
     --title "New roadmap: finite regular cell complexes and shellability" --body-file <body.md>
   gh pr comment -R TauCetiProject/TauCetiRoadmap <PR#> --body "awaiting-review"
   ```

   The body says which roadmaps the PR touches and why, names a subject-area expert if you can,
   and attributes AI assistance (CONTRIBUTING: say which models were used, e.g. "I selected the
   scope and reviewed the roadmap; Claude helped survey the libraries, draft the text and
   `Suggested.lean`, and check details"). Do not mention this repository's plan or the review
   process in the README text itself.

## Per-item notes

- **A0** is classified `editorial`; reviewers check that claim. Every moved item is proved at the
  roadmap's Tau Ceti pin by the named declaration. The record's fingerprints are relative to
  `1871f3adfe78`; regenerate them if §1.6 or §2.1 has changed.
- **RegularCellComplexes** uses Björner's augmented thinness throughout. DD's unaugmented form is
  §3.1's internal thinness, and §3.2 states it only with both end-rank conditions as hypotheses. The
  rank-zero case (`P̂` thin iff `P` has exactly two elements) is stated explicitly.
- **FiniteStratifications** puts the homotopy-category comparison in §3.2 and the quasicategory
  equivalence in its own §3.3, the last and hardest section, which nothing else uses.
- **Trusses** has Layers 1–3 (bordisms; bundles, `n`-trusses and zigzags; strict normalization).
  Its `Suggested.lean` states Layer 1 only, since the categories `TBord` and `LBord C` are
  themselves targets; the file says so.
- **A2**: intention #285 holds smooth collars and gluing. A2 is PL and takes collars as data, but
  confirm with its holder before filing.
- **A5** is not ready to merge without an expert: it names Hirsch–Mazur obstruction theory and
  `Γ_i = 0` for `i ≤ 4` (from GeometricTopology §3.4) as intermediate targets.
