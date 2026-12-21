# R0 benchmark baselines: Mathlib proofs of the §8.4 targets

Machine-readable version: [`manifest.json`](manifest.json) (regenerate with
`python3 -I Tests/MathlibProofs/tools/baseline_metrics.py <mathlib git dir> <timing file>`;
regions, denylists and notes are in [`tools/regions.json`](tools/regions.json)).

- Mathlib revision: `3b556f815b813d7d43e156c4ffc2c07abb413ce0` (Tau Ceti `main` pin, Lean `v4.38.0-rc2`).
- Plan pin: `59eeb892afd065d2c2235b764388c2ea2f47e00b` (PLAN.md §8.4). Between the plan pin and our pin every target file only loses the three lines `set_option doc.verso true`, `set_option doc.verso.suggestions false` and a blank line near the top, so every cited line number decreases by exactly 3. No statement or proof changed.
- Build: `lake build Tests` (or `lake build Tests.MathlibProofs.<File>`), from `diagram/`.

## Files

| File | Targets | Checks |
|---|---|---|
| `Check.lean` | — | `#assert_same_statement mine theirs`: alpha-equivalence of the two types (universe parameters matched positionally), else reports reducible/default defeq and the first differing subterm, else fails. |
| `Audit.lean` | — | `#audit_forbidden decl [f, …]`: full transitive dependency closure of the proof of `decl` (all constants, including Mathlib lemmas, `simp` lemmas, instances and auxiliary declarations), minus the closure of its statement; reports every denylisted constant reached (name prefix, or `_assoc`/`_inv`/`_hom`/`_symm`/`_apply`/`'` variants) with a dependency chain. |
| `R1BraidingLeftUnitor.lean` | R1 | identical statements; negative control for the check |
| `R2BimonCompatibility.lean` | R2 | identical statements |
| `R3HomAntipode.lean` | R3 | identical statement; positive audit control (direct use of the original is caught) |
| `R4ScalarRestriction.lean` | R4 | raw `one_smul`/`mul_smul` laws stated separately; rebuilt `scalarRestriction` is `rfl`-equal to Mathlib's; Mathlib's fields prove the raw laws (default transparency); `scalarRestriction_hom` reducibly defeq; positive audit control |
| `R5TensorAssociativity.lean` | R5 | identical statements (with Mathlib's local instance choice reproduced, see finding 1); explicit-map form of the morphism law; positive control showing the default instance choice differs |
| `R6MulAntipode.lean` | R6 | identical statements; positive audit control (original reached through `simp`) |
| `R7AntipodeComul.lean` | R7 | identical statements; uses the local R2 copy |
| `R8AntipodeAntipode.lean` | R8 | identical statement; uses the local R6 copy; negative control: without the commutativity hypothesis the script fails exactly at the commutativity rewrite |
| `DerivedBraidedModule.lean` | derived R4 × R5 | baseline passes the R5 law explicitly into R4; `rfl` against `Mod.scalarRestriction (f ⊗ₘ g) X` |
| `DerivedAntipodeUnique.lean` | derived uniqueness | `Conv` form and raw form; hypotheses checked against `HopfObj.antipode_left/right` |
| `AuxInputs.lean` | `Comon.tensorObj_comul`, `Functor.isCommMonObj_obj` | identical statements |

Every baseline declaration is audited against its denylist below under `#guard_msgs`; all report
`no forbidden dependencies`. A re-proof must additionally not reference the baseline namespace
`DiagramTests.MathlibProofs.<id>` of its own target (only the *reconstructed* upstream results
may be chained: R2 → R6/R7, R6 → R8, R4 + R5 → derived module).

## Per-target measurements

Locations are at our revision; "plan pin" is the same range at `59eeb892af`. Metrics cover the
proof body only (statement, attributes and docstring excluded). Lines = all / nonblank / code
(code drops blank, full-line `--` comments and `/- -/` blocks). `simp` counts every `simp` word
(in parentheses: `simp only`); `simpa`/`dsimp` separately; `rw` counts `rw` words; calc = `_ =`
steps. Time: AMD EPYC 9R14, 192 cores, shared dev desktop, load average ~80-120 during measurement; single run; `lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold=0`, value of the `elaborating proof of <decl>` trace node (excludes statement elaboration and kernel check; the first `simp` in a file includes simp-set warm-up, ~0.3 s).

| ID | Mathlib declaration | Declaration | Proof body | Plan pin | Lines | Tokens | slice_lhs / rhs | simp (only) | simpa / dsimp | rw | monoidal / coherence | calc | Elab ms |
|---|---|---|---|---|---|---:|---|---|---|---:|---|---:|---:|
| R1 | `braiding_leftUnitor_aux₂` | Braided/Basic.lean:278–293 | 280–293 | 281–296 | 14 / 14 / 14 | 378 | 1 / 0 | 4 (1) | 0 / 0 | 4 | 0 / 0 | 6 | 169 |
| R1 | `braiding_leftUnitor` | Braided/Basic.lean:295–297 | 297–297 | 298–300 | 1 / 1 / 1 | 9 | 0 / 0 | 0 (0) | 0 / 0 | 1 | 0 / 0 | 0 | 6 |
| R2 | `Bimon.one_comul` | Bimon_.lean:279–283 | 283–283 | 282–286 | 1 / 1 / 1 | 1 | 0 / 0 | 1 (0) | 0 / 0 | 0 | 0 / 0 | 0 | 38 |
| R2 | `Bimon.mul_counit` | Bimon_.lean:285–288 | 288–288 | 288–291 | 1 / 1 / 1 | 1 | 0 / 0 | 1 (0) | 0 / 0 | 0 | 0 / 0 | 0 | 20 |
| R2 | `Bimon.compatibility` | Bimon_.lean:290–298 | 298–298 | 293–301 | 1 / 1 / 1 | 9 | 0 / 0 | 1 (1) | 0 / 0 | 0 | 0 / 0 | 0 | 7 |
| R3 | `HopfObj.hom_antipode` | Hopf_.lean:84–114 | 87–114 | 87–117 | 28 / 28 / 25 | 160 | 10 / 0 | 3 (3) | 0 / 0 | 10 | 0 / 0 | 0 | 368 |
| R4 | `Mod.scalarRestriction (field one_smul)` | Mod.lean:342–354 | 353–354 | 345–357 | 2 / 2 / 2 | 11 | 0 / 0 | 0 (0) | 0 / 0 | 2 | 0 / 0 | 0 | 7 |
| R4 | `Mod.scalarRestriction (field mul_smul)` | Mod.lean:355–364 | 356–364 | 358–367 | 9 / 9 / 8 | 65 | 0 / 4 | 1 (1) | 0 / 0 | 5 | 0 / 0 | 0 | 79 |
| R4 | `Mod.scalarRestriction_hom` | Mod.lean:366–382 | 379–382 | 369–385 | 4 / 4 / 4 | 28 | 0 / 0 | 0 (0) | 1 / 0 | 0 | 0 / 0 | 0 | 32 |
| R5 | `MonoidalCategory.tensor_associativity` | Braided/Basic.lean:697–709 | 703–709 | 700–712 | 7 / 7 / 7 | 94 | 0 / 0 | 1 (1) | 0 / 1 | 1 | 2 / 0 | 2 | 362 |
| R5 | `MonObj.Mon_tensor_mul_assoc` | Mon.lean:383–396 | 390–396 | 386–399 | 7 / 7 / 7 | 55 | 4 / 0 | 2 (1) | 0 / 0 | 4 | 0 / 0 | 0 | 94 |
| R5 | `MonObj.instIsMonHomTensorHom (field one_hom)` | Mon.lean:452–456 | 455–456 | 455–459 | 2 / 2 / 2 | 17 | 1 / 0 | 0 (0) | 0 / 1 | 1 | 0 / 0 | 0 | 30 |
| R5 | `MonObj.instIsMonHomTensorHom (field mul_hom)` | Mon.lean:457–461 | 458–461 | 460–464 | 4 / 4 / 4 | 34 | 1 / 1 | 1 (1) | 0 / 1 | 2 | 0 / 0 | 0 | 65 |
| R6 | `HopfObj.mul_antipode₁` | Hopf_.lean:272–293 | 285–293 | 275–296 | 9 / 9 / 9 | 39 | 4 / 0 | 1 (0) | 0 / 0 | 4 | 0 / 0 | 0 | 102 |
| R6 | `HopfObj.mul_antipode₂` | Hopf_.lean:295–410 | 331–410 | 298–413 | 80 / 80 / 80 | 417 | 22 / 0 | 26 (26) | 0 / 0 | 30 | 1 / 0 | 0 | 507 |
| R6 | `HopfObj.mul_antipode` | Hopf_.lean:412–431 | 414–431 | 415–434 | 18 / 18 / 16 | 146 | 0 / 0 | 7 (7) | 0 / 0 | 0 | 0 / 0 | 0 | 392 |
| R7 | `HopfObj.antipode_comul₁` | Hopf_.lean:140–158 | 152–158 | 143–161 | 7 / 7 / 7 | 38 | 3 / 0 | 1 (0) | 0 / 0 | 3 | 0 / 0 | 0 | 99 |
| R7 | `HopfObj.antipode_comul₂` | Hopf_.lean:160–252 | 200–252 | 163–255 | 53 / 53 / 52 | 295 | 14 / 0 | 15 (15) | 0 / 0 | 16 | 1 / 0 | 0 | 475 |
| R7 | `HopfObj.antipode_comul` | Hopf_.lean:254–270 | 256–270 | 257–273 | 15 / 15 / 14 | 138 | 0 / 0 | 7 (7) | 0 / 0 | 0 | 0 / 0 | 0 | 391 |
| R8 | `HopfObj.antipode_antipode` | Hopf_.lean:433–447 | 438–447 | 436–450 | 10 / 10 / 8 | 77 | 0 / 0 | 4 (2) | 0 / 0 | 1 | 0 / 0 | 0 | 350 |
| Aux | `Comon.tensorObj_comul` | Comon_.lean:369–377 | 377–377 | 372–380 | 1 / 1 / 1 | 4 | 0 / 0 | 1 (0) | 0 / 0 | 0 | 0 / 0 | 0 | 19 |
| Aux | `Functor.isCommMonObj_obj` | CommMon_.lean:156–158 | 157–158 | 159–161 | 2 / 2 / 2 | 16 | 0 / 0 | 0 (0) | 0 / 1 | 1 | 0 / 0 | 0 | 15 |

The §11.1 baseline table is confirmed at our revision (code lines / positional slices):
`hom_antipode` 25 / 10, `antipode_comul₂` 52 / 14, `mul_antipode₂` 80 / 22,
`scalarRestriction` `mul_smul` 8 / 4; the two long bodies total 132 lines and 36 slices.

Derived tests (no Mathlib declaration): the baselines are one-line term proofs
(`DerivedBraidedModule.mul_smul`/`one_smul`: 9 / 8 ms; `DerivedAntipodeUnique.antipode_unique_conv`
/ `antipode_unique`: 12 / 374 ms, the latter dominated by first-`simp` warm-up).

## Authorship (line blame of the declaration range, `git blame -w -M -C -C` at our revision)

File headers: Braided/Basic.lean, Mon.lean, CommMon_.lean © 2020 Kim Morrison; Mod.lean © 2020
Kim Morrison, authors Kim Morrison, Paul Lezeau, Robin Carlier; Hopf_.lean, Bimon_.lean, Comon_.lean,
Conv.lean © 2024 Lean FRO LLC, author Kim Morrison. "Scott Morrison" is the same author under an
earlier git name. Lines per author, PR in parentheses:

- R1 `braiding_leftUnitor_aux₂`: Yuma Mizuno 5 (#10078); grunweg 5 (#13419); Scott Morrison 2 (#4560); Kim Morrison 2 (#20484); euprunin 1 (#28114); Yuma Mizuno 1 (#10912)
- R1 `braiding_leftUnitor`: Yuma Mizuno 2 (#10078); Scott Morrison 1 (#4560)
- R2 `Bimon.one_comul`: Yaël Dillies 2 (#28406); Kim Morrison 2 (#13317); Robin Carlier 1 (#25922)
- R2 `Bimon.mul_counit`: Kim Morrison 2 (#13317); Yaël Dillies 1 (#28406); Robin Carlier 1 (#25922)
- R2 `Bimon.compatibility`: Yuma Mizuno 4 (#24646); Yaël Dillies 2 (#28406); Robin Carlier 2 (#25922); Kim Morrison 1 (#13317)
- R3 `HopfObj.hom_antipode`: Kim Morrison 18 (#13317); Yaël Dillies 5 (#29660); David Loeffler 5 (#47012); Yuma Mizuno 3 (#24646)
- R4 `Mod.scalarRestriction (field one_smul)`: Robin Carlier 5 (#25762); Christian Merten 4 (#38722); Garmelon 1 (#41779); Yaël Dillies 1 (#29641); Christian Merten 1 (#38342); Yaël Dillies 1 (#29660)
- R4 `Mod.scalarRestriction (field mul_smul)`: Robin Carlier 6 (#25762); Christian Merten 1 (#38342); Joël Riou 1 (#4866); Yaël Dillies 1 (#29641); Yaël Dillies 1 (#29660)
- R4 `Mod.scalarRestriction_hom`: Robin Carlier 10 (#25762); Christian Merten 4 (#38722); Christian Merten 2 (#38342); euprunin 1 (#32324)
- R5 `MonoidalCategory.tensor_associativity`: Yuma Mizuno 3 (#16852); Joël Riou 3 (#17904); Yuma Mizuno 3 (#10078); Scott Morrison 2 (#4560); Robin Carlier 1 (#25922); Yaël Dillies 1 (#26256)
- R5 `MonObj.Mon_tensor_mul_assoc`: Robin Carlier 4 (#25922); Yaël Dillies 2 (#30157); Joël Riou 2 (#17904); Yuma Mizuno 2 (#10078); Joël Riou 1 (#37167); Yuma Mizuno 1 (#24597); Yuma Mizuno 1 (#26705); Yaël Dillies 1 (#26448)
- R5 `MonObj.instIsMonHomTensorHom (field one_hom)`: Joël Riou 1 (#37167); Yaël Dillies 1 (#29660); Scott Morrison 1 (#4763); Yaël Dillies 1 (#25601); Yaël Dillies 1 (#26448)
- R5 `MonObj.instIsMonHomTensorHom (field mul_hom)`: Scott Morrison 2 (#4763); Yaël Dillies 1 (#25601); Joël Riou 1 (#17904); Yaël Dillies 1 (#26448)
- R6 `HopfObj.mul_antipode₁`: Yuma Mizuno 10 (#24646); Kim Morrison 9 (#13317); Robin Carlier 2 (#25922); Yaël Dillies 1 (#29641)
- R6 `HopfObj.mul_antipode₂`: Kim Morrison 75 (#13317); Yuma Mizuno 19 (#26705); Yuma Mizuno 11 (#24646); Yaël Dillies 4 (#28406); Robin Carlier 3 (#25922); Ruben Van de Velde 2 (#20154); Yaël Dillies 1 (#29641); Yuma Mizuno 1 (#16852)
- R6 `HopfObj.mul_antipode`: Kim Morrison 5 (#13317); David Loeffler 5 (#47012); Yaël Dillies 3 (#29660); Joël Riou 2 (#17904); Yuma Mizuno 2 (#24646); Yaël Dillies 1 (#29641); Robin Carlier 1 (#25922); Yuma Mizuno 1 (#26705)
- R7 `HopfObj.antipode_comul₁`: Yuma Mizuno 10 (#24646); Kim Morrison 4 (#13317); Robin Carlier 2 (#25922); Yaël Dillies 1 (#29641); Yaël Dillies 1 (#29660); Yaël Dillies 1 (#28406)
- R7 `HopfObj.antipode_comul₂`: Kim Morrison 52 (#13317); Yuma Mizuno 21 (#26705); Yuma Mizuno 9 (#24646); Robin Carlier 3 (#25922); Yaël Dillies 3 (#28406); Ruben Van de Velde 2 (#20154); Yaël Dillies 1 (#29641); Joachim Breitner 1 (#26430); Yuma Mizuno 1 (#16852)
- R7 `HopfObj.antipode_comul`: David Loeffler 6 (#47012); Kim Morrison 5 (#13317); Yaël Dillies 2 (#28406); Joël Riou 2 (#17904); Yaël Dillies 1 (#29641); Robin Carlier 1 (#25922)
- R8 `HopfObj.antipode_antipode`: Kim Morrison 8 (#13317); David Loeffler 4 (#47012); Yuma Mizuno 2 (#24646); Yaël Dillies 1 (#29641)
- Aux `Comon.tensorObj_comul`: Kim Morrison 5 (#10098); Yuma Mizuno 1 (#24646); Yaël Dillies 1 (#28406); Robin Carlier 1 (#25922); euprunin 1 (#35156)
- Aux `Functor.isCommMonObj_obj`: Yaël Dillies 2 (#29641); Yaël Dillies 1 (#25327)

Provenance cited by PLAN.md §8.4, checked: Hopf monoids #13317 (`a7e0ad18e89`) still accounts for
75 of 116 lines of `mul_antipode₂` and 52 of 93 of `antipode_comul₂`; bimonoids #12970
(`20b1e82e997`); `Mod_.comap` at `3b8ea3556c2:Mathlib/CategoryTheory/Monoidal/Mod_.lean:123–149`
(self-action, `(f.hom ⊗ 𝟙 M.X) ≫ M.act`) generalised to `MonoidalLeftAction` in #25762
(`12bf70911d6`, Robin Carlier); the widget comment is at Mod.lean:356 here (359 at the plan pin);
`tensor_associativity` traces to the port `b265a524c4b` with rewrites in #10078, #16852, #17904.

## Denylists (per-proof forbidden dependencies, PLAN.md §11.1 item 3)

All names are in `CategoryTheory.`. Besides the listed names, anything whose proof reaches one of
them is caught by the closure (e.g. `IsMonHom` whiskering instances built from
`instIsMonHomTensorHom`). Constants needed to state the theorem are given (e.g. the `MonObj (A ⊗ B)`
instance in the derived module test, whose `mul_assoc` field is `Mon_tensor_mul_assoc`).

- **R1**: `braiding_leftUnitor_aux₂`, `braiding_leftUnitor`, `braiding_rightUnitor_aux₂`, `braiding_rightUnitor`
- **R2**: `Bimon.one_comul`, `Bimon.mul_counit`, `Bimon.compatibility`
- **R3**: `HopfObj.hom_antipode`
- **R4**: `Mod.scalarRestriction`, `Mod.scalarRestriction_smul`, `Mod.scalarRestriction_hom`, `Mod.comap`, `AddMod.scalarRestriction`, `AddMod.scalarRestriction_vadd`, `AddMod.scalarRestriction_hom`, `AddMod.comap`
- **R5**: `MonoidalCategory.tensor_associativity`, `MonoidalCategory.tensorMonoidal`, `MonObj.Mon_tensor_mul_assoc`, `AddMonObj.AddMon_tensor_add_assoc`, `MonObj.tensorObj.instTensorObj`, `Mon.instMonObjTensorObj`, `Mon.monMonoidal`, `MonObj.instIsMonHomTensorHom`, `AddMonObj.instIsAddMonHomTensorHom`
- **R6**: `HopfObj.mul_antipode₁`, `HopfObj.mul_antipode₂`, `HopfObj.mul_antipode`, `HopfObj.antipode_antipode`
- **R7**: `HopfObj.antipode_comul₁`, `HopfObj.antipode_comul₂`, `HopfObj.antipode_comul`, `Bimon.compatibility`, `Bimon.one_comul`, `Bimon.mul_counit`
- **R8**: `HopfObj.antipode_antipode`, `HopfObj.mul_antipode₁`, `HopfObj.mul_antipode₂`, `HopfObj.mul_antipode`
- **DerivedBraidedModule**: `Mod.scalarRestriction`, `Mod.scalarRestriction_smul`, `Mod.scalarRestriction_hom`, `Mod.comap`, `MonObj.instIsMonHomTensorHom`, `MonObj.instIsMonHomWhiskerLeft`, `MonObj.instIsMonHomWhiskerRight`, `MonoidalCategory.tensor_associativity`, `MonObj.Mon_tensor_mul_assoc`
- **DerivedAntipodeUnique**: `HopfObj`, `Hopf`
- **Aux**: `Comon.tensorObj_comul`, `Comon.tensorObj_comul'`, `Functor.isCommMonObj_obj`, `Functor.mapCommMon`

Re-proofs must also not import anything outside Mathlib and the `diagram` package (no Tau Ceti,
FCT or reference repositories; PLAN.md §11.1 item 5).

## Findings and plan errata

1. **Two tensor-monoid instances (affects R5, the derived module test and "same local instance
   choices").** Mathlib has `MonObj.tensorObj.instTensorObj` (Mon.lean:439) and
   `Mon.instMonObjTensorObj` (Mon.lean:717), reducibly defeq. The `IsMonHom (f ⊗ₘ g)` instance
   (Mon.lean:453) is stated with the first; every downstream file, including `Hopf_.lean` and these
   tests, synthesizes the second. A fresh restatement is therefore only reducibly defeq, not
   identical, unless the first instance is given local priority (done in `R5TensorAssociativity`).
   The editor's reifier must treat both as the same `μ[M ⊗ N]`.
2. **Copied proofs can silently use the original.** Mathlib's `Comon.tensorObj_comul` proof is
   `simp [tensorObj_comul']`; in a downstream file the imported `@[simp]` original closes the goal
   by itself. The audit caught this; the baseline erases it (`simp [-Comon.tensorObj_comul, …]`).
   Any re-proof using bare `simp` near an `@[simp]` target needs the audit, not just review.
3. **R2 also feeds R6**, not only R7 (§10.2 dependency edges): the terminal `simp` of
   `mul_antipode₁` uses `Bimon.compatibility_assoc`.
4. **Line ranges.** All plan ranges are right at the plan pin and shift by −3 at ours. Small
   boundary slips at the plan pin: R2's 284–301 omits `attribute [local simp] MonObj.tensorObj.one_def in`
   (needed by `one_comul`'s `simp`) and `@[reassoc]`; Conv.lean 34–65 stops before the final `simp`
   of `mul_assoc` and `end Conv` (34–68).
5. **R4 wording.** "Rebuild the definition with the original general C-action on D": the original
   `Mod_.comap` (3b8ea3556c2) used the self-action of `C`; the general `MonoidalLeftAction C D` is
   the current form (#25762). The current statement is the test, as the plan says elsewhere.
6. **R7 docstring vs proof.** `antipode_comul₂`'s docstring says "use `antipode_right` then
   `antipode_left`"; the proof uses only `antipode_right` (twice) plus `counit_comul`. The plan's
   R7 description ("antipode laws") is consistent with either.
7. `Mod.scalarRestriction`'s fields are only default-transparency defeq to the raw action laws
   (it is a plain `def` with `instance_reducible`), so field-level statement checks use `example`
   at default transparency rather than `#assert_same_statement`.
8. The plan's `Fixtures/manifest` (§10.1, §11.2) is not created here; this manifest covers
   `Tests/MathlibProofs/` only, pending I0's fixture schema.
