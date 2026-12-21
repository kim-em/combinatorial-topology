# C2: performance and polish of the conventional tactic layer

## Method

`Tests/Reproofs/bench.sh [RUNS] [CASE...]` (run from `diagram/` after `lake build Tests`)
elaborates each re-proof and its `Tests/MathlibProofs` baseline RUNS times under
`trace.profiler`. It records the `elaborating proof of <decl>` node for each theorem. That
node covers tactic run, sharing and the kernel check. Times are the minimum of 3 runs in seconds.
The host is shared (load average 100–140 during the runs), so the ratio is the more stable figure.
"Before" is `main` at the start of C2 (commit before 3ac3ef7). "After" is the head of `c2-perf`.

| case | theorem | before s | after s | baseline s | ratio before | ratio after |
|---|---|---:|---:|---:|---:|---:|
| DerivedAntipodeUnique | antipode_unique | 0.583 | 0.177 | 0.303 | 1.94 | 0.58 |
| DerivedAntipodeUnique | antipode_unique_conv | 0.027 | 0.018 | 0.008 | 3.39 | 2.20 |
| DerivedBraidedModule | isMonHom_tensorHom | 0.009 | 0.007 | — | — | — |
| DerivedBraidedModule | mul_smul | 0.007 | 0.005 | 0.006 | 0.93 | 0.86 |
| DerivedBraidedModule | mul_smul_cheat | 0.008 | 0.007 | — | — | — |
| DerivedBraidedModule | one_smul | 0.005 | 0.005 | 0.007 | 0.87 | 0.68 |
| DerivedBraidedModule | tensorHom_mul_hom | 4.459 | 0.886 | — | — | — |
| DerivedBraidedModule | tensorHom_one_hom | 0.065 | 0.050 | — | — | — |
| R1BraidingLeftUnitor | braiding_leftUnitor | 0.025 | 0.037 | 0.005 | 4.49 | 7.41 |
| R1BraidingLeftUnitor | braiding_leftUnitor_aux₂ | 0.085 | 0.088 | 0.151 | 0.66 | 0.59 |
| R1BraidingLeftUnitor | braiding_leftUnitor_cheat | 0.001 | 0.001 | — | — | — |
| R2BimonCompatibility | compatibility | 0.112 | 0.128 | 0.006 | 17.17 | 19.81 |
| R2BimonCompatibility | mul_counit | 0.025 | 0.025 | 0.019 | 1.55 | 1.32 |
| R2BimonCompatibility | one_comul | 0.028 | 0.030 | 0.028 | 1.17 | 1.09 |
| R3HomAntipode | hom_antipode | 0.170 | 0.095 | 0.360 | 0.53 | 0.26 |
| R4ScalarRestriction | mul_smul | 0.397 | 0.429 | 0.047 | 8.53 | 9.17 |
| R4ScalarRestriction | one_smul | 0.108 | 0.123 | 0.008 | 13.77 | 15.85 |
| R4ScalarRestriction | scalarRestriction_hom | 0.059 | 0.068 | 0.025 | 2.25 | 2.74 |
| R4ScalarRestriction | scalarRestriction_hom' | 0.056 | 0.066 | — | — | — |
| R5TensorAssociativity | Mon_tensor_mul_assoc | 3.674 | 1.113 | 0.065 | 58.19 | 17.22 |
| R5TensorAssociativity | isMonHom_tensorHom | 0.004 | 0.005 | 0.006 | 0.59 | 0.84 |
| R5TensorAssociativity | tensorHom_mul_hom | 0.003 | 0.003 | 0.036 | 0.09 | 0.08 |
| R5TensorAssociativity | tensorHom_mul_hom_explicit | 2.091 | 0.699 | 0.020 | 106.87 | 34.84 |
| R5TensorAssociativity | tensorHom_one_hom | 0.125 | 0.090 | 0.021 | 5.58 | 4.26 |
| R5TensorAssociativity | tensor_associativity | 1.499 | 0.664 | 0.221 | 6.05 | 3.01 |
| R6MulAntipode | mul_antipode | 1.028 | 0.380 | 0.303 | 3.34 | 1.25 |
| R6MulAntipode | mul_antipode₁ | 0.370 | 0.155 | 0.093 | 4.46 | 1.67 |
| R6MulAntipode | mul_antipode₂ | 2.653 | 0.574 | 0.377 | 7.10 | 1.52 |
| R7AntipodeComul | antipode_comul | 0.755 | 0.324 | 0.317 | 2.33 | 1.02 |
| R7AntipodeComul | antipode_comul₁ | 0.202 | 0.145 | 0.084 | 2.62 | 1.72 |
| R7AntipodeComul | antipode_comul₂ | 2.106 | 0.523 | 0.289 | 7.06 | 1.81 |
| R8AntipodeAntipode | antipode_antipode | 0.111 | 0.050 | 0.300 | 0.31 | 0.17 |

R1–R3, R6–R8 and the derived proofs together: 12.8 s before, 3.7 s after. R5 alone: 7.4 s before, 2.6 s after. R4 (action engine, not changed): 0.62 s before, 0.69 s after.

## What changed

1. **Windowed steps** (`Layered.lean`, "Canonical displays as chains of factors" and
   "Windowed steps"). The goal's display is read as a chain of factors (`Canon`). Each move
   (exchange, rewrite, insertion) is proved on the affected factors and their adjacent connectors
   only. It is then lifted to the whole goal with `chain_assoc_step`, `chain_congr_left` and
   `chain_congr_right` (`Lemmas.lean`). The untouched suffix of the display is reused as it is.
   The coherence proof is skipped when the window's factors are unchanged.
2. **Caches**: canonical readings (`canonCache`) and reified non-canonical goals (`reifyCache`)
   are cached by expression, so a goal produced by one step is not reified again by the next.
3. **Coherence proofs as auxiliary lemmas** (`proveCoherent`, option `diagram.auxCoherence`,
   default on). Each `monoidal` proof becomes an aux theorem, so the main proof term stays small.
   This removed most of the sharing and kernel cost.
4. **Block exchanges** (`exchangeBlock?`). A layer is moved past a whole block of independent
   layers with one `whisker_exchange` of the composite block. Before, it took one exchange, and
   two coherence proofs, per layer. `gatherLayers` tries this first, and `rewriteAuto` now gathers
   with it before replaying the planned single exchanges.
5. **Trivial structural gaps** (`monoidalMain` in `MathlibCompat.lean`). This is Mathlib's
   `BicategoryLike.main`, except that gaps whose two sides are syntactically equal are closed by
   `rfl` and not by `pureCoherence`.
6. A canonicalisation is done once per non-canonical goal (`rewriteSplit`), not once per
   placement attempt.

## Why some ratios stay above 1.5×

Tactic code imported from Mathlib runs interpreted. One `monoidal` call on even a 3-factor window
costs about 10–40 ms: about 5 ms to normalise and about 5 ms per structural gap. Each exchange
needs two such calls and each rewrite one or two. Profiles (`-Dtrace.profiler=true
-Dtrace.Diagram.perf=true`) show these calls are now about 70–80 % of every slow proof. The rest
is reification (about 5 ms per goal) and the aux-lemma kernel checks.

* R6/R7 (the M2 benchmark) are now at 1.0–1.8× of the baseline. The main theorems are at 1.25×
  and 1.02×. `mul_antipode₂` (1.52×) and `antipode_comul₂` (1.81×) each need about 12 moves
  against a 0.3 s `simp` proof.
* R5, R2 `compatibility`, R1 `braiding_leftUnitor` and R4 have baselines of 5–65 ms. That is
  about the cost of a single interpreted coherence call, so no proof made of several diagram
  moves can come within 1.5× of them. R5 still dropped from 7.4 s to 2.6 s in total. R4 uses the
  action engine and was not changed.
* Getting further would need the coherence normaliser compiled (or a precompiled
  `Diagram`-specific coherence prover). That is outside C2's scope.

## Polish

* `diagram_rw side [rule] including t`: chooses among several occurrences the one whose layers
  include `t`. This replaces `occ n` in R6 and R7.
* `diagram_rw side [r₁, r₂, …]`: several rules in sequence, with `← ` allowed per rule.
* `diagram_insert side [rule] above t` / `below t`: inserts on the inputs or outputs of the
  layer named by `t`. This replaces numeric positions in R1 and DerivedAntipodeUnique.
* Pattern matching is now up to interchange inside the matched block. So `f ⊗ₘ g`-shaped
  left-hand sides (e.g. `← IsMonHom.mul_hom g`) match either order of their layers. R5 and
  DerivedBraidedModule now have no numeric `at` ranges. The R5 `f ⊗ₘ g` morphism law was already
  3 moves on `main`.
* The only numeric positions left are R2's two `[← tensorμ_unfold] at 3 3` folds. Their
  left-hand sides contain no layer that the matcher could select.
* `diagram_show` now names the layers. Each line reads `k: <factor> — <atom> on wire(s) a–b of w,
  n outputs`. Units (η) read `<atom> creates wire(s) … between wires p and p+1 of w`.
* R8 is down to 7 tactic lines from 10 (it was 8 before the regression), using multi-rule
  `diagram_rw`.

## Follow-up: compiled coherence prover

After the windowed steps, Mathlib's interpreted `monoidal` was most of the remaining cost:
10–40 ms for each coherence step. `DiagramCoherence` (`DiagramCoherence/Prover.lean`) is a
decision procedure for the goals these steps produce. Its library sets `precompileModules = true`
and imports only `Lean`, so it runs as native code and no Mathlib module needs compiling.
The Mathlib and `Diagram.Conventional.CoherenceLemmas` lemmas it uses are referred to by name.

* **Normalise** each side to a chain of structural pieces and canonical layers
  `l₁ ◁ ⋯ ◁ (a ▷ r₁ ▷ ⋯)` whose whiskering objects are atomic. Every step is proved with
  Mathlib's whiskering lemmas (`tensor_whiskerLeft`, `whisker_assoc`, …).
* **Group** each chain as `s₀ ≫ ℓ₁ ≫ s₁ ≫ ⋯ ≫ sₙ`.
* **Compare** the layers. Each pair of structural gaps is proved equal by reflection into
  `FreeMonoidalCategory C`, which is thin (`free_coherence`). The proof relies only on
  unfolding `projectMapAux`, `projectObj` and the `MonoidalCoherence` instances.

All terms are built with explicit arguments. The prover reads only operations over the goal's own
`Category`/`MonoidalCategory` instances, so the kernel never has to resolve an instance diamond.
Anything else is an atom, and a goal outside the fragment returns `none`. In that case
`proveCoherent` falls back to `monoidal` (option `diagram.compiledCoherence`, on by default).
A synchronous kernel pre-check exists for debugging the prover
(`diagram.compiledCoherence.kernelCheck`). It is off by default because it waits for the
kernel environment, i.e. for the file's earlier theorems, and cost up to 0.4 s per call in a
full file. A typical step now takes 0.1–0.4 ms in the prover and 0.5–1.5 ms in the kernel.
Tests: `Tests/Conventional/CompiledCoherence.lean` (prover only, no fallback).

Times are in seconds (min of 3, same method as above). "#22" is the merged C2 PR.

| case | theorem | #22 s | compiled s | baseline s | ratio #22 | ratio compiled |
|---|---|---:|---:|---:|---:|---:|
| DerivedAntipodeUnique | antipode_unique | 0.177 | 0.091 | 0.302 | 0.58 | 0.30 |
| DerivedAntipodeUnique | antipode_unique_conv | 0.018 | 0.011 | 0.008 | 2.20 | 1.39 |
| DerivedBraidedModule | isMonHom_tensorHom | 0.007 | 0.007 | — | — | — |
| DerivedBraidedModule | mul_smul | 0.005 | 0.005 | 0.008 | 0.86 | 0.64 |
| DerivedBraidedModule | mul_smul_cheat | 0.007 | 0.008 | — | — | — |
| DerivedBraidedModule | one_smul | 0.005 | 0.004 | 0.006 | 0.68 | 0.75 |
| DerivedBraidedModule | tensorHom_mul_hom | 0.886 | 0.331 | — | — | — |
| DerivedBraidedModule | tensorHom_one_hom | 0.050 | 0.029 | — | — | — |
| R1BraidingLeftUnitor | braiding_leftUnitor | 0.037 | 0.022 | 0.005 | 7.41 | 4.79 |
| R1BraidingLeftUnitor | braiding_leftUnitor_aux₂ | 0.088 | 0.061 | 0.130 | 0.59 | 0.47 |
| R1BraidingLeftUnitor | braiding_leftUnitor_cheat | 0.001 | 0.001 | — | — | — |
| R2BimonCompatibility | compatibility | 0.128 | 0.057 | 0.006 | 19.81 | 9.90 |
| R2BimonCompatibility | mul_counit | 0.025 | 0.016 | 0.016 | 1.32 | 0.99 |
| R2BimonCompatibility | one_comul | 0.030 | 0.021 | 0.024 | 1.09 | 0.89 |
| R3HomAntipode | hom_antipode | 0.095 | 0.059 | 0.321 | 0.26 | 0.18 |
| R4ScalarRestriction | mul_smul | 0.429 | 0.365 | 0.049 | 9.17 | 7.46 |
| R4ScalarRestriction | one_smul | 0.123 | 0.111 | 0.006 | 15.85 | 18.62 |
| R4ScalarRestriction | scalarRestriction_hom | 0.068 | 0.057 | 0.025 | 2.74 | 2.25 |
| R4ScalarRestriction | scalarRestriction_hom' | 0.066 | 0.058 | — | — | — |
| R5TensorAssociativity | Mon_tensor_mul_assoc | 1.113 | 0.356 | 0.059 | 17.22 | 6.03 |
| R5TensorAssociativity | isMonHom_tensorHom | 0.005 | 0.005 | 0.006 | 0.84 | 0.76 |
| R5TensorAssociativity | tensorHom_mul_hom | 0.003 | 0.003 | 0.036 | 0.08 | 0.08 |
| R5TensorAssociativity | tensorHom_mul_hom_explicit | 0.699 | 0.255 | 0.020 | 34.84 | 12.59 |
| R5TensorAssociativity | tensorHom_one_hom | 0.090 | 0.054 | 0.024 | 4.26 | 2.28 |
| R5TensorAssociativity | tensor_associativity | 0.664 | 0.202 | 0.224 | 3.01 | 0.90 |
| R6MulAntipode | mul_antipode | 0.380 | 0.169 | 0.304 | 1.25 | 0.56 |
| R6MulAntipode | mul_antipode₁ | 0.155 | 0.082 | 0.090 | 1.67 | 0.91 |
| R6MulAntipode | mul_antipode₂ | 0.574 | 0.244 | 0.375 | 1.52 | 0.65 |
| R7AntipodeComul | antipode_comul | 0.324 | 0.147 | 0.306 | 1.02 | 0.48 |
| R7AntipodeComul | antipode_comul₁ | 0.145 | 0.083 | 0.077 | 1.72 | 1.07 |
| R7AntipodeComul | antipode_comul₂ | 0.523 | 0.285 | 0.279 | 1.81 | 1.02 |
| R8AntipodeAntipode | antipode_antipode | 0.050 | 0.036 | 0.299 | 0.17 | 0.12 |

The targets R6₁, R7₁ and R7₂ are now at 0.91×, 1.07× and 1.02×. Every R6/R7 theorem is within
1.1× of its baseline, and R3, R8, R2 `mul_counit`/`one_comul`, `tensor_associativity` and
DerivedAntipodeUnique are at or below theirs. What
remains above 1.5× has baselines of 5–60 ms (R1 `braiding_leftUnitor`, R2 `compatibility`, R5's
`f ⊗ₘ g` laws), or uses the action engine (R4: left actions go through `bicategory` on the
collage, which this prover does not cover yet).

## Follow-up: one engine for monoidal categories and bicategories

T1's bicategory backend (`Diagram/Conventional/Bicategory.lean`) had its own copy of the
engine. That copy proved every step with a global `bicategory` call. Now
`Diagram.Conventional.Layered` and `Select` serve both cases, and dispatch on the kind of
morphism: `isTwoCell`, decided once per category by `isBicategoryCell` and cached. The pieces that
differ by kind are:

* the constructions: whiskering, `⊗≫`, connectors, wire composition and the exchange lemmas
  (`bicat_exchange_left/right` in `Lemmas.lean`);
* the coherence closer: `bicategory` for 2-cells, the compiled prover then `monoidal`
  otherwise;
* the reader: `normalLayersBicat`.

The recognisers accept both vocabularies (`isConnector`, `parseLayer?`, `ruleAtoms`, structural
isomorphisms). `Bicategory.lean` now holds only the entry points used by
`Diagram.Tactic.Bicategory` and the widget, plus the region-annotated `diagram_show` table.
So 2-cells get windowed steps, display caches, block exchanges, canonicalise-once and auxiliary
coherence lemmas. The canonical reader also no longer treats an atom with a reducible head
(e.g. `leftZigzag`, an `abbrev`) as an atom; Mathlib's reader unfolds it.

| theorem | before s | after s |
|---|---:|---:|
| T1Mates `conjugateEquiv_comp` | 3.010 | 1.138 |
| T1Mates `conjugateEquiv_id` | 0.051 | 0.095 |
| T1BicatAdjunction `comp_left_triangle_aux` | 0.562 | 0.354 |
| T1BicatAdjunction `comp_right_triangle_aux` | 0.606 | 0.359 |
| T1BicatAdjunction `rightZigzag_idempotent_of_left_triangle` | 0.722 | 0.409 |

The monoidal re-proofs are unchanged (within noise). `conjugateEquiv_id` is a single rewrite.
It now pays for one canonicalisation and a windowed step, two `bicategory` calls instead of one.
A compiled bicategory prover, by reflection into `FreeBicategory`, would remove most of what is
left, since the `bicategory` calls are now the bulk of the T1 time.

## Follow-up: compiled bicategory coherence prover

`DiagramCoherence/Bicategory.lean` is the bicategory counterpart of the compiled monoidal
prover. It is precompiled in the same way: it imports only `Lean`, and it names Mathlib lemmas
by constant. `proveCoherent` tries it first on 2-cells, and `bicategory` remains the fallback.
`ActionCoherence` does the same on the collage bicategory, so left actions (R4) use it too. The
method is unchanged:

1. Normalise both sides to chains of structural pieces and layers `f₁ ◁ ⋯ ◁ (η ▷ g₁ ▷ ⋯)`,
   whiskered by atomic 1-cells. This uses Mathlib's `comp_whiskerLeft`, `id_whiskerLeft`,
   `whiskerRight_comp`, `whiskerRight_id`, `whisker_assoc`, `whiskerLeft_comp` and
   `comp_whiskerRight`.
2. Group and compare the chains. This code is shared with the monoidal prover, which now
   factors it over a plain category, `Diagram.Coherence.Cat`. The bicategory prover runs it on
   the hom-categories `catAt a b`.
3. Prove each structural gap by reflection into `FreeBicategory B`. This is
   `free_bicat_coherence` in `CoherenceLemmas`: `liftHom₂ (Prefunctor.id B)` agrees on any two
   formal 2-cells with the same ends, because the free bicategory is locally thin
   (`FreeBicategory.locally_thin`).

Two details matter in practice:

* The guards are syntactic, as in the monoidal prover. The prover first rewrites the
  non-canonical instances to the canonical ones (`canonInsts`), so that the guards still apply,
  and checks each rewrite with `isDefEq` at instance transparency. Goals in `Cat` mix
  `Cat.instQuiver` and `Cat.Hom.instCategory` with the `Bicategory` projections. The proof is
  stated, with `id`, as the original equation.
* Reducible abbreviations such as `leftZigzag` are unfolded, as `bicategory` does.

In T1Mates and T1BicatAdjunction, all 60 coherence steps now go through the compiled prover,
with no `bicategory` fallback. Each proof was also kernel-checked, with
`diagram.compiledCoherence.kernelCheck`. Timings are the minimum of 3 runs, in seconds:

| theorem | #39 | compiled |
|---|---:|---:|
| T1Mates `conjugateEquiv_comp` | 1.181 | 0.294 |
| T1Mates `conjugateEquiv_id` | 0.101 | 0.053 |
| T1BicatAdjunction `comp_left_triangle_aux` | 0.354 | 0.114 |
| T1BicatAdjunction `comp_right_triangle_aux` | 0.359 | 0.110 |
| T1BicatAdjunction `rightZigzag_idempotent_of_left_triangle` | 0.409 | 0.152 |
| R4 `mul_smul` | 0.390 | 0.245 |
| R4 `one_smul` | 0.106 | 0.083 |

`conjugateEquiv_id` is back to its time before the shared engine (0.051 s). `conjugateEquiv_comp`
took 3.0 s before #39, and both changes together make it 10× faster. The monoidal re-proofs are
unchanged: R6, R7 and T1MonoidalFunctor are within noise.

`Tests/Conventional/CompiledBicatCoherence.lean` runs the prover with no fallback. It covers
pure coherence, whiskering by composites and identities, `⊗≫`, abbreviations, and one goal
outside the fragment, which the prover declines.

## Follow-up: no separate bicategory front end

Since #39, the engine has dispatched on the kind of morphism. That left T1's front end as a
second copy of the tactic layer, with the same code repeated. It is now removed:

* `Diagram/Tactic/Bicategory.lean` had six `@[no_fallback]` elaborators, which repeated
  `Tactic/Conventional`, `Braided` and `Select` for 2-cells. The file now only imports those
  modules, as an entry point.
* `Diagram/Tactic/BicategorySet.lean` was a copy of `gatherLayers` without block exchanges. It
  is deleted, and `diagramRwSet` in `Braided` serves 2-cells.
* `Diagram/Conventional/Bicategory.lean` held aliases of the `Diagram.Conventional` functions.
  It is deleted. The widget (`Scene`, `Edit`) now calls the shared functions directly.
* `diagram_show` on 2-cells prints the shared layer table. The regions of each atom are appended
  to it, and `Tests/Breadth/BicatErrors.lean` guards the output.

The widget's literal reader for 2-cells (`literalLayersBicat`) stays separate. It reads 1-cell
composites as wires, which the monoidal reader cannot do safely, because there objects can
themselves be 1-cells. The T1 timings are unchanged (`conjugateEquiv_comp` 0.31 s,
`conjugateEquiv_id` 0.055 s, T1BicatAdjunction 0.10–0.14 s).

## Follow-up: the remaining slow re-proofs

The full bench after #53 had six re-proofs above 1.5×, all of them in R1, R2, R4 and R5. Profiling
them showed three costs, all outside the coherence prover:

1. **Unification in the action engine (R4).** `ActionCoherence` and `Action` built every term
   with `mkAppM`. They now use explicit-argument builders, cached per `(C, D)`.
   `diagram.actionCoherence.check` re-checks each built proof with `isDefEq`.
2. **Mathlib's `normalLayers` (R5, R2).** `reify` used Mathlib's `normalLayers`, which runs
   `BicategoryLike.eval` in the interpreter and took up to 39 ms per call. The compiled prover's
   normal form is also a reading as layers, so `layers?` (in `DiagramCoherence`, for monoidal
   categories and bicategories) now supplies them. `diagram.compiledReader` (default on) selects
   it, and `diagram.compiledReader.check` compares it with Mathlib on every call.
3. **`MonoidalCoherence` search (R5).** Each `⊗≫` gap in a display synthesised an instance.
   That took 2–6 ms each and about half of R5's elaboration time. `monCohInst?` in `Layered`
   finds the same instance by a depth-first search over Mathlib's eleven instances. It tries them
   in the order `synthInstance` does (`getInstancesLazy`, last first), and matches them
   structurally. For goals without metavariables, tabled resolution returns the same first
   answer. If it meets a local or unknown instance, a non-canonical tensor or a metavariable, it
   falls back to `synthInstance`. `diagram.compiledCoherenceInst.check` compares the two.

The compiled reader recognises structure only over the canonical instance path. Tau Ceti's
presented categories reach their tensor product through `Quotient.monoidalCategoryStruct`, which
is defeq but not syntactically equal. There the reader returned associators as atoms, and broke
two DiagramTauCeti examples. `readLayers` now defers to Mathlib whenever an atom it read is a
structural morphism, or a wire is still a tensor product or unit.

Both check modes were run over every Tests file, and over the DiagramTauCeti examples and
re-proofs. There were no mismatches.

| theorem | before | after | baseline | ratio |
|---|---:|---:|---:|---:|
| R5 `tensorHom_mul_hom_explicit` | 0.325 | 0.170 | 0.016 | 10.4 |
| R5 `Mon_tensor_mul_assoc` | 0.363 | 0.210 | 0.054 | 3.9 |
| R5 `tensor_associativity` | 0.221 | 0.124 | 0.226 | 0.55 |
| R2 `compatibility` | 0.057 | 0.032 | 0.006 | 5.7 |
| R1 `braiding_leftUnitor` | 0.018 | 0.017 | 0.006 | 2.9 |
| R4 `mul_smul` | 0.245 | 0.048 | 0.044 | 1.1 |
| R4 `one_smul` | 0.083 | 0.026 | 0.006 | 4.7 |
| R6 `mul_antipode₂` | 0.357 | 0.218 | 0.414 | 0.53 |
| R7 `antipode_comul` | 0.190 | 0.140 | 0.326 | 0.43 |
| T1Mates `conjugateEquiv_comp` | 0.342 | 0.297 | — | — |

Times are in seconds, the minimum of 3 runs. In the "before" column, the R4 rows are from before
the builder change, and the other rows are from just after it.

The rows still above 1.5× have Mathlib baselines of 6–54 ms. Those proofs are one `simp`, or a
few `rw`s with `monoidal`. Each `diagram_rw` reifies, matches, rewrites a window and proves two
coherence side goals. After these changes, `tensorHom_mul_hom_explicit` spends its time as
follows:

| step | time |
|---|---:|
| `rewriteSplit` | 108 ms, of which `proveCoherent` 63 ms and `replaceWindow` 37 ms |
| exchanges in `gatherLayers` | 52 ms |
| failed `monoidal` attempt in `diagram_close` | 13 ms |

The `monoidal` attempt fails before the exchange-normalised retry succeeds. No single step
dominates any more, so these ratios measure the cost of four diagrammatic steps against one Mathlib
tactic call. They are not a hotspot. Kernel checking of the auxiliary lemmas runs asynchronously
and is not in these numbers.

## Follow-up: deciding permutation braids (`diagram_braid`)

For Kim's Hopf and braided demonstrations, the most useful automatic closer is one for goals that
only rearrange strands. `diagram_braid` closes `lhs = rhs` when both sides are *permutation
braids* of the same permutation. A permutation braid is a composite of crossings and structural
isomorphisms with all crossings positive, or all inverse, and no two strands crossing twice. The
equality holds in every braided category by Matsumoto's theorem. The decision is made by
`Diagram/Conventional/PermBraid.lean`:

1. `expandAll` (`diagram_expand`) splits crossings of compound strands, using the hexagons and
   `tensorμ`/`tensorδ`.
2. Each side is read as a word of crossing positions. The tactic refuses a layer that is not a
   crossing, a crossing with a unit strand, mixed signs, a word that is not reduced (two strands
   crossing twice) and different permutations, and explains each refusal.
3. `braidMoves` turns the word of `lhs` into the word of `rhs`. It follows the constructive proof
   of Matsumoto's theorem. To bring a left descent `s` of `t·v` to the front, it brings `s` to the
   front of `v`. When `s` and `t` are adjacent, it then brings `t` to the front of the rest. It
   finishes with one move. The number of moves is polynomial in the length of the word, with no
   search.
4. Each move is a proved step on the goal:
   - far commutation is `exchangeLayers`;
   - Yang–Baxter is `rewriteBlock` with Mathlib's `yang_baxter`, or with `yang_baxter_inv` (new,
     proved from `yang_baxter_iso`), in either direction.

   After each move the word is read again and compared with the prediction.
5. `proveCoherentModExchange` closes the remaining structural difference.

The certificate is therefore a chain of Mathlib lemma applications, checked by the kernel like
every other `diagram_*` step. As PLAN N5 says, a permutation does not determine a general braid.
Double crossings, mixed signs and twists are therefore refused, not decided. Refuting them is
`diagram_refute` on the fct side (`fct/docs-notes/TC-adapters.md` §6).

The tests are in `Tests/Conventional/PermBraid.lean`. They cover:
- Yang–Baxter in both directions, for positive and for inverse crossings;
- a far commutation;
- a hexagon;
- the crossing of `W ⊗ X` with `Y ⊗ Z` against a hand-written reduced word;
- a six-crossing braid on four strands;
- `tensorμ`;
- the empty braid;
- the four refusals.

The whole file elaborates in about 3 s.
