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
