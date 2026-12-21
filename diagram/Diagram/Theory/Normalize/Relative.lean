module

public import Diagram.Theory.Normalize.Relative.Correct
public import Diagram.Theory.Normalize.Relative.Glob
public import Diagram.Theory.Normalize.Relative.AgreeN2
public import Diagram.Theory.Normalize.Relative.NfEq
public import Diagram.Theory.Normalize.Relative.Memo

/-!
# N3: HRV relative normalisation (certified)

Heidemann–Reutter–Vicary relative normalisation (`2205.08952`, Construction
`constr:normalisation`) on a finite sink `Aᵢ → T` of iterated zigzags of every
dimension; the empty sink is absolute normalisation (`absNorm`).

* `Relative/Ops.lean` — the construction (`NormOps`, its lift `NormOps.zz`, `relNorm`);
* `Relative/Correct.lean` — the output is a degeneracy into `T` through which the sink
  factors and is least such (`relNorm_deg`, `relNorm_factors`, `relNorm_least`,
  `relNorm_unique`), idempotence (`relNorm_idem`, `absNorm_idem`) and naturality in
  degeneracies (`relNorm_comp_deg`);
* `Relative/AgreeN2.lean`, `Relative/NfEq.lean` — agreement with N2 for the empty sink:
  the same singulars are retained (`keep_rigid_eq_nonTriv`) and the normal forms are
  equal (`normZ_rigid_eq_nf`, `absNorm_eq_nf`);
* `Relative/Memo.lean` — memoised `relNormFast`, proved equal to `relNorm`
  (`relNormFast_eq`); benchmark in `Tests/Normalize/RelativeBench.lean`;
* `Relative/Glob.lean` — HRV Lemma `normalisation-invariant` and Proposition
  `normalisation-globular` (`relNorm_globular`, `absNorm_globular`).

## Deviations from HRV

* Labels live in any lawful level (`Lawful`: a category, on valid typed data;
  non-identity isomorphisms allowed).  Dimension-0 degeneracies are the identities
  and HRV's isomorphism test is an identity test, so the output is the
  *identity-normal* form.  It is HRV's normal form exactly when isomorphisms of
  labels are identities (PLAN B4 `IsoIsEqToHom`, e.g. HRV's ℕ); B0 `Divergence`
  shows the two differ otherwise.  `Lawful.zz` proves `Z(L)` is again lawful.
* `Deg` at a successor is the decomposed form of HRV Lemma
  `degeneracy-decomposition` (`NormOps.DegZ`), not the closure of HRV
  Def. `degeneracy-map`.
* Leastness is proved by induction on the dimension and an explicit block
  induction over unhit heights (`RegDual.block_induction`), not by HRV's pullback of
  degeneracies; uniqueness follows from rigidity of degeneracies (`deg_rigid`,
  `deg_antisymm`), which holds because dimension-0 degeneracies are identities.
* Sinks are lists.  Memoisation is per call (`relNormFast`); nothing is cached across calls.

## Errata in `2205.08952` noted along the way

* Def. `zigzag-map`: the index range `0 ≤ j < m` should be `< n`, and the inner
  triangle's arrow is reversed (both already in note 07).
* Construction `constr:normalisation`: "factorisations `Aᵢ → N → X`" should end in
  `T`, and "`d_P : P → N`" should be `P → T`.
* Fig. `normalisation-sink` cannot be realised in a poset unless `F = G = X`
  (B0 remark); the regression test uses B0's `ℕ` instance.
-/

@[expose] public section
