module

public import Diagram.Theory.Normalize.Relative.Correct
public import Diagram.Theory.Normalize.Relative.Glob
public import Diagram.Theory.Normalize.Relative.GlobIso
public import Diagram.Theory.Normalize.Relative.AgreeN2
public import Diagram.Theory.Normalize.Relative.NfEq
public import Diagram.Theory.Normalize.Relative.Memo
public import Diagram.Theory.Normalize.Relative.IsoNormal
public import Diagram.Theory.Normalize.Relative.Direction
public import Diagram.Theory.Normalize.Relative.DenseCmp
public import Diagram.Theory.Normalize.Relative.DenseAgree
public import Diagram.Theory.Normalize.Relative.DenseAgreeTop
public import Diagram.Theory.Normalize.Relative.DenseAgreeStep
public import Diagram.Theory.Normalize.Relative.DenseAgreeN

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
  `normalisation-globular` (`relNorm_globular`, `absNorm_globular`), for
  normalisers with trivial units;
* `Relative/IsoNormal.lean` (N3b) — HRV's iso-normal form `isoOps` over any lawful
  level: the isomorphism test and inverses one dimension up (`isoOps_isUnit_iff`,
  `isoOps_inv`), leastness (`isoNorm_least`), uniqueness and idempotence up to
  isomorphism (`isoNorm_unique`, `isoNorm_idem`), and the comparison with the
  identity-normal form (`rigid_eq_iso`, `rigid_ne_iso`, `rigid_eq_iso_iff`);
* `Relative/GlobIso.lean` — the globularity results with isomorphisms as units, for
  any correct normaliser (`GlobInvU.iter`) and for `isoOps` (`isoNorm_globular`,
  `isoAbsNorm_globular`); regular slices are normal forms up to a unit, and an
  absolute normal form moves along an isomorphism (`normUpTo_comp_unit`);
* `Relative/Direction.lean` (B3) — at the top stage over any lawful level with
  trivial units, HRV's least incoming degeneracies and N2's terminal outgoing
  coarsenings are parameterised by the same admissible retained sets with arrows
  reversed (`direction`), the coarsening is the Wraith dual of the degeneracy
  (`transport_rPos`, `transport_sPos`), and relative normalisation is N2 with the hit
  heights as retention constraints.  Iterated level by level this holds in every
  dimension (`iter_norm_eq_normalizeRel`, `relNorm_succ_eq`, `direction_iter`); in
  dimension 1 every degeneracy is a re-insertion map (`deg_eq_degR`) and
  `relNorm_one_eq` compares with N2 on `T` itself;
* `Relative/DenseCmp.lean` (B4) — in dimension 2, HRV's parallel stage retains exactly
  what N2's lawful (unpinned) dense stage 1 retains (`hrv_reg_eq_stage1`,
  `hrv_sing_eq_stage1`).  The pinned encoding `normalizeD` retains at least as much
  (`hrv_reg_le_normalizeD`), the same when no pin fires (`hrv_reg_eq_normalizeD`), and
  strictly more on the kernel-checked witness `sepD` (`hrv_ne_normalizeD`);
* `Relative/DenseAgree.lean` (B4) — **dimension-2 agreement**: HRV's parallel stage is
  the coarsening of `D` by lawful stage 1 (`hrvP_eq_nfOf`), so the absolute HRV normal
  form of a valid dense 2-diagram is N2's lawful dense normal form `nfFullL`
  (`normZ_rigid_two_eq_nfFullL`; thin labels, e.g. `Z²(ℕ)`: `absNorm_two_eq_nfFullL`).
* `Relative/DenseAgreeTop.lean`, `Relative/DenseAgreeStep.lean`, `Relative/DenseAgreeN.lean`
  — **agreement in every dimension**: the re-insertion degeneracies `hrvD n E` are HRV's
  relative normalisations of the fibres for their own sinks (`hrvD_spec`), so the absolute
  HRV normal form of a valid dense `(n + 1)`-diagram is the top-first normal form
  `normalizeZ` (`normZ_rigid_eq_normalizeZ`; thin labels: `absNorm_eq_normalizeZ`).

## Deviations from HRV

* Labels live in any lawful level (`Lawful`: a category, on valid typed data;
  non-identity isomorphisms allowed).  The framework is parameterised by the
  dimension-0 *units*: `rigidBase` takes the identities (the *identity-normal*
  form, `relNorm`), `isoBase` takes HRV's isomorphisms (the *iso-normal* form,
  `isoOps`).  Units one dimension up are detected by `isUnitZ` and inverted by
  `invZ`; cospans whose two legs are units and which no sink map hits are deleted,
  and the re-insertion map's regular components are the composites `fwd ≫ bwd⁻¹`
  across the deleted cospans (`chain`).  The two forms agree exactly when
  isomorphisms of labels are identities (`rigid_eq_iso_iff`, PLAN B4
  `IsoIsEqToHom`, e.g. HRV's ℕ).  `Lawful.zz` proves `Z(L)` is again lawful.
* `Deg` at a successor is the decomposed form of HRV Lemma
  `degeneracy-decomposition` (`NormOps.DegZ`), not the closure of HRV
  Def. `degeneracy-map`.
* Leastness is proved by induction on the dimension and an explicit block
  induction over unhit heights (`RegDual.block_induction`), not by HRV's pullback of
  degeneracies.  It holds on the nose; uniqueness, idempotence and naturality in
  degeneracies hold up to a unit (`norm_unique`, `norm_idem`, `norm_comp_deg`), and
  on the nose when units are identities (`UnitsTrivial`, e.g. `relNorm_unique`).
* Sinks are lists.  Memoisation is per call (`relNormFast`); nothing is cached across calls.

## Errata in `2205.08952` noted along the way

* Def. `zigzag-map`: the index range `0 ≤ j < m` should be `< n`, and the inner
  triangle's arrow is reversed (both already in note 07).
* Construction `constr:normalisation`: "factorisations `Aᵢ → N → X`" should end in
  `T`, and "`d_P : P → N`" should be `P → T`.
* Fig. `normalisation-sink` cannot be realised in a poset unless `F = G = X`
  (B0 remark); the regression test uses B0's `ℕ` instance.
-/
