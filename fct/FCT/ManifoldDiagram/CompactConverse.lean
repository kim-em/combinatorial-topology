module

public import FCT.ManifoldDiagram.CompactInvariance

/-!
# Compact combinatorial conicality from refining meshes and charts

Toward the framed ⇒ combinatorial direction of MD arXiv:2208.13758, Thm. 2.3.8 (the compact case
of Thm. 2.3.3), for normalized stratified trusses with respect to closed refining meshes
(`NMesh.IsClosedNormalizedOf`).  The combinatorial invariance of `CompactInvariance` is carried
to meshes, as the cone criterion is in the open case (`TameConical`).

* **`NMesh.isCompactCombConicalAt_cellOf_iff`**: compact combinatorial conicality at the cell of
  a point does not depend on the refining bundle mesh, if the support carries an `n`-mesh with
  monotone open ends (closed meshes do): both meshes coarsen to the coarsest refining mesh (DD
  arXiv:2112.14700, Thm 5.27), endpoint-preservingly, carrying the cell of the point to the cell
  of the point.
* **`NMesh.IsClosedNormalizedOf.isCompactCombMDiag_iff_cellOf`**: a normalized stratified truss
  `N` of `f` with respect to closed meshes is a compact combinatorial manifold diagram iff, in any
  one refining bundle mesh, the stratified entrance path truss is compact combinatorially
  conical at the cell of every point.  **`isCompactCombMDiag_of_forall_exists`**: it suffices to
  find, for every point, some refining bundle mesh conical at its cell.
* `NMesh.isCompRefining_strTruss_of_cons`: the general form of `isCompRefining_strTruss` (any
  bundle mesh with singular limits on any support, any continuous map conservative on strata).
* **`NMesh.isCompactCombConicalAt_iff_of_lowerEmb`**: a stratified subtruss given by a continuous
  map `u`, constant and conservative on strata, with a lower embedding of entrance path trusses
  tracking cells, matches compact combinatorial conicality at the cells of `v` and `u v`.
* **`NMesh.IsClosedNormalizedOf.isCompactCombMDiag_of_charts`**: hence MD Thm. 2.3.8, framed ⇒
  combinatorial, holds for neighbourhoods that descend to refining meshes and whose model is
  compact combinatorially conical at the chart point (the compact analogue of
  `coneCrit_of_tameFramedConicalAt`, with the model case as a hypothesis).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory FCT.Truss

namespace FCT.Mesh

namespace NMesh

open MeshTower

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
  [Fact (IsEntrAntisymm f)]

omit [Fact (IsEntrAntisymm f)] in
/-- **Every cell is the cell of a point of the support.** -/
lemma exists_cellOf_eq (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f)
    (y : (ETrsGen M hM).top) : ∃ z, cellOf M hM ((M.zHomeo hR.supp).symm z) = y := by
  refine ⟨M.zHomeo hR.supp (topIso M hM y).rep, ?_⟩
  rw [Homeomorph.symm_apply_apply]
  change (topIso M hM).symm (FPos.of M.topStrat (topIso M hM y).rep) = y
  rw [FPos.of_rep]
  exact (topIso M hM).symm_apply_apply y

/-- **Compact combinatorial conicality at the cell of a point does not depend on the refining
bundle mesh** (compare MD arXiv:2208.13758, the passage to `NFTrs` in the proof of Thm. 2.3.3),
if the support carries an `n`-mesh with monotone open ends: both meshes coarsen,
endpoint-preservingly, to the coarsest refining mesh of `f` (DD arXiv:2112.14700, Thm 5.27),
carrying the cell of `z` to the cell of `z`. -/
theorem isCompactCombConicalAt_cellOf_iff {M₀ : NMesh n} (hM₀ : M₀.RegEndsMono)
    (hM₀Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀.Mem k ((), v) ↔ v ∈ Z k)
    (M₁ M₂ : NMesh n) (hB₁ : M₁.IsBundleTower) (hB₂ : M₂.IsBundleTower)
    (hM₁ : M₁.HasEntrBundles) (hM₂ : M₂.HasEntrBundles) (hR₁ : M₁.Refines Z f)
    (hR₂ : M₂.Refines Z f) (z : Z (Fin.last n)) :
    (M₁.strTruss hM₁ hR₁).IsCompactCombConicalAt (cellOf M₁ hM₁ ((M₁.zHomeo hR₁.supp).symm z)) ↔
      (M₂.strTruss hM₂ hR₂).IsCompactCombConicalAt
        (cellOf M₂ hM₂ ((M₂.zHomeo hR₂.supp).symm z)) := by
  obtain ⟨m, hm, -⟩ := exists_coarsest_nMesh_of_regEndsMono hM₀ hM₀Z f
    ⟨_, IsNormalizedOf.mem_refining hB₁ False.elim hR₁⟩
  obtain ⟨C, hCB, -, hCZ, hCm, hCf⟩ := hm.mem
  have hC : C.HasEntrBundles := hasEntrBundles_of_isBundleTower C hCB
    (hasSingularLimits_of_support hM₀ hM₀Z C hCB hCZ)
  have hRC : C.Refines Z f := ⟨hCZ, by rw [← hCm]; exact hCf⟩
  have key : ∀ (M : NMesh n) (hB : M.IsBundleTower) (hM : M.HasEntrBundles)
      (hR : M.Refines Z f),
      (M.strTruss hM hR).IsCompactCombConicalAt (cellOf M hM ((M.zHomeo hR.supp).symm z)) ↔
        (C.strTruss hC hRC).IsCompactCombConicalAt
          (cellOf C hC ((C.zHomeo hRC.supp).symm z)) := by
    intro M hB hM hR
    have hle : ∀ k x y, M.Rel k x y → C.Rel k x y :=
      rel_of_forall_stageSetoid_le hR.supp hCZ fun k ↦ by
        rw [← hCm k]
        exact hm.le _ (IsNormalizedOf.mem_refining hB False.elim hR) k
    have hd := strCoarsening_isEP hM hC hR hRC
      (stageMapOfLE M C (mem_iff_of_support hR.supp hCZ) hle) fun _ ↦ rfl
    rw [← strCoarsening_cellOf hM hC hR hRC
      (stageMapOfLE M C (mem_iff_of_support hR.supp hCZ) hle) (fun _ ↦ rfl) z]
    exact (hd.isCompactCombConicalAt_iff _).symm
  rw [key M₁ hB₁ hM₁ hR₁, key M₂ hB₂ hM₂ hR₂]

/-- **Compact combinatorial manifold diagrams are read in any refining bundle mesh** (MD
arXiv:2208.13758, Defn. 2.2.16, for normalized stratified trusses with respect to closed meshes):
`N` is a compact combinatorial manifold diagram iff the stratified entrance path truss of a
refining bundle mesh is compact combinatorially conical at the cell of every point. -/
theorem IsClosedNormalizedOf.isCompactCombMDiag_iff_cellOf
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (h : IsClosedNormalizedOf Z f N) (M : NMesh n) (hB : M.IsBundleTower)
    (hM : M.HasEntrBundles) (hR : M.Refines Z f) :
    N.IsCompactCombMDiag ↔
      ∀ z, (M.strTruss hM hR).IsCompactCombConicalAt (cellOf M hM ((M.zHomeo hR.supp).symm z)) := by
  rw [h.isCompactCombMDiag_iff]
  obtain ⟨-, -, M₀, hM₀, hR₀, hB₀, hC₀, c, hc⟩ := h
  have hE : M₀.RegEndsMono := hC₀.regEndsMono
  refine Iff.trans ?_ (forall_congr' fun z =>
    isCompactCombConicalAt_cellOf_iff hE hR₀.supp M₀ M hB₀ hB hM₀ hM hR₀ hR z)
  constructor
  · intro H z
    exact (hc.isCompactCombConicalAt_iff _).1 (H _)
  · intro H x
    obtain ⟨y, rfl⟩ := c.surjective x
    obtain ⟨z, rfl⟩ := exists_cellOf_eq M₀ hM₀ hR₀ y
    exact (hc.isCompactCombConicalAt_iff _).2 (H z)

/-- **It suffices to find, for every point, one refining bundle mesh that is compact
combinatorially conical at its cell.** -/
theorem IsClosedNormalizedOf.isCompactCombMDiag_of_forall_exists
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (h : IsClosedNormalizedOf Z f N)
    (H : ∀ z, ∃ (M : NMesh n) (_ : M.IsBundleTower) (hM : M.HasEntrBundles) (hR : M.Refines Z f),
      (M.strTruss hM hR).IsCompactCombConicalAt (cellOf M hM ((M.zHomeo hR.supp).symm z))) :
    N.IsCompactCombMDiag := by
  obtain ⟨-, -, M₀, hM₀, hR₀, hB₀, hC₀, -⟩ := id h
  refine (h.isCompactCombMDiag_iff_cellOf M₀ hB₀ hM₀ hR₀).2 fun z => ?_
  obtain ⟨M, hB, hM, hR, hz⟩ := H z
  exact (isCompactCombConicalAt_cellOf_iff hC₀.regEndsMono hR₀.supp M₀ M hB₀ hB hM₀ hM hR₀ hR
    z).2 hz

omit [Fact (IsEntrAntisymm f)] in
/-- **A conservative continuous map refines the strata of a mesh component-wise** (the general
form of `isCompRefining_strTruss`): if `u` is constant on the strata of `g` and conservative (a
point in the closure of a stratum of `g` with the same `f`-stratum lies in it), cells of
`ETrs (N, g)` joined by a zigzag of cells with the same image stratum carry the same stratum of
`g`. -/
theorem isCompRefining_strTruss_of_cons {J : Type*} {g : W (Fin.last n) → J}
    [Fact (IsEntrAntisymm f)] [Fact (IsEntrAntisymm g)] (N : NMesh n) (hNB : N.IsBundleTower)
    (hNL : N.HasSingularLimits) (hN : N.HasEntrBundles) (hRN : N.Refines W g)
    (u : W (Fin.last n) → Z (Fin.last n)) (hu : Continuous u)
    (hs : ∀ p q, g p = g q → f (u p) = f (u q))
    (hcons : ∀ p q, p ∈ closure {r | g r = g q} → f (u p) = f (u q) → g p = g q) :
    (N.strTruss hN hRN).IsCompRefining (refineMap u hu hs) := by
  set A := N.strTruss hN hRN
  set ψ := refineMap u hu hs
  have hB : IsBoundaryConstructible N.topStrat :=
    N.isBoundaryConstructible_topStrat hNB hNL isBoundaryConstructible_pointStrat
  have hlab : ∀ y : (ETrsGen N hN).top, A.label.obj y =
      FPos.of g (N.zHomeo hRN.supp (topIso N hN y).rep) := by
    intro y
    change refineMap (f := g) (N.zHomeo hRN.supp)
      (N.zHomeo hRN.supp).continuous hRN.strat (topIso N hN y) = _
    conv_lhs => rw [← FPos.of_rep (topIso N hN y)]
    exact refineMap_of _
  have step : ∀ c d : (ETrsGen N hN).top, c ≤ d → ψ (A.label.obj c) = ψ (A.label.obj d) →
      A.label.obj c = A.label.obj d := by
    intro c d hcd he
    set wc := (topIso N hN c).rep
    set wd := (topIso N hN d).rep
    rw [hlab, hlab] at he ⊢
    rw [refineMap_of, refineMap_of] at he
    have hle : topIso N hN c ≤ topIso N hN d := (topIso N hN).monotone hcd
    have hwd : wd ∈ closure (N.topStrat ⁻¹' {(topIso N hN c).1}) :=
      subset_closure_of_entr hB hle (FPos.strat_rep _)
    have hcl : N.zHomeo hRN.supp wd ∈ closure {r | g r = g (N.zHomeo hRN.supp wc)} := by
      have h1 := (N.zHomeo hRN.supp).continuous.continuousWithinAt.mem_closure_image (x := wd)
        (s := N.topStrat ⁻¹' {(topIso N hN c).1}) hwd
      refine closure_mono ?_ h1
      rintro _ ⟨w, hw, rfl⟩
      exact hRN.strat w wc (hw.trans (FPos.strat_rep _).symm)
    have := hcons _ _ hcl (congrArg Subtype.val he).symm
    exact (Subtype.ext this).symm
  intro a b hab
  have hlabel : ∀ c, SameComp (A.relabel ψ).label.obj a c → A.label.obj c = A.label.obj a := by
    intro c hc
    induction hc with
    | refl => rfl
    | tail _ hst ih =>
      rename_i c' d _
      have e₁ : ψ (A.label.obj c') = ψ (A.label.obj d) := hst.1.trans hst.2.1.symm
      rcases hst.2.2 with hle | hle
      · exact (step _ _ hle e₁).symm.trans ih
      · exact (step _ _ hle e₁.symm).trans ih
  exact (hlabel b hab).symm

/-- **Stratified subtrusses match compact combinatorial conicality** (MD arXiv:2208.13758, the
step "`FTrs (N, e) ↪ FTrs (M, f)` is a stratified subtruss" in the proof of Thm. 2.3.3 (1), in
the compact case): if `u : W → Z` is continuous, constant and conservative on strata, and a lower
embedding `ETrs N ↪ ETrs M` carries the cell of every point `v` to the cell of `u v`, then
`ETrs (M, f)` is compact combinatorially conical at the cell of `u v` iff `ETrs (N, g)` is at the
cell of `v`. -/
theorem isCompactCombConicalAt_iff_of_lowerEmb {J : Type*} {g : W (Fin.last n) → J}
    [Fact (IsEntrAntisymm g)] (N : NMesh n) (hNB : N.IsBundleTower) (hNL : N.HasSingularLimits)
    (hN : N.HasEntrBundles) (hRN : N.Refines W g) (M : NMesh n) (hM : M.HasEntrBundles)
    (hR : M.Refines Z f) (u : W (Fin.last n) → Z (Fin.last n)) (hu : Continuous u)
    (hs : ∀ p q, g p = g q → f (u p) = f (u q))
    (hcons : ∀ p q, p ∈ closure {r | g r = g q} → f (u p) = f (u q) → g p = g q)
    (φ : (ETrsGen N hN).top →o (ETrsGen M hM).top)
    (hφ : (ETrsGen N hN).toSnoc.IsLowerEmbOver (ETrsGen M hM).toSnoc OrderHom.id φ)
    (hc : ∀ v, φ (cellOf N hN ((N.zHomeo hRN.supp).symm v)) =
      cellOf M hM ((M.zHomeo hR.supp).symm (u v))) (v : W (Fin.last n)) :
    (M.strTruss hM hR).IsCompactCombConicalAt (cellOf M hM ((M.zHomeo hR.supp).symm (u v))) ↔
      (N.strTruss hN hRN).IsCompactCombConicalAt
        (cellOf N hN ((N.zHomeo hRN.supp).symm v)) := by
  let q := lowerEmbOfCells N hN hRN M hM hR u hu hs φ hφ hc
  have e : q.toFun (cellOf N hN ((N.zHomeo hRN.supp).symm v)) =
      cellOf M hM ((M.zHomeo hR.supp).symm (u v)) := hc v
  refine (iff_of_eq (congrArg _ e)).symm.trans ((q.isCompactCombConicalAt_iff
    (cellOf N hN ((N.zHomeo hRN.supp).symm v))).trans ?_)
  exact LSTower.isCompactCombConicalAt_relabel_iff _
    ((isCompRefining_strTruss_of_cons N hNB hNL hN hRN u hu hs hcons).localBraceOver _ _ rfl)

/-- **Framed ⇒ combinatorial for neighbourhoods that descend to refining meshes** (MD
arXiv:2208.13758, Thm. 2.3.8, framed ⇒ combinatorial, in the tame form of the proof of
Thm. 2.3.3 (1)): if every point `z` has a chart `u : W → Z` hitting it, continuous, constant and
conservative on strata, which descends to a refining bundle mesh `N` of the chart's model `g`
with a cell-tracking lower embedding into the entrance path truss of a refining bundle mesh of
`f`, and the model is compact combinatorially conical at the cell of the chart point, then
every normalized stratified truss of `f` with respect to closed meshes is a compact combinatorial
manifold diagram.  The chart and the conicality of the model are hypotheses here; MD obtains the
former from tameness (Rmk. 2.1.9) and the latter from Lemma 2.3.1. -/
theorem IsClosedNormalizedOf.isCompactCombMDiag_of_charts
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (h : IsClosedNormalizedOf Z f N)
    (H : ∀ z, ∃ (M : NMesh n) (_ : M.IsBundleTower) (hM : M.HasEntrBundles)
      (hR : M.Refines Z f) (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (J : Type)
      (g : W (Fin.last n) → J) (_ : Fact (IsEntrAntisymm g)) (P : NMesh n) (_ : P.IsBundleTower)
      (_ : P.HasSingularLimits) (hP : P.HasEntrBundles) (hRP : P.Refines W g)
      (u : W (Fin.last n) → Z (Fin.last n)) (_ : Continuous u)
      (_ : ∀ p q, g p = g q → f (u p) = f (u q))
      (_ : ∀ p q, p ∈ closure {r | g r = g q} → f (u p) = f (u q) → g p = g q)
      (φ : (ETrsGen P hP).top →o (ETrsGen M hM).top)
      (_ : (ETrsGen P hP).toSnoc.IsLowerEmbOver (ETrsGen M hM).toSnoc OrderHom.id φ)
      (_ : ∀ v, φ (cellOf P hP ((P.zHomeo hRP.supp).symm v)) =
        cellOf M hM ((M.zHomeo hR.supp).symm (u v))) (v : W (Fin.last n)),
      u v = z ∧ (P.strTruss hP hRP).IsCompactCombConicalAt
        (cellOf P hP ((P.zHomeo hRP.supp).symm v))) :
    N.IsCompactCombMDiag := by
  refine h.isCompactCombMDiag_of_forall_exists fun z => ?_
  obtain ⟨M, hB, hM, hR, W, J, g, hg, P, hPB, hPL, hP, hRP, u, hu, hs, hcons, φ, hφ, hc, v, rfl,
    hv⟩ := H z
  exact ⟨M, hB, hM, hR, (isCompactCombConicalAt_iff_of_lowerEmb P hPB hPL hP hRP M hM hR u hu hs
    hcons φ hφ hc v).2 hv⟩

end NMesh

end FCT.Mesh
