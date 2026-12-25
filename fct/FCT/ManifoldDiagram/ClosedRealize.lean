module

public import FCT.ManifoldDiagram.CornerIff
public import FCT.ManifoldDiagram.RealExamples
public import FCT.Realization.EquivalenceOpen

/-!
# MD Thm. 2.3.8 for realizations of closed trusses

The closed analogue of the realization part of `FCT.ManifoldDiagram.RealExamples`: MD
(arXiv:2208.13758) Thm. 2.3.8 (`IsClosedNormalizedOf.isCompactCombMDiag_iff_compactFramedConicalAt`)
applied to the realization (DD arXiv:2112.14700, Thm. 5.4, surjectivity) of a fibrewise-closed
stratified truss.

* `Bundle.mem_range_stageIncl_of_isClosed`: over a closed fibre, the completed fibre has no new
  ends.  **`isClosedBundle_stageMesh`**, **`isClosedTower_CMshGenAux`**: the classifying mesh of a
  closed truss tower is a closed tower (the closed analogue of `isOpenTower_CMshGenAux`).
* **`NMesh.isClosedNormalizedOf_realStrat`**: a DD-normalized, fibrewise-closed stratified truss is
  the closed normalized truss of the label stratification of its realization.
* **`NMesh.compactFramedConicalAt_realStrat_iff`**: for such a truss `N`, the label stratification
  `realStrat N` of the support of its classifying mesh is compact framed conical at every point iff
  `N` is a compact combinatorial manifold diagram (MD Thm. 2.3.8 for realizations).
* `LSTower.IsCompactCombMDiag.compactFramedConicalAt_realStrat`,
  `NMesh.exists_not_compactFramedConicalAt_realStrat`: the two directions, for positive and
  negative examples (`FCT.ManifoldDiagram.CompactExamples`).
-/

@[expose] public section

noncomputable section

open Set FCT.Truss

namespace FCT.Truss.Bundle

universe w

variable {B E C : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder C] (p : Bundle B E)
  {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)

/-- **Over a closed fibre, the completed fibre has no new ends**: every element of the completed
stage over `i b` is old. -/
lemma mem_range_stageIncl_of_isClosed {b : B} (hb : (p.fibre b).IsClosed)
    (z : (p.pullback r).CplTot) (hz : (p.stage r).proj z = i b) :
    z ∈ range (p.stageIncl r i hri) := by
  obtain ⟨⟨c, w⟩, hw⟩ := z
  change c = i b at hz
  subst hz
  have hb' : (p.fibre (r (i b))).IsClosed := (hri b).symm ▸ hb
  have hc := (OneTrussStr.isClosed_iff _).1 hb'
  have hL : ¬ ((p.pullback r).fibre (i b)).LOpen := fun h =>
    SingMap.not_lOpen_of_fmin hc.1 (OneTrussStr.fmin_fLE _)
      ((OneTrussStr.lOpen_ofOrderIso _).1 h)
  have hR : ¬ ((p.pullback r).fibre (i b)).ROpen := fun h =>
    SingMap.not_rOpen_of_fmax hc.2 (OneTrussStr.fLE_fmax _)
      ((OneTrussStr.rOpen_ofOrderIso _).1 h)
  rcases w with _ | ⟨⟨c', f⟩, hf⟩ | _
  · exact (hL hw).elim
  · change c' = i b at hw
    subst hw
    have hfb : p.proj f = b := by rw [← hf, hri]
    subst hfb
    exact ⟨f, rfl⟩
  · exact (hR hw).elim

end FCT.Truss.Bundle

namespace FCT.Mesh

universe u v

section Stage

open FCT.Truss.Bundle

variable {B E C : Type} [PartialOrder B] [PartialOrder E] [PartialOrder C] (p : Bundle B E)
  {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)
  {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S} [Fintype C] [DecidableEq C]
  (M : PCellModel τ C (range i)) [Fintype (p.pullback r).CplTot]

/-- **The realization of a closed stage is a closed 1-mesh bundle.** -/
theorem isClosedBundle_stageMesh (hp : ∀ b, (p.fibre b).IsClosed) :
    (stageMesh p r hri M).IsClosedBundle := by
  refine ⟨isBundle_stageMesh p hri M, fun x ↦ ?_⟩
  obtain ⟨b, hb⟩ := M.leastVertex_mem x
  dsimp only [stageMesh, MeshFamily.genStage]
  rw [M.lift_label, M.lift_label, ← hb]
  exact ⟨p.mem_range_stageIncl_of_isClosed hri (hp b) _ ((p.stage r).fibre (i b)).fmin.2,
    p.mem_range_stageIncl_of_isClosed hri (hp b) _ ((p.stage r).fibre (i b)).fmax.2⟩

end Stage

/-- **The classifying mesh of a closed truss tower is a closed tower.** -/
theorem isClosedTower_CMshGenAux : {n : ℕ} → {B : PartOrd.{0}} → (T : Truss.Tower n B) →
    T.IsClosed → {C : Type} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (M : PCellModel τ C (range i)) →
    (CMshGenAux T i r hri M).IsClosedTower
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, t⟩, ⟨hp, ht⟩, _, _, _, _, i, r, hri, _, _, _, _, M =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    ⟨isClosedBundle_stageMesh p hri M hp, isClosedTower_CMshGenAux t ht (p.stageIncl r i hri)
      (p.stageRetr r) (Bundle.stageRetr_stageIncl p hri) (stageModel p r hri M)⟩

end FCT.Mesh

namespace FCT.Mesh.NMesh

open CategoryTheory MeshTower

variable {n : ℕ} {P : Type*} [PartialOrder P]
  {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P}

/-- **A closed normalized stratified truss is the closed normalized stratified truss of its
realization** (DD arXiv:2112.14700, Thm 5.4, surjectivity, closed case): a DD-normalized,
fibrewise-closed stratified truss `N` labelled in `P` is, after relabelling along
`realFPosIso hS`, a normalized stratified truss of the label stratification `realStrat N` with
respect to closed meshes. -/
theorem isClosedNormalizedOf_realStrat (hS : N.IsStrat) (hN : N.IsEPNormal)
    (hC : N.tower.IsFibClosed) :
    IsClosedNormalizedOf (realSupp N) (realStrat N)
      (N.mapLabel (realFPosIso hS).symm.monotone.functor) := by
  set θ := realFPosIso hS
  have e₀ : ∀ {α β : FPos pointStrat.{0, 0} ≃o PartOrd.of (FPos pointStrat.{0, 0})}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  set G := etrsCMshGenAuxIso N.tower.toTower ptI ptR ptR_ptI ptPCell
  set J := G.cast (α' := OrderIso.refl _) e₀
  have hEP := Tower.Hom.isEPCoarsening_toSnoc J.toHom J.isCoarsening_toHom J.isEndPres_toHom
  have hEP' := STower.IsEPCoarsening.of_sigma_eq (Tower.toTower_toSnoc N.tower) hEP
  have htop : ∀ e, ((STower.sigmaTopIso (Tower.toTower_toSnoc N.tower)).toHom'.comp
      J.toHom.top) e = realTopIso N e := fun e ↦ by
    change STower.sigmaTopIso (Tower.toTower_toSnoc N.tower) (J.toHom.top e) =
      STower.sigmaTopIso (Tower.toTower_toSnoc N.tower) (G.topIso e)
    rw [Tower.Iso.top_toHom, Tower.Iso.topIso_cast]
  have hR := realMsh_refines N
  have hMC : (realMsh N).IsClosedTower :=
    isClosedTower_CMshGenAux N.tower.toTower (STower.isClosed_toTower _ hC) ptI ptR ptR_ptI ptPCell
  let c : LSTower.Coarsening ((realMsh N).strTruss (hasEntrBundles_realMsh N) hR)
      (N.mapLabel θ.symm.monotone.functor) :=
    ⟨(STower.sigmaTopIso (Tower.toTower_toSnoc N.tower)).toHom'.comp J.toHom.top,
      hEP'.isCoarsening, CategoryTheory.Functor.ext (fun e ↦ by
        change θ.symm (N.label.obj (((STower.sigmaTopIso (Tower.toTower_toSnoc N.tower)).toHom'.comp
          J.toHom.top) e)) = (realMsh N).strLabel _ hR e
        refine (congrArg (fun a ↦ θ.symm (N.label.obj a)) (htop e)).trans (Subtype.ext ?_)
        change N.label.obj (realTopIso N e) =
          realStrat N (zHomeo _ (realSupp_iff N) (topIso _ (hasEntrBundles_realMsh N) e).rep)
        rw [realStrat_zHomeo, FPos.of_rep, realCellLab_apply]
        exact congrArg (fun a ↦ N.label.obj (realTopIso N a))
          ((topIso _ (hasEntrBundles_realMsh N)).symm_apply_apply e).symm)
        fun _ _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨LSTower.isStrat_mapLabel θ.symm hS,
    LSTower.isEPNormal_mapLabel θ.symm hN, realMsh N, hasEntrBundles_realMsh N, hR,
    isBundleTower_CMshGenAux _ _ _ _ _,
    hMC, c, hEP'⟩

/-- **MD Thm. 2.3.8 for realizations** (MD arXiv:2208.13758; the realization is DD
arXiv:2112.14700, Thm. 5.4): for a stratified, DD-normalized, fibrewise-closed truss `N`, the
label stratification `realStrat N` of the support `realSupp N` of its classifying mesh is compact
framed conical at every point iff `N` is a compact combinatorial manifold diagram. -/
theorem compactFramedConicalAt_realStrat_iff (hS : N.IsStrat) (hN : N.IsEPNormal)
    (hC : N.tower.IsFibClosed) :
    (∀ z, CompactFramedConicalAt (realSupp N) (realStrat N) z) ↔ N.IsCompactCombMDiag := by
  have hZ := isClosedNormalizedOf_realStrat hS hN hC
  rw [← hZ.isCompactCombMDiag_iff_compactFramedConicalAt]
  set θ := realFPosIso hS
  refine ⟨fun h => ⟨hS, hC, hN, fun x => ?_⟩, fun h => ⟨hZ.1, hC, hZ.2.1, fun x => ?_⟩⟩
  · exact (LSTower.isCompactCombConicalAt_relabel_iff (π := ⟨θ.symm, θ.symm.monotone⟩) x
      (LSTower.isCompRefining_of_injective _ θ.symm.injective)).1 (h.2.2.2 x)
  · exact (LSTower.isCompactCombConicalAt_relabel_iff (π := ⟨θ.symm, θ.symm.monotone⟩) x
      (LSTower.isCompRefining_of_injective _ θ.symm.injective)).2 (h.2.2.2 x)

/-- The realization of a compact combinatorial manifold diagram is compact framed conical
everywhere. -/
theorem _root_.FCT.Truss.LSTower.IsCompactCombMDiag.compactFramedConicalAt_realStrat
    (h : N.IsCompactCombMDiag) (z) : CompactFramedConicalAt (realSupp N) (realStrat N) z :=
  (compactFramedConicalAt_realStrat_iff h.1 h.2.2.1 h.2.1).2 h z

/-- The realization of a stratified, DD-normalized, fibrewise-closed truss that is not a compact
combinatorial manifold diagram has a point where it is not compact framed conical. -/
theorem exists_not_compactFramedConicalAt_realStrat (hS : N.IsStrat) (hN : N.IsEPNormal)
    (hC : N.tower.IsFibClosed) (h : ¬ N.IsCompactCombMDiag) :
    ∃ z, ¬ CompactFramedConicalAt (realSupp N) (realStrat N) z :=
  not_forall.1 fun hz => h ((compactFramedConicalAt_realStrat_iff hS hN hC).1 hz)

end FCT.Mesh.NMesh
