module

public import FCT.Realization.BundleIsoPart
public import FCT.Realization.EssInjTower
public import FCT.Realization.EquivalenceOpen

/-!
# Essential injectivity of `ETrs` for open `n`-meshes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering): Prop 4.2.22 (essential injectivity
of the fundamental truss functor), open case, by induction on the dimension from the one-stage
bundle isomorphism over partial cellular bases (Prop 4.2.26, Constr 4.2.35, Obs 4.2.27;
FCT/Realization/BundleIsoPart.lean).

* `MeshFamily.isOpen_fibStr`, **`FCT.Mesh.isOpen_ETrsGen`**: the fundamental truss of an open
  tower is open; `Tower.isOpen_reBase`.
* **`FCT.Mesh.exists_iso_CMshGenAux`**: a mesh bundle tower with singular limits whose fundamental
  truss is isomorphic to an open truss tower `U`, over a stratified homeomorphism of bases followed
  by a partial cellular model by a lower set, is isomorphic over that homeomorphism to the mesh
  realization `CMshGenAux` of `U`.  At each stage the fundamental 1-truss bundle isomorphism,
  composed with the inverse of `fundIso_stageMesh`, gives the bundle isomorphism
  `MeshFamily.kappaPartStrat`; on fundamental posets it is the given isomorphism, so the induction
  continues over it, with the partial cellular model `stageModel` of the realized stage, whose
  cells form a lower set since the fibres are open (`isLowerSet_range_stageIncl`).
* **`FCT.Mesh.etrsEssInjOpen`**: `ETrsEssInjOpen n` for all `n`.  Both meshes are compared with
  the mesh realization of the fundamental truss of the second.
-/

@[expose] public section

noncomputable section

open Set FCT.Truss FCT.Truss.Bundle

namespace FCT.Mesh

universe u v

/-! ### Fundamental trusses of open towers are open -/

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {F : MeshFamily τ}

/-- **The fibres of the fundamental 1-truss bundle of an open bundle are open.** -/
lemma isOpen_fibStr (hO : ∀ b, ¬ F.loClosed (τ b) ∧ ¬ F.hiClosed (τ b)) (x : FPos τ) :
    (F.fibStr x).IsOpen := by
  obtain ⟨hmin, hmax⟩ := minH_maxH_of_open hO x
  intro a ha
  rw [fibStr_dim] at ha
  have hodd : ht a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (ht a) with e | e
    · simp [e] at ha
    · exact e
  have hm := ht_mem a
  obtain ⟨b, hb⟩ := exists_ht_iff.2 (show F.minH x.1 ≤ ht a - 1 ∧ ht a - 1 ≤ F.maxH x.1 by omega)
  obtain ⟨c, hc⟩ := exists_ht_iff.2 (show F.minH x.1 ≤ ht a + 1 ∧ ht a + 1 ≤ F.maxH x.1 by omega)
  refine ⟨⟨b, ?_⟩, ⟨c, ?_⟩⟩
  · change ht b < ht a; omega
  · change ht a < ht c; omega

end MeshFamily

/-- **The fundamental truss of an open tower is open.** -/
theorem isOpen_ETrsGen : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.IsOpenTower →
    (hΦ : T.HasFund) → (ETrsGen T hΦ).IsOpen
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩, ⟨_, hΦT⟩ =>
    ⟨fun x ↦ MeshFamily.isOpen_fibStr hF.2 x, isOpen_ETrsGen T hT hΦT⟩

/-- Rebasing keeps openness. -/
theorem Tower.isOpen_reBase : {n : ℕ} → {B B' : PartOrd.{0}} → (t : Truss.Tower n B) →
    (α : B' ≃o B) → t.IsOpen → (t.reBase α).IsOpen
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, _, ⟨hp, ht⟩ => ⟨fun _ ↦ (OneTrussStr.isOpen_ofOrderIso _).2 (hp _), ht⟩

/-! ### The induction -/

/-- **Essential injectivity onto mesh realizations of open trusses** (DD Prop 4.2.22, open case,
by induction from DD Prop 4.2.26): a mesh bundle tower with singular limits whose fundamental
truss is isomorphic to an open truss tower `U`, over a stratified homeomorphism `h` of bases
followed by a partial cellular model of the second base by a lower set, is isomorphic over `h` to
the mesh realization of `U`, by maps of mesh towers inverse to each other on total spaces. -/
theorem exists_iso_CMshGenAux : {n : ℕ} → {X : Type u} → [TopologicalSpace X] → {I : Type v} →
    {τ : X → I} → [Fact (IsEntrAntisymm τ)] → (T : MeshTower n τ) → T.IsBundleTower →
    T.HasSingularLimits → (hΦ : T.HasFund) →
    {X' : Type u} → [TopologicalSpace X'] → {I' : Type v} → {τ' : X' → I'} →
    [Fact (IsEntrAntisymm τ')] → {B : PartOrd.{0}} → (U : Truss.Tower n B) → U.IsOpen →
    {C : Type} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) → IsLowerSet (range i) →
    (N : PCellModel τ' C (range i)) → (h : StratHomeo τ τ') →
    (J : Tower.Iso (ETrsGen T hΦ) U (h.fposIso.trans (baseIso hri N))) →
    (hΦ' : (CMshGenAux U i r hri N).HasFund) →
    ∃ (k : T.Hom (CMshGenAux U i r hri N) h.toStratMap)
      (k' : (CMshGenAux U i r hri N).Hom T h.symm.toStratMap),
      (k.comp k').Eqv (MeshTower.Hom.id T) ∧ (k'.comp k).Eqv (MeshTower.Hom.id _) ∧
      Tower.Hom.IsNatSq (ETrsGen.map hΦ hΦ' k) J (etrsCMshGenAuxIso U i r hri N)
        (Tower.Hom.id U) ∧
      Tower.Hom.IsNatSq (ETrsGen.map hΦ' hΦ k') (etrsCMshGenAuxIso U i r hri N) J
        (Tower.Hom.id U)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨PUnit.unit, PUnit.unit, trivial, trivial, trivial, trivial⟩
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hB, hT⟩, ⟨hL, hLT⟩, ⟨hΦ, hΦT⟩, _, _, _, _, _, _, ⟨E, p, t⟩,
    ⟨hp, ht⟩, _, _, _, _, i, r, hri, hi, N, h, ⟨c, J⟩, ⟨_, hΦT'⟩ => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    have hB' := isBundle_stageMesh p hri N
    have hL' := hasSingularLimits_stageMesh p hri N
    have hΦ' := (fundIso_stageMesh p hri N).isFund
    let r' := (fundIso_stageMesh p hri N).isoOver
    have hα : (h.fposIso.trans (baseIso hri N)).trans (baseIso hri N).symm = h.fposIso := by
      ext a; simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
    set c' := (c.trans r'.symm).cast hα
    have L := MeshFamily.LandData.of_isoOver_gen hΦ hΦ' h c' hL hL' hB'
    have hE := MeshFamily.IsoOver.endMatch hΦ hΦ' h c'
    let gc := MeshFamily.globalCuts_genStage (p.stage r) N (range (p.stageIncl r i hri))
      (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri)
    set κ := MeshFamily.kappaPartStrat hB hB' hL hL' h L hE hi N gc
    have hβ : c.toOrderIso =
        κ.fposIso.trans (baseIso (stageRetr_stageIncl p hri) (stageModel p r hri N)) := by
      rw [MeshFamily.kappaPartStrat_fposIso hB hB' hL hL' h L hE hi N gc hΦ hΦ' c']
      refine DFunLike.ext _ _ fun a ↦ ?_
      change c.toOrderIso a = r'.toOrderIso (((c.trans r'.symm).cast hα).toOrderIso a)
      rw [IsoOver.cast_toOrderIso]
      exact (r'.toOrderIso.apply_symm_apply _).symm
    obtain ⟨k, k', hk, hk', nk, nk'⟩ := exists_iso_CMshGenAux T hT hLT hΦT t ht
      (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri)
      (isLowerSet_range_stageIncl p hri hi hp) (stageModel p r hri N) κ (J.cast hβ) hΦT'
    refine ⟨⟨MeshFamily.kappaPartHom hB hB' hL hL' h L hE hi N gc, k⟩,
      ⟨MeshFamily.kappaPartInvHom hB hB' hL hL' h L hE hi N gc, k'⟩,
      ⟨κ.toHomeomorph.symm_apply_apply, hk⟩, ⟨κ.toHomeomorph.apply_symm_apply, hk'⟩,
      ⟨fun e ↦ ?_, Tower.Hom.IsNatSq.of_cast_left hβ nk⟩,
      ⟨fun e ↦ ?_, Tower.Hom.IsNatSq.of_cast_right hβ nk'⟩⟩
    · change totIso p r hri N (κ.fposIso e) = c.toOrderIso e
      rw [hβ]; rfl
    · change c.toOrderIso (κ.fposIso.symm e) = totIso p r hri N e
      rw [hβ, OrderIso.trans_apply, OrderIso.apply_symm_apply]
      rfl

/-! ### Over the point -/

lemma isLowerSet_range_id {P : Type*} [PartialOrder P] :
    IsLowerSet (range (OrderHom.id : P →o P)) := fun _ b _ _ ↦ ⟨b, rfl⟩

/-- **Every open `n`-mesh with singular limits is isomorphic to the mesh realization of an open
`n`-truss**, namely of its fundamental truss (DD Prop 4.2.22 with Obs 4.2.62, open case). -/
theorem exists_iso_CMshGen_open {n : ℕ} (M : NMesh n) (hM : M.IsBundleTower)
    (hL : M.HasSingularLimits) (U : Truss.Tower n (PartOrd.of PUnit.{1})) (hU : U.IsOpen)
    (J : Tower.Iso (ETrsGen M (MeshTower.hasFund_of_isBundleTower M hM hL)) U
      ((StratHomeo.refl pointStrat).fposIso.trans (baseIso (B := PartOrd.of PUnit.{1})
        (r := OrderHom.id) (fun _ ↦ rfl) pointModel.{0, 0, 0}.toPCell))) :
    ∃ (k : M.Hom (CMshGen U) (StratHomeo.refl pointStrat).toStratMap)
      (k' : (CMshGen U).Hom M (StratHomeo.refl pointStrat).symm.toStratMap),
      (k.comp k').Eqv (MeshTower.Hom.id M) ∧ (k'.comp k).Eqv (MeshTower.Hom.id _) ∧
      Tower.Hom.IsNatSq (ETrsGen.map _ (hasFund_CMshGen U) k) J (etrsCMshGenIso U)
        (Tower.Hom.id U) ∧
      Tower.Hom.IsNatSq (ETrsGen.map (hasFund_CMshGen U) _ k') (etrsCMshGenIso U) J
        (Tower.Hom.id U) :=
  exists_iso_CMshGenAux M hM hL _ U hU OrderHom.id OrderHom.id (fun _ ↦ rfl) isLowerSet_range_id
    pointModel.{0, 0, 0}.toPCell (StratHomeo.refl pointStrat) J _

/-- **Essential injectivity of `ETrs` for open `n`-meshes** (DD Prop 4.2.22 over the point, open
case): open `n`-meshes with singular limits and isomorphic fundamental trusses are isomorphic.
Both are isomorphic to the mesh realization of the fundamental truss of the second. -/
theorem etrsEssInjOpen (n : ℕ) : ETrsEssInjOpen n := by
  intro M M' hM hM' hL hL' ⟨I⟩
  have hB := MeshTower.isBundleTower_of_isOpenTower hM
  have hB' := MeshTower.isBundleTower_of_isOpenTower hM'
  set U := (ETrsGen M' (MeshTower.hasFund_of_isOpenTower hM' hL')).reBase
    (B' := PartOrd.of PUnit.{1}) pointModel.{0, 0, 0}.fposIso.symm
  have hU : U.IsOpen := Tower.isOpen_reBase _ _ (isOpen_ETrsGen M' hM' _)
  have e : ∀ {α β : FPos pointStrat.{0, 0} ≃o PUnit.{1}}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  obtain ⟨a, a', ha, ha', -⟩ := exists_iso_CMshGen_open M hB hL U hU
    ((I.trans (Tower.reBaseIso _ _).symm).cast e)
  obtain ⟨b, b', hb, hb', -⟩ := exists_iso_CMshGen_open M' hB' hL' U hU
    ((Tower.reBaseIso _ _).symm.cast e)
  exact ⟨a.comp b', b.comp a', MeshTower.Hom.Eqv.cancel a a' b b' ha hb',
    MeshTower.Hom.Eqv.cancel b b' a a' hb ha'⟩

end FCT.Mesh
