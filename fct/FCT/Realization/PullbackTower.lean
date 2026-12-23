module

public import FCT.Realization.Pullback
public import FCT.Realization.TowerIso
public import FCT.Truss.ClassifierBaseChange

/-!
# The entrance path truss of an inductive pullback

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Rmk 4.79 (the entrance path truss
functor preserves pullbacks), Constr 4.65 (inductive pullbacks of
`n`-meshes);
`docs/ReferenceResults.md` row DD6.

* **`MeshTower.etrsPullIso`**: for a closed mesh tower `T` and a stratified map `G`, the
  entrance path truss of the inductive pullback `T.pull G` is isomorphic, as a tower, to the pullback
  `Tower.pull (fmap G) (ETrs T)` of the entrance path truss along the induced map of entrance path
  posets.  Stage by stage this is `MeshFamily.pullIso`, transported along the identification of
  the base (`Bundle.pullTotalCongr`).
-/

@[expose] public section

noncomputable section

open FCT.Truss

namespace FCT.Truss.Bundle

universe u

variable {B E : Type u} [PartialOrder B] [PartialOrder E] (p : Bundle B E)
  {B₁ B₂ : Type u} [PartialOrder B₁] [PartialOrder B₂]

/-- Pullbacks along maps that agree over an isomorphism of bases are isomorphic. -/
def pullTotalCongr (β : B₁ ≃o B₂) {γ₁ : B₁ →o B} {γ₂ : B₂ →o B} (h : ∀ x, γ₂ (β x) = γ₁ x) :
    PullTotal p γ₁ ≃o PullTotal p γ₂ where
  toFun z := ⟨(β z.1.1, z.1.2), (h _).trans z.2⟩
  invFun z := ⟨(β.symm z.1.1, z.1.2), by
    rw [← h, OrderIso.apply_symm_apply]; exact z.2⟩
  left_inv z := Subtype.ext (Prod.ext (β.symm_apply_apply _) rfl)
  right_inv z := Subtype.ext (Prod.ext (β.apply_symm_apply _) rfl)
  map_rel_iff' {z w} := by
    change (β z.1.1 ≤ β w.1.1 ∧ z.1.2 ≤ w.1.2) ↔ (z.1.1 ≤ w.1.1 ∧ z.1.2 ≤ w.1.2)
    rw [β.le_iff_le]

end FCT.Truss.Bundle

namespace FCT.Mesh

universe u u' v

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {B' : Type u'} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]
  {G : B' → B} {g : S' → S}
  (F : MeshFamily σ) (hF : F.IsClosedBundle) (hG : Continuous G) (hσ : ∀ b', σ (G b') = g (σ' b'))
  {B₂ : PartOrd.{v}} (γ : B₂ →o FPos σ) (β : FPos σ' ≃o B₂) (hγ : ∀ x, γ (β x) = fmap hG hσ x)

/-- **One stage of `ETrs` of a pullback**: the entrance path 1-truss bundle of the pullback is the
pullback of the entrance path 1-truss bundle, over any identification of the base. -/
def pullIsoOver :
    ((F.pullback hG hσ).entrBundle (F.isClosedBundle_pullback hF hG hσ)).IsoOver
      ((F.entrBundle hF).pullback γ) β where
  toOrderIso := (F.pullIso hF hG hσ).trans ((F.entrBundle hF).pullTotalCongr β hγ)
  proj_apply _ := rfl
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

@[simp] lemma pullIsoOver_apply_snd (t : FPos (F.pullback hG hσ).tot) :
    ((F.pullIsoOver hF hG hσ γ β hγ).toOrderIso t).1.2.1 = (g t.1.1, t.1.2) := rfl

end MeshFamily

namespace MeshTower

/-- **`ETrs` of an inductive pullback**, over an identification `β` of the base with a poset
mapping to the old base compatibly with the induced map of entrance path posets. -/
def etrsPullIsoAux : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u'} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    (T : MeshTower n σ) → (hT : T.IsClosedTower) → {G : B' → B} → (hG : Continuous G) →
    {g : S' → S} → (hσ : ∀ b', σ (G b') = g (σ' b')) → {B₂ : PartOrd.{v}} →
    (γ : B₂ →o FPos σ) → (β : FPos σ' ≃o B₂) → (∀ x, γ (β x) = MeshFamily.fmap hG hσ x) →
    Tower.Iso (ETrs (T.pull hG hσ) (isClosedTower_pull T hT hG hσ)) (Tower.pull γ (ETrs T hT)) β
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, _, hG, g, hσ, _, γ, β, hγ =>
    ⟨F.pullIsoOver hF hG hσ γ β hγ,
      etrsPullIsoAux T hT (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
        (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))
        (B₂ := PartOrd.of (Bundle.PullTotal (F.entrBundle hF) γ)) ((F.entrBundle hF).pullSnd γ)
        (F.pullIsoOver hF hG hσ γ β hγ).toOrderIso
        fun _ ↦ Subtype.ext rfl⟩

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {B' : Type u'} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]

/-- **`ETrs` preserves pullbacks** (DD Rmk 4.79): the entrance path truss of the inductive
pullback of a closed mesh tower is the pullback of its entrance path truss along the induced map of
entrance path posets. -/
def etrsPullIso {n : ℕ} (T : MeshTower n σ) (hT : T.IsClosedTower) {G : B' → B}
    (hG : Continuous G) {g : S' → S} (hσ : ∀ b', σ (G b') = g (σ' b')) :
    Tower.Iso (ETrs (T.pull hG hσ) (isClosedTower_pull T hT hG hσ))
      (Tower.pull (B' := PartOrd.of (FPos σ')) (MeshFamily.fmap hG hσ) (ETrs T hT))
      (OrderIso.refl _) :=
  etrsPullIsoAux T hT hG hσ (B₂ := PartOrd.of (FPos σ')) (MeshFamily.fmap hG hσ)
    (OrderIso.refl _) fun _ ↦ rfl

end MeshTower

end FCT.Mesh
