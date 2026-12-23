module

public import FCT.Realization.PullbackTower
public import FCT.Realization.ConservativityOpenTower

/-!
# `ETrs` of pullbacks of general mesh towers, and conservativity after refinement

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Constr 4.65 and Rmk 4.79
(`ETrs` preserves inductive pullbacks), for general (open, closed or mixed) mesh bundle towers
with singular limits. The closed case is `FCT.Mesh.MeshTower.etrsPullIso`.

* **`FCT.Truss.Bundle.IsoOver.pullback`**, **`FCT.Truss.Tower.Iso.pull`**: isomorphisms of truss
  bundles and of truss towers pull back along compatible base maps.
* **`FCT.Mesh.MeshTower.isBundleTower_pull`**, `hasSingularLimits_pull`, `regEndsMono_pull`:
  inductive pullbacks keep bundle towers, singular limits and monotone open ends.
* **`FCT.Mesh.MeshFamily.pullIsoGen`**, **`FCT.Mesh.MeshTower.etrsPullIsoGen`**: the entrance path
  truss of the inductive pullback of a mesh tower is the pullback of its entrance path truss.
* **`FCT.Mesh.etrsConservOver_refine`**: conservativity after refinement. Let a base be
  refined by a stratification with a cellular model. Two mesh bundle towers over the base with
  singular limits and isomorphic entrance path trusses (the second with monotone open ends below
  the top) have isomorphic pullbacks to the refinement. This is the first half of the reduction of
  conservativity over bases admitting a regular cell refinement to cellular bases. The second
  half, descending the isomorphism of pullbacks along the identity of the space to the original
  towers, is
  `FCT.Mesh.etrsConservOver_of_refine` in `FCT.Realization.PullbackDescent`.
-/

@[expose] public section

noncomputable section

open Set FCT.Truss

universe u v

namespace FCT.Truss

namespace Bundle

variable {B E B' E' : Type u} [PartialOrder B] [PartialOrder E] [PartialOrder B'] [PartialOrder E']
  {p : Bundle B E} {p' : Bundle B' E'} {α : B ≃o B'}

lemma fibre_fle_congr (q : Bundle B E) {b₁ b₂ : B} (hb : b₁ = b₂) {e₁ e₂ : E} (h₁ : q.proj e₁ = b₁)
    (h₂ : q.proj e₂ = b₁) (h₁' : q.proj e₁ = b₂) (h₂' : q.proj e₂ = b₂) :
    (q.fibre b₁).FLE ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↔ (q.fibre b₂).FLE ⟨e₁, h₁'⟩ ⟨e₂, h₂'⟩ := by
  subst hb; rfl

lemma dim_pullback {B₂ : Type u} [PartialOrder B₂] (q : Bundle B E) (γ : B₂ →o B)
    (z : PullTotal q γ) : (q.pullback γ).dim z = q.dim z.1.2 :=
  q.dim_eq_fibre ⟨z.1.2, z.2.symm⟩

/-- **Isomorphisms of truss bundles pull back** along base maps compatible with an isomorphism
of the new bases. -/
def IsoOver.pullback (c : p.IsoOver p' α) {B₂ B₂' : Type u} [PartialOrder B₂] [PartialOrder B₂']
    (γ : B₂ →o B) (γ' : B₂' →o B') (β : B₂ ≃o B₂') (h : ∀ x, γ' (β x) = α (γ x)) :
    (p.pullback γ).IsoOver (p'.pullback γ') β where
  toOrderIso :=
    { toFun z := ⟨(β z.1.1, c.toOrderIso z.1.2), by
        rw [h, z.2, c.proj_apply]⟩
      invFun z := ⟨(β.symm z.1.1, c.toOrderIso.symm z.1.2), by
        apply α.injective
        rw [← h, OrderIso.apply_symm_apply, z.2, ← c.proj_apply, OrderIso.apply_symm_apply]⟩
      left_inv z := Subtype.ext (Prod.ext (β.symm_apply_apply _) (c.toOrderIso.symm_apply_apply _))
      right_inv z := Subtype.ext (Prod.ext (β.apply_symm_apply _) (c.toOrderIso.apply_symm_apply _))
      map_rel_iff' {z w} := by
        change (β z.1.1 ≤ β w.1.1 ∧ c.toOrderIso z.1.2 ≤ c.toOrderIso w.1.2) ↔
          (z.1.1 ≤ w.1.1 ∧ z.1.2 ≤ w.1.2)
        rw [β.le_iff_le, c.toOrderIso.le_iff_le] }
  proj_apply _ := rfl
  frame_iff {x} s t := by
    have hs : p.proj s.1.1.2 = γ x := s.1.2.symm.trans (congrArg γ s.2)
    have ht : p.proj t.1.1.2 = γ x := t.1.2.symm.trans (congrArg γ t.2)
    change (p'.fibre (γ' (β x))).FLE ⟨c.toOrderIso s.1.1.2, _⟩ ⟨c.toOrderIso t.1.1.2, _⟩ ↔
      (p.fibre (γ x)).FLE ⟨s.1.1.2, hs⟩ ⟨t.1.1.2, ht⟩
    rw [fibre_fle_congr p' (h x) _ _ (by rw [c.proj_apply, hs]) (by rw [c.proj_apply, ht])]
    exact c.frame_iff ⟨s.1.1.2, hs⟩ ⟨t.1.1.2, ht⟩
  dim_eq z := by
    rw [dim_pullback, dim_pullback]
    exact c.dim_eq z.1.2

end Bundle

/-- **Isomorphisms of truss towers pull back** along base maps compatible with an isomorphism of
the new bases. -/
def Tower.Iso.pull : {n : ℕ} → {B B' : PartOrd.{u}} → {t : Tower n B} → {t' : Tower n B'} →
    {α : B ≃o B'} → Tower.Iso t t' α → {B₂ B₂' : PartOrd.{u}} → (γ : B₂ →o B) →
    (γ' : B₂' →o B') → (β : B₂ ≃o B₂') → (∀ x, γ' (β x) = α (γ x)) →
    Tower.Iso (t.pull γ) (t'.pull γ') β
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, _, ⟨c, J⟩, _, _, γ, γ', β, h =>
    ⟨c.pullback γ γ' β h, Tower.Iso.pull J (B₂ := PartOrd.of (Bundle.PullTotal p γ))
      (B₂' := PartOrd.of (Bundle.PullTotal p' γ')) (p.pullSnd γ) (p'.pullSnd γ')
      (c.pullback γ γ' β h).toOrderIso fun _ ↦ rfl⟩

/-- Pullbacks of towers keep monotone regular ends. -/
theorem Tower.regEndsMono_pull : {n : ℕ} → {B B' : PartOrd.{u}} → (G : B' →o B) →
    (t : Tower n B) → t.RegEndsMono → (t.pull G).RegEndsMono
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, G, ⟨_, p, t⟩, ⟨hp, ht⟩ =>
    ⟨fun hn ↦ Bundle.regEndsMono_pullback (r := G) p (hp hn),
      Tower.regEndsMono_pull (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t ht⟩

end FCT.Truss

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]
  {G : B' → B} {g : S' → S}
  (F : MeshFamily σ) (hF : F.IsEntrBundle) (hG : Continuous G) (hσ : ∀ b', σ (G b') = g (σ' b'))
  (hF' : (F.pullback hG hσ).IsEntrBundle)

include hF hF' in
/-- Entrance paths of `F` between the images of two sheets of the pullback come from entrance
paths of the pullback, for families with entrance path truss bundles. -/
theorem le_of_entr_pullback_gen {x' y' : FPos σ'} (hxy : x' ≤ y') (a : (F.pullback hG hσ).Fib x')
    (b : (F.pullback hG hσ).Fib y') (h : Entr F.tot (g x'.1, ht a) (g y'.1, ht b)) :
    a.1 ≤ b.1 := by
  have hc : ∀ q, F.tot (pullbackMap q) =
      (fun t : S' × ℕ ↦ (g t.1, t.2)) ((F.pullback hG hσ).tot q) := tot_pullbackMap
  have hfwd : ∀ {t u : S' × ℕ}, Entr (F.pullback hG hσ).tot t u →
      Entr F.tot (g t.1, t.2) (g u.1, u.2) :=
    fun h ↦ Entr.map (ψ := fun t : S' × ℕ ↦ (g t.1, t.2)) continuous_pullbackMap hc h
  have hR₁ := hF' hxy
  have hR₂ := (hF ((fmap hG hσ).monotone hxy)).of_iso
    (F.pullFib hG hσ (x' := x')) (F.pullFib hG hσ (x' := y'))
  have hR₂' : ∀ (a : (F.pullback hG hσ).Fib x') (b : (F.pullback hG hσ).Fib y'),
      ((F.pullFib hG hσ).toOrderIso a).1 ≤ ((F.pullFib hG hσ).toOrderIso b).1 ↔
        Entr F.tot (g x'.1, ht a) (g y'.1, ht b) := fun a b ↦ by
    change Entr F.tot ((F.pullFib hG hσ).toOrderIso a).1.1
      ((F.pullFib hG hσ).toOrderIso b).1.1 ↔ _
    rw [Fib.eq ((F.pullFib hG hσ).toOrderIso a), Fib.eq ((F.pullFib hG hσ).toOrderIso b)]
    rfl
  have hsub := hR₂.le_of_sing hR₁ fun a b ha h ↦ by
    obtain ⟨b₁, hb₁, hab₁⟩ := hR₁.sing_exists a ha
    have hb := hR₂.dim_eq_zero_of_rel ha h
    have h₁ := (hR₂' a b₁).2 (by
      have := hfwd (show Entr (F.pullback hG hσ).tot a.1.1 b₁.1.1 from hab₁)
      rwa [Fib.eq a, Fib.eq (show (F.pullback hG hσ).Fib y' from b₁)] at this)
    obtain rfl := hR₂.sing_unique a b b₁ hb hb₁ h h₁ ha
    exact hab₁
  exact hsub a b ((hR₂' a b).2 h)

include hF hF' in
/-- **Arrow fibres of the pullback agree with those of `F`**, for families with entrance path truss
bundles. -/
theorem entr_pullback_iff_gen {t u : FPos (F.pullback hG hσ).tot} :
    Entr (F.pullback hG hσ).tot t.1 u.1 ↔
      Entr σ' t.1.1 u.1.1 ∧ Entr F.tot (g t.1.1, t.1.2) (g u.1.1, u.1.2) := by
  refine ⟨fun h ↦ ⟨entr_fst h, Entr.map (ψ := fun t : S' × ℕ ↦ (g t.1, t.2))
    continuous_pullbackMap tot_pullbackMap h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact F.le_of_entr_pullback_gen hF hG hσ hF' (x' := (F.pullback hG hσ).fproj t)
    (y' := (F.pullback hG hσ).fproj u) h₁ ⟨t, rfl⟩ ⟨u, rfl⟩ h₂

/-- **`ETrs` respects pullbacks**, for families with entrance path truss bundles: the total
entrance path poset of the pullback is the pullback of the entrance path 1-truss bundle of `F`. -/
def pullIsoGen :
    FPos (F.pullback hG hσ).tot ≃o Bundle.PullTotal (F.entrBundleGen hF) (fmap hG hσ) where
  toFun t := ⟨((F.pullback hG hσ).fproj t, ⟨(g t.1.1, t.1.2), by
      have := t.2
      have hs' : (σ' ⁻¹' {t.1.1}).Nonempty := ((F.pullback hG hσ).fproj t).2
      rw [show t.1 = (t.1.1, t.1.2) from rfl, F.pullback_sheet_nonempty hG hσ hs'] at this
      exact this⟩), Subtype.ext rfl⟩
  invFun z := ⟨(z.1.1.1, z.1.2.1.2), by
      have h := z.1.2.2
      have hz : g z.1.1.1 = z.1.2.1.1 := congrArg Subtype.val z.2
      rw [show z.1.2.1 = (z.1.2.1.1, z.1.2.1.2) from rfl, ← hz] at h
      exact (F.pullback_sheet_nonempty hG hσ z.1.1.2).2 h⟩
  left_inv _ := rfl
  right_inv z := by
    have hz : g z.1.1.1 = z.1.2.1.1 := congrArg Subtype.val z.2
    refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext ?_ rfl)))
    exact hz
  map_rel_iff' {t u} := by
    change (_ ∧ _) ↔ _
    exact (F.entr_pullback_iff_gen hF hG hσ hF').symm

variable {B₂ : PartOrd.{v}} (γ : B₂ →o FPos σ) (β : FPos σ' ≃o B₂)
  (hγ : ∀ x, γ (β x) = fmap hG hσ x)

/-- **One stage of `ETrs` of a pullback**, for families with entrance path truss bundles. -/
def pullIsoOverGen :
    ((F.pullback hG hσ).entrBundleGen hF').IsoOver ((F.entrBundleGen hF).pullback γ) β where
  toOrderIso := (F.pullIsoGen hF hG hσ hF').trans ((F.entrBundleGen hF).pullTotalCongr β hγ)
  proj_apply _ := rfl
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

/-- Pullbacks keep monotone open ends. -/
lemma regEndsMono_pullback (hM : F.RegEndsMono) : (F.pullback hG hσ).RegEndsMono :=
  fun _ _ hxy ↦ hM ((fmap hG hσ).monotone hxy)

end MeshFamily

namespace MeshTower

/-- **Inductive pullbacks of bundle towers with singular limits** are bundle towers with singular
limits. -/
theorem isBundleTower_pull : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → T.IsBundleTower → T.HasSingularLimits → {G : B' → B} →
    (hG : Continuous G) → {g : S' → S} → (hσ : ∀ b', σ (G b') = g (σ' b')) →
    (T.pull hG hσ).IsBundleTower ∧ (T.pull hG hσ).HasSingularLimits
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, ⟨hL, hLT⟩, _, hG, _, hσ =>
    have h := MeshFamily.IsBundle.pullback F hG hσ hF hL
    have h' := isBundleTower_pull T hT hLT (g := fun t : _ × ℕ ↦ (_, t.2))
      MeshFamily.continuous_pullbackMap (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))
    ⟨⟨h.1, h'.1⟩, ⟨h.2, h'.2⟩⟩

/-- Inductive pullbacks keep monotone open ends below the top. -/
theorem regEndsMono_pull : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → (T : MeshTower n σ) →
    T.RegEndsMono → {G : B' → B} → (hG : Continuous G) → {g : S' → S} →
    (hσ : ∀ b', σ (G b') = g (σ' b')) → (T.pull hG hσ).RegEndsMono
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, _, hG, _, hσ =>
    ⟨fun hn ↦ F.regEndsMono_pullback hG hσ (hF hn),
      regEndsMono_pull T hT (g := fun t : _ × ℕ ↦ (_, t.2)) MeshFamily.continuous_pullbackMap
        (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))⟩

/-- **`ETrs` of an inductive pullback** of a general mesh tower, over an identification `β` of
the base with a poset mapping to the old base compatibly with the induced map of entrance path
posets. -/
def etrsPullIsoGenAux : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    (T : MeshTower n σ) → (hΦ : T.HasEntrBundles) → {G : B' → B} → (hG : Continuous G) →
    {g : S' → S} → (hσ : ∀ b', σ (G b') = g (σ' b')) → (hΦ' : (T.pull hG hσ).HasEntrBundles) →
    {B₂ : PartOrd.{v}} → (γ : B₂ →o FPos σ) → (β : FPos σ' ≃o B₂) →
    (∀ x, γ (β x) = MeshFamily.fmap hG hσ x) →
    Tower.Iso (ETrsGen (T.pull hG hσ) hΦ') (Tower.pull γ (ETrsGen T hΦ)) β
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, _, hG, g, hσ, ⟨hF', hT'⟩, _, γ, β,
      hγ =>
    ⟨F.pullIsoOverGen hF hG hσ hF' γ β hγ,
      etrsPullIsoGenAux T hT (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
        (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ)) hT'
        (B₂ := PartOrd.of (Bundle.PullTotal (F.entrBundleGen hF) γ))
        ((F.entrBundleGen hF).pullSnd γ) (F.pullIsoOverGen hF hG hσ hF' γ β hγ).toOrderIso
        fun _ ↦ Subtype.ext rfl⟩

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]

/-- **`ETrs` preserves pullbacks of general mesh towers** (DD arXiv:2112.14700, Rmk 4.79): the
entrance path truss of the inductive pullback of a mesh tower with entrance path truss bundles is the
pullback of its entrance path truss along the induced map of entrance path posets. -/
def etrsPullIsoGen {n : ℕ} (T : MeshTower n σ) (hΦ : T.HasEntrBundles) {G : B' → B}
    (hG : Continuous G) {g : S' → S} (hσ : ∀ b', σ (G b') = g (σ' b'))
    (hΦ' : (T.pull hG hσ).HasEntrBundles) :
    Tower.Iso (ETrsGen (T.pull hG hσ) hΦ')
      (Tower.pull (B' := PartOrd.of (FPos σ')) (MeshFamily.fmap hG hσ) (ETrsGen T hΦ))
      (OrderIso.refl _) :=
  etrsPullIsoGenAux T hΦ hG hσ hΦ' (B₂ := PartOrd.of (FPos σ')) (MeshFamily.fmap hG hσ)
    (OrderIso.refl _) fun _ ↦ rfl

end MeshTower

/-! ### conservativity after refinement -/

/-- **Conservativity after refinement to a cellular base.** Let `c` refine the base
stratification `τ` (`τ = g ∘ c`) and have a cellular model. Mesh bundle towers over `τ` with
singular limits, with isomorphic entrance path trusses over the identity, the second with monotone
open ends below the top, have isomorphic pullbacks to `c`. -/
theorem etrsConservOver_refine {n : ℕ} {X : Type u} [TopologicalSpace X] {I J : Type}
    {τ : X → I} [Fact (IsEntrAntisymm τ)] {c : X → J} [Fact (IsEntrAntisymm c)] {g : J → I}
    (hcg : ∀ x, τ (id x) = g (c x)) {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (N : PCellModel c P (range (OrderHom.id : P →o P))) (T T' : MeshTower n τ)
    (hT : T.IsBundleTower) (hT' : T'.IsBundleTower) (hL : T.HasSingularLimits)
    (hL' : T'.HasSingularLimits) (hE' : T'.RegEndsMono)
    (Jt : Tower.Iso (ETrsGen T (MeshTower.hasEntrBundles_of_isBundleTower T hT hL))
      (ETrsGen T' (MeshTower.hasEntrBundles_of_isBundleTower T' hT' hL')) (OrderIso.refl _)) :
    (T.pull continuous_id hcg).Isomorphic (T'.pull continuous_id hcg) := by
  obtain ⟨hP, hLP⟩ := MeshTower.isBundleTower_pull T hT hL continuous_id hcg
  obtain ⟨hP', hLP'⟩ := MeshTower.isBundleTower_pull T' hT' hL' continuous_id hcg
  have hE := MeshTower.regEndsMono_pull T' hE' continuous_id hcg
  refine etrsConservOver_of_regEndsMono N _ _ hP hP' hLP hLP'
    (regEndsMono_ETrsGen _ hE _) ?_
  let φ := MeshFamily.fmap (σ' := c) continuous_id hcg
  have K := ((MeshTower.etrsPullIsoGen T _ continuous_id hcg
      (MeshTower.hasEntrBundles_of_isBundleTower _ hP hLP)).trans
    (Jt.pull (B₂ := PartOrd.of (FPos c)) (B₂' := PartOrd.of (FPos c)) φ φ (OrderIso.refl _)
      fun _ ↦ rfl)).trans
    (MeshTower.etrsPullIsoGen T' _ continuous_id hcg
      (MeshTower.hasEntrBundles_of_isBundleTower _ hP' hLP')).symm
  exact K.cast (DFunLike.ext _ _ fun _ ↦ rfl)

end FCT.Mesh
