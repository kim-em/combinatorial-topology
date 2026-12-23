module

public import FCT.Realization.EntranceTruss
public import FCT.Truss.LabelledBundleCoarsening

/-!
# The entrance path truss respects pullbacks

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Rmk 4.79 (the entrance path truss
functor preserves pullbacks), Constr 4.39 (pullbacks of 1-mesh bundles), Constr 4.65
(inductive pullbacks of `n`-meshes); `docs/ReferenceResults.md` row DD6.

Let `G : (B', σ') → (B, σ)` be a stratified map over a label map `g`, between posetal bases, and
`F` a closed 1-mesh bundle over `(B, σ)`.  Then `G` induces the monotone map
`MeshFamily.fmap : FPos σ' → FPos σ`, and:

* **`MeshFamily.pullIso`**: the total entrance path poset of the pulled-back bundle `G^* F` is
  isomorphic to the pullback, along `fmap`, of the entrance path 1-truss bundle of `F`.  The sheet
  `(s', k)` goes to `(s', (g s', k))`.  The isomorphism commutes with the projections
  (`pullIso_proj`), and on every fibre it is an isomorphism of 1-trusses (**`pullFibreIso'`**).
  So `ETrs (G^* F) ≅ (Entr G)^* ETrs F`.
* The order part is the content.  An entrance path of `G^* F` maps to one of `F` by
  `pullbackMap`.  Conversely both arrow fibres are bordisms between the same fibre 1-trusses, and
  the first is contained in the second, so they agree on singular rows and hence everywhere
  (`IsBordism.le_of_sing`, DD Lemma 2.51).
* **`MeshTower.pull`**: the inductive pullback of a tower (Constr 4.65): pull back the bottom
  family along `G`, then the rest of the tower along `pullbackMap`.  At every stage the
  isomorphism above applies to that stage.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Truss.IsBordism

universe u₁ u₂ u₃ u₄

variable {T : Type u₁} [PartialOrder T] {S : Type u₂} [PartialOrder S]
  {T' : Type u₃} [PartialOrder T'] {S' : Type u₄} [PartialOrder S']
  {X : OneTrussStr T} {Y : OneTrussStr S} {X' : OneTrussStr T'} {Y' : OneTrussStr S'}
  {R : T → S → Prop}

/-- Bordisms transport along isomorphisms of source and target 1-trusses. -/
theorem of_iso (h : IsBordism X Y R) (e : X'.Iso X) (f : Y'.Iso Y) :
    IsBordism X' Y' (fun a b ↦ R (e.toOrderIso a) (f.toOrderIso b)) where
  nonempty := by
    obtain ⟨a, b, hab⟩ := h.nonempty
    exact ⟨e.toOrderIso.symm a, f.toOrderIso.symm b, by simpa using hab⟩
  mono := fun _ _ _ _ ha hb hab ↦ h.mono (e.toOrderIso.monotone ha) (f.toOrderIso.monotone hb) hab
  sing_exists := fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := h.sing_exists _ (by rw [e.dim_eq]; exact ha)
    exact ⟨f.toOrderIso.symm b, by rw [← f.dim_eq]; simpa using hb, by simpa using hab⟩
  sing_unique := fun a b b' hb hb' h₁ h₂ ha ↦ f.toOrderIso.injective
    (h.sing_unique _ _ _ (by rw [f.dim_eq]; exact hb) (by rw [f.dim_eq]; exact hb') h₁ h₂
      (by rw [e.dim_eq]; exact ha))
  reg_exists := fun b hb ↦ by
    obtain ⟨a, ha, hab⟩ := h.reg_exists _ (by rw [f.dim_eq]; exact hb)
    exact ⟨e.toOrderIso.symm a, by rw [← e.dim_eq]; simpa using ha, by simpa using hab⟩
  reg_unique := fun a a' b ha ha' h₁ h₂ hb ↦ e.toOrderIso.injective
    (h.reg_unique _ _ _ (by rw [e.dim_eq]; exact ha) (by rw [e.dim_eq]; exact ha') h₁ h₂
      (by rw [f.dim_eq]; exact hb))
  bimono := fun _ _ _ _ haa hbb h₁ h₂ ↦
    h.bimono (e.frameIso.lt_iff_lt.2 haa) (f.frameIso.lt_iff_lt.2 hbb) h₁ h₂

end FCT.Truss.IsBordism

namespace FCT.Mesh

universe u u' v

namespace MeshFamily

/-! ### Fibres with the same heights -/

section FibIso

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {B₂ : Type u'} [TopologicalSpace B₂] {S₂ : Type v} {σ₂ : B₂ → S₂} [Fact (IsEntrAntisymm σ₂)]
  {F : MeshFamily σ} {F₂ : MeshFamily σ₂}

/-- Fibres with the same range of heights are isomorphic 1-trusses, by heights. -/
def fibIso {x : FPos σ} {x₂ : FPos σ₂} (hmin : F.minH x.1 = F₂.minH x₂.1)
    (hmax : F.maxH x.1 = F₂.maxH x₂.1) : (F.fibStr x).Iso (F₂.fibStr x₂) where
  toOrderIso :=
    { toFun a := Fib.mk x₂ (k := ht a) (hmin ▸ (ht_mem a).1) (hmax ▸ (ht_mem a).2)
      invFun b := Fib.mk x (k := ht b) (hmin ▸ (ht_mem b).1) (hmax ▸ (ht_mem b).2)
      left_inv a := ht_injective (by simp)
      right_inv b := ht_injective (by simp)
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_fn_mk, Fib.le_iff, ht_mk] }
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

@[simp] lemma ht_fibIso {x : FPos σ} {x₂ : FPos σ₂} (hmin : F.minH x.1 = F₂.minH x₂.1)
    (hmax : F.maxH x.1 = F₂.maxH x₂.1) (a : F.Fib x) :
    ht ((fibIso hmin hmax).toOrderIso a) = ht a := rfl

end FibIso

/-! ### The base map -/

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {B' : Type u'} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]
  {G : B' → B} {g : S' → S}

/-- The map of entrance path posets induced by a stratified map. -/
def fmap (hG : Continuous G) (hσ : ∀ b', σ (G b') = g (σ' b')) : FPos σ' →o FPos σ where
  toFun x := ⟨g x.1, by
    obtain ⟨b, hb⟩ := x.2
    have hb : σ' b = x.1 := hb
    exact ⟨G b, by simp [hσ, hb]⟩⟩
  monotone' _ _ h := Entr.map (ψ := g) hG (fun b' ↦ hσ b') h

@[simp] lemma fmap_val (hG : Continuous G) (hσ : ∀ b', σ (G b') = g (σ' b')) (x : FPos σ') :
    (fmap hG hσ x).1 = g x.1 := rfl

/-! ### The isomorphism -/

variable (F : MeshFamily σ) (hF : F.IsClosedBundle) (hG : Continuous G)
  (hσ : ∀ b', σ (G b') = g (σ' b'))

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
include hF in
/-- The pulled-back bundle over `(B', σ')` is closed. -/
lemma isClosedBundle_pullback : (F.pullback hG hσ).IsClosedBundle :=
  IsClosedBundle.pullback F hG hσ hF

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
/-- Sheets of the pullback and of `F`. -/
lemma pullback_sheet_nonempty {s' : S'} {k : ℕ} (hs' : (σ' ⁻¹' {s'}).Nonempty) :
    ((F.pullback hG hσ).tot ⁻¹' {(s', k)}).Nonempty ↔ (F.tot ⁻¹' {(g s', k)}).Nonempty := by
  rw [tot_nonempty_iff, tot_nonempty_iff]
  have : (σ ⁻¹' {g s'}).Nonempty := by
    obtain ⟨b, hb⟩ := hs'
    have hb : σ' b = s' := hb
    exact ⟨G b, by simp [hσ, hb]⟩
  simp only [hs', this, true_and]
  rfl

variable {F hF hG hσ}

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
lemma minH_pullback (s' : S') : (F.pullback hG hσ).minH s' = F.minH (g s') := rfl

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
lemma maxH_pullback (s' : S') : (F.pullback hG hσ).maxH s' = F.maxH (g s') := rfl

variable (F hF hG hσ)

/-- The fibre of the pullback over `x'` is the fibre of `F` over the image of `x'`. -/
def pullFib {x' : FPos σ'} : ((F.pullback hG hσ).fibStr x').Iso (F.fibStr (fmap hG hσ x')) :=
  fibIso (minH_pullback x'.1) (maxH_pullback x'.1)

include hF in
/-- Entrance paths of `F` between the images of two sheets of the pullback come from entrance
paths of the pullback: both arrow fibres are bordisms, one inside the other. -/
theorem le_of_entr_pullback {x' y' : FPos σ'} (hxy : x' ≤ y') (a : (F.pullback hG hσ).Fib x')
    (b : (F.pullback hG hσ).Fib y') (h : Entr F.tot (g x'.1, ht a) (g y'.1, ht b)) :
    a.1 ≤ b.1 := by
  have hF' := F.isClosedBundle_pullback hF hG hσ
  have hc : ∀ q, F.tot (pullbackMap q) =
      (fun t : S' × ℕ ↦ (g t.1, t.2)) ((F.pullback hG hσ).tot q) := tot_pullbackMap
  have hfwd : ∀ {t u : S' × ℕ}, Entr (F.pullback hG hσ).tot t u →
      Entr F.tot (g t.1, t.2) (g u.1, u.2) :=
    fun h ↦ Entr.map (ψ := fun t : S' × ℕ ↦ (g t.1, t.2)) continuous_pullbackMap hc h
  have hR₁ := ((F.pullback hG hσ).entrBundle hF').arrow hxy
  have hR₂ := ((F.entrBundle hF).arrow ((fmap hG hσ).monotone hxy)).of_iso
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

include hF in
/-- **Arrow fibres of the pullback agree with those of `F`.** -/
theorem entr_pullback_iff {t u : FPos (F.pullback hG hσ).tot} :
    Entr (F.pullback hG hσ).tot t.1 u.1 ↔
      Entr σ' t.1.1 u.1.1 ∧ Entr F.tot (g t.1.1, t.1.2) (g u.1.1, u.1.2) := by
  refine ⟨fun h ↦ ⟨entr_fst h, Entr.map (ψ := fun t : S' × ℕ ↦ (g t.1, t.2))
    continuous_pullbackMap tot_pullbackMap h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact F.le_of_entr_pullback hF hG hσ (x' := (F.pullback hG hσ).fproj t)
    (y' := (F.pullback hG hσ).fproj u) h₁ ⟨t, rfl⟩ ⟨u, rfl⟩ h₂

/-- **`ETrs` respects pullbacks**: the total entrance path poset of the pullback is the pullback
of the entrance path 1-truss bundle of `F`. -/
def pullIso :
    FPos (F.pullback hG hσ).tot ≃o Bundle.PullTotal (F.entrBundle hF) (fmap hG hσ) where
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
    exact (F.entr_pullback_iff hF hG hσ).symm

@[simp] lemma pullIso_apply_fst (t : FPos (F.pullback hG hσ).tot) :
    (F.pullIso hF hG hσ t).1.1 = (F.pullback hG hσ).fproj t := rfl

@[simp] lemma pullIso_apply_snd (t : FPos (F.pullback hG hσ).tot) :
    (F.pullIso hF hG hσ t).1.2.1 = (g t.1.1, t.1.2) := rfl

/-- The isomorphism lies over the base. -/
lemma pullIso_proj (t : FPos (F.pullback hG hσ).tot) :
    ((F.entrBundle hF).pullback (fmap hG hσ)).proj (F.pullIso hF hG hσ t) =
      ((F.pullback hG hσ).entrBundle (F.isClosedBundle_pullback hF hG hσ)).proj t := rfl

/-- **On every fibre the isomorphism is an isomorphism of 1-trusses**: it preserves dimensions
and frame orders. -/
def pullFibreIso' (x' : FPos σ') :
    (((F.pullback hG hσ).entrBundle (F.isClosedBundle_pullback hF hG hσ)).fibre x').Iso
      (((F.entrBundle hF).pullback (fmap hG hσ)).fibre x') where
  toOrderIso :=
    { toFun a := ⟨F.pullIso hF hG hσ a.1, a.2⟩
      invFun z := ⟨(F.pullIso hF hG hσ).symm z.1, by
        rw [← pullIso_proj]; simpa using z.2⟩
      left_inv a := Subtype.ext ((F.pullIso hF hG hσ).symm_apply_apply a.1)
      right_inv z := Subtype.ext ((F.pullIso hF hG hσ).apply_symm_apply z.1)
      map_rel_iff' := (F.pullIso hF hG hσ).le_iff_le }
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

end MeshFamily

/-! ### Inductive pullbacks of towers -/

namespace MeshTower

/-- **The inductive pullback of a tower** along a stratified map (DD Constr 4.65): the bottom
family is pulled back along `G`, and the rest of the tower along the induced map of total
spaces, over the label map `(s', k) ↦ (g s', k)`. -/
def pull : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u'} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → {G : B' → B} → Continuous G → {g : S' → S} →
    (∀ b', σ (G b') = g (σ' b')) → MeshTower n σ'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, _, hG, g, hσ =>
    ⟨F.pullback hG hσ, pull T (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
      (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))⟩

/-- Inductive pullbacks of closed towers are closed. -/
theorem isClosedTower_pull : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u'} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → T.IsClosedTower → {G : B' → B} → (hG : Continuous G) →
    {g : S' → S} → (hσ : ∀ b', σ (G b') = g (σ' b')) → (T.pull hG hσ).IsClosedTower
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, _, hG, g, hσ =>
    ⟨MeshFamily.IsClosedBundle.pullback F hG hσ hF,
      isClosedTower_pull T hT (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
        (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))⟩

end MeshTower

end FCT.Mesh
