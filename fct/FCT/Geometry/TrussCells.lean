module

public import FCT.Geometry.TrussCombFlat

/-!
# Closed truss cells are framed regular cells

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.3 and §3.2.  The proframed complex translation
functor (Constr 3.33) sends a closed truss over a point to a framed regular cell complex
(Def 1.251): its top poset with the gradient framing.  Besides PL cellularity
(`STower.isPLCellular`) this needs the restriction of the gradient framing to every closed cell
`Ici x` to be combinatorially flat.  The restriction is again the gradient framing of a tower of linear
steps, between the closed cells `Ici x` and `Ici (proj x)`.

* `OrdComplex.isFace_induce`, `Framing.lab_induce`: faces and labels of full subcomplexes.
* **`IsLinearStep.induce`**: a linear step restricts to a linear step between full subcomplexes,
  if sections over faces of the smaller base lift and extend inside the smaller total complex and
  the latter is convex in the fibres.
* **`STower.isLinearStep_Ici`**: the top projection of a closed truss restricts to a linear step
  `Ici x → Ici (proj x)`.
* **`STower.isCombFlat_induce_Ici`**: the gradient framing of a closed truss is combinatorially flat on
  every closed cell, and **`STower.toFrCellComplex`**: a fibrewise closed truss over a point is a
  framed regular cell complex, combinatorially flat (`STower.isCombFlat_toFrCellComplex`).
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

/-! ### Full subcomplexes -/

namespace OrdComplex

variable {V : Type u} {K : OrdComplex V} {S : Set V}

lemma comp_pair_val (a b : S) : Subtype.val ∘ ![a, b] = ![a.1, b.1] := by
  funext i; fin_cases i <;> rfl

lemma isSimplex_induce_pair {a b : S} : (K.induce S).IsSimplex ![a, b] ↔ K.IsSimplex ![a.1, b.1] := by
  show K.IsSimplex (Subtype.val ∘ ![a, b]) ↔ _
  rw [comp_pair_val]

lemma isFace_induce {σ : Set S} : (K.induce S).IsFace σ ↔ K.IsFace (Subtype.val '' σ) := by
  constructor
  · rintro ⟨m, x, hx, rfl⟩
    exact ⟨m, _, hx, range_comp _ _⟩
  · rintro ⟨m, y, hy, e⟩
    have hyS : ∀ i, y i ∈ S := fun i => by
      have : y i ∈ Subtype.val '' σ := by rw [← e]; exact mem_range_self i
      obtain ⟨z, -, hz⟩ := this
      exact hz ▸ z.2
    refine ⟨m, fun i => ⟨y i, hyS i⟩, hy, Subtype.val_injective.image_injective ?_⟩
    rw [← e, ← range_comp]
    rfl

end OrdComplex

lemma Framing.lab_induce {V : Type u} {K : OrdComplex V} {n : ℕ} (F : Framing K n) (S : Set V)
    {a b : S} (hab : (K.induce S).IsSimplex ![a, b]) (hab' : K.IsSimplex ![a.1, b.1]) :
    (F.induce S).lab hab = F.lab hab' := by
  show F.fr (Subtype.val ∘ ![a, b]) hab 0 = F.fr ![a.1, b.1] hab' 0
  rw [F.fr_congr hab (OrdComplex.comp_pair_val a b)]

/-! ### Restricting linear steps -/

namespace IsLinearStep

variable {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} {p : V → W} {h : V → ℕ}
  {S : Set V} {S' : Set W} (hS : MapsTo p S S')

include hS

lemma image_val_image (σ : Set S) :
    Subtype.val '' (hS.restrict p S S' '' σ) = p '' (Subtype.val '' σ) := by
  rw [image_image, image_image]
  rfl

lemma injOn_restrict_iff {σ : Set S} : InjOn (hS.restrict p S S') σ ↔ InjOn p (Subtype.val '' σ) := by
  constructor
  · rintro hi _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact congrArg Subtype.val (hi ha hb (Subtype.ext e))
  · intro hi a ha b hb e
    exact Subtype.ext (hi ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (congrArg Subtype.val e))

lemma isSec_restrict_iff {σ : Set S} :
    IsSec (K.induce S) (hS.restrict p S S') σ ↔ IsSec K p (Subtype.val '' σ) :=
  and_congr OrdComplex.isFace_induce (injOn_restrict_iff hS)

lemma secLE_restrict_iff {σ σ' : Set S} :
    SecLE (hS.restrict p S S') (h ∘ Subtype.val) σ σ' ↔
      SecLE p h (Subtype.val '' σ) (Subtype.val '' σ') := by
  constructor
  · rintro H _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact H a ha b hb (Subtype.ext e)
  · intro H a ha b hb e
    exact H _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ (congrArg Subtype.val e)

omit hS in
/-- **Restriction of a linear step to full subcomplexes** `S → S'`: sections over faces of `L`
in `S'` lift into `S` and extend inside `S`, and `S` is convex in the fibres. -/
theorem induce (hL : IsLinearStep K L p h) (hS : MapsTo p S S')
    (hlift : ∀ τ, L.IsFace τ → τ ⊆ S' → ∃ σ ⊆ S, IsSec K p σ ∧ p '' σ = τ)
    (hext : ∀ σ, σ ⊆ S → ∀ τ, IsSec K p σ → L.IsFace τ → τ ⊆ S' → p '' σ ⊆ τ →
      ∃ σ', σ ⊆ σ' ∧ σ' ⊆ S ∧ IsSec K p σ' ∧ p '' σ' = τ)
    (hconv : ∀ a ∈ S, ∀ a' ∈ S, ∀ b, p b = p a → p a' = p a → h a ≤ h b → h b ≤ h a' → b ∈ S) :
    IsLinearStep (K.induce S) (L.induce S') (hS.restrict p S S') (h ∘ Subtype.val) where
  isMap := by
    intro m x hx
    obtain ⟨l, y, s, hy, hs, e⟩ := hL.isMap hx
    have hyS : ∀ j, y j ∈ S' := fun j => by
      obtain ⟨i, rfl⟩ := hs j
      have := congrFun e i
      simp only [Function.comp_apply] at this
      rw [← this]
      exact hS (x i).2
    exact ⟨l, fun j => ⟨y j, hyS j⟩, s, hy, hs, funext fun i => Subtype.ext (congrFun e i)⟩
  lift := by
    intro m y hy
    obtain ⟨σ, hσS, hσ, hστ⟩ := hlift _ (L.isFace_range hy) (by rintro _ ⟨i, rfl⟩; exact (y i).2)
    obtain ⟨l, x, hx, rfl⟩ := hσ.1
    have hinj : Function.Injective (p ∘ x) := fun i j e =>
      K.injective hx (hσ.2 (mem_range_self i) (mem_range_self j) e)
    have hpx := hL.isMap.isSimplex_comp hx hinj
    have hr : range (p ∘ x) = range (Subtype.val ∘ y) := by rw [range_comp, hστ]
    obtain rfl := L.dim_eq hpx hy hr
    have := L.ordered hpx hy hr
    exact ⟨fun i => ⟨x i, hσS (mem_range_self i)⟩, hx, funext fun i => Subtype.ext (congrFun this i)⟩
  inj _ _ e e' := Subtype.ext (hL.inj (congrArg Subtype.val e) e')
  edge a b e := by
    rw [OrdComplex.isSimplex_induce_pair]
    exact hL.edge (congrArg Subtype.val e)
  two σ hσ a b c d ha hb hc hd hab hcd e₁ e₂ :=
    Subtype.ext (hL.two (OrdComplex.isFace_induce.1 hσ) (mem_image_of_mem _ ha)
      (mem_image_of_mem _ hb) (mem_image_of_mem _ hc) (mem_image_of_mem _ hd)
      (fun h => hab (Subtype.ext h)) (fun h => hcd (Subtype.ext h)) (congrArg Subtype.val e₁)
      (congrArg Subtype.val e₂))
  total σ σ' hσ hσ' he := by
    rw [secLE_restrict_iff, secLE_restrict_iff]
    exact hL.total ((isSec_restrict_iff hS).1 hσ) ((isSec_restrict_iff hS).1 hσ')
      (by rw [← image_val_image hS, ← image_val_image hS, he])
  step σ σ' hσ hσ' he hle hne := by
    have he₁ : p '' (Subtype.val '' σ) = p '' (Subtype.val '' σ') := by
      rw [← image_val_image hS, ← image_val_image hS, he]
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hba, hb, hface, hle'⟩ := hL.step ((isSec_restrict_iff hS).1 hσ)
      ((isSec_restrict_iff hS).1 hσ') he₁ ((secLE_restrict_iff hS).1 hle)
      (fun h => hne (Subtype.val_injective.image_injective h))
    obtain ⟨_, ⟨a', ha', rfl⟩, hpa'⟩ : p a.1 ∈ p '' (Subtype.val '' σ') := by
      rw [← he₁]; exact mem_image_of_mem _ (mem_image_of_mem _ ha)
    have hbS : b ∈ S := hconv a a.2 a' a'.2 b hba hpa' (by omega)
      (hle' b (mem_insert _ _) a' ⟨a', ha', rfl⟩ (hba.trans hpa'.symm))
    refine ⟨a, ha, ⟨b, hbS⟩, Subtype.ext hba, hb, ?_, ?_⟩
    · rw [OrdComplex.isFace_induce, image_insert_eq]
      exact hface
    · rw [secLE_restrict_iff, image_insert_eq, image_sdiff Subtype.val_injective, image_singleton]
      exact hle'
  ext σ τ hσ hτ hsub := by
    obtain ⟨σ', h₁, h₂, h₃, h₄⟩ := hext _ (by rintro _ ⟨a, -, rfl⟩; exact a.2) _
      ((isSec_restrict_iff hS).1 hσ) (OrdComplex.isFace_induce.1 hτ)
      (by rintro _ ⟨a, -, rfl⟩; exact a.2) (by rw [← image_val_image hS]; exact image_mono hsub)
    have hval : Subtype.val '' (Subtype.val ⁻¹' σ' : Set S) = σ' := by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 h₂]
    refine ⟨Subtype.val ⁻¹' σ', fun a ha => h₁ ⟨a, ha, rfl⟩,
      (isSec_restrict_iff hS).2 (by rw [hval]; exact h₃), Subtype.val_injective.image_injective ?_⟩
    rw [image_val_image hS, hval, h₄]

end IsLinearStep

end FCT.Geometry

namespace FCT.Truss.STower

open FCT.Geometry Set

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B]

omit [Finite B] [Subsingleton B] in
lemma mapsTo_Ici {E F : PartOrd.{u}} (p : Bundle E F) (x : F) :
    MapsTo p.proj (Ici x) (Ici (p.proj x)) := fun _ h => p.proj.monotone h

/-- **Sections through a closed cell.**  A section through an element over `proj x` of the closed
cell `Ici x` extends, inside `Ici x`, over every face of `Ici (proj x)`. -/
lemma exists_isSec_Ici {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F)
    (hcl : ∀ x, (p.fibre x).IsClosed) (x : F) {σ₀ : Set F} (hσ₀ : σ₀ ⊆ Ici x)
    (hsec : IsSec (snoc T p).cplx p.proj σ₀) {s : F} (hs : s ∈ σ₀) (hsx : p.proj s = p.proj x)
    {τ : Set E} (hτ : T.cplx.IsFace τ) (hτx : τ ⊆ Ici (p.proj x))
    (hsub : p.proj '' σ₀ ⊆ insert (p.proj x) τ) :
    ∃ σ, σ₀ ∩ p.proj ⁻¹' τ ⊆ σ ∧ σ ⊆ Ici x ∧ IsSec (snoc T p).cplx p.proj σ ∧
      p.proj '' σ = τ := by
  have hL := isLinearStep_snoc T p hcl
  have hτc := (isFace_cplx_iff T τ).1 hτ
  have hτ₀ : T.cplx.IsFace (insert (p.proj x) τ) :=
    (isFace_cplx_iff T _).2 ⟨insert_nonempty _ _, hτc.2.insert fun b hb _ => Or.inl (hτx hb)⟩
  obtain ⟨σ', h₁, h₂, h₃⟩ := hL.ext hsec hτ₀ hsub
  have hσ'c := ((isFace_cplx_iff _ σ').1 h₂.1).2
  have hσ'x : σ' ⊆ Ici x := by
    intro z hz
    have hpz : p.proj z ∈ insert (p.proj x) τ := by rw [← h₃]; exact mem_image_of_mem _ hz
    have hpz' : p.proj x ≤ p.proj z := by
      rcases hpz with h | h
      · exact h.ge
      · exact hτx h
    by_cases e : p.proj z = p.proj x
    · obtain rfl := h₂.2 hz (h₁ hs) (e.trans hsx.symm)
      exact hσ₀ hs
    · have hzs : z ≠ s := fun h => e (by rw [h]; exact hsx)
      rcases hσ'c hz (h₁ hs) hzs with h | h
      · exact absurd (le_antisymm ((p.proj.monotone h).trans hsx.le) hpz') e
      · exact (hσ₀ hs).trans h
  refine ⟨σ' ∩ p.proj ⁻¹' τ, inter_subset_inter_left _ h₁, inter_subset_left.trans hσ'x,
    ⟨?_, h₂.2.mono inter_subset_left⟩, ?_⟩
  · obtain ⟨t, ht⟩ := hτc.1
    obtain ⟨z, hz, rfl⟩ : t ∈ p.proj '' σ' := by rw [h₃]; exact mem_insert_of_mem _ ht
    exact (isFace_cplx_iff _ _).2 ⟨⟨z, hz, ht⟩, hσ'c.mono inter_subset_left⟩
  · apply subset_antisymm
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact hz
    · intro t ht
      obtain ⟨z, hz, rfl⟩ : t ∈ p.proj '' σ' := by rw [h₃]; exact mem_insert_of_mem _ ht
      exact ⟨z, ⟨hz, ht⟩, rfl⟩

/-- **The top projection of a closed truss restricts to a linear step between closed cells**
`Ici x → Ici (proj x)`. -/
theorem isLinearStep_Ici {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F)
    (hcl : ∀ x, (p.fibre x).IsClosed) (x : F) :
    IsLinearStep ((snoc T p).cplx.induce (Ici x)) (T.cplx.induce (Ici (p.proj x)))
      ((mapsTo_Ici p x).restrict p.proj _ _) (p.ht ∘ Subtype.val) := by
  classical
  refine (isLinearStep_snoc T p hcl).induce (mapsTo_Ici p x) (fun τ hτ hτx => ?_)
    (fun σ hσS τ hσ hτ hτx hsub => ?_) (fun a ha a' ha' b hba hpa' h₁ h₂ => ?_)
  · obtain ⟨σ, -, h₁, h₂, h₃⟩ := exists_isSec_Ici T p hcl x (σ₀ := {x}) (by simp)
      ⟨(snoc T p).cplx.isFace_singleton x, injOn_singleton _ _⟩ (mem_singleton x) rfl hτ hτx
      (by simp)
    exact ⟨σ, h₁, h₂, h₃⟩
  · by_cases hx : p.proj x ∈ p.proj '' σ
    · obtain ⟨s, hs, hsx⟩ := hx
      obtain ⟨σ', h₁, h₂, h₃, h₄⟩ := exists_isSec_Ici T p hcl x hσS hσ hs hsx hτ hτx
        (hsub.trans (subset_insert _ _))
      exact ⟨σ', fun a ha => h₁ ⟨ha, hsub ⟨a, ha, rfl⟩⟩, h₂, h₃, h₄⟩
    · have hσ₀ : IsSec (snoc T p).cplx p.proj (insert x σ) :=
        ⟨(isFace_cplx_iff _ _).2 ⟨insert_nonempty _ _,
          ((isFace_cplx_iff _ σ).1 hσ.1).2.insert fun b hb _ => Or.inl (hσS hb)⟩,
          (injOn_insert (fun h => hx ⟨x, h, rfl⟩)).2 ⟨hσ.2, hx⟩⟩
      obtain ⟨σ', h₁, h₂, h₃, h₄⟩ := exists_isSec_Ici T p hcl x
        (insert_subset (show x ∈ Ici x from le_rfl) hσS) hσ₀ (mem_insert x σ) rfl hτ hτx
        (by rw [image_insert_eq]; exact insert_subset_insert hsub)
      exact ⟨σ', fun a ha => h₁ ⟨mem_insert_of_mem _ ha, hsub ⟨a, ha, rfl⟩⟩, h₂, h₃, h₄⟩
  · have hxb : p.proj x ≤ p.proj b := hba ▸ p.proj.monotone ha
    exact (p.arrow hxb).rel_of_fLE_of_fLE (a := ⟨x, rfl⟩) (b₁ := ⟨a, hba.symm⟩) (b := ⟨b, rfl⟩)
      (b₂ := ⟨a', hpa'.trans hba.symm⟩) ha ha' ((Bundle.ht_le_iff _ _).1 h₁)
      ((Bundle.ht_le_iff _ _).1 h₂)

/-- **The gradient framing of a closed truss is combinatorially flat on every closed cell**: a framing of
the full subcomplex on `Ici x` labelling every vector by its gradient label, relabelled along an
order embedding, is combinatorially flat. -/
theorem isCombFlat_induce_Ici : {n : ℕ} → {F : PartOrd.{u}} → (T : STower B n F) →
    T.IsFibClosed → (x : F) → ∀ {N : ℕ} (e : Fin n ↪o Fin N)
    (Fr : Framing (T.cplx.induce (Ici x)) N),
    (∀ ⦃a b : Ici x⦄ (hab : (T.cplx.induce (Ici x)).IsSimplex ![a, b]) (hne : a.1 ≠ b.1),
      Fr.lab hab = e ((toCTower T).glab hne)) → FCT.Geometry.IsCombFlat Fr
  | _, _, .base, _, x, _, _, Fr, _ => .point Fr inferInstance ⟨⟨x, le_rfl⟩⟩
  | n + 1, _, .snoc T p, hT, x, N, e, Fr, hFr => by
    have := (snoc T p).finite_top
    have hGc := isCombFlat_induce_Ici T hT.1 (p.proj x) (Fin.castSuccOrderEmb.trans e)
      (((gradFraming T hT.1).induce (Ici (p.proj x))).map (Fin.castSuccOrderEmb.trans e))
      (fun a b hab hne => by
        rw [Framing.lab_map, Framing.lab_induce _ _ hab (OrdComplex.isSimplex_induce_pair.1 hab),
          gradFraming, CTower.lab_gradFraming])
    refine (isLinearStep_Ici T p hT.2 x).isCombFlat (k := e (Fin.last n))
      (fun a b hab => ⟨fun hpe => ?_, fun hab' => ?_⟩) (fun a b hab => ?_) hGc
    · have hne : a.1 ≠ b.1 := fun h =>
        ((snoc T p).cplx.induce (Ici x)).ne_of_isSimplex_pair hab (Subtype.ext h)
      rw [hFr hab hne]
      exact congrArg e (CTower.glab_cons_eq _ _ _ _ _ (congrArg Subtype.val hpe))
    · have hne : a.1 ≠ b.1 := fun h =>
        ((snoc T p).cplx.induce (Ici x)).ne_of_isSimplex_pair hab (Subtype.ext h)
      have hpne : p.proj a.1 ≠ p.proj b.1 := fun h =>
        (T.cplx.induce _).ne_of_isSimplex_pair hab' (Subtype.ext h)
      refine (hFr hab hne).trans ((congrArg e (CTower.glab_cons_ne _ _ _ _ _ hpne)).trans ?_)
      rw [Framing.lab_map, Framing.lab_induce _ _ hab' (OrdComplex.isSimplex_induce_pair.1 hab'),
        gradFraming, CTower.lab_gradFraming]
      rfl
    · rw [Framing.lab_map]
      exact e.strictMono (Fin.castSucc_lt_last _)

/-- **A fibrewise closed truss over a point is a framed regular cell complex** (DD Def 1.251,
Constr 3.33 on objects): its top poset, PL cellular by DD Lemma 3.27, with the gradient
framing of its ordered nerve, combinatorially flat on every closed cell. -/
def toFrCellComplex {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibClosed) :
    FrCellComplex.{u} n where
  X := F
  finite := T.finite_top
  plCellular := isPLCellular T hT
  K := T.cplx
  isFace_iff := isFace_cplx_iff T
  F := gradFraming T hT
  cell x := isCombFlat_induce_Ici T hT x (RelEmbedding.refl _) _ fun a b hab hne => by
    rw [Framing.lab_induce _ _ hab (OrdComplex.isSimplex_induce_pair.1 hab), gradFraming,
      CTower.lab_gradFraming]
    rfl

/-- **The framed regular cell complex of a fibrewise closed truss over a point is combinatorially flat.** -/
theorem isCombFlat_toFrCellComplex {n : ℕ} {F : PartOrd.{u}} (T : STower B n F)
    (hT : T.IsFibClosed) [Nonempty F] : (toFrCellComplex T hT).IsCombFlat :=
  isCombFlat_gradFraming T hT

end FCT.Truss.STower
