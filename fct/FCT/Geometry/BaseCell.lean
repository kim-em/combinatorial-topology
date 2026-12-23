module

public import FCT.Geometry.ProjectedCells

/-!
# The base of a framed regular cell is a framed regular cell

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Obs 3.20, one step.  Let `C`
be a nonempty combinatorially flat `(n + 1)`-framed regular cell complex, and `p : C.X → W` the top step of
an integral proframing `cons p T'`.  The base `W`, with the partial order of DD Lemma 3.18
(`IsLinearStep.exists_cellular_order`) and the gradient framing of `T'`, is a combinatorially flat
`n`-framed regular cell complex (**`FrCellComplex.exists_base`**); no bottom element is needed.  The projection `p`
is cellular, collapses exactly the vectors of top label, and keeps the labels of the other
vectors (shifted by `Fin.castSucc`).  It restricts to a linear step `Ici c → Ici (p c)` on every
closed cell (**`IsLinearStep.isLinearStep_Ici`**, the hypotheses of `IsLinearStep.induce`): DD
Lemma 3.17 for the first projection, in the form of a restriction of linear steps.

The lowest element `γ w` over `w` is a section cell (DD Prop 3.12 for the restricted step), so
`γ` is an order isomorphism from `Ici w` onto the closed cell `Ici (γ w)` of `C`.  This gives PL
cellularity of the base (`IsPLCellular.of_Ici`).  The framing of the base is combinatorially flat on every
closed cell `Ici w`: `γ` is an isomorphism of ordered complexes from `Ici w` onto `Ici (γ w)`
(`IsLinearStep.isSimplex_iff_minSec`), carrying the labels of the base, shifted by
`Fin.castSucc`, to those of `C`; and combinatorial flatness survives isomorphisms
(`IsCombFlat.of_equiv`) and the removal of an unused top label
(`IsCombFlat.of_map_castSucc`).
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

/-- **An unused top label can be removed**: a framing is combinatorially flat if its relabelling along
`Fin.castSucc` is. -/
theorem IsCombFlat.of_map_castSucc {V : Type u} {K : OrdComplex V} {n : ℕ} {H : Framing K n}
    [Finite V] [Nonempty V] (h : IsCombFlat (H.map Fin.castSuccOrderEmb)) : IsCombFlat H := by
  obtain ⟨T, hT, hTl⟩ := IsCombFlat.exists_tower n _ h fun a b hab => by
    rw [Framing.lab_map]; exact (H.lab hab).isLt
  refine CTower.isCombFlat_of_lab T hT ‹_› ‹_› (RelEmbedding.refl _) H fun a b hab => ?_
  apply Fin.ext
  rw [RelEmbedding.refl_apply, hTl hab, Framing.lab_map]
  rfl

namespace IsLinearStep

variable {X W : Type u} [PartialOrder X] [Finite X] {K : OrdComplex X} {L : OrdComplex W}
  {p : X → W} {h : X → ℕ} (hL : IsLinearStep K L p h)

/-- **The lower section is an isomorphism of ordered complexes onto its image**: if the faces of
`K` are the nonempty chains of `X` and those of `L` the nonempty chains of an order on `W` pulled
back along `minSec`, then a tuple of `W` is a simplex of `L` exactly when its lower section is a
simplex of `K`. -/
theorem isSimplex_iff_minSec (hK : ∀ σ, K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ)
    (o : PartialOrder W) (hle : ∀ w w', o.le w w' ↔ hL.minSec w ≤ hL.minSec w')
    (hface : ∀ τ, L.IsFace τ ↔ τ.Nonempty ∧ IsChain o.le τ) {m : ℕ} (y : Fin (m + 1) → W) :
    L.IsSimplex y ↔ K.IsSimplex (hL.minSec ∘ y) := by
  constructor
  · intro hy
    obtain ⟨hne, hch⟩ := (hface _).1 (L.isFace_range hy)
    have hc : IsChain (· ≤ ·) (hL.minSec '' range y) := by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hww
      rcases hch hw hw' fun e => hww (by rw [e]) with h' | h'
      · exact Or.inl ((hle _ _).1 h')
      · exact Or.inr ((hle _ _).1 h')
    obtain ⟨k, z, hz, hr⟩ := (hK _).2 ⟨hne.image _, hc⟩
    have hzm : ∀ i, hL.minSec (p (z i)) = z i := fun i => by
      obtain ⟨w, -, hw⟩ : z i ∈ hL.minSec '' range y := hr ▸ mem_range_self i
      rw [← hw, hL.p_minSec]
    have hinj : Function.Injective (p ∘ z) := fun i j e =>
      K.injective hz (by rw [← hzm i, ← hzm j]; exact congrArg hL.minSec e)
    have hpz := hL.isMap.isSimplex_comp hz hinj
    have hr' : range (p ∘ z) = range y := by
      rw [range_comp, hr, image_image]
      simp only [hL.p_minSec, image_id']
    obtain rfl := L.dim_eq hpz hy hr'
    have e := L.ordered hpz hy hr'
    have : hL.minSec ∘ y = z := funext fun i => by
      rw [Function.comp_apply, ← e, Function.comp_apply, hzm]
    rw [this]; exact hz
  · intro hz
    have hpy : p ∘ (hL.minSec ∘ y) = y := funext fun i => hL.p_minSec (y i)
    have hinj : Function.Injective (p ∘ (hL.minSec ∘ y)) := by
      rw [hpy]
      exact fun i j e => K.injective hz (by simp only [Function.comp_apply, e])
    have := hL.isMap.isSimplex_comp hz hinj
    rwa [hpy] at this

section Ici

variable [PartialOrder W] (hK : ∀ σ, K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ)
  (hmono : Monotone p) (hface : ∀ τ, L.IsFace τ ↔ τ.Nonempty ∧ IsChain (· ≤ ·) τ)

include hL hK hmono hface

omit [Finite X] in
/-- **Sections through a closed cell extend inside it**: a section through an element over
`p c` of the closed cell `Ici c` extends, inside `Ici c`, over every face of `Ici (p c)`. -/
lemma exists_isSec_Ici (c : X) {σ₀ : Set X} (hσ₀ : σ₀ ⊆ Ici c) (hsec : IsSec K p σ₀) {s : X}
    (hs : s ∈ σ₀) (hsx : p s = p c) {τ : Set W} (hτ : L.IsFace τ) (hτx : τ ⊆ Ici (p c))
    (hsub : p '' σ₀ ⊆ insert (p c) τ) :
    ∃ σ, σ₀ ∩ p ⁻¹' τ ⊆ σ ∧ σ ⊆ Ici c ∧ IsSec K p σ ∧ p '' σ = τ := by
  have hτc := (hface τ).1 hτ
  have hτ₀ : L.IsFace (insert (p c) τ) :=
    (hface _).2 ⟨insert_nonempty _ _, hτc.2.insert fun b hb _ => Or.inl (hτx hb)⟩
  obtain ⟨σ', h₁, h₂, h₃⟩ := hL.ext hsec hτ₀ hsub
  have hσ'c := ((hK σ').1 h₂.1).2
  have hσ'x : σ' ⊆ Ici c := by
    intro z hz
    have hpz : p z ∈ insert (p c) τ := by rw [← h₃]; exact mem_image_of_mem _ hz
    have hpz' : p c ≤ p z := by
      rcases hpz with h | h
      · exact h.ge
      · exact hτx h
    by_cases e : p z = p c
    · obtain rfl := h₂.2 hz (h₁ hs) (e.trans hsx.symm)
      exact hσ₀ hs
    · have hzs : z ≠ s := fun h => e (by rw [h]; exact hsx)
      rcases hσ'c hz (h₁ hs) hzs with h | h
      · exact absurd (le_antisymm ((hmono h).trans hsx.le) hpz') e
      · exact (hσ₀ hs).trans h
  refine ⟨σ' ∩ p ⁻¹' τ, inter_subset_inter_left _ h₁, inter_subset_left.trans hσ'x,
    ⟨?_, h₂.2.mono inter_subset_left⟩, ?_⟩
  · obtain ⟨t, ht⟩ := hτc.1
    obtain ⟨z, hz, rfl⟩ : t ∈ p '' σ' := by rw [h₃]; exact mem_insert_of_mem _ ht
    exact K.isFace_of_subset h₂.1 inter_subset_left ⟨z, hz, ht⟩
  · apply subset_antisymm
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact hz
    · intro t ht
      obtain ⟨z, hz, rfl⟩ : t ∈ p '' σ' := by rw [h₃]; exact mem_insert_of_mem _ ht
      exact ⟨z, ⟨hz, ht⟩, rfl⟩

omit [Finite X] in
/-- **The step restricts to closed cells** (DD Lemma 3.17, the restriction of the first
projection to a closed cell is a linear step): for a cellular linear step whose comparable pairs
in a fibre are covering relations, `p` restricts to a linear step `Ici c → Ici (p c)`. -/
theorem isLinearStep_Ici (hcov : ∀ ⦃u v : X⦄, u < v → p u = p v → u ⋖ v) (c : X) :
    IsLinearStep (K.induce (Ici c)) (L.induce (Ici (p c)))
      ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hmono hx).restrict p _ _)
      (h ∘ Subtype.val) := by
  classical
  refine hL.induce _ (fun τ hτ hτx => ?_) (fun σ hσS τ hσ hτ hτx hsub => ?_)
    (fun a ha a' ha' b hba hpa' h₁ h₂ => ?_)
  · obtain ⟨σ, -, h₁, h₂, h₃⟩ := exists_isSec_Ici hL hK hmono hface c (σ₀ := {c})
      (singleton_subset_iff.2 le_rfl) ⟨K.isFace_singleton c, injOn_singleton _ _⟩
      (mem_singleton c) rfl hτ hτx
      (by rw [image_singleton, singleton_subset_iff]; exact mem_insert _ _)
    exact ⟨σ, h₁, h₂, h₃⟩
  · by_cases hx : p c ∈ p '' σ
    · obtain ⟨s, hs, hsx⟩ := hx
      obtain ⟨σ', h₁, h₂, h₃, h₄⟩ := exists_isSec_Ici hL hK hmono hface c hσS hσ hs hsx hτ hτx
        (hsub.trans (subset_insert _ _))
      exact ⟨σ', fun a ha => h₁ ⟨ha, hsub ⟨a, ha, rfl⟩⟩, h₂, h₃, h₄⟩
    · have hσ₀ : IsSec K p (insert c σ) :=
        ⟨(hK _).2 ⟨insert_nonempty _ _,
          ((hK σ).1 hσ.1).2.insert fun b hb _ => Or.inl (hσS hb)⟩,
          (injOn_insert (fun h => hx ⟨c, h, rfl⟩)).2 ⟨hσ.2, hx⟩⟩
      obtain ⟨σ', h₁, h₂, h₃, h₄⟩ := exists_isSec_Ici hL hK hmono hface c
        (insert_subset (show c ∈ Ici c from le_rfl) hσS) hσ₀ (mem_insert c σ) rfl hτ hτx
        (by rw [image_insert_eq]; exact insert_subset_insert hsub)
      exact ⟨σ', fun a ha => h₁ ⟨mem_insert_of_mem _ ha, hsub ⟨a, ha, rfl⟩⟩, h₂, h₃, h₄⟩
  · exact hL.mem_Ici_of_fibre hK hcov ha ha' hba hpa' h₁ h₂

end Ici

end IsLinearStep

namespace FrCellComplex

/-- **The base of a framed complex is a framed regular cell complex** (DD Obs 3.20, one
step, and Lemma 3.18).  For a nonempty combinatorially flat `(n + 1)`-framed regular cell complex `C`
there are a combinatorially flat `n`-framed regular cell complex `B` and a cellular linear step
`p : C.X → B.X` which collapses exactly the vectors of top label and keeps the labels of the
others, shifted by `Fin.castSucc`.  No bottom element is needed: every closed cell `Ici w` of the
base is isomorphic to the closed cell of `C` at the lowest element over `w`. -/
theorem exists_base {n : ℕ} (C : FrCellComplex.{u} (n + 1)) (hC : C.IsCombFlat)
    (hne : Nonempty C.X) :
    ∃ (B : FrCellComplex.{u} n) (p : C.X → B.X) (h : C.X → ℕ), IsLinearStep C.K B.K p h ∧
      (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b) ∧
      (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]) (hab' : B.K.IsSimplex ![p a, p b]),
        C.F.lab hab = (B.F.lab hab').castSucc) ∧
      IsCellularMap p ∧ B.IsCombFlat ∧
      ∃ hmono : Monotone p, ∀ c : C.X,
        IsLinearStep (C.K.induce (Ici c)) (B.K.induce (Ici (p c)))
          ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hmono hx).restrict p _ _)
          (h ∘ Subtype.val) := by
  obtain ⟨T, hT, hTF⟩ := IsCombFlat.exists_integral hC
  revert hT hTF
  cases T with
  | @cons _ _ W _ L p hp hs T' =>
  intro hT hTF
  obtain ⟨⟨h, hL⟩, hT'⟩ := hT
  let G := T'.gradFraming (CTower.isProframing_of_isCombFlat T' hT')
  have hlab : ∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]),
      C.F.lab hab = Fin.last n ↔ p a = p b := fun a b hab => by
    rw [← hTF, CTower.lab_gradFraming]
    by_cases e : p a = p b
    · simp only [CTower.glab_cons_eq _ _ _ _ _ e, e]
    · simp only [CTower.glab_cons_ne _ _ _ _ _ e, e, iff_false]
      exact Fin.castSucc_lt_last _ |>.ne
  have hlab' : ∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]) (hab' : L.IsSimplex ![p a, p b]),
      C.F.lab hab = (G.lab hab').castSucc := fun a b hab hab' => by
    rw [← hTF, CTower.lab_gradFraming,
      CTower.glab_cons_ne _ _ _ _ _ (L.ne_of_isSimplex_pair hab'), CTower.lab_gradFraming]
  have hK := fun σ => C.isFace_iff σ
  have hcov := C.covBy_of_fibre hlab
  obtain ⟨o, hle, -, hcell, hface, -⟩ := hL.exists_cellular_order hK hcov
  let _ := o
  have hfin : Finite W := Finite.of_surjective p fun w => ⟨_, hL.p_minSec w⟩
  have hres := hL.isLinearStep_Ici hK hcell.1 hface hcov
  /- The lowest element over `w` is a section cell, so the image of the lower section is an
  upper set. -/
  have hup : ∀ w u, hL.minSec w ≤ u → hL.minSec (p u) = u := by
    intro w u hu
    have hinj : InjOn p (Ici (hL.minSec w)) := by
      obtain ⟨r, hr⟩ := (C.plCellular.Ici (hL.minSec w)).chainPseudomanifold
        (⟨hL.minSec w, le_rfl⟩ : Ici (hL.minSec w))
      rcases (hres (hL.minSec w)).injective_or_spacer (isFace_induce_iff hK _)
        (fun y : Ici (hL.minSec w) => y.2) hr with hi | ⟨a, -, ha, -, hah, -⟩
      · intro x hx y hy e
        exact congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext e))
      · have hpa : p a.1 = w := (congrArg Subtype.val ha).trans (hL.p_minSec w)
        have h₁ := hL.minSec_le w hpa
        have h₂ : h (hL.minSec w) = h a.1 + 1 := hah
        omega
    have hmu : hL.minSec w ≤ hL.minSec (p u) := by
      have := hL.minSec_mono hK hcov hu
      rwa [hL.p_minSec] at this
    exact hinj hmu hu (hL.p_minSec (p u))
  /- The closed cells of the base are the closed cells of `C` at lowest elements. -/
  let eIci : ∀ w : W, Ici w ≃o Ici (hL.minSec w) := fun w =>
    { toFun := fun z => ⟨hL.minSec z, (hle w z).1 z.2⟩
      invFun := fun u => ⟨p u, by
        change o.le w (p u)
        rw [hle, hup w u u.2]; exact u.2⟩
      left_inv := fun z => Subtype.ext (hL.p_minSec z)
      right_inv := fun u => Subtype.ext (hup w u u.2)
      map_rel_iff' := fun {a b} => (hle a b).symm }
  have hpl : IsPLCellular W :=
    IsPLCellular.of_Ici fun w => (C.plCellular.Ici (hL.minSec w)).of_orderIso (eIci w).symm
  have hglab : ∀ {a b a' b' : W} (h₁ : L.IsSimplex ![a, b]) (h₂ : L.IsSimplex ![a', b']),
      a = a' → b = b' → G.lab h₁ = G.lab h₂ := by
    rintro a b _ _ h₁ h₂ rfl rfl; rfl
  let _ := o
  let B : FrCellComplex.{u} n :=
    { X := W
      plCellular := hpl
      K := L
      isFace_iff := hface
      F := G
      cell := fun w => by
        let m := hL.minSec w
        let e : Ici w ≃ Ici m := (eIci w).toEquiv
        have he : ∀ {k : ℕ} (x : Fin (k + 1) → Ici w),
            (L.induce (Ici w)).IsSimplex x ↔ (C.K.induce (Ici m)).IsSimplex (e ∘ x) := fun x =>
          hL.isSimplex_iff_minSec hK o hle hface (Subtype.val ∘ x)
        have hF : ∀ ⦃a b : Ici w⦄ (hab : (L.induce (Ici w)).IsSimplex ![a, b])
            (hab' : (C.K.induce (Ici m)).IsSimplex ![e a, e b]),
            ((G.induce (Ici w)).map Fin.castSuccOrderEmb).lab hab =
              (C.F.induce (Ici m)).lab hab' := by
          intro a b hab hab'
          have h₁ := OrdComplex.isSimplex_induce_pair.1 hab
          have h₂ := OrdComplex.isSimplex_induce_pair.1 hab'
          have h₃ : L.IsSimplex ![p (e a).1, p (e b).1] := by
            rw [show p (e a).1 = a.1 from hL.p_minSec a, show p (e b).1 = b.1 from hL.p_minSec b]
            exact h₁
          rw [Framing.lab_map, Framing.lab_induce _ _ hab h₁, Framing.lab_induce _ _ hab' h₂,
            hlab' h₂ h₃, hglab h₁ h₃ (hL.p_minSec a).symm (hL.p_minSec b).symm]
          rfl
        have : Nonempty (Ici w) := ⟨⟨w, le_rfl⟩⟩
        exact IsCombFlat.of_map_castSucc (IsCombFlat.of_equiv e he hF (C.cell m)) }
  have : Nonempty W := ⟨p hne.some⟩
  exact ⟨B, p, h, hL, hlab, fun a b hab hab' => hlab' hab hab', hcell,
    CTower.isCombFlat_gradFraming T' hT', hcell.1, hres⟩

end FrCellComplex

end FCT.Geometry
