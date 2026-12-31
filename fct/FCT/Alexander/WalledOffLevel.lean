module

public import FCT.Alexander.WalledSlabBase

/-!
# Caps off the levels of the walled induction are pairwise disjoint

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (W3 brief §47b open issue 2, §48c finding 3). The class of walled
pieces allows two caps at a common height off the levels `R` to touch (an annular pair, say), and
then the base pieces cannot be merged into pairwise disjoint caps. This file records the invariant
that the induction actually keeps, and proves that every step keeps it.

* **The invariant** (`IsWalledOffLevelDisjoint ℓ R 𝓔`): two distinct caps at a common height off
  `R` are disjoint. It survives subfamilies (`IsWalledOffLevelDisjoint.mono`), new caps at a level
  of `R` (`insert_of_level`: a cap in a level of `R` lies at no other height unless it is empty),
  new caps missing all caps (`insert_of_disjoint`), and merges at a level of `R`
  (`IsWalledOffLevelDisjoint.mergeCaps`). Pairwise disjoint families have it, and with it the caps
  at a height off `R` form a merge chain (`isMergeChain_of_offLevel`).
* **The steps keep it.** The free step and the hole compression add the compression disk, at a
  level of `R`, to the caps on one side (`exists_walled_free_step_filter`, whose families are
  explicit). The flat move adds a cap at a fresh height missing all caps
  (**`exists_walled_flatMove_offLevel`**, **`exists_walled_flatMove_of_side_offLevel`**: the flat
  moves of `FCT.Alexander.WalledFlatMove` and `FCT.Alexander.WalledSideMove` with the invariant in
  hypothesis and conclusion; the proofs are those of the originals, whose statements hide the
  family). The hole merges merge at a level of `R` (**`exists_walled_holeMerge_step_offLevel`**,
  **`exists_walled_holeMerge_step_of_meet_offLevel`**, likewise copied). Merges at a level of `R`
  and rerouted curves do not touch the caps off `R`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Metric Filter Topology

namespace FCT.Geometry

/-! ### The invariant -/

section Invariant

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {R : Finset ℝ} {𝓔 𝓕 : Set (Set (Fin 3 → ℝ))}
  {E E₁ E₂ : Set (Fin 3 → ℝ)} {r : ℝ}

/-- **Caps off the levels are pairwise disjoint**: two distinct caps of `𝓔` at a common height
off `R` are disjoint. -/
def IsWalledOffLevelDisjoint (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ)
    (𝓔 : Set (Set (Fin 3 → ℝ))) : Prop :=
  ∀ E ∈ 𝓔, ∀ E' ∈ 𝓔, E ≠ E' → ∀ h, h ∉ R → E ⊆ {x | ℓ x = h} → E' ⊆ {x | ℓ x = h} →
    Disjoint E E'

namespace IsWalledOffLevelDisjoint

theorem mono (h : IsWalledOffLevelDisjoint ℓ R 𝓔) (hs : 𝓕 ⊆ 𝓔) :
    IsWalledOffLevelDisjoint ℓ R 𝓕 :=
  fun E hE E' hE' hne => h E (hs hE) E' (hs hE') hne

/-- A set in a level of `R` lying at a height off `R` is empty. -/
theorem eq_empty_of_level (hr : r ∈ R) (hE : E ⊆ {x | ℓ x = r}) {h : ℝ} (hh : h ∉ R)
    (hEh : E ⊆ {x | ℓ x = h}) : E = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => hh
    ((Set.mem_ofPred_eq.mp (hE hx)).symm.trans (Set.mem_ofPred_eq.mp (hEh hx)) ▸ hr)

/-- **A new cap at a level of `R`** keeps the invariant. -/
theorem insert_of_level (h : IsWalledOffLevelDisjoint ℓ R 𝓔) (hr : r ∈ R)
    (hE : E ⊆ {x | ℓ x = r}) : IsWalledOffLevelDisjoint ℓ R (insert E 𝓔) := by
  rintro E₁ (rfl | hE₁) E₂ (rfl | hE₂) hne t ht hE₁t hE₂t
  · exact (hne rfl).elim
  · rw [eq_empty_of_level hr hE ht hE₁t]
    exact Set.empty_disjoint _
  · rw [eq_empty_of_level hr hE ht hE₂t]
    exact Set.disjoint_empty _
  · exact h E₁ hE₁ E₂ hE₂ hne t ht hE₁t hE₂t

/-- **A new cap missing all caps** keeps the invariant. -/
theorem insert_of_disjoint (h : IsWalledOffLevelDisjoint ℓ R 𝓔)
    (hE : ∀ E' ∈ 𝓔, Disjoint E E') : IsWalledOffLevelDisjoint ℓ R (insert E 𝓔) := by
  rintro E₁ (rfl | hE₁) E₂ (rfl | hE₂) hne t ht hE₁t hE₂t
  · exact (hne rfl).elim
  · exact hE E₂ hE₂
  · exact (hE E₁ hE₁).symm
  · exact h E₁ hE₁ E₂ hE₂ hne t ht hE₁t hE₂t

/-- **Merging two caps at a level of `R`** keeps the invariant. -/
theorem mergeCaps (h : IsWalledOffLevelDisjoint ℓ R 𝓔) (hr : r ∈ R)
    (hl : E₁ ∪ E₂ ⊆ {x | ℓ x = r}) :
    IsWalledOffLevelDisjoint ℓ R (FCT.Geometry.mergeCaps 𝓔 E₁ E₂) :=
  (h.mono sdiff_subset).insert_of_level hr hl

/-- The families of a free step at a level of `R` keep the invariant. -/
theorem insert_sep (h : IsWalledOffLevelDisjoint ℓ R 𝓔) (hr : r ∈ R) (hE : E ⊆ {x | ℓ x = r})
    (D : Set (Fin 3 → ℝ)) : IsWalledOffLevelDisjoint ℓ R (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) :=
  (h.mono (sep_subset _ _)).insert_of_level hr hE

/-- Families whose touching caps lie in a common level of `R` have the invariant. -/
theorem of_pairwise
    (h : 𝓔.Pairwise fun E E' => Disjoint E E' ∨ ∃ r ∈ R, E ∪ E' ⊆ {x | ℓ x = r}) :
    IsWalledOffLevelDisjoint ℓ R 𝓔 := by
  intro E hE E' hE' hne t ht hEt _
  rcases h hE hE' hne with hd | ⟨r, hr, hl⟩
  · exact hd
  · rw [eq_empty_of_level hr (subset_union_left.trans hl) ht hEt]
    exact Set.empty_disjoint _

/-- Pairwise disjoint families have the invariant. -/
theorem of_pairwiseDisjoint (h : 𝓔.PairwiseDisjoint id) : IsWalledOffLevelDisjoint ℓ R 𝓔 :=
  fun _ hE _ hE' hne _ _ _ _ => h hE hE' hne

end IsWalledOffLevelDisjoint

/-- **The caps at a height off `R` form a merge chain** when the invariant holds: they are pairwise
disjoint. -/
theorem isMergeChain_of_offLevel {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (hf : IsWalledCapFamily ℓ H S 𝓔) (h : IsWalledOffLevelDisjoint ℓ R 𝓔) {t : ℝ} (ht : t ∉ R) :
    IsMergeChain ℓ H S {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = t}} :=
  IsMergeChain.disjoint (hf.subfamily (sep_subset _ _))
    fun E hE E' hE' hne => h E hE.1 E' hE'.1 hne t ht hE.2 hE'.2

end Invariant

/-! ### The flat moves keep the invariant -/

section FlatMove

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **The flat move keeps the invariant.** As `exists_walled_flatMove` (same proof), with
`IsWalledOffLevelDisjoint` for the old and the new caps: the new family is the new cap `E'`, at a
height off `H` and missing all caps, together with the caps on one side of the compression. -/
theorem exists_walled_flatMove_offLevel (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ}
    (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r})
    (hisoE : ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ ⊆ {x | ℓ x = r} → Disjoint E E₂)
    (hisoN : ∀ C ∈ N, Disjoint E C) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ'or : ℓ' = ℓ ∨ ℓ' = -ℓ)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x)
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hXK : X ⊆ K.space ∪ ⋃₀ 𝓔) {η : ℝ} (hη : 0 < η)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x) :
    ∃ (r' : ℝ) (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ)))
      (N' : Finset (Set (Fin 3 → ℝ))),
      0 < |r' - r| ∧ |r' - r| < η ∧ r' ∉ H ∧ X' ⊆ X ∪ {x | ℓ x = r'} ∧
      IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
      IsWalledLevelData X' 𝓔' ℓ R N' ∧ IsWalledOffLevelDisjoint ℓ R 𝓔' ∧ N' ⊆ N ∧
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) := by
  classical
  -- the height `ℓ'` and the level `c` of `E` for it
  have hℓ' : ℓ' ≠ 0 := by
    rcases hℓ'or with h | h <;> rw [h]
    · exact hℓ
    · exact neg_ne_zero.2 hℓ
  obtain ⟨c, habs⟩ : ∃ c : ℝ, ∀ x, |ℓ' x - c| = |ℓ x - r| := by
    rcases hℓ'or with h | h
    · exact ⟨r, fun x => by rw [h]⟩
    · refine ⟨-r, fun x => ?_⟩
      rw [h, neg_apply, ← abs_neg]
      congr 1
      ring
  have hlev : ∀ x, ℓ' x = c ↔ ℓ x = r := fun x => by
    have h := habs x
    constructor <;> intro hx
    · rw [hx, sub_self, abs_zero] at h
      exact sub_eq_zero.1 (abs_eq_zero.1 h.symm)
    · rw [hx, sub_self, abs_zero] at h
      exact sub_eq_zero.1 (abs_eq_zero.1 h)
  obtain ⟨φS⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE𝓔
  have hES : E ⊆ X := hI.caps.subset E hE𝓔
  have hcapc : ∀ E₂ ∈ 𝓔, IsClosed E₂ := fun E₂ h => by
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ h
    exact (Ψ₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hcapne : ∀ E₂ ∈ 𝓔, E₂.Nonempty := fun E₂ h => by
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ h
    obtain ⟨x, hx⟩ := chartRim_nonempty Ψ₂
    exact ⟨x, chartRim_subset Ψ₂ hx⟩
  have hcircc : ∀ C ∈ N, IsClosed C := fun C h => by
    obtain ⟨φC⟩ := hN.circle C h
    exact (φC.isCompact (isCompact_diskBoundary 2)).isClosed
  have hcapH : ∀ y ∈ ⋃₀ 𝓔, ℓ y ∈ H := by
    intro y hy
    obtain ⟨E₂, hE₂, hy₂⟩ := mem_sUnion.1 hy
    obtain ⟨h, hh, hE₂h⟩ := hI.caps.level E₂ hE₂
    rw [show ℓ y = h from hE₂h hy₂]
    exact hh
  have hcircH : ∀ C ∈ N, ∀ y ∈ C, ℓ y ∈ H := by
    intro C hC y hy
    obtain ⟨r₁, hr₁, hCr₁⟩ := hN.level C hC
    rw [show ℓ y = r₁ from hCr₁ hy]
    exact hI.levels hr₁
  -- the radius: no other cap height, and no other vertex height of `K₀`, near `r`
  obtain ⟨εH, hεH, hHgap⟩ := exists_pos_forall_le (H.filter (· ≠ r)) (fun h => |h - r|)
    fun h hh => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hh).2)
  set V₀ : Finset ℝ := ((finite_vertices_of_finite hK₀f).toFinset.image ℓ).filter (· ≠ r)
  obtain ⟨εV, hεV, hVgap⟩ := exists_pos_forall_le V₀ (fun h => |h - r|)
    fun h hh => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hh).2)
  -- the hypotheses of the flat compression
  set H' : Finset ℝ := H ∪ H.image Neg.neg
  have hCH : ∀ y ∈ ⋃₀ 𝓔, ℓ' y ∈ H' := by
    intro y hy
    have h := hcapH y hy
    rcases hℓ'or with h' | h' <;> rw [h']
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ℓ y, h, (neg_apply ℓ y).symm⟩)
  set Rs : Set (Fin 3 → ℝ) := (⋃ E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ≠ E ∧ E₂ ⊆ {x | ℓ x = r}}, E₂) ∪
    ⋃ C ∈ N, C with hRsdef
  have hRc : IsClosed Rs :=
    ((hI.caps.finite.subset fun E₂ (h : E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ≠ E ∧ E₂ ⊆ {x | ℓ x = r}}) =>
      h.1).isClosed_biUnion fun E₂ h => hcapc E₂ h.1).union
        (isClosed_biUnion_finset fun C hC => hcircc C hC)
  have hER : Disjoint E Rs := by
    refine Set.disjoint_left.2 fun x hxE hxR => ?_
    rcases hxR with h | h
    · obtain ⟨E₂, ⟨hE₂, hne, hE₂l⟩, hx₂⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hisoE E₂ hE₂ hne hE₂l) hxE hx₂
    · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hisoN C hC) hxE hxC
  have hSR : ∀ x ∈ X, ℓ' x = c → x ∈ E ∨ x ∈ Rs := by
    intro x hxX hx
    rcases hN.slice r hr ⟨hxX, (hlev x).1 hx⟩ with h | h
    · obtain ⟨E₂, ⟨hE₂, hE₂l⟩, hx₂⟩ := mem_sUnion.1 h
      by_cases he : E₂ = E
      · exact Or.inl (he ▸ hx₂)
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨E₂, ⟨hE₂, he, hE₂l⟩, hx₂⟩))
    · obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
      exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨C, hC, hxC⟩))
  have hEl' : E ⊆ {x | ℓ' x = c} := fun x hx => (hlev x).2 (hEl hx)
  have hv : ∀ v ∈ K.vertices, ℓ' v ∈ Icc (c - η) (c + η) → ℓ' v = c ∧ v ∉ E := by
    intro v hvK hvI
    have h1 : |ℓ v - r| ≤ η := by
      rw [← habs]
      exact abs_le.2 ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
    obtain ⟨h2, h3⟩ := hKv v hvK h1
    exact ⟨(hlev v).2 h2, h3⟩
  have hKl' : ∀ x ∈ K.space, ℓ' x ∈ Ioo c (c + η) → IsLocallyPlanarAt K.space x := by
    intro x hxK hx
    have h1 : |ℓ' x - c| = ℓ' x - c := abs_of_pos (by linarith [hx.1])
    exact hKl x hxK (by rw [← habs, h1]; linarith [hx.1]) (by rw [← habs, h1]; linarith [hx.2])
  have hside' : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → c < ℓ' x := fun y hy => by
    have := hside y hy
    rwa [show ℓ' y = c from hEl' hy] at this
  -- the flat compression
  obtain ⟨τ, hτ, hτε, E', Ψ', hE'l, hE'S, hDstmt⟩ := exists_flatCompression_of_local hKf hℓ'
    (by linarith : c - η < c) (by linarith : c < c + η) hv hKl' φS
    (hI.caps.finite.isClosed_sUnion hcapc) hCH hXK Ψ hES hEl' hside' hRc hER hSR
    (lt_min hη (lt_min hεH hεV))
  have hτη : τ < η := hτε.trans_le (min_le_left _ _)
  have hτH : τ < εH := hτε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτV : τ < εV := hτε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the new level for `ℓ`
  obtain ⟨r', hr'x, hr'τ⟩ : ∃ r', (∀ x, ℓ' x = c + τ → ℓ x = r') ∧ |r' - r| = τ := by
    rcases hℓ'or with h | h
    · have hcr : c = r := by
        obtain ⟨y, hy⟩ := hcapne E hE𝓔
        have h1 := hEl' hy
        have h2 := hEl hy
        simp only [mem_ofPred_eq, h] at h1 h2
        rw [← h1, h2]
      refine ⟨r + τ, fun x hx => ?_, by rw [add_sub_cancel_left, abs_of_pos hτ]⟩
      rw [h, hcr] at hx
      exact hx
    · have hcr : c = -r := by
        obtain ⟨y, hy⟩ := hcapne E hE𝓔
        have h1 := hEl' hy
        have h2 := hEl hy
        simp only [mem_ofPred_eq, h, neg_apply] at h1 h2
        rw [← h1, h2]
      refine ⟨r - τ, fun x hx => ?_, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]⟩
      rw [h, hcr, neg_apply] at hx
      linarith
  have hE'r : E' ⊆ {x | ℓ x = r'} := fun x hx => hr'x x (hE'l hx)
  have hr'r : r' ≠ r := fun h => by rw [h, sub_self, abs_zero] at hr'τ; exact hτ.ne' hr'τ.symm
  have hr'H : r' ∉ H := fun h => by
    have := hHgap r' (Finset.mem_filter.2 ⟨h, hr'r⟩)
    rw [hr'τ] at this
    linarith
  have hr'R : r' ∉ R := fun h => hr'H (hI.levels h)
  have hr'V : ∀ v ∈ K₀.vertices, ℓ v ≠ r' := by
    intro v hvK hvr
    by_cases hv' : ℓ v = r
    · exact hr'r (hvr.symm.trans hv')
    have := hVgap (ℓ v) (Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨v, (Set.Finite.mem_toFinset _).2 hvK, rfl⟩, hv'⟩)
    rw [hvr, hr'τ] at this
    linarith
  have hrimr' : ∀ x ∈ chartRim Ψ', ℓ x = r' := fun x hx => hE'r (chartRim_subset Ψ' hx)
  have hE'ne : E'.Nonempty := by
    obtain ⟨e', he'⟩ := chartRim_nonempty Ψ'
    exact ⟨e', chartRim_subset Ψ' he'⟩
  have hr'ab : r' ∈ Ioo a b := by
    obtain ⟨e', he'⟩ := chartRim_nonempty Ψ'
    have h1 : a < ℓ e' ∧ ℓ e' < b := hI.slab (hE'S.symm.subset he').2
    rw [hrimr' e' he'] at h1
    exact h1
  -- the caps and the curves of `X` miss the rim
  have hcaprim : ∀ E₂ ∈ 𝓔, Disjoint E₂ (chartRim Ψ') := fun E₂ hE₂ =>
    Set.disjoint_left.2 fun x hx₂ hxr => hr'H (hrimr' x hxr ▸ hcapH x (mem_sUnion.2 ⟨E₂, hE₂, hx₂⟩))
  have hcircrim : ∀ C ∈ N, Disjoint C (chartRim Ψ') := fun C hC =>
    Set.disjoint_left.2 fun x hxC hxr => hr'H (hrimr' x hxr ▸ hcircH C hC x hxC)
  obtain ⟨q₀, hq₀⟩ := hcapne E hE𝓔
  have hq₀C : q₀ ∉ chartRim Ψ' := fun h => Set.disjoint_left.1 (hcaprim E hE𝓔) hq₀ h
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, hs₁, hs₂⟩ := φS.exists_split Ψ' hE'S (hES hq₀) hq₀C
  -- the move, for the piece `D` containing `E`
  suffices key : ∀ (D D' : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2))
      (d' : PLHomeo D' (closedDisk 2)), chartRim d = chartRim Ψ' → chartRim d' = chartRim Ψ' →
      D ∪ D' = X → D ∩ D' = chartRim Ψ' → Nonempty (PLHomeo (D ∪ E') (diskBoundary 3)) →
      Nonempty (PLHomeo (D' ∪ E') (diskBoundary 3)) → E ⊆ D →
      ∃ (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ))) (N' : Finset (Set (Fin 3 → ℝ))),
        X' ⊆ X ∪ {x | ℓ x = r'} ∧
        IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
        IsWalledLevelData X' 𝓔' ℓ R N' ∧ IsWalledOffLevelDisjoint ℓ R 𝓔' ∧ N' ⊆ N ∧
        (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
        ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) by
    have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
    have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
    have hτ' : 0 < |r' - r| := by rw [hr'τ]; exact hτ
    have hτ'' : |r' - r| < η := by rw [hr'τ]; exact hτη
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 Ψ.isPreconnected_of_closedDisk D₁ D₂
        hD₁c hD₂c (hU ▸ hES) (by rw [hII]; exact (hcaprim E hE𝓔).inter_eq) with h | h
    · obtain ⟨X', 𝓔', N', h⟩ := key D₁ D₂ d₁ d₂ h₁ h₂ hU hII hs₁ hs₂ h
      exact ⟨r', X', 𝓔', N', hτ', hτ'', hr'H, h⟩
    · obtain ⟨X', 𝓔', N', h⟩ := key D₂ D₁ d₂ d₁ h₂ h₁ (by rw [union_comm]; exact hU)
        (by rw [inter_comm]; exact hII) hs₂ hs₁ h
      exact ⟨r', X', 𝓔', N', hτ', hτ'', hr'H, h⟩
  intro D D' dd dd' hd hd' hDD' hDI hsph hsph' hED
  have hDc : IsClosed D := (dd.isCompact (isCompact_closedDisk 2)).isClosed
  have hD'c : IsClosed D' := (dd'.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨-, hballD⟩ := hDstmt D D' hDD' hDI hDc hD'c hED hsph
  have hD'X : D' ⊆ X := hDD' ▸ subset_union_right
  have hrimE' : chartRim Ψ' ⊆ E' := chartRim_subset Ψ'
  have hDD'r : ∀ x ∈ D, x ∈ D' → ℓ x = r' := fun x hx hx' => hrimr' x (hDI ▸ ⟨hx, hx'⟩)
  -- caps and curves go to one side
  have hcapside : ∀ E₂ ∈ 𝓔, E₂ ⊆ D ∨ E₂ ⊆ D' := by
    intro E₂ hE₂
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ hE₂
    exact isPreconnected_iff_subset_of_disjoint_closed.1 Ψ₂.isPreconnected_of_closedDisk D D'
      hDc hD'c (hDD' ▸ hI.caps.subset E₂ hE₂)
      (by rw [hDI]; exact (hcaprim E₂ hE₂).inter_eq)
  have hcircside : ∀ C ∈ N, C ⊆ D ∨ C ⊆ D' := by
    intro C hC
    obtain ⟨φC⟩ := hN.circle C hC
    exact subset_or_subset_of_plCircle φC hDc hD'c (hDD' ▸ hN.subset C hC)
      (by rw [hDI]; exact (hcircrim C hC).inter_eq)
  have hD'E : ∀ x ∈ D', x ∈ E → False := fun x hx hxE =>
    hr'r ((hDD'r x (hED hxE) hx).symm.trans (hEl hxE))
  have hED' : ¬ E ⊆ D' := fun h => hD'E q₀ (h hq₀) hq₀
  have hE'cap : ∀ E₂ ∈ 𝓔, Disjoint E' E₂ := fun E₂ hE₂ =>
    Set.disjoint_left.2 fun x hx hx₂ =>
      hr'H (hE'r hx ▸ hcapH x (mem_sUnion.2 ⟨E₂, hE₂, hx₂⟩))
  have hE'circ : ∀ C ∈ N, Disjoint C E' := fun C hC =>
    Set.disjoint_left.2 fun x hxC hx => hr'H (hE'r hx ▸ hcircH C hC x hxC)
  -- the new piece
  set 𝓔' : Set (Set (Fin 3 → ℝ)) := insert E' {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'} with h𝓔'
  set N' := N.filter fun C => C ⊆ D' with hN'
  have hN'mem : ∀ C ∈ N', C ∈ N ∧ C ⊆ D' := fun C hC => Finset.mem_filter.1 hC
  have hcaps' : IsWalledCapFamily ℓ (insert r' H) (D' ∪ E') 𝓔' := by
    refine ⟨(hI.caps.finite.subset fun E₂ (h : E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'}) => h.1).insert E',
      ?_, ?_, ?_, ?_⟩
    · rintro E₂ (rfl | hE₂)
      · exact subset_union_right
      · exact hE₂.2.trans subset_union_left
    · rintro E₂ (rfl | hE₂)
      · exact ⟨r', Finset.mem_insert_self _ _, hE'r⟩
      · obtain ⟨h, hh, hE₂h⟩ := hI.caps.level E₂ hE₂.1
        exact ⟨h, Finset.mem_insert_of_mem hh, hE₂h⟩
    · rintro E₂ (rfl | hE₂)
      · exact ⟨Ψ'⟩
      · exact hI.caps.disk E₂ hE₂.1
    · intro E₁ hE₁ E₂ hE₂ hne
      rcases hE₁ with rfl | ⟨hE₁, -⟩ <;> rcases hE₂ with rfl | ⟨hE₂, -⟩
      · exact absurd rfl hne
      · intro _ _ x hx
        exact (Set.disjoint_left.1 (hE'cap E₂ hE₂) hx.1 hx.2).elim
      · intro _ _ x hx
        exact (Set.disjoint_left.1 (hE'cap E₁ hE₁) hx.2 hx.1).elim
      · exact hI.caps.touch hE₁ hE₂ hne
  refine ⟨D' ∪ E', 𝓔', N', ?_, ⟨fun h hh hhp v hvK hvh => ?_, ?_, hI.le_a, hI.b_le, hI.a_lt,
    hI.lt_b, hI.unique, hsph', ?_, hcaps', ?_⟩, ⟨fun C hC => hN.circle C (hN'mem C hC).1,
    fun C hC => hN.level C (hN'mem C hC).1,
    hN.pairwiseDisjoint.mono fun C hC => (hN'mem C hC).1,
    fun C hC => (hN'mem C hC).2.trans subset_union_left, ?_, ?_⟩,
    (hQ.mono (sep_subset _ _)).insert_of_disjoint fun E₂ hE₂ => hE'cap E₂ hE₂.1,
    Finset.filter_subset _ _, ?_, fun hB' =>
    IsCompression.exists_isPLBallFilling
      (⟨hℓ, hE'r, hE'S, hd, hd', hDD', hDI⟩ : IsCompression ℓ r' X E' D D' Ψ' dd dd')
      φS hballD hB'⟩
  · -- the new piece lies in `X` and the new level
    rintro x (hx | hx)
    · exact Or.inl (hD'X hx)
    · exact Or.inr (hE'r hx)
  · -- no vertex at the new height
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact hr'V v hvK hvh
    · exact hI.heights h hh hhp v hvK hvh
  · exact hI.levels.trans (Finset.subset_insert _ _)
  · -- the slab
    rintro x (hx | hx)
    · exact hI.slab (hD'X hx)
    · rw [mem_ofPred_eq, hE'r hx]
      exact hr'ab
  · -- the cover
    rintro x (hx | hx)
    · rcases hI.cover (hD'X hx) with h | h
      · exact Or.inl h
      · obtain ⟨E₂, hE₂, hx₂⟩ := mem_sUnion.1 h
        rcases hcapside E₂ hE₂ with h' | h'
        · exact Or.inr (mem_sUnion.2 ⟨E', Or.inl rfl, hrimE' (hDI ▸ ⟨h' hx₂, hx⟩)⟩)
        · exact Or.inr (mem_sUnion.2 ⟨E₂, Or.inr ⟨hE₂, h'⟩, hx₂⟩)
    · exact Or.inr (mem_sUnion.2 ⟨E', Or.inl rfl, hx⟩)
  · -- the curves meet the caps only in their rims
    intro C hC E₂ hE₂ Ψ₂ x hx
    obtain ⟨hCN, -⟩ := hN'mem C hC
    rcases hE₂ with rfl | ⟨hE₂, -⟩
    · exact (Set.disjoint_left.1 (hE'circ C hCN) hx.1 hx.2).elim
    · exact hN.rim C hCN E₂ hE₂ Ψ₂ hx
  · -- the slices
    intro r₁ hr₁ x ⟨hx, hxl⟩
    rcases hx with hxD' | hxE'
    · rcases hN.slice r₁ hr₁ ⟨hD'X hxD', hxl⟩ with h | h
      · obtain ⟨E₂, ⟨hE₂, hE₂l⟩, hx₂⟩ := mem_sUnion.1 h
        rcases hcapside E₂ hE₂ with h' | h'
        · exact absurd ((hDD'r x (h' hx₂) hxD').symm.trans hxl ▸ hr₁) hr'R
        · exact Or.inl (mem_sUnion.2 ⟨E₂, ⟨Or.inr ⟨hE₂, h'⟩, hE₂l⟩, hx₂⟩)
      · obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
        rcases hcircside C hC with h' | h'
        · exact absurd ((hDD'r x (h' hxC) hxD').symm.trans hxl ▸ hr₁) hr'R
        · exact Or.inr (mem_sUnion.2 ⟨C, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hC, h'⟩), hxC⟩)
    · exact absurd ((hE'r hxE').symm.trans hxl ▸ hr₁) hr'R
  · -- fewer caps at the levels of `R`
    have hE'R : ∀ r₁ ∈ R, ¬ E' ⊆ {x | ℓ x = r₁} := fun r₁ hr₁ h =>
      hr'R ((hE'r hE'ne.some_mem).symm.trans (h hE'ne.some_mem) ▸ hr₁)
    refine Set.ncard_lt_ncard ?_ (hI.caps.finite.subset fun E₂ h => h.1)
    refine ⟨fun E₂ ⟨hE₂, r₁, hr₁, hE₂l⟩ => ?_, fun hsub => ?_⟩
    · rcases hE₂ with rfl | hE₂
      · exact absurd hE₂l (hE'R r₁ hr₁)
      · exact ⟨hE₂.1, r₁, hr₁, hE₂l⟩
    · obtain ⟨hE, -⟩ := hsub ⟨hE𝓔, r, hr, hEl⟩
      rcases hE with he | hE
      · exact hr'r ((hE'r (he ▸ hq₀)).symm.trans (hEl hq₀))
      · exact hED' hE.2

/-- **The flat move of a one-sided cap keeps the invariant.** As
`exists_walled_flatMove_of_side` (same proof), from `exists_walled_flatMove_offLevel`. -/
theorem exists_walled_flatMove_of_side_offLevel (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ}
    (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r}) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ'or : ℓ' = ℓ ∨ ℓ' = -ℓ) (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x)
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hXK : X ⊆ K.space ∪ ⋃₀ 𝓔) {η : ℝ} (hη : 0 < η)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x) :
    ∃ (r' : ℝ) (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ)))
      (N' : Finset (Set (Fin 3 → ℝ))),
      0 < |r' - r| ∧ |r' - r| < η ∧ r' ∉ H ∧ X' ⊆ X ∪ {x | ℓ x = r'} ∧
      IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
      IsWalledLevelData X' 𝓔' ℓ R N' ∧ IsWalledOffLevelDisjoint ℓ R 𝓔' ∧ N' ⊆ N ∧
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) := by
  classical
  obtain ⟨Ψ⟩ := hI.caps.disk E hE𝓔
  have hEc : IsClosed E := (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  -- the height `ℓ'` is constant on the level of `E`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, ℓ x = r → ℓ' x = c := by
    rcases hℓ'or with h | h
    · exact ⟨r, fun x hx => by rw [h]; exact hx⟩
    · exact ⟨-r, fun x hx => by rw [h, neg_apply, hx]⟩
  have hisoE := hI.caps.disjoint_of_side hE𝓔 hEl hc hside
  have hsubN := hN.subset_of_side hEc hEl hc hside
  obtain ⟨r', X', 𝓔', N', h1, h2, h3, h4, h5, h6, hQ', hN', h8, h9⟩ :=
    exists_walled_flatMove_offLevel hℓ hK₀f hI hQ (hN.filter_disjoint hE𝓔 hEl hsubN) hE𝓔 hr hEl
      hisoE
      (fun C hC => (Finset.mem_filter.1 hC).2) hℓ'or hside hKf hXK hη hKv hKl
  exact ⟨r', X', 𝓔', N', h1, h2, h3, h4, h5, h6, hQ', hN'.trans (Finset.filter_subset _ _), h8, h9⟩

end FlatMove

/-! ### The hole merges keep the invariant -/

section HoleMerge

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

open Classical in
/-- **The hole merge step keeps the invariant.** As `exists_walled_holeMerge_step` (same proof),
with `IsWalledOffLevelDisjoint` for the old caps and for the caps of both pieces: the hole disk
lies at a level of `R`, and so do the merges. -/
theorem exists_walled_holeMerge_step_offLevel (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {r : ℝ} (hr : r ∈ R) {D : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r}) (hCX : chartRim Ψ ⊆ X)
    (hcap : ∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ)
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ')
    (hND : ∀ C ∈ N, Disjoint C D) {E₀ E₁ : Set (Fin 3 → ℝ)} (hE₀ : E₀ ∈ 𝓔) (hE₁ : E₁ ∈ 𝓔)
    (hne : E₀ ≠ E₁) (hl : E₀ ∪ E₁ ⊆ {x | ℓ x = r}) (h₀ : IsMergeContact D E₀)
    (h₁ : IsMergeContact D E₁) (h₀₁ : IsMergeContact (D ∪ E₀) E₁)
    (hN₀₁ : ∀ C ∈ N, Disjoint C ((D ∪ E₀) ∩ E₁)) :
    ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
      (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔₁ ∧
      N₁ ⊆ N ∧ (levelsCaps 𝓔₁ ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔₂ ∧
      N₂ ⊆ N ∧ (levelsCaps 𝓔₂ ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
        ∃ B, IsPLBallFilling 3 X B) := by
  classical
  set C := chartRim Ψ with hCdef
  have hCD : C ⊆ D := chartRim_subset Ψ
  have hE₀l : E₀ ⊆ {x | ℓ x = r} := subset_union_left.trans hl
  have hE₁l : E₁ ⊆ {x | ℓ x = r} := subset_union_right.trans hl
  -- `D` lies in no cap
  have hDsub : ∀ E ∈ 𝓔, ¬ D ⊆ E := fun E hE hDE => by
    obtain ⟨z, hz⟩ := chartInterior_nonempty Ψ
    have h0 := chartInterior_inter_eq_empty_of_subset_chartRim Ψ (C := D)
      (fun u hu => hcap E hE ⟨hu.1, hDE hu.2⟩)
    exact (eq_empty_iff_forall_notMem.1 h0) z ⟨hz, hz.1⟩
  have hDne : ∀ E ∈ 𝓔, D ≠ E := fun E hE h => hDsub E hE h.le
  have hD₀₁ : D ∪ E₀ ≠ E₁ := fun h => hDsub E₁ hE₁ (h ▸ subset_union_left)
  -- `D` meets `X` in its rim
  have hDX : D ∩ X = C := by
    refine Subset.antisymm (fun z ⟨hzD, hzX⟩ => ?_) fun z hz => ⟨hCD hz, hCX hz⟩
    rcases hN.slice r hr ⟨hzX, hD hzD⟩ with h | h
    · obtain ⟨E, ⟨hE, -⟩, hzE⟩ := mem_sUnion.1 h
      exact hcap E hE ⟨hzD, hzE⟩
    · obtain ⟨C', hC', hzC'⟩ := mem_sUnion.1 h
      exact (Set.disjoint_left.1 (hND C' hC') hzC' hzD).elim
  -- the rim of `D` as an additional curve
  have hCN : C ∉ N := fun h => by
    obtain ⟨z, hz⟩ := chartRim_nonempty Ψ
    exact Set.disjoint_left.1 (hND C h) hz (hCD hz)
  have hN' : IsWalledLevelData X 𝓔 ℓ R (insert C N) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r' hr' => (hN.slice r' hr').trans
      (union_subset_union_right _ (sUnion_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))))⟩
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact ⟨Ψ.rimChart⟩
      · exact hN.circle C' h
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact ⟨r, hr, hCD.trans hD⟩
      · exact hN.level C' h
    · rw [Finset.coe_insert]
      exact hN.pairwiseDisjoint.insert fun C' hC' _ =>
        ⟨(hND C' hC').symm.mono_left hCD, (hND C' hC').mono_right hCD⟩
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact hCX
      · exact hN.subset C' h
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact hrim
      · exact hN.rim C' h
  obtain ⟨D₁, D₂, hU, hII, hI₁, hN₁, hI₂, hN₂, hglue⟩ :=
    exists_walled_free_step_filter hℓ hI hN' (Finset.mem_insert_self _ _) hr Ψ hD rfl hDX
  rw [Finset.erase_insert hCN] at hN₁ hN₂
  -- both sides are closed
  have hclosed : ∀ (Dⱼ : Set (Fin 3 → ℝ)), Dⱼ ⊆ X → C ⊆ Dⱼ →
      Nonempty (PLHomeo (Dⱼ ∪ D) (diskBoundary 3)) → IsClosed Dⱼ := fun Dⱼ hDX' hCj ⟨φ⟩ => by
    obtain ⟨φX⟩ := hI.sphere
    have e₁ := (φ.isCompact (isCompact_sphere 0 1)).isClosed
    have e₂ := (φX.isCompact (isCompact_sphere 0 1)).isClosed
    have he : Dⱼ = (Dⱼ ∪ D) ∩ X := by
      refine Subset.antisymm (fun z hz => ⟨Or.inl hz, hDX' hz⟩) ?_
      rintro z ⟨hz | hz, hzX⟩
      · exact hz
      · exact hCj (hDX ▸ (⟨hz, hzX⟩ : z ∈ D ∩ X))
    rw [he]
    exact e₁.inter e₂
  have hc₁ := hclosed D₁ (hU ▸ subset_union_left) (hII ▸ inter_subset_left) hI₁.sphere
  have hc₂ := hclosed D₂ (hU ▸ subset_union_right) (hII ▸ inter_subset_right) hI₂.sphere
  -- every cap lies on one side
  have hcapside : ∀ E ∈ 𝓔, E ⊆ D₁ ∨ E ⊆ D₂ := fun E hE => by
    obtain ⟨Ψ'⟩ := hI.caps.disk E hE
    have hEX := hI.caps.subset E hE
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_chartInterior Ψ')
      D₁ D₂ hc₁ hc₂ (hU.symm ▸ fun z hz => hEX hz.1)
      (hII.symm ▸ chartInterior_inter_eq_empty_of_subset_chartRim Ψ' (hrim E hE Ψ')) with h | h
    · exact Or.inl ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₁))
    · exact Or.inr ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₂))
  -- the caps at the levels of `R` on the two sides
  set L := levelsCaps 𝓔 ℓ R with hLdef
  have hLf : L.Finite := hI.caps.finite.subset fun _ h => h.1
  have hsum : (capsOn L D₁).ncard + (capsOn L D₂).ncard ≤ L.ncard :=
    ncard_capsOn_add_ncard_capsOn_le hLf hII (fun E hE => hI.caps.disk E hE.1)
      fun E hE => hrim E hE.1
  have hcf : ∀ Dⱼ : Set (Fin 3 → ℝ), (capsOn L Dⱼ).Finite :=
    fun Dⱼ => hLf.subset fun E (h : E ∈ capsOn L Dⱼ) => h.1
  have hbound : ∀ Dⱼ : Set (Fin 3 → ℝ),
      (levelsCaps (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ Dⱼ}) ℓ R).ncard ≤ (capsOn L Dⱼ).ncard + 1 := by
    intro Dⱼ
    have hsub : levelsCaps (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ Dⱼ}) ℓ R ⊆ insert D (capsOn L Dⱼ) := by
      rintro E ⟨hE | hE, r', hr', hEr⟩
      · exact Or.inl hE
      · exact Or.inr ⟨⟨hE.1, r', hr', hEr⟩, hE.2⟩
    exact (ncard_le_ncard hsub ((hcf Dⱼ).insert _)).trans (ncard_insert_le _ _)
  have hL₀ : E₀ ∈ L := ⟨hE₀, r, hr, hE₀l⟩
  have hL₁ : E₁ ∈ L := ⟨hE₁, r, hr, hE₁l⟩
  have hpos : ∀ Dⱼ : Set (Fin 3 → ℝ), ∀ E ∈ L, E ⊆ Dⱼ → 1 ≤ (capsOn L Dⱼ).ncard :=
    fun Dⱼ E hE hEj => (ncard_pos (hcf Dⱼ)).2 ⟨E, hE, hEj⟩
  have hpos₂ : ∀ Dⱼ : Set (Fin 3 → ℝ), E₀ ⊆ Dⱼ → E₁ ⊆ Dⱼ → 2 ≤ (capsOn L Dⱼ).ncard :=
    fun Dⱼ h0 h1 => (ncard_pair hne).symm.le.trans (ncard_le_ncard
      (insert_subset ⟨hL₀, h0⟩ (singleton_subset_iff.2 ⟨hL₁, h1⟩)) (hcf Dⱼ))
  -- one merge on a side
  have red1 : ∀ (Y : Set (Fin 3 → ℝ)) (𝓕 : Set (Set (Fin 3 → ℝ))) (M : Finset (Set (Fin 3 → ℝ))),
      𝓕 ⊆ 𝓔 → IsWalledPieceInput K₀ ℓ p δ H a b U W R Y (insert D 𝓕) →
      IsWalledLevelData Y (insert D 𝓕) ℓ R M → IsWalledOffLevelDisjoint ℓ R (insert D 𝓕) → M ⊆ N →
      ∀ E ∈ 𝓕, E ⊆ {x | ℓ x = r} → IsMergeContact D E →
      ∃ 𝓔', IsWalledPieceInput K₀ ℓ p δ H a b U W R Y 𝓔' ∧ IsWalledLevelData Y 𝓔' ℓ R M ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔' ∧
        (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps (insert D 𝓕) ℓ R).ncard := by
    intro Y 𝓕 M h𝓕 hIY hNY hQY hMN E hE hEl hc
    have hm : IsCapMerge ℓ H Y (insert D 𝓕) D E :=
      hc.isCapMerge hIY.caps (mem_insert _ _) (mem_insert_of_mem _ hE) (hDne E (h𝓕 hE))
    exact ⟨_, hIY.merge hℓ hm, hm.isWalledLevelData hℓ hNY fun C' hC' =>
        (hND C' (hMN hC')).mono_right inter_subset_left, hQY.mergeCaps hr (union_subset hD hEl),
      ncard_levelsCaps_mergeCaps_lt hIY.caps.finite hm.mem_left hm.mem_right hm.ne hr
        (union_subset hD hEl)⟩
  -- two merges on a side
  have red2 : ∀ (Y : Set (Fin 3 → ℝ)) (𝓕 : Set (Set (Fin 3 → ℝ))) (M : Finset (Set (Fin 3 → ℝ))),
      𝓕 ⊆ 𝓔 → IsWalledPieceInput K₀ ℓ p δ H a b U W R Y (insert D 𝓕) →
      IsWalledLevelData Y (insert D 𝓕) ℓ R M → IsWalledOffLevelDisjoint ℓ R (insert D 𝓕) →
      M ⊆ N → E₀ ∈ 𝓕 → E₁ ∈ 𝓕 →
      ∃ 𝓔', IsWalledPieceInput K₀ ℓ p δ H a b U W R Y 𝓔' ∧ IsWalledLevelData Y 𝓔' ℓ R M ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔' ∧
        (levelsCaps 𝓔' ℓ R).ncard + 1 < (levelsCaps (insert D 𝓕) ℓ R).ncard := by
    intro Y 𝓕 M h𝓕 hIY hNY hQY hMN h0 h1
    have hm : IsCapMerge ℓ H Y (insert D 𝓕) D E₀ :=
      h₀.isCapMerge hIY.caps (mem_insert _ _) (mem_insert_of_mem _ h0) (hDne E₀ hE₀)
    have hNm := hm.isWalledLevelData hℓ hNY fun C' hC' =>
      (hND C' (hMN hC')).mono_right inter_subset_left
    have hE₁m : E₁ ∈ mergeCaps (insert D 𝓕) D E₀ := by
      refine Or.inr ⟨mem_insert_of_mem _ h1, ?_⟩
      rintro (h | h)
      · exact hDne E₁ hE₁ h.symm
      · exact hne h.symm
    have hm' : IsCapMerge ℓ H Y (mergeCaps (insert D 𝓕) D E₀) (D ∪ E₀) E₁ :=
      h₀₁.isCapMerge (hm.isWalledCapFamily hℓ) (mem_insert _ _) hE₁m hD₀₁
    have hlt₁ := ncard_levelsCaps_mergeCaps_lt hIY.caps.finite hm.mem_left hm.mem_right hm.ne hr
      (union_subset hD hE₀l)
    have hlt₂ := ncard_levelsCaps_mergeCaps_lt (hm.isWalledCapFamily hℓ).finite hm'.mem_left
      hm'.mem_right hm'.ne hr (union_subset (union_subset hD hE₀l) hE₁l)
    exact ⟨_, (hIY.merge hℓ hm).merge hℓ hm', hm'.isWalledLevelData hℓ hNm fun C' hC' =>
      hN₀₁ C' (hMN hC'), (hQY.mergeCaps hr (union_subset hD hE₀l)).mergeCaps hr
        (union_subset (union_subset hD hE₀l) hE₁l), by omega⟩
  have hF₁ : {E' | E' ∈ 𝓔 ∧ E' ⊆ D₁} ⊆ 𝓔 := sep_subset _ _
  have hF₂ : {E' | E' ∈ 𝓔 ∧ E' ⊆ D₂} ⊆ 𝓔 := sep_subset _ _
  have hM₁ : N.filter (fun C => C ⊆ D₁) ⊆ N := Finset.filter_subset _ _
  have hM₂ : N.filter (fun C => C ⊆ D₂) ⊆ N := Finset.filter_subset _ _
  have hb₁ := hbound D₁
  have hb₂ := hbound D₂
  -- the conclusion from reduced families on both sides
  have fin : ∀ 𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₁ ∪ D) 𝓔₁ →
      IsWalledLevelData (D₁ ∪ D) 𝓔₁ ℓ R (N.filter fun C => C ⊆ D₁) →
      IsWalledOffLevelDisjoint ℓ R 𝓔₁ →
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₂ ∪ D) 𝓔₂ →
      IsWalledLevelData (D₂ ∪ D) 𝓔₂ ℓ R (N.filter fun C => C ⊆ D₂) →
      IsWalledOffLevelDisjoint ℓ R 𝓔₂ →
      (levelsCaps 𝓔₁ ℓ R).ncard < L.ncard → (levelsCaps 𝓔₂ ℓ R).ncard < L.ncard →
      ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
        (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
        IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔₁ ∧
        N₁ ⊆ N ∧ (levelsCaps 𝓔₁ ℓ R).ncard < L.ncard ∧
        IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔₂ ∧
        N₂ ⊆ N ∧ (levelsCaps 𝓔₂ ℓ R).ncard < L.ncard ∧
        ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
          ∃ B, IsPLBallFilling 3 X B) :=
    fun 𝓔₁ 𝓔₂ hI₁' hN₁' hQ₁' hI₂' hN₂' hQ₂' hlt₁ hlt₂ =>
      ⟨_, _, 𝓔₁, 𝓔₂, _, _, hI₁', hN₁', hQ₁', hM₁, hlt₁, hI₂', hN₂', hQ₂', hM₂, hlt₂, hglue⟩
  have hQ₁ : IsWalledOffLevelDisjoint ℓ R (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ D₁}) :=
    hQ.insert_sep hr hD D₁
  have hQ₂ : IsWalledOffLevelDisjoint ℓ R (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ D₂}) :=
    hQ.insert_sep hr hD D₂
  rcases hcapside E₀ hE₀ with h0 | h0 <;> rcases hcapside E₁ hE₁ with h1 | h1
  · -- both on the first side
    obtain ⟨𝓔₁, hI₁', hN₁', hQ₁', hlt₁⟩ :=
      red2 _ _ _ hF₁ hI₁ hN₁ hQ₁ hM₁ ⟨hE₀, h0⟩ ⟨hE₁, h1⟩
    have := hpos₂ D₁ h0 h1
    exact fin 𝓔₁ _ hI₁' hN₁' hQ₁' hI₂ hN₂ hQ₂ (by omega) (by omega)
  · -- `E₀` on the first side, `E₁` on the second
    obtain ⟨𝓔₁, hI₁', hN₁', hQ₁', hlt₁⟩ := red1 _ _ _ hF₁ hI₁ hN₁ hQ₁ hM₁ E₀ ⟨hE₀, h0⟩ hE₀l h₀
    obtain ⟨𝓔₂, hI₂', hN₂', hQ₂', hlt₂⟩ := red1 _ _ _ hF₂ hI₂ hN₂ hQ₂ hM₂ E₁ ⟨hE₁, h1⟩ hE₁l h₁
    have := hpos D₁ E₀ hL₀ h0
    have := hpos D₂ E₁ hL₁ h1
    exact fin 𝓔₁ 𝓔₂ hI₁' hN₁' hQ₁' hI₂' hN₂' hQ₂' (by omega) (by omega)
  · -- `E₀` on the second side, `E₁` on the first
    obtain ⟨𝓔₁, hI₁', hN₁', hQ₁', hlt₁⟩ := red1 _ _ _ hF₁ hI₁ hN₁ hQ₁ hM₁ E₁ ⟨hE₁, h1⟩ hE₁l h₁
    obtain ⟨𝓔₂, hI₂', hN₂', hQ₂', hlt₂⟩ := red1 _ _ _ hF₂ hI₂ hN₂ hQ₂ hM₂ E₀ ⟨hE₀, h0⟩ hE₀l h₀
    have := hpos D₁ E₁ hL₁ h1
    have := hpos D₂ E₀ hL₀ h0
    exact fin 𝓔₁ 𝓔₂ hI₁' hN₁' hQ₁' hI₂' hN₂' hQ₂' (by omega) (by omega)
  · -- both on the second side
    obtain ⟨𝓔₂, hI₂', hN₂', hQ₂', hlt₂⟩ :=
      red2 _ _ _ hF₂ hI₂ hN₂ hQ₂ hM₂ ⟨hE₀, h0⟩ ⟨hE₁, h1⟩
    have := hpos₂ D₂ h0 h1
    exact fin _ 𝓔₂ hI₁ hN₁ hQ₁ hI₂' hN₂' hQ₂' (by omega) (by omega)

open Classical in
/-- **The hole merge step with a meet point keeps the invariant.** As
`exists_walled_holeMerge_step_of_meet` (same proof), with `IsWalledOffLevelDisjoint` for the old
caps and for the caps of both pieces. -/
theorem exists_walled_holeMerge_step_of_meet_offLevel (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {r : ℝ} (hr : r ∈ R) {D : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r}) (hCX : chartRim Ψ ⊆ X)
    (hcap : ∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ)
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ')
    (hND : ∀ C ∈ N, Disjoint C D) {E₀ E₁ : Set (Fin 3 → ℝ)} (hE₀ : E₀ ∈ 𝓔) (hE₁ : E₁ ∈ 𝓔)
    (hne : E₀ ≠ E₁) (hl : E₀ ∪ E₁ ⊆ {x | ℓ x = r}) (h₀ : IsMergeContact D E₀)
    (hmeet : ∃ z ∈ E₀ ∩ E₁, z ∉ D) (h₀₁ : IsMergeContact (D ∪ E₀) E₁)
    (hN₀₁ : ∀ C ∈ N, Disjoint C ((D ∪ E₀) ∩ E₁)) :
    ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
      (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔₁ ∧
      N₁ ⊆ N ∧ (levelsCaps 𝓔₁ ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔₂ ∧
      N₂ ⊆ N ∧ (levelsCaps 𝓔₂ ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
        ∃ B, IsPLBallFilling 3 X B) := by
  classical
  set C := chartRim Ψ with hCdef
  have hCD : C ⊆ D := chartRim_subset Ψ
  have hE₀l : E₀ ⊆ {x | ℓ x = r} := subset_union_left.trans hl
  have hE₁l : E₁ ⊆ {x | ℓ x = r} := subset_union_right.trans hl
  -- `D` lies in no cap
  have hDsub : ∀ E ∈ 𝓔, ¬ D ⊆ E := fun E hE hDE => by
    obtain ⟨z, hz⟩ := chartInterior_nonempty Ψ
    have h0 := chartInterior_inter_eq_empty_of_subset_chartRim Ψ (C := D)
      (fun u hu => hcap E hE ⟨hu.1, hDE hu.2⟩)
    exact (eq_empty_iff_forall_notMem.1 h0) z ⟨hz, hz.1⟩
  have hDne : ∀ E ∈ 𝓔, D ≠ E := fun E hE h => hDsub E hE h.le
  have hD₀₁ : D ∪ E₀ ≠ E₁ := fun h => hDsub E₁ hE₁ (h ▸ subset_union_left)
  -- `D` meets `X` in its rim
  have hDX : D ∩ X = C := by
    refine Subset.antisymm (fun z ⟨hzD, hzX⟩ => ?_) fun z hz => ⟨hCD hz, hCX hz⟩
    rcases hN.slice r hr ⟨hzX, hD hzD⟩ with h | h
    · obtain ⟨E, ⟨hE, -⟩, hzE⟩ := mem_sUnion.1 h
      exact hcap E hE ⟨hzD, hzE⟩
    · obtain ⟨C', hC', hzC'⟩ := mem_sUnion.1 h
      exact (Set.disjoint_left.1 (hND C' hC') hzC' hzD).elim
  -- the rim of `D` as an additional curve
  have hCN : C ∉ N := fun h => by
    obtain ⟨z, hz⟩ := chartRim_nonempty Ψ
    exact Set.disjoint_left.1 (hND C h) hz (hCD hz)
  have hN' : IsWalledLevelData X 𝓔 ℓ R (insert C N) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r' hr' => (hN.slice r' hr').trans
      (union_subset_union_right _ (sUnion_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))))⟩
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact ⟨Ψ.rimChart⟩
      · exact hN.circle C' h
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact ⟨r, hr, hCD.trans hD⟩
      · exact hN.level C' h
    · rw [Finset.coe_insert]
      exact hN.pairwiseDisjoint.insert fun C' hC' _ =>
        ⟨(hND C' hC').symm.mono_left hCD, (hND C' hC').mono_right hCD⟩
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact hCX
      · exact hN.subset C' h
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact hrim
      · exact hN.rim C' h
  obtain ⟨D₁, D₂, hU, hII, hI₁, hN₁, hI₂, hN₂, hglue⟩ :=
    exists_walled_free_step_filter hℓ hI hN' (Finset.mem_insert_self _ _) hr Ψ hD rfl hDX
  rw [Finset.erase_insert hCN] at hN₁ hN₂
  -- both sides are closed
  have hclosed : ∀ (Dⱼ : Set (Fin 3 → ℝ)), Dⱼ ⊆ X → C ⊆ Dⱼ →
      Nonempty (PLHomeo (Dⱼ ∪ D) (diskBoundary 3)) → IsClosed Dⱼ := fun Dⱼ hDX' hCj ⟨φ⟩ => by
    obtain ⟨φX⟩ := hI.sphere
    have e₁ := (φ.isCompact (isCompact_sphere 0 1)).isClosed
    have e₂ := (φX.isCompact (isCompact_sphere 0 1)).isClosed
    have he : Dⱼ = (Dⱼ ∪ D) ∩ X := by
      refine Subset.antisymm (fun z hz => ⟨Or.inl hz, hDX' hz⟩) ?_
      rintro z ⟨hz | hz, hzX⟩
      · exact hz
      · exact hCj (hDX ▸ (⟨hz, hzX⟩ : z ∈ D ∩ X))
    rw [he]
    exact e₁.inter e₂
  have hc₁ := hclosed D₁ (hU ▸ subset_union_left) (hII ▸ inter_subset_left) hI₁.sphere
  have hc₂ := hclosed D₂ (hU ▸ subset_union_right) (hII ▸ inter_subset_right) hI₂.sphere
  -- every cap lies on one side
  have hcapside : ∀ E ∈ 𝓔, E ⊆ D₁ ∨ E ⊆ D₂ := fun E hE => by
    obtain ⟨Ψ'⟩ := hI.caps.disk E hE
    have hEX := hI.caps.subset E hE
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_chartInterior Ψ')
      D₁ D₂ hc₁ hc₂ (hU.symm ▸ fun z hz => hEX hz.1)
      (hII.symm ▸ chartInterior_inter_eq_empty_of_subset_chartRim Ψ' (hrim E hE Ψ')) with h | h
    · exact Or.inl ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₁))
    · exact Or.inr ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₂))
  -- the caps at the levels of `R` on the two sides
  set L := levelsCaps 𝓔 ℓ R with hLdef
  have hLf : L.Finite := hI.caps.finite.subset fun _ h => h.1
  have hsum : (capsOn L D₁).ncard + (capsOn L D₂).ncard ≤ L.ncard :=
    ncard_capsOn_add_ncard_capsOn_le hLf hII (fun E hE => hI.caps.disk E hE.1)
      fun E hE => hrim E hE.1
  have hcf : ∀ Dⱼ : Set (Fin 3 → ℝ), (capsOn L Dⱼ).Finite :=
    fun Dⱼ => hLf.subset fun E (h : E ∈ capsOn L Dⱼ) => h.1
  have hbound : ∀ Dⱼ : Set (Fin 3 → ℝ),
      (levelsCaps (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ Dⱼ}) ℓ R).ncard ≤ (capsOn L Dⱼ).ncard + 1 := by
    intro Dⱼ
    have hsub : levelsCaps (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ Dⱼ}) ℓ R ⊆ insert D (capsOn L Dⱼ) := by
      rintro E ⟨hE | hE, r', hr', hEr⟩
      · exact Or.inl hE
      · exact Or.inr ⟨⟨hE.1, r', hr', hEr⟩, hE.2⟩
    exact (ncard_le_ncard hsub ((hcf Dⱼ).insert _)).trans (ncard_insert_le _ _)
  have hL₀ : E₀ ∈ L := ⟨hE₀, r, hr, hE₀l⟩
  have hL₁ : E₁ ∈ L := ⟨hE₁, r, hr, hE₁l⟩
  have hpos₂ : ∀ Dⱼ : Set (Fin 3 → ℝ), E₀ ⊆ Dⱼ → E₁ ⊆ Dⱼ → 2 ≤ (capsOn L Dⱼ).ncard :=
    fun Dⱼ h0 h1 => (ncard_pair hne).symm.le.trans (ncard_le_ncard
      (insert_subset ⟨hL₀, h0⟩ (singleton_subset_iff.2 ⟨hL₁, h1⟩)) (hcf Dⱼ))
  -- two merges on a side
  have red2 : ∀ (Y : Set (Fin 3 → ℝ)) (𝓕 : Set (Set (Fin 3 → ℝ))) (M : Finset (Set (Fin 3 → ℝ))),
      𝓕 ⊆ 𝓔 → IsWalledPieceInput K₀ ℓ p δ H a b U W R Y (insert D 𝓕) →
      IsWalledLevelData Y (insert D 𝓕) ℓ R M → IsWalledOffLevelDisjoint ℓ R (insert D 𝓕) →
      M ⊆ N → E₀ ∈ 𝓕 → E₁ ∈ 𝓕 →
      ∃ 𝓔', IsWalledPieceInput K₀ ℓ p δ H a b U W R Y 𝓔' ∧ IsWalledLevelData Y 𝓔' ℓ R M ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔' ∧
        (levelsCaps 𝓔' ℓ R).ncard + 1 < (levelsCaps (insert D 𝓕) ℓ R).ncard := by
    intro Y 𝓕 M h𝓕 hIY hNY hQY hMN h0 h1
    have hm : IsCapMerge ℓ H Y (insert D 𝓕) D E₀ :=
      h₀.isCapMerge hIY.caps (mem_insert _ _) (mem_insert_of_mem _ h0) (hDne E₀ hE₀)
    have hNm := hm.isWalledLevelData hℓ hNY fun C' hC' =>
      (hND C' (hMN hC')).mono_right inter_subset_left
    have hE₁m : E₁ ∈ mergeCaps (insert D 𝓕) D E₀ := by
      refine Or.inr ⟨mem_insert_of_mem _ h1, ?_⟩
      rintro (h | h)
      · exact hDne E₁ hE₁ h.symm
      · exact hne h.symm
    have hm' : IsCapMerge ℓ H Y (mergeCaps (insert D 𝓕) D E₀) (D ∪ E₀) E₁ :=
      h₀₁.isCapMerge (hm.isWalledCapFamily hℓ) (mem_insert _ _) hE₁m hD₀₁
    have hlt₁ := ncard_levelsCaps_mergeCaps_lt hIY.caps.finite hm.mem_left hm.mem_right hm.ne hr
      (union_subset hD hE₀l)
    have hlt₂ := ncard_levelsCaps_mergeCaps_lt (hm.isWalledCapFamily hℓ).finite hm'.mem_left
      hm'.mem_right hm'.ne hr (union_subset (union_subset hD hE₀l) hE₁l)
    exact ⟨_, (hIY.merge hℓ hm).merge hℓ hm', hm'.isWalledLevelData hℓ hNm fun C' hC' =>
      hN₀₁ C' (hMN hC'), (hQY.mergeCaps hr (union_subset hD hE₀l)).mergeCaps hr
        (union_subset (union_subset hD hE₀l) hE₁l), by omega⟩
  have hF₁ : {E' | E' ∈ 𝓔 ∧ E' ⊆ D₁} ⊆ 𝓔 := sep_subset _ _
  have hF₂ : {E' | E' ∈ 𝓔 ∧ E' ⊆ D₂} ⊆ 𝓔 := sep_subset _ _
  have hM₁ : N.filter (fun C => C ⊆ D₁) ⊆ N := Finset.filter_subset _ _
  have hM₂ : N.filter (fun C => C ⊆ D₂) ⊆ N := Finset.filter_subset _ _
  have hb₁ := hbound D₁
  have hb₂ := hbound D₂
  -- the conclusion from reduced families on both sides
  have fin : ∀ 𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₁ ∪ D) 𝓔₁ →
      IsWalledLevelData (D₁ ∪ D) 𝓔₁ ℓ R (N.filter fun C => C ⊆ D₁) →
      IsWalledOffLevelDisjoint ℓ R 𝓔₁ →
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₂ ∪ D) 𝓔₂ →
      IsWalledLevelData (D₂ ∪ D) 𝓔₂ ℓ R (N.filter fun C => C ⊆ D₂) →
      IsWalledOffLevelDisjoint ℓ R 𝓔₂ →
      (levelsCaps 𝓔₁ ℓ R).ncard < L.ncard → (levelsCaps 𝓔₂ ℓ R).ncard < L.ncard →
      ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
        (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
        IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔₁ ∧
        N₁ ⊆ N ∧ (levelsCaps 𝓔₁ ℓ R).ncard < L.ncard ∧
        IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
        IsWalledOffLevelDisjoint ℓ R 𝓔₂ ∧
        N₂ ⊆ N ∧ (levelsCaps 𝓔₂ ℓ R).ncard < L.ncard ∧
        ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
          ∃ B, IsPLBallFilling 3 X B) :=
    fun 𝓔₁ 𝓔₂ hI₁' hN₁' hQ₁' hI₂' hN₂' hQ₂' hlt₁ hlt₂ =>
      ⟨_, _, 𝓔₁, 𝓔₂, _, _, hI₁', hN₁', hQ₁', hM₁, hlt₁, hI₂', hN₂', hQ₂', hM₂, hlt₂, hglue⟩
  have hQ₁ : IsWalledOffLevelDisjoint ℓ R (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ D₁}) :=
    hQ.insert_sep hr hD D₁
  have hQ₂ : IsWalledOffLevelDisjoint ℓ R (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ D₂}) :=
    hQ.insert_sep hr hD D₂
  rcases hcapside E₀ hE₀ with h0 | h0 <;> rcases hcapside E₁ hE₁ with h1 | h1
  · -- both on the first side
    obtain ⟨𝓔₁, hI₁', hN₁', hQ₁', hlt₁⟩ :=
      red2 _ _ _ hF₁ hI₁ hN₁ hQ₁ hM₁ ⟨hE₀, h0⟩ ⟨hE₁, h1⟩
    have := hpos₂ D₁ h0 h1
    exact fin 𝓔₁ _ hI₁' hN₁' hQ₁' hI₂ hN₂ hQ₂ (by omega) (by omega)
  · -- `E₀` on the first side, `E₁` on the second: they meet off `D`
    obtain ⟨z, ⟨hz0, hz1⟩, hzD⟩ := hmeet
    exact (hzD (hCD (hII ▸ (⟨h0 hz0, h1 hz1⟩ : z ∈ D₁ ∩ D₂)))).elim
  · -- `E₀` on the second side, `E₁` on the first: likewise
    obtain ⟨z, ⟨hz0, hz1⟩, hzD⟩ := hmeet
    exact (hzD (hCD (hII ▸ (⟨h1 hz1, h0 hz0⟩ : z ∈ D₁ ∩ D₂)))).elim
  · -- both on the second side
    obtain ⟨𝓔₂, hI₂', hN₂', hQ₂', hlt₂⟩ :=
      red2 _ _ _ hF₂ hI₂ hN₂ hQ₂ hM₂ ⟨hE₀, h0⟩ ⟨hE₁, h1⟩
    have := hpos₂ D₂ h0 h1
    exact fin _ 𝓔₂ hI₁ hN₁ hQ₁ hI₂' hN₂' hQ₂' (by omega) (by omega)

end HoleMerge

end FCT.Geometry
