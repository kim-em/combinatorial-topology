module

public import FCT.Alexander.WalledMergeChain

/-!
# Merge chains level by level

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the localized
base pieces of the walled induction (`WalledSlabBaseAt`, `FCT.Alexander.WalledHole`). The inner
base pieces bound balls once their caps form a merge chain
(`IsWalledPieceInput.exists_isPLBallFilling_of_transverse`). Caps at different levels are
disjoint, so a merge chain can be built one level at a time (W3 brief §47c, item 4).

* `mergeCaps_union_of_notMem`: merging two caps of `𝓔₁` in `𝓔₁ ∪ 𝓔₂` is merging them in `𝓔₁`.
* **`IsMergeChain.union`**: the union of two merge chains whose caps pairwise miss each other is
  a merge chain (when it is a walled cap family).
* **`isMergeChain_of_levels`**: a walled cap family whose caps at each height form a merge chain
  is a merge chain.
* `isMergeChain_of_levels_insert`: in particular, if at each height the caps form a star
  (`isMergeChain_insert`) or are pairwise disjoint.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

section Union

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ))} {E₁ E₂ : Set (Fin 3 → ℝ)}

/-- Merging two caps not in `𝓔₂` commutes with adding `𝓔₂`. -/
theorem mergeCaps_union_of_notMem (h₁ : E₁ ∉ 𝓔₂) (h₂ : E₂ ∉ 𝓔₂) :
    mergeCaps (𝓔₁ ∪ 𝓔₂) E₁ E₂ = mergeCaps 𝓔₁ E₁ E₂ ∪ 𝓔₂ := by
  ext F
  simp only [mergeCaps, mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]
  constructor
  · rintro (h | ⟨h | h, hF⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h, hF⟩)
    · exact Or.inr h
  · rintro ((h | ⟨h, hF⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h, hF⟩
    · refine Or.inr ⟨Or.inr h, ?_⟩
      rintro (rfl | rfl)
      · exact h₁ h
      · exact h₂ h

/-- A cap of a walled family is not disjoint from itself. -/
theorem IsWalledCapFamily.not_disjoint_self {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hf : IsWalledCapFamily ℓ H S 𝓔) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔) : ¬ Disjoint E E := by
  intro h
  obtain ⟨Ψ⟩ := hf.disk E hE
  obtain ⟨z, hz⟩ := chartRim_nonempty Ψ
  exact Set.disjoint_left.1 h (chartRim_subset Ψ hz) (chartRim_subset Ψ hz)

variable (hℓ : ℓ ≠ 0)
include hℓ

/-- The union of a pairwise disjoint family with a merge chain whose caps it misses is a merge
chain. -/
theorem IsMergeChain.union_of_pairwiseDisjoint (h₂ : IsMergeChain ℓ H S 𝓔₂) :
    ∀ {𝓔₁ : Set (Set (Fin 3 → ℝ))}, IsWalledCapFamily ℓ H S (𝓔₁ ∪ 𝓔₂) →
      𝓔₁.PairwiseDisjoint id → (∀ E ∈ 𝓔₁, ∀ E' ∈ 𝓔₂, Disjoint E E') →
      IsMergeChain ℓ H S (𝓔₁ ∪ 𝓔₂) := by
  induction h₂ with
  | @disjoint 𝓔₂ _ hd₂ =>
    intro 𝓔₁ hf hd₁ hx
    exact .disjoint hf (hd₁.union hd₂ fun E hE E' hE' _ => hx E hE E' hE')
  | @merge 𝓔₂ F₁ F₂ hm _ ih =>
    intro 𝓔₁ hf hd₁ hx
    have hn : ∀ F ∈ 𝓔₂, F ∉ 𝓔₁ := fun F hF hF₁ =>
      hf.not_disjoint_self (Or.inr hF) (hx F hF₁ F hF)
    have hm' : IsCapMerge ℓ H S (𝓔₁ ∪ 𝓔₂) F₁ F₂ :=
      ⟨hf, Or.inr hm.mem_left, Or.inr hm.mem_right, hm.ne, hm.preconnected, hm.nontrivial,
        hm.ne_left, hm.ne_right⟩
    have heq : mergeCaps (𝓔₁ ∪ 𝓔₂) F₁ F₂ = 𝓔₁ ∪ mergeCaps 𝓔₂ F₁ F₂ := by
      rw [union_comm, mergeCaps_union_of_notMem (hn F₁ hm.mem_left) (hn F₂ hm.mem_right),
        union_comm]
    refine .merge hm' ?_
    have hf' := hm'.isWalledCapFamily hℓ
    rw [heq] at hf' ⊢
    refine ih hf' hd₁ fun E hE E' hE' => ?_
    rcases hE' with rfl | ⟨hE', -⟩
    · exact Set.disjoint_union_right.2 ⟨hx E hE _ hm.mem_left, hx E hE _ hm.mem_right⟩
    · exact hx E hE E' hE'

/-- **The union of two merge chains whose caps miss each other is a merge chain.** -/
theorem IsMergeChain.union (h₁ : IsMergeChain ℓ H S 𝓔₁) (h₂ : IsMergeChain ℓ H S 𝓔₂)
    (hf : IsWalledCapFamily ℓ H S (𝓔₁ ∪ 𝓔₂)) (hx : ∀ E ∈ 𝓔₁, ∀ E' ∈ 𝓔₂, Disjoint E E') :
    IsMergeChain ℓ H S (𝓔₁ ∪ 𝓔₂) := by
  induction h₁ with
  | @disjoint 𝓔₁ _ hd₁ => exact h₂.union_of_pairwiseDisjoint hℓ hf hd₁ hx
  | @merge 𝓔₁ F₁ F₂ hm _ ih =>
    have hn : ∀ F ∈ 𝓔₁, F ∉ 𝓔₂ := fun F hF hF₂ =>
      hf.not_disjoint_self (Or.inl hF) (hx F hF F hF₂)
    have hm' : IsCapMerge ℓ H S (𝓔₁ ∪ 𝓔₂) F₁ F₂ :=
      ⟨hf, Or.inl hm.mem_left, Or.inl hm.mem_right, hm.ne, hm.preconnected, hm.nontrivial,
        hm.ne_left, hm.ne_right⟩
    refine .merge hm' ?_
    have hf' := hm'.isWalledCapFamily hℓ
    rw [mergeCaps_union_of_notMem (hn F₁ hm.mem_left) (hn F₂ hm.mem_right)] at hf' ⊢
    refine ih hf' fun E hE E' hE' => ?_
    rcases hE with rfl | ⟨hE, -⟩
    · exact Set.disjoint_union_left.2 ⟨hx _ hm.mem_left E' hE', hx _ hm.mem_right E' hE'⟩
    · exact hx E hE E' hE'

end Union

section Levels

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- A subfamily of a walled cap family is a walled cap family. -/
theorem IsWalledCapFamily.subfamily (hf : IsWalledCapFamily ℓ H S 𝓔)
    {𝓕 : Set (Set (Fin 3 → ℝ))} (h : 𝓕 ⊆ 𝓔) : IsWalledCapFamily ℓ H S 𝓕 :=
  ⟨hf.finite.subset h, fun E hE => hf.subset E (h hE), fun E hE => hf.level E (h hE),
    fun E hE => hf.disk E (h hE), hf.touch.mono h⟩

/-- **Merge chains level by level.** A walled cap family whose caps at each height of `H` form a
merge chain is a merge chain: caps at different heights are disjoint, so the chains of the heights
combine (`IsMergeChain.union`, by induction on the heights). -/
theorem isMergeChain_of_levels (hℓ : ℓ ≠ 0) (hf : IsWalledCapFamily ℓ H S 𝓔)
    (h : ∀ r ∈ H, IsMergeChain ℓ H S {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}) :
    IsMergeChain ℓ H S 𝓔 := by
  classical
  suffices key : ∀ H' : Finset ℝ, H' ⊆ H →
      IsMergeChain ℓ H S {E | E ∈ 𝓔 ∧ ∃ r ∈ H', E ⊆ {x | ℓ x = r}} by
    have heq : {E | E ∈ 𝓔 ∧ ∃ r ∈ H, E ⊆ {x | ℓ x = r}} = 𝓔 :=
      Subset.antisymm (fun E hE => hE.1) fun E hE => ⟨hE, hf.level E hE⟩
    simpa [heq] using key H subset_rfl
  intro H'
  induction H' using Finset.induction_on with
  | empty =>
    intro _
    refine .disjoint (hf.subfamily fun E hE => hE.1) ?_
    rintro E ⟨-, r, hr, -⟩
    simp at hr
  | @insert r H' hr ih =>
    intro hH
    have heq : {E | E ∈ 𝓔 ∧ ∃ r' ∈ insert r H', E ⊆ {x | ℓ x = r'}} =
        {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} ∪ {E | E ∈ 𝓔 ∧ ∃ r' ∈ H', E ⊆ {x | ℓ x = r'}} := by
      ext E
      simp only [Finset.mem_insert, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨hE, r', hr' | hr', hEr⟩
        · exact Or.inl ⟨hE, hr' ▸ hEr⟩
        · exact Or.inr ⟨hE, r', hr', hEr⟩
      · rintro (⟨hE, hEr⟩ | ⟨hE, r', hr', hEr⟩)
        · exact ⟨hE, r, Or.inl rfl, hEr⟩
        · exact ⟨hE, r', Or.inr hr', hEr⟩
    rw [heq]
    refine (h r (hH (Finset.mem_insert_self _ _))).union hℓ
      (ih ((Finset.subset_insert _ _).trans hH))
      (hf.subfamily fun E hE => hE.elim (fun h => h.1) fun h => h.1) ?_
    rintro E ⟨-, hEr⟩ E' ⟨-, r', hr', hEr'⟩
    have hne : r ≠ r' := fun h => hr (h ▸ hr')
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    exact (Set.mem_ofPred_eq.mp (hEr hz)).symm.trans (Set.mem_ofPred_eq.mp (hEr' hz'))

/-- **Merge chains from stars level by level.** If at each height of `H` the caps either are
pairwise disjoint or form a star around one of them (`isMergeChain_insert`: the others pairwise
disjoint, each meeting the centre at most in an arc that is a proper part of both rims), the family
is a merge chain. -/
theorem isMergeChain_of_levels_insert (hℓ : ℓ ≠ 0) (hf : IsWalledCapFamily ℓ H S 𝓔)
    (h : ∀ r ∈ H, {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}.PairwiseDisjoint id ∨
      ∃ E₀ ∈ 𝓔, E₀ ⊆ {x | ℓ x = r} ∧
        ({E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} \ {E₀}).PairwiseDisjoint id ∧
        ∀ E ∈ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} \ {E₀}, (E₀ ∩ E).Nonempty →
          IsPreconnected (E₀ ∩ E) ∧ (E₀ ∩ E).Nontrivial ∧
          (∀ Ψ : PLHomeo E₀ (closedDisk 2), E₀ ∩ E ≠ chartRim Ψ) ∧
          ∀ Ψ : PLHomeo E (closedDisk 2), E₀ ∩ E ≠ chartRim Ψ) :
    IsMergeChain ℓ H S 𝓔 := by
  refine isMergeChain_of_levels hℓ hf fun r hr => ?_
  have hsub : IsWalledCapFamily ℓ H S {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} :=
    hf.subfamily fun E hE => hE.1
  rcases h r hr with hd | ⟨E₀, hE₀, hE₀r, hd, harc⟩
  · exact .disjoint hsub hd
  · have heq : insert E₀ ({E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} \ {E₀}) =
        {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} := insert_sdiff_self_of_mem ⟨hE₀, hE₀r⟩
    have := isMergeChain_insert hℓ (heq.symm ▸ hsub)
      (fun (h : E₀ ∈ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} \ {E₀}) => h.2 (mem_singleton E₀)) hd harc
    rwa [heq] at this

end Levels

end FCT.Geometry
