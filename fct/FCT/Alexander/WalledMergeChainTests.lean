module

public import FCT.Alexander.WalledMergeChain

/-!
# Tests for iterated cap merging and hole compressions

Checks for `FCT.Alexander.WalledMergeChain`: a cap family (pairwise disjoint caps) is a merge
chain without contact points; two caps meeting in an arc form a merge chain (the star with one
satellite); a pairwise disjoint family stays a merge chain after adding a cap meeting each of its
caps at most in an arc; and the two pieces of a hole compression have together at most two caps
more than the piece.
-/

@[expose] public section

open Set

namespace FCT.Geometry.AlexanderTests

open FCT.Geometry

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- A cap family is a merge chain, and its caps have no contact points. -/
example (h : IsCapFamily ℓ H S 𝓔) : IsMergeChain ℓ H S 𝓔 ∧ capContact 𝓔 = ∅ := by
  refine ⟨.disjoint h.isWalledCapFamily h.disjoint, eq_empty_of_forall_notMem ?_⟩
  rintro z ⟨F, hF, F', hF', hne, hz, hz'⟩
  exact Set.disjoint_left.1 (h.disjoint hF hF' hne) hz hz'

/-- **Two caps meeting in an arc form a merge chain** (`isMergeChain_insert` with one satellite). -/
example (hℓ : ℓ ≠ 0) {E₀ E : Set (Fin 3 → ℝ)} (h : IsWalledCapFamily ℓ H S {E₀, E})
    (hne : E₀ ≠ E) (hpc : IsPreconnected (E₀ ∩ E)) (hnt : (E₀ ∩ E).Nontrivial)
    (h₀ : ∀ Ψ : PLHomeo E₀ (closedDisk 2), E₀ ∩ E ≠ chartRim Ψ)
    (h₁ : ∀ Ψ : PLHomeo E (closedDisk 2), E₀ ∩ E ≠ chartRim Ψ) :
    IsMergeChain ℓ H S {E₀, E} := by
  refine isMergeChain_insert hℓ h (fun h' => hne (mem_singleton_iff.1 h')) (by simp)
    fun F hF _ => ?_
  rw [mem_singleton_iff.1 hF]
  exact ⟨hpc, hnt, h₀, h₁⟩

/-- Two caps meeting in an arc form a merge chain, also through the definition: one merge leaves a
single cap. -/
example (hℓ : ℓ ≠ 0) {E₁ E₂ : Set (Fin 3 → ℝ)} (hm : IsCapMerge ℓ H S {E₁, E₂} E₁ E₂) :
    IsMergeChain ℓ H S {E₁, E₂} := by
  refine .merge hm (.disjoint (hm.isWalledCapFamily hℓ) ?_)
  have : mergeCaps {E₁, E₂} E₁ E₂ = {E₁ ∪ E₂} := by
    unfold mergeCaps
    rw [sdiff_self, insert_empty_eq]
  rw [this]
  exact pairwiseDisjoint_singleton _ _

/-- A cap meeting no cap of a cap family gives a merge chain without merging. -/
example (hℓ : ℓ ≠ 0) {E₀ : Set (Fin 3 → ℝ)} {𝓕 : Set (Set (Fin 3 → ℝ))}
    (h : IsWalledCapFamily ℓ H S (insert E₀ 𝓕)) (hE₀ : E₀ ∉ 𝓕) (hd : 𝓕.PairwiseDisjoint id)
    (hmiss : ∀ E ∈ 𝓕, E₀ ∩ E = ∅) : IsMergeChain ℓ H S (insert E₀ 𝓕) :=
  isMergeChain_insert hℓ h hE₀ hd fun E hE hne => by
    rw [hmiss E hE] at hne
    exact (not_nonempty_empty hne).elim

/-- **The pieces of a hole compression** have together at most two caps more than the piece. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {δ a b : ℝ}
    {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ} (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    {r : ℝ} (hr : r ∈ R) {D : Set (Fin 3 → ℝ)} (Ψ : PLHomeo D (closedDisk 2))
    (hD : D ⊆ {x | ℓ x = r}) (hCX : chartRim Ψ ⊆ X) (hcap : ∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ)
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ') :
    ∃ D₁ D₂ : Set (Fin 3 → ℝ),
      (insert D (capsOn 𝓔 D₁)).ncard + (insert D (capsOn 𝓔 D₂)).ncard ≤ 𝓔.ncard + 2 := by
  obtain ⟨D₁, D₂, -, -, -, -, -, -, hle, -⟩ :=
    exists_walled_hole_step hℓ hI hN hr Ψ hD hCX hcap hrim
  have h₁ := ncard_insert_le D (capsOn 𝓔 D₁)
  have h₂ := ncard_insert_le D (capsOn 𝓔 D₂)
  exact ⟨D₁, D₂, by omega⟩

end FCT.Geometry.AlexanderTests
