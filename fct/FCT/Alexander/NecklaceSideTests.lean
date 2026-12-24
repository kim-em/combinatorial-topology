module

public import FCT.Alexander.NecklaceSide

/-!
# Tests for the collar side of a cap arc

Checks for `FCT.Alexander.NecklaceSide`: the vertical collar vector of the middle square, and the
collar side of a single point of the cut in the abstract form.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- The collar vector for `ℓ' = -ℓ` points up and moves the middle square along the box boundary. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {ρ : ℝ}
    (he : ∀ x, e x 0 = ℓ x) :
    ∃ v : Fin 3 → ℝ, 0 < ℓ v ∧ ∀ w ∈ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p},
      w + (ρ / 2) • v ∈ e ⁻¹' sphere (e p) ρ ∨ ρ ≤ 0 := by
  obtain ⟨v, hv, hU⟩ := exists_collar_vector (p := p) (ρ := ρ) he (ℓ' := -ℓ) (Or.inr rfl)
  refine ⟨v, by simpa using hv, fun w hw => ?_⟩
  by_cases hρ : 0 < ρ
  · exact Or.inl (hU w hw (ρ / 2) (by positivity) (by linarith))
  · exact Or.inr (not_lt.1 hρ)

/-- The abstract collar side, for an arc that is a single point: the collar and the gap segments
at the point lie in one disk. -/
example {D₁ D₂ T Γ : Set (Fin 3 → ℝ)} (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) (hII : D₁ ∩ D₂ = T) (hΓU : Γ ⊆ D₁ ∪ D₂) {v : Fin 3 → ℝ}
    (hΓ : ∀ w ∈ Γ, ∀ t : ℝ, 0 < t → t < 1 → w + t • v ∈ D₁ ∪ D₂) (ψ : (Fin 3 → ℝ) →L[ℝ] ℝ) {c : ℝ}
    (hΓc : ∀ w ∈ Γ, ψ w = c) (hv : ψ v < 0) {j u u' : Fin 3 → ℝ} (hj : j ∈ Γ)
    (hloc : ∀ᶠ x in 𝓝 j, x ∈ T → c ≤ ψ x) (hu : openSegment ℝ j u ⊆ Γ \ T)
    (hu' : openSegment ℝ j u' ⊆ Γ \ T) :
    (segment ℝ j u ⊆ D₁ ∧ segment ℝ j u' ⊆ D₁) ∨ (segment ℝ j u ⊆ D₂ ∧ segment ℝ j u' ⊆ D₂) := by
  obtain ⟨D, hD, -, hseg⟩ := exists_collar_side d₁ d₂ hII hΓU one_pos hΓ ψ hΓc hv
    (singleton_subset_iff.2 hj) isCompact_singleton isPreconnected_singleton
    (singleton_nonempty j) fun z hz => (mem_singleton_iff.1 hz) ▸ hloc
  rcases hD with rfl | rfl
  · exact Or.inl ⟨hseg j rfl u hu, hseg j rfl u' hu'⟩
  · exact Or.inr ⟨hseg j rfl u hu, hseg j rfl u' hu'⟩

end FCT.Geometry.AlexanderTests
