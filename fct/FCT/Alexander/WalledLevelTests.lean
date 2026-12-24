module

public import FCT.Alexander.WalledLevel

/-!
# Tests for walled level data at the faces of the flat box

Checks for `FCT.Alexander.WalledLevel`: the unit square of the plane is the standard planar
disk, the faces of the box have the boundary square as rim, and level data combine.
-/

open Set Metric

namespace FCT.Geometry.AlexanderTests

/-- The unit square filling is the standard one. -/
example : IsPLBallFilling 2 (diskBoundary 2) (closedDisk 2) :=
  isPLBallFilling_closedBall_two 0 one_pos

/-- The faces of the box are planar PL disks with the boundary square as rim. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x)
    {p : Fin 3 → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Ψ : PLHomeo (e ⁻¹' closedBall (e p) ρ ∩ {x | ℓ x = ℓ p + ρ}) (closedDisk 2),
      chartRim Ψ = {x | ℓ x = ℓ p + ρ ∧ chartTail e x ∈ sphere (chartTail e p) ρ} := by
  have h := preimage_closedBall_inter_level (p := p) (r := ℓ p + ρ) he
    (by rw [add_sub_cancel_left, abs_of_pos hρ])
  rw [h]
  exact ⟨PLHomeo.boxFace he hρ _, chartRim_boxFace he hρ _⟩

/-- Level data at disjoint sets of levels combine, and the curve count adds up. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    {R₁ R₂ : Finset ℝ} {N₁ N₂ : Finset (Set (Fin 3 → ℝ))} [DecidableEq (Set (Fin 3 → ℝ))]
    (h₁ : IsWalledLevelData X 𝓔 ℓ R₁ N₁) (h₂ : IsWalledLevelData X 𝓔 ℓ R₂ N₂)
    (hR : Disjoint R₁ R₂) :
    IsWalledLevelData X 𝓔 ℓ (R₁ ∪ R₂) (N₁ ∪ N₂) ∧ (N₁ ∪ N₂).card ≤ N₁.card + N₂.card :=
  ⟨h₁.union h₂ hR, Finset.card_union_le _ _⟩

end FCT.Geometry.AlexanderTests
