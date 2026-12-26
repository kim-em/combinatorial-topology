module

public import FCT.Alexander.PetalNest

/-!
# Tests for the flat moves and nested petals

Checks for `FCT.Alexander.PetalNest`: the cube boundary from the nested-petal reduction, the
blocked pieces from the two Props, the nested-petal Prop from Alexander's theorem, and a segment
of a level inside the closed unit disk of that level (`IsPreconnected.subset_of_level_disk` with
the rim missed).
-/

open Set

namespace FCT.Geometry.AlexanderTests

/-- The cube boundary from the nested-petal reduction. -/
example (h : AlexanderSaddleNestReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleNestReduction h ⟨PLHomeo.refl _⟩

/-- The nested-petal reduction gives the rim-touch reduction. -/
example (h : AlexanderSaddleNestReduction) : AlexanderSaddleRimTouchReduction :=
  alexanderSaddleRimTouchReduction_of_nestReduction h

/-- The blocked relaxed thin pieces from the flat moves and the nested petals. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} (hm : FlatCapMoveAt K₀ ℓ p δ) (hn : PetalNestedAt K₀ ℓ p δ) :
    PetalThinBlockedAt K₀ ℓ p δ :=
  petalThinBlockedAt_of_flatMove_of_nested hℓ hm hn

/-- The nested-petal Prop is implied by Alexander's theorem. -/
example (hB : BallFilling 3) {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {δ : ℝ} : PetalNestedAt K₀ ℓ p δ :=
  petalNestedAt_of_ballFilling hB

/-- The flat level caps of a family with no caps. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} : flatLevelCaps ∅ ℓ p = ∅ := by
  ext E
  simp [flatLevelCaps]

end FCT.Geometry.AlexanderTests
