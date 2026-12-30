module

public import FCT.Alexander.FlatMove

/-!
# Tests for the flat moves

Checks for `FCT.Alexander.FlatMove`: the cube boundary from the petal-nest reduction, the
nested-petal reduction from it, the flat moves at every vertex of a PL sphere, and the blocked
pieces from the nested petals alone.
-/

open Set

namespace FCT.Geometry.AlexanderTests

/-- The cube boundary from the petal-nest reduction. -/
example (h : AlexanderSaddlePetalNestReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddlePetalNestReduction h ⟨PLHomeo.refl _⟩

/-- The petal-nest reduction gives the nested-petal reduction. -/
example (h : AlexanderSaddlePetalNestReduction) : AlexanderSaddleNestReduction :=
  alexanderSaddleNestReduction_of_petalNestReduction h

/-- The flat moves hold at every vertex, for every radius. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) (δ : ℝ) : FlatCapMoveAt K₀ ℓ p δ :=
  flatCapMoveAt hK₀f hK₀ hℓ hp

/-- The blocked relaxed thin pieces from the nested petals alone. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {δ : ℝ} (hn : PetalNestedAt K₀ ℓ p δ) :
    PetalThinBlockedAt K₀ ℓ p δ :=
  petalThinBlockedAt_of_flatMove_of_nested hℓ (flatCapMoveAt hK₀f hK₀ hℓ hp) hn

end FCT.Geometry.AlexanderTests
