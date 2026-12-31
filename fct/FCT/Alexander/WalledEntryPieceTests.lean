module

public import FCT.Alexander.WalledEntryPiece

/-!
# Tests for the entry step of the walled induction

Checks for `FCT.Alexander.WalledEntryPiece`: the flat-box nested petals and Alexander's theorem
from the blocked walled pieces, and the walled saddle reduction from Alexander's theorem.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- The flat-box nested petals follow from Alexander's theorem through the walled induction. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} (hB : BallFilling 3)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hpK : p ∈ K₀.vertices) :
    PetalNestFlatBoxAt K₀ ℓ p δ :=
  petalNestFlatBoxAt_of_petalWalledBlockedAt hK₀ hpK (petalWalledBlockedAt_of_ballFilling hB)

/-- The walled saddle reduction is equivalent to Alexander's theorem. -/
example : AlexanderSaddleWalledReduction ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_saddleWalledReduction, alexanderSaddleWalledReduction_of_ballFilling⟩

/-- The open box is the interior of the box. -/
example {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ} :
    interior (e ⁻¹' closedBall (e p) 1) = e ⁻¹' ball (e p) 1 :=
  interior_preimage_closedBall one_pos

end FCT.Geometry.AlexanderTests
