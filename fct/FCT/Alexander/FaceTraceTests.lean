module

public import FCT.Alexander.FaceTrace

/-!
# Tests for the trace of a vertex star on the faces of a flat box

Checks for `FCT.Alexander.FaceTrace`: the planar convexity facts on a segment from the centre of
a ball, and steep edges crossing the face levels over the open square.
-/

open Set Metric

namespace FCT.Geometry.AlexanderTests

/-- The midpoint between the centre and a point of the unit sphere is inside. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c b : E}
    (hb : b ∈ closedBall c 1) : AffineMap.lineMap c b (1 / 2 : ℝ) ∈ ball c 1 :=
  lineMap_mem_ball_of_lt_one (mem_ball_self one_pos) hb (by norm_num) (by norm_num)

/-- A segment from the centre meets the sphere at most once. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c z q q' : E}
    (hq : q ∈ segment ℝ c z) (hq' : q' ∈ segment ℝ c z) (hqS : q ∈ sphere c 1)
    (hq'S : q' ∈ sphere c 1) : q = q' :=
  eq_of_mem_segment_sphere (mem_ball_self one_pos) hq hq' hqS hq'S

/-- The far end of a steep edge at the level `ℓ p + ρ` lies over the open square. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p v : Fin 3 → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hv : ∀ i : Fin 3, i ≠ 0 → |e v i - e p i| < |ℓ v - ℓ p|)
    (hvr : ℓ v = ℓ p + ρ) : chartTail e v ∈ ball (chartTail e p) ρ :=
  norm_chartTail_sub_lt hρ (by rw [add_sub_cancel_left, abs_of_pos hρ]) hv
    (right_mem_segment ℝ p v) hvr

end FCT.Geometry.AlexanderTests
