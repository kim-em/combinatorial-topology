module

public import FCT.Alexander.FaceCrosscut

/-!
# Tests for the crosscuts of a square from a polygon

Checks for `FCT.Alexander.FaceCrosscut`: cyclic vertices are periodic, the lift of the plane to a
level inverts the plane coordinates, and a polygon missing the closed ball has no crosscut there.
-/

open Set Metric

namespace FCT.Geometry.AlexanderTests

/-- Cyclic vertices are periodic. -/
example (l : List (Fin 2 → ℝ)) (k : ℕ) :
    cyclicVertex l (k + 2 * l.length) = cyclicVertex l k := by
  rw [two_mul, ← add_assoc, cyclicVertex_add_length, cyclicVertex_add_length]

/-- The lift of the plane to a level and the plane coordinates are inverse. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x)
    (r : ℝ) (w : Fin 2 → ℝ) :
    ℓ (chartLift e r w) = r ∧ chartTail e (chartLift e r w) = w :=
  ⟨apply_chartLift he r w, chartTail_chartLift r w⟩

/-- A simple polygon missing a closed ball meets it in no point, as the union of its crosscuts. -/
example {l : List (Fin 2 → ℝ)} (hl : IsSimplePolygon l) {z : Fin 2 → ℝ} {ρ : ℝ}
    (hmiss : Disjoint (polygonSet l) (closedBall z ρ)) (hne : (polygonSet l).Nonempty) :
    ∃ l', IsSimplePolygon l' ∧ polygonSet l' = polygonSet l ∧
      ∃ (s : Finset ℕ) (x y : ℕ → Fin 2 → ℝ) (M : ℕ → List (Fin 2 → ℝ)),
        (∀ i ∈ s, IsCrosscut l' (sphere z ρ) (closedBall z ρ) (x i) (y i) (M i)) ∧
        (s : Set ℕ).PairwiseDisjoint (fun i => pathSet (x i :: (M i ++ [y i]))) ∧
        ⋃ i ∈ s, pathSet (x i :: (M i ++ [y i])) = ∅ := by
  have hS : polygonSet l ∩ sphere z ρ = ∅ :=
    Set.eq_empty_of_forall_notMem fun c hc =>
      Set.disjoint_left.1 hmiss hc.1 (sphere_subset_closedBall hc.2)
  obtain ⟨q, hq⟩ := hne
  have h := hl.exists_crosscuts_closedBall (z := z) (ρ := ρ) (by rw [hS]; exact finite_empty)
    (fun c hc => by rw [hS] at hc; exact absurd hc (notMem_empty c))
    (fun c hc => by rw [hS] at hc; exact absurd hc (notMem_empty c))
    (fun h => Set.disjoint_left.1 hmiss hq (ball_subset_closedBall (h hq)))
  rwa [Set.disjoint_iff_inter_eq_empty.1 hmiss] at h

end FCT.Geometry.AlexanderTests
