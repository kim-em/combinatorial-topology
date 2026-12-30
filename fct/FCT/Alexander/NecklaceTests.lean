module

public import FCT.Alexander.Necklace

/-!
# Tests for the tools for the necklaces

Checks for `FCT.Alexander.Necklace`: two pieces near a point of the cut are not on the same side,
the edges of a chain of two paths, and a simple polygon through the centre of a small box crosses
the box boundary in finitely many points.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- Two nonempty pieces covering the boundary off the cut near a point of the cut do not both lie
in `D₁`. -/
example {D₁ D₂ T A B O : Set (Fin 3 → ℝ)} (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) (h₁ : chartRim d₁ = T) (h₂ : chartRim d₂ = T)
    (hII : D₁ ∩ D₂ = T) {q : Fin 3 → ℝ} (hq : q ∈ T) (hO : IsOpen O) (hqO : q ∈ O)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAs : A ⊆ (D₁ ∪ D₂) \ T)
    (hBs : B ⊆ (D₁ ∪ D₂) \ T) (hcov : O ∩ ((D₁ ∪ D₂) \ T) ⊆ A ∪ B) {a b : Fin 3 → ℝ}
    (ha : a ∈ A) (hb : b ∈ B) : ¬ (A ⊆ D₁ ∧ B ⊆ D₁) := by
  rintro ⟨hA₁, hB₁⟩
  rcases subset_and_subset_or_of_mem_rim d₁ d₂ h₁ h₂ hII hq hO hqO hA hB hAs hBs hcov with
    ⟨-, hB₂⟩ | ⟨hA₂, -⟩
  · exact (hBs hb).2 (hII ▸ ⟨hB₁ hb, hB₂ hb⟩)
  · exact (hAs ha).2 (hII ▸ ⟨hA₁ ha, hA₂ ha⟩)

/-- The edges of a chain of two paths are the edges of the two paths. -/
example {E : Type*} (x : ℕ → E) (m : ℕ → List E) :
    pathEdges (((List.range 2).flatMap fun j => x j :: m j) ++ [x 2]) =
      pathEdges (x 0 :: (m 0 ++ [x 1])) ++ pathEdges (x 1 :: (m 1 ++ [x 2])) := by
  rw [pathEdges_flatMap_range]
  simp [List.range_succ]

/-- A simple polygon through the centre of a small box crosses the box boundary in finitely many
points. -/
example {l : List (Fin 3 → ℝ)} (h : IsSimplePolygon l) {p : Fin 3 → ℝ}
    (hp : p ∈ polygonSet l) (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (polygonSet l ∩ e ⁻¹' sphere (e p) ρ).Finite := by
  filter_upwards [h.eventually_box_arc hp e] with ρ ⟨c, a, M, _, _, h3, _⟩
  rw [h3]
  exact (finite_singleton a).insert c

end FCT.Geometry.AlexanderTests
