module

public import FCT.Alexander.NecklaceEnds

/-!
# Tests for the ends of the cap traces on the middle square

Checks for `FCT.Alexander.NecklaceEnds`: finite traces of segments on small box boundaries, and the
locally constant traces on preconnected sets.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- A polygon meets the boundary of a small box about any point in finitely many points. -/
example {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (l : List (Fin 3 → ℝ)) :
    ∃ ρ > 0, (polygonSet l ∩ e ⁻¹' sphere (e p) ρ).Finite := by
  obtain ⟨ρ, h, hρ⟩ := ((isSegmentUnion_polygonSet l).eventually_finite_inter_sphere (e := e)
    (p := p)).and self_mem_nhdsWithin |>.exists
  exact ⟨ρ, hρ, h⟩

/-- On a preconnected set, a set that is everywhere locally all or nothing is all or nothing. -/
example {Z Q : Set ℝ} (hZ : IsClopen Z) (hQ : IsPreconnected Q) : Q ⊆ Z ∨ Disjoint Q Z := by
  refine IsPreconnected.subset_or_disjoint_of_locally (Γ := univ) (V := ∅) (fun x _ => ?_) hQ
    (by simp)
  by_cases hx : x ∈ Z
  · exact ⟨Z, hZ.isOpen, hx, Or.inl fun y hy => hy.1⟩
  · exact ⟨Zᶜ, hZ.isClosed.isOpen_compl, hx, Or.inr disjoint_compl_left⟩

end FCT.Geometry.AlexanderTests
