module

public import FCT.Alexander.NecklaceSlice

/-!
# Tests for the slice of the excised sphere at the vertex level

Checks for `FCT.Alexander.NecklaceSlice`: the excised slice, and the finiteness of the petal
crossings on the middle square for small boxes.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- The excised sphere at the vertex level is the slice off the open box and the trace of `D₁`. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {ρ : ℝ}
    {S D₁ : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hx : x ∈ D₁) (hxl : ℓ x = ℓ p) :
    x ∈ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) ∩ {x | ℓ x = ℓ p} := by
  rw [excised_inter_vertexLevel]
  exact Or.inr ⟨hx, hxl⟩

/-- For small boxes, the sphere meets the middle square off the caps in finitely many points. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    {S A : Set (Fin 3 → ℝ)} {L P : Finset (List (Fin 3 → ℝ))}
    (hD : IsVertexLevelData S A ℓ p L P) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ((S ∩ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ A).Finite := by
  filter_upwards [hD.eventually_trace (e := e)] with ρ ⟨C, hC, hEq, _⟩
  rw [hEq]
  exact hC.subset fun x ⟨hx, hxA⟩ => hx.resolve_left fun h => hxA h.1

end FCT.Geometry.AlexanderTests
