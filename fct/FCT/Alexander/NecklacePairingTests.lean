module

public import FCT.Alexander.NecklacePairing

/-!
# Tests for the necklaces at the level of the vertex

Checks for `FCT.Alexander.NecklacePairing`: the walled level data at `ℓ p` at one radius, and the
box boundary on the rims of the caps minus the box.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- The necklace level data at some positive radius. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
    {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (hℓ : ℓ ≠ 0) (hKf : K₀.faces.Finite)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) (he : IsGenericFlatBoxChart K₀ ℓ p e)
    (hpK : p ∈ K₀.vertices) :
    ∃ ρ > 0, ∀ {D₁ D₂ : Set (Fin 3 → ℝ)} (d₁ : PLHomeo D₁ (closedDisk 2))
      (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' sphere (e p) ρ →
      chartRim d₂ = S ∩ e ⁻¹' sphere (e p) ρ →
      D₁ ∪ D₂ = e ⁻¹' sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' sphere (e p) ρ →
      ∃ N : Finset (Set (Fin 3 → ℝ)),
        IsWalledLevelData ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁)
          ((fun E => E \ e ⁻¹' ball (e p) ρ) '' {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}}) ℓ {ℓ p} N := by
  obtain ⟨ρ, h, hρ⟩ := ((hI.eventually_vertex_levelData hℓ hKf hdim hD he hpK).and
    self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ, h⟩

/-- A planar PL disk of the level of `p` with no point in the open box is its own cap minus the
box, and its points on the box boundary are on its rim. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {ρ : ℝ}
    (hℓ : ℓ ≠ 0) (hρ : 0 < ρ) {E : Set (Fin 3 → ℝ)} (hE : E ⊆ {x | ℓ x = ℓ p})
    (Ψ : PLHomeo (E \ e ⁻¹' ball (e p) ρ) (closedDisk 2)) :
    E ∩ e ⁻¹' sphere (e p) ρ ⊆ chartRim Ψ := fun _ hx =>
  mem_chartRim_sdiff_ball hℓ hρ hE Ψ hx.1 hx.2

end FCT.Geometry.AlexanderTests
