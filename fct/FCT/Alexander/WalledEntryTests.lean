module

public import FCT.Alexander.WalledEntry

/-!
# Tests for generic flat box charts

Checks for `FCT.Alexander.WalledEntry`: generic flat box charts exist, are flat box charts, and
keep the star of `p` off the vertical edges of the boxes and its level rays off the diagonals.
-/

open Set

namespace FCT.Geometry.AlexanderTests

/-- Generic flat box charts exist for a finite complex of dimension at most two. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} (hKf : K₀.faces.Finite) (hℓ : ℓ ≠ 0)
    (hne : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v ≠ ℓ p)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) :
    ∃ e, IsFlatBoxChart K₀ ℓ p e ∧ IsGenericFlatBoxChart K₀ ℓ p e :=
  let ⟨e, he⟩ := exists_isGenericFlatBoxChart hKf hℓ hne hdim
  ⟨e, he.toIsFlatBoxChart, he⟩

/-- In a generic flat box chart, a point of the star on a vertical edge of a box is impossible:
it would be steeper than the box is high. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : IsGenericFlatBoxChart K₀ ℓ p e)
    {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K₀.faces) (hpσ : p ∈ σ) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) {ρ : ℝ} (hρ : 0 < ρ)
    (h₁ : |e x 1 - e p 1| = ρ) (h₂ : |e x 2 - e p 2| = ρ) (h₀ : |ℓ x - ℓ p| ≤ ρ) : False :=
  (he.lt_of_corner hσ hpσ hx hρ h₁ h₂).not_ge h₀

/-- In a generic flat box chart, the rays of the star in the level of `p` avoid the diagonals. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : IsGenericFlatBoxChart K₀ ℓ p e)
    {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K₀.faces) (hpσ : p ∈ σ) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) (hxp : x ≠ p) (hxl : ℓ x = ℓ p) :
    |e x 1 - e p 1| ≠ |e x 2 - e p 2| :=
  he.abs_ne_of_level hσ hpσ hx hxp hxl

end FCT.Geometry.AlexanderTests
