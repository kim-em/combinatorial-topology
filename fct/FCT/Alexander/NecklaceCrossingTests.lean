module

public import FCT.Alexander.NecklaceCrossing

/-!
# Tests for the local structure at a petal crossing

Checks for `FCT.Alexander.NecklaceCrossing`: transversality at a wall coordinate, and the plane of
the sphere near a point off the caps.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- On the line through `p` and `q`, the point `q` is the only one at the wall coordinate of `q`;
so the plane meets the wall on the level only at `q`. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p q u : Fin 3 → ℝ} {f : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hfq : f q = f p) (hql : ℓ q = ℓ p)
    (hline : ∀ x : Fin 3 → ℝ, ℓ x = ℓ p → f x = f p → ∃ t : ℝ, x = AffineMap.lineMap p q t)
    (ψ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hψp : ψ p = 0) (hψq : ψ q ≠ 0) (hul : ℓ u = ℓ p)
    (hψu : ψ u = ψ q) (huq : u ≠ q) : f u ≠ f p :=
  apply_ne_of_wall isOpen_univ (mem_univ q) hfq hql (fun x _ => hline x) ψ hψp hψq hul hψu huq

/-- Near a point of a relaxed thin piece off the caps and close to `p`, the piece is a plane through
`q`. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hKf : K₀.faces.Finite) (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3)
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) {q : Fin 3 → ℝ} (hqS : q ∈ S)
    (hql : ℓ q = ℓ p) (hqp : q ≠ p) (hqA : q ∉ levelCaps 𝓔 ℓ p)
    (hfar : ∀ σ ∈ K₀.faces, p ∉ σ → q ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ))) :
    ∃ (f : (Fin 3 → ℝ) →L[ℝ] ℝ) (O : Set (Fin 3 → ℝ)), f ≠ 0 ∧ IsOpen O ∧ q ∈ O ∧
      S ∩ O = {x | f x = f q} ∩ O := by
  obtain ⟨f, O, hf, hO, hqO, hfq, hSO, -⟩ := hI.exists_plane_nbhd hKf hdim hqS hql hqp hqA hfar
  exact ⟨f, O, hf, hO, hqO, by rw [hfq]; exact hSO⟩

end FCT.Geometry.AlexanderTests
