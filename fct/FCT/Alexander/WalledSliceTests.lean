module

public import FCT.Alexander.WalledSlice

/-!
# Tests for the slice circles of a relaxed thin piece

Checks for `FCT.Alexander.WalledSlice`: the local slice theorem contains the slice theorem for a
locally planar complex (take the whole space as the open set), and the slice circles of a relaxed
thin piece have the form of the curve hypotheses of `isWalledLevelData_excised_level`.
-/

open Set Metric

namespace FCT.Geometry.AlexanderTests

/-- The local slice theorem with the whole space: the slice of a locally planar finite complex at
a level without vertices. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {r : ℝ}
    (hKf : K.faces.Finite) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) (hS : IsLocallyPlanar K.space) :
    ∃ L : Finset (List (Fin 3 → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
      (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
      ⋃ l ∈ L, polygonSet l = K.space ∩ {x | ℓ x = r} :=
  exists_slice_polygons_of_inter_eq_of_off (by norm_num) hKf hoff (fun x hx _ => hS x hx)
    isOpen_univ (subset_univ _) rfl

/-- Slice circles of a relaxed thin piece just above its vertex level. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) {r : ℝ} (hr : ℓ p < r) (hrb : r < min b d) :
    ∃ N : Finset (Set (Fin 3 → ℝ)), (∀ C ∈ N, Nonempty (PLHomeo C (diskBoundary 2))) ∧
      (∀ C ∈ N, C ⊆ {x | ℓ x = r}) ∧ (N : Set (Set (Fin 3 → ℝ))).Pairwise Disjoint ∧
      ⋃₀ (N : Set (Set (Fin 3 → ℝ))) = S ∩ {x | ℓ x = r} :=
  hI.exists_slice_circles hKf hK₀ (max_lt hI.a_lt hI.c_lt).le le_rfl
    (fun h => lt_irrefl _ h.1) ⟨hr, hrb⟩

end FCT.Geometry.AlexanderTests
