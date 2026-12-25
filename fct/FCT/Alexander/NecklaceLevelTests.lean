module

public import FCT.Alexander.NecklaceLevel

/-!
# Tests for the level data at the vertex level

Checks for `FCT.Alexander.NecklaceLevel`: caps at a level off `R` can be added to walled level
data, the middle square has a vertex at a prescribed point, and at a transverse crossing of the
cut the two segments do not lie in the same disk.
-/

open Set Metric

namespace FCT.Geometry.AlexanderTests

/-- Caps at a level outside `R` can be added to walled level data. -/
example {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {r s : ℝ}
    {N : Finset (Set (Fin 3 → ℝ))} (h : IsWalledLevelData X 𝓔 ℓ {r} N) (hs : s ≠ r)
    {E : Set (Fin 3 → ℝ)} (hE : E ⊆ {x | ℓ x = s}) :
    IsWalledLevelData X (𝓔 ∪ {E}) ℓ {r} N :=
  h.union_caps_of_level fun E' hE' => ⟨s, by simpa using hs, (mem_singleton_iff.1 hE') ▸ hE⟩

/-- The middle square is a simple polygon with a prescribed point of it as a vertex. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p q : Fin 3 → ℝ}
    {ρ : ℝ} (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ)
    (hq : q ∈ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) :
    ∃ g : List (Fin 3 → ℝ), IsSimplePolygon g ∧ q ∈ g ∧
      polygonSet g = {x | ℓ x = ℓ p ∧ chartTail e x ∈ sphere (chartTail e p) ρ} := by
  obtain ⟨g, hg, hgS, hqg⟩ := exists_middle_square he hρ {q} (by simpa using hq)
  exact ⟨g, hg, hqg q (Finset.mem_singleton_self q), hgS.trans (preimage_sphere_inter_level he)⟩

/-- At a transverse crossing of the cut, the two segments are not in the same disk. -/
example {D₁ D₂ T : Set (Fin 3 → ℝ)} (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) (h₁ : chartRim d₁ = T) (h₂ : chartRim d₂ = T)
    (hII : D₁ ∩ D₂ = T) {q u w : Fin 3 → ℝ} (hq : q ∈ T) {O W : Set (Fin 3 → ℝ)}
    (hO : IsOpen O) (hqO : q ∈ O) (hW : Convex ℝ W) (hWO : (D₁ ∪ D₂) ∩ O = W ∩ O)
    (φ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hTO : T ∩ O = W ∩ O ∩ {x | φ x = 0}) (hu : u ∈ W) (hw : w ∈ W)
    (hquw : q ∈ openSegment ℝ u w) (hφu : φ u ≠ 0)
    (hus : openSegment ℝ u q ⊆ (D₁ ∪ D₂) \ T) (hws : openSegment ℝ q w ⊆ (D₁ ∪ D₂) \ T) :
    ¬ (segment ℝ u q ⊆ D₁ ∧ segment ℝ q w ⊆ D₁) := by
  rintro ⟨hu₁, hw₁⟩
  -- a point of the open segment from `u` to `q` lies in both disks, hence on the cut
  obtain ⟨y, hy⟩ : (openSegment ℝ u q).Nonempty := ⟨_, midpoint_mem_openSegment u q⟩
  rcases subset_and_subset_or_of_crossing d₁ d₂ h₁ h₂ hII hq hO hqO hW hWO φ hTO hu hw hquw hφu
    hus hws with ⟨-, hw₂⟩ | ⟨hu₂, -⟩
  · obtain ⟨z, hz⟩ : (openSegment ℝ q w).Nonempty := ⟨_, midpoint_mem_openSegment q w⟩
    exact (hws hz).2 (hII ▸ ⟨hw₁ (openSegment_subset_segment ℝ q w hz),
      hw₂ (openSegment_subset_segment ℝ q w hz)⟩)
  · exact (hus hy).2 (hII ▸ ⟨hu₁ (openSegment_subset_segment ℝ u q hy),
      hu₂ (openSegment_subset_segment ℝ u q hy)⟩)

end FCT.Geometry.AlexanderTests
