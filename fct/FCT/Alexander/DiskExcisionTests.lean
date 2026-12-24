module

public import FCT.Alexander.DiskExcision

/-!
# Tests for planar disks minus a small square

Checks for `FCT.Alexander.DiskExcision`: polygon surgery, planar disks minus a small square at a
frontier point, and caps in a level of `ℝ³` minus a small box at a rim point.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- A simple polygon read backwards from a vertex is a simple polygon with the same set. -/
example {p : Fin 2 → ℝ} {l : List (Fin 2 → ℝ)} (h : IsSimplePolygon (p :: l)) :
    IsSimplePolygon (p :: l.reverse) :=
  h.cons_reverse.1

/-- Any point of a simple polygon can be made a vertex. -/
example {l : List (Fin 2 → ℝ)} (h : IsSimplePolygon l) {z : Fin 2 → ℝ} (hz : z ∈ polygonSet l) :
    ∃ l', IsSimplePolygon l' ∧ polygonSet l' = polygonSet l ∧ z ∈ l' :=
  let ⟨l', h', hs, hz', _⟩ := h.exists_insert hz
  ⟨l', h', hs, hz'⟩

/-- A planar PL disk minus a small square at a frontier point is a PL disk. -/
example {B : Set (Fin 2 → ℝ)} (Φ : PLHomeo B (closedDisk 2)) {z : Fin 2 → ℝ}
    (hz : z ∈ frontier B) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Nonempty (PLHomeo (B \ ball z ρ) (closedDisk 2)) := by
  filter_upwards [Φ.eventually_isPLBallFilling_sdiff_ball hz] with ρ h
  exact ⟨h.2.choose⟩

/-- The frontier of a set minus an open ball. -/
example {B : Set (Fin 2 → ℝ)} (hB : IsClosed B) {z : Fin 2 → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    frontier (B \ ball z ρ) ⊆ frontier B ∪ sphere z ρ := by
  rw [frontier_sdiff_ball hB z hρ.ne']
  exact union_subset_union sdiff_subset inter_subset_right

/-- A cap minus a small box at a rim point is a PL disk whose rim lies in the old rim and the box
boundary. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x)
    {E : Set (Fin 3 → ℝ)} {r : ℝ} (hE : E ⊆ {x | ℓ x = r}) (Ψ : PLHomeo E (closedDisk 2))
    {p : Fin 3 → ℝ} (hp : p ∈ chartRim Ψ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ Ψ' : PLHomeo (E \ e ⁻¹' ball (e p) ρ) (closedDisk 2),
      chartRim Ψ' ⊆ chartRim Ψ ∪ e ⁻¹' sphere (e p) ρ := by
  filter_upwards [Ψ.eventually_disk_sdiff_box he hE hp] with ρ ⟨Ψ', h⟩
  exact ⟨Ψ', h ▸ union_subset_union sdiff_subset inter_subset_right⟩

end FCT.Geometry.AlexanderTests
