module

public import FCT.Alexander.BoxRunFill

/-!
# Checks for the thin filling of a stack with one run

Tests for `FCT.Alexander.BoxTrace` and `FCT.Alexander.BoxRunFill` (session 31a): simple polygons
through affine maps, the midpoint of the left side of a box, the reflection of the plane, and the
unconditional thin filling of a run with its consequences.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 31a -/

/-- A list whose affine image is a simple polygon is a simple polygon. -/
example {l : List (Fin 3 → ℝ)} (h : IsSimplePolygon (l.map (traceShear 1))) : IsSimplePolygon l :=
  IsSimplePolygon.of_map (traceShear 1) h

/-- The level embedding puts the height in front. -/
example (y : Fin 2 → ℝ) : levelAffine 2 y 0 = 2 := by simp [levelAffine_apply]

/-- The midpoint of the left side lies on the open left arc. -/
example : ![(-1 : ℝ), 0] ∈ boxArc ![0, 1] ![0, -1] (-1) 1 \ {![0, 1], ![0, -1]} :=
  mem_boxArc_left_sdiff one_pos (by simp) (by simp)

/-- The reflection of the plane preserves the sup norm. -/
example : ‖reflectEquiv ![3, -1]‖ = ‖(![3, -1] : Fin 2 → ℝ)‖ := norm_reflectEquiv _

/-- The reflection flips the first coordinate. -/
example : reflectEquiv ![3, -1] = ![-3, -1] := by
  rw [reflectEquiv_apply]; simp

/-- The thin filling of a run in normal form holds. -/
example : StackRunThinFillingNormal := stackRunThinFillingNormal

/-- The thin filling of a stack with one run holds. -/
example : StackRunThinFilling := stackRunThinFilling

/-- The rim-disk and rim-cap cases hold. -/
example : RimDiskFillingZero ∧ RimCapFillingZero := ⟨rimDiskFillingZero, rimCapFillingZero⟩

/-- The stack reduction reduces to its saddle part. -/
example : AlexanderSaddleStackRunReduction ↔ ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
    K₀.faces.Finite → Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        (∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ) ∧ ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ :=
  ⟨fun h => h.2, fun h => ⟨stackRunThinFilling, h⟩⟩

end FCT.Geometry

