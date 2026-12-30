module

public import FCT.Alexander.RimPinch

/-!
# Checks for the touching rim case from the pinched thin filling

Tests for `FCT.Alexander.RimPinch` (session 32a): runs of indices, merged loops as ranges, and the
reductions of the touching rim case and of Alexander's theorem to `StackPinchThinFilling`.
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### Session 32a -/

/-- The even indices below `6` form runs. -/
example : ∃ (r : ℕ) (α β : ℕ → ℕ), (∀ m < r, α m ≤ β m ∧ β m < 6) ∧
    (∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m') ∧
    ∀ i < 6, (i % 2 = 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m) :=
  exists_runs (fun i => i % 2 = 0) 6

/-- A merged loop whose next vertex is the pinch point is a range of stack vertices. -/
example (P w : ℕ → Fin 2 → ℝ) (h : stackVertex P w 0 4 = 0) :
    stackLoop P w 0 0 1 3 = (List.range 4).map (fun j => stackVertex P w 0 (1 + j)) :=
  stackLoop_eq_map_range P w 0 0 (by norm_num) h

/-- The touching rim case follows from the thin filling of a pinched stack. -/
example (h : StackPinchThinFilling) : RimTouchFillingZero :=
  rimTouchFillingZero_of_stackPinchThinFilling h

/-- With the pinched thin filling, the flat moves and the nested petals give Alexander's theorem. -/
example (hT : StackPinchThinFilling)
    (h : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, FlatCapMoveAt K₀ ℓ p δ ∧ PetalNestedAt K₀ ℓ p δ) :
    BallFilling 3 :=
  ballFilling_three_of_stackPinch_flatMove_nested hT h

end FCT.Geometry
