module

public import FCT.Alexander.BoxPinch

/-!
# Checks for the several-run box cut: gluing and the normal form

Tests for `FCT.Alexander.BoxPinch` (session 33a): connected frontiers, disjoint balls, gluing
several balls along a level, the squash of the plane, and the reduction of the pinched thin filling
and of the touching rim case to the normal form.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 33a -/

/-- The boundary of the cube is connected. -/
example : IsPreconnected (diskBoundary 3) :=
  (isPLBallFilling_closedDisk 3).isPreconnected_frontier (by norm_num)

/-- Two balls whose frontiers are disjoint, each with a point outside the other ball, are
disjoint. -/
example {S₁ S₂ B₁ B₂ : Set (Fin 3 → ℝ)} (h₁ : IsPLBallFilling 3 S₁ B₁)
    (h₂ : IsPLBallFilling 3 S₂ B₂) (hS : Disjoint S₁ S₂) {x₁ x₂ : Fin 3 → ℝ} (hx₁ : x₁ ∈ S₁)
    (hx₁' : x₁ ∉ B₂) (hx₂ : x₂ ∈ S₂) (hx₂' : x₂ ∉ B₁) : Disjoint B₁ B₂ :=
  h₁.disjoint_of_disjoint_frontier h₂ (by norm_num) hS hx₁ hx₁' hx₂ hx₂'

/-- Gluing no balls below a level changes nothing. -/
example {S₀ B₀ : Set (Fin 3 → ℝ)} (h₀ : IsPLBallFilling 3 S₀ B₀) (hS₀ : ∀ x ∈ S₀, 0 ≤ x 0) :
    IsPLBallFilling 3 ((S₀ ∪ ⋃ m < 0, (fun _ : ℕ => (∅ : Set (Fin 3 → ℝ))) m) \
      ⋃ m < 0, FCT.Geometry.prism {(0 : ℝ)}
        ((fun _ : ℕ => (∅ : Set (Fin 2 → ℝ))) m \ (fun _ : ℕ => (∅ : Set (Fin 2 → ℝ))) m))
      (B₀ ∪ ⋃ m < 0, (fun _ : ℕ => (∅ : Set (Fin 3 → ℝ))) m) :=
  IsPLBallFilling.biUnion_level 0 h₀ (by omega) (by omega) hS₀ (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-- The squash of the plane. -/
example : squashEquiv 2 two_ne_zero ![1, 3] = ![2, 3] := by
  rw [squashEquiv_apply]
  ext j; fin_cases j <;> simp

/-- A vector off finitely many lines near any nonzero vector. -/
example : ∃ u : Fin 2 → ℝ, ‖u - ![1, 0]‖ < 1 ∧
    ∀ d ∈ [![1, 0], ![0, 1]], d ≠ 0 → u 0 * d 1 - u 1 * d 0 ≠ 0 :=
  exists_det_ne_zero_near (by simp [funext_iff, Fin.forall_fin_two]) _ one_pos

/-- The pinched thin filling and the touching rim case follow from the normal form. -/
example (h : StackPinchThinFillingNormal) : StackPinchThinFilling :=
  stackPinchThinFilling_of_normal h

example (h : StackPinchThinFillingNormal) : RimTouchFillingZero :=
  rimTouchFillingZero_of_stackPinchThinFillingNormal h

end FCT.Geometry
