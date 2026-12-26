module

public import FCT.Alexander.ThinPiece

/-!
# Supplying Alexander's theorem downstream (step 11, conditional form)

The native Alexander theorem `BallFilling 3` (PLAN §5.2 W3) is to be supplied to W2.4, the
relative surface replacement (row GE22, Wei's thesis Thm 6.21). In Wei's development the ball
filling is consumed through the *chamber* form of the PL Schoenflies theorem in `ℝ³` (TT
`SurfaceBoundedSchoenfliesBridge.euclidean_of_ballFilling : BallFilling → PLSchoenflies3`): an
embedded PL 2-sphere separates `ℝ³` with a connected bounded open chamber whose closure is a PL
ball with exactly the sphere as its boundary.

This file proves the native chamber form from `BallFilling 3` and records the downstream statements
in their current conditional form. Everything here is complete modulo exactly one named
hypothesis, **`AlexanderThinPieceCase`** (`FCT.Alexander.ThinPiece`):

* `IsPLBallFilling.chamber`: the chamber of a filling (unconditional);
* `PLSchoenfliesChamber` (native form of TT `PLSchoenflies3`) and
  `plSchoenfliesChamber_of_ballFilling : BallFilling 3 → PLSchoenfliesChamber`;
* **`ballFilling_three_of_thinPieceCase`** (ThinPiece.lean) and
  **`plSchoenfliesChamber_of_thinPieceCase`**, the two statements W2.4 consumes, with
  `AlexanderThinPieceCase` as an explicit hypothesis.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-- **The chamber of a filling.** If `B` fills the PL sphere `S`, then `U = interior B` and
`V = Bᶜ` are disjoint open sets covering the complement of `S`, `U` is connected and bounded,
`closure U = U ∪ S = B`, and so the closure of the chamber fills `S`. -/
theorem IsPLBallFilling.chamber {n : ℕ} {S B : Set (Fin n → ℝ)} (h : IsPLBallFilling n S B) :
    IsOpen (interior B) ∧ IsOpen Bᶜ ∧ IsConnected (interior B) ∧
      Bornology.IsBounded (interior B) ∧ Disjoint (interior B) Bᶜ ∧ interior B ∪ Bᶜ = Sᶜ ∧
      closure (interior B) = interior B ∪ S ∧ closure (interior B) = B := by
  have hcl : closure (interior B) = B :=
    subset_antisymm (closure_minimal interior_subset h.isClosed) h.subset_closure_interior
  have hS := h.subset
  refine ⟨isOpen_interior, h.isClosed.isOpen_compl, ⟨h.interior_nonempty,
    h.isPreconnected_interior⟩, h.isCompact.isBounded.subset interior_subset,
    disjoint_compl_right.mono_left interior_subset, ?_, ?_, hcl⟩
  · rw [h.interior_eq]
    ext x
    by_cases hxB : x ∈ B <;> by_cases hxS : x ∈ S <;> simp [hxB, hxS]
    exact hxB (hS hxS)
  · rw [hcl, h.interior_eq, sdiff_union_self, union_eq_left.2 hS]

/-- **The PL Schoenflies theorem in `ℝ³`, chamber form** (native form of TT
`SurfaceSchoenflies.PLSchoenflies3`): every PL 2-sphere `S ⊆ ℝ³` has complementary open sets `U`
(connected and bounded, the chamber) and `V` with `closure U = U ∪ S`, and `closure U` is a PL
ball filling `S`. -/
def PLSchoenfliesChamber : Prop :=
  ∀ ⦃S : Set (Fin 3 → ℝ)⦄, Nonempty (PLHomeo S (diskBoundary 3)) →
    ∃ U V : Set (Fin 3 → ℝ), IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      Disjoint U V ∧ U ∪ V = Sᶜ ∧ closure U = U ∪ S ∧ IsPLBallFilling 3 S (closure U)

/-- **The ball filling gives the chamber form** (native form of TT
`SurfaceBoundedSchoenfliesBridge.euclidean_of_ballFilling`). -/
theorem plSchoenfliesChamber_of_ballFilling (h : BallFilling 3) : PLSchoenfliesChamber := by
  intro S hS
  obtain ⟨B, hB⟩ := h hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hB.chamber
  refine ⟨interior B, Bᶜ, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [h8]
  exact hB

/-- **The PL Schoenflies chamber form, conditional on the thin-piece case.** -/
theorem plSchoenfliesChamber_of_thinPieceCase (hT : AlexanderThinPieceCase) :
    PLSchoenfliesChamber :=
  plSchoenfliesChamber_of_ballFilling (ballFilling_three_of_thinPieceCase hT)

end FCT.Geometry
