module

public import FCT.Alexander.RimRun

/-!
# Checks for the one-run lemmas of the rim-disk case

Tests for `FCT.Alexander.RimRun` (session 25b): the reduction of the rim-disk case to the thin
filling of a stack with one run, cyclic rotations of indices, and segments as arc unions.
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### Session 25b -/

/-- The rim-disk case from the thin filling of a stack with one run. -/
example (h : StackRunThinFilling) : RimDiskFillingZero := rimDiskFillingZero_of_stackRunThinFilling h

/-- The rim-cap case from the thin filling of a stack with one run. -/
example (h : StackRunThinFilling) : RimCapFillingZero := rimCapFillingZero_of_stackRunThinFilling h

/-- The cube boundary bounds a ball, from the stack reduction. -/
example (h : AlexanderSaddleStackRunReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleStackRunReduction h ⟨PLHomeo.refl _⟩

/-- Rotating indices commutes with the cyclic successor. -/
example : (cycSucc 5 4 + 2) % 5 = cycSucc 5 ((4 + 2) % 5) := cycSucc_add_mod (by norm_num) 2

example : cycSucc 5 4 = 0 := by simp [cycSucc]

/-- A segment without its left end accumulates at that end and is an arc union. -/
example : IsArcUnion (segment ℝ (0 : Fin 2 → ℝ) ![1, 0] \ {0}) ∧
    (0 : Fin 2 → ℝ) ∈ closure (segment ℝ (0 : Fin 2 → ℝ) ![1, 0] \ {0}) :=
  isArcUnion_segment_sdiff fun h => by simpa using congrFun h 0

/-- A rotated stack has the same side. -/
example (P w : ℕ → Fin 2 → ℝ) :
    stackSide 4 (fun i => P ((i + 1) % 4)) (fun i => w ((i + 1) % 4)) 0 1 = stackSide 4 P w 0 1 :=
  stackSide_rotate 4 1 P w 0 1

end FCT.Geometry
