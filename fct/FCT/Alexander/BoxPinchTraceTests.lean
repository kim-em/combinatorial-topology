module

public import FCT.Alexander.BoxPinchTrace

/-!
# Checks for the pinched thin filling in normal form

Tests for `FCT.Alexander.BoxPinchTrace` (session 37a): joining simple paths, gap arcs as paths,
the chain indices, the case without loops, and the pinched thin filling with its consequences.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 37a -/

/-- Two distinct points form a simple path. -/
example : IsSimplePath [(0 : ℝ), 1] := isSimplePath_pair zero_ne_one

/-- Two segments meeting only in their common end join to a simple path. -/
example : IsSimplePath [(0 : ℝ), 1, 2] := by
  refine IsSimplePath.append (A := [0]) (b := 1) (B := [2]) (isSimplePath_pair zero_ne_one)
    (isSimplePath_pair (by norm_num)) ?_
  simp only [List.singleton_append, pathSet_pair]
  rw [segment_eq_Icc (by norm_num), segment_eq_Icc (by norm_num)]
  rintro y ⟨⟨-, h1⟩, h2, -⟩
  exact le_antisymm h1 h2

/-- The gap arc between two points of the open top side of the box is a simple path. -/
example : ∃ G : List (Fin 2 → ℝ), IsSimplePath (![0, 1] :: (G ++ [![1 / 2, 1]])) ∧
    pathSet (![0, 1] :: (G ++ [![1 / 2, 1]])) = gapArc 1 ![0, 1] ![1 / 2, 1] :=
  exists_gapPath one_pos (Or.inl (by simp)) (by simp) (Or.inl (by simp)) (by norm_num [abs_of_pos])
    (fun h => by simpa using congrFun h 0)

/-- The successor index modulo the length. -/
example : cycSucc 5 (7 % 5) = 8 % 5 := cycSucc_mod (by norm_num)

/-- The chain after the last loop wraps around to the first loop. -/
example : nextStart (fun m => 3 * m + 1) 2 10 1 = 11 := by decide

example : pinchLen (fun m => 3 * m + 1) (fun m => 3 * m + 2) 2 10 0 = 1 := by decide

/-- With no loops the capped stack of a stack at rest at the pinch bounds a ball. -/
example {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {Ds : Set (Fin 2 → ℝ)} (hn : 0 < n)
    (hP : ∀ i < n, P i = 0) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hDs : IsPLBallFilling 2 (polygonSet (stackPolygon n P w 1)) Ds) :
    ∃ B, IsPLBallFilling 3 (stackSphere n P w 0 1 (⋃ m < 0, (fun _ => ∅) m) Ds) B :=
  exists_filling_pinch_zero hn one_pos hP hw hDs _

/-- **The pinched thin filling in normal form.** -/
example : StackPinchThinFillingNormal := stackPinchThinFillingNormal

example : StackPinchThinFilling := stackPinchThinFilling

/-- **The touching rim case.** -/
example : RimTouchFillingZero := rimTouchFillingZero

end FCT.Geometry
