module

public import FCT.Alexander.BoxWall

/-!
# Checks for the walled stack of a box cut

Tests for `FCT.Alexander.BoxWall` (session 28a): the wall path of the unit box, the corners of the
walled stack, and the one-step replacement of a sub-path of a simple polygon.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 28a -/

/-- The wall path of the box `[-1, 1]²` from the top midpoint to the bottom midpoint lies in the
box and has distinct vertices. -/
example : (![(0 : ℝ), 1] :: ([![-1, 1], ![-1, -1]] ++ [![0, -1]])).Nodup ∧
    pathSet (![(0 : ℝ), 1] :: ([![-1, 1], ![-1, -1]] ++ [![0, -1]])) ⊆
      closedBall (0 : Fin 2 → ℝ) 1 := by
  obtain ⟨h1, -, h3⟩ := wallPath_facts (x := ![0, 1]) (x' := ![0, -1]) (δ := 1) one_pos
    (by simp) (by simp) (by simp) (by simp)
  exact ⟨h1, h3⟩

/-- The corners of the walled stack do not move. -/
example (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (t : ℝ) :
    stackVertex (wallBase P k 2) (wallDir P w k n) t (k + 1) = ![-2, 2] ∧
    stackVertex (wallBase P k 2) (wallDir P w k n) t (k + 2) = ![-2, -2] :=
  ⟨stackVertex_wall_k1, stackVertex_wall_k2⟩

/-- A point of a segment `[p, c]` that also has `c` between it and `p` is `c`. -/
example (p c x : Fin 2 → ℝ) (hx : x ∈ segment ℝ p c) (hc : c ∈ segment ℝ p x) : x = c :=
  eq_of_mem_segment_of_mem_segment hx hc

end FCT.Geometry
