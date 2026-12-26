module

public import FCT.Alexander.BoxRun

/-!
# Checks for the box cut of a stack with one run

Tests for `FCT.Alexander.BoxRun` (session 29a): faces and capped planar stacks are polyhedral and
conical, the normal-form charts, and the reduction of the thin filling of a run to its normal
form.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 29a -/

/-- The face of a stationary edge is a vertical rectangle, a convex polyhedron. -/
example (p : ℕ → Fin 2 → ℝ) :
    TauCeti.IsConvexPolyhedron (stackFace p (fun _ => 0) 0 1 0 1) :=
  isConvexPolyhedron_stackFace zero_le_one (u := p 1 - p 0) (α := 1) (β := 0) (by simp)
    (by simp) (Or.inl ⟨by norm_num, by norm_num⟩)

/-- Every face of a planar stack edge is polyhedral, also when the edge flips inside the slab. -/
example : IsPolyhedralSet (stackFace (fun i => if i = 0 then ![1, 0] else 0)
    (fun i => if i = 0 then ![-2, 0] else 0) 0 1 0 1) :=
  isPolyhedralSet_stackFace 0 1 (u := ![1, 0]) (α := -1) (β := 2)
    (by ext j; fin_cases j <;> simp) (by ext j; fin_cases j <;> simp)

/-- The plane chart of the normal form. -/
example (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (q : Fin 2 → ℝ) : runChart A q q = 0 := by
  rw [runChart_apply, sub_self, map_zero]

/-- The space chart of the normal form sends the pinch point to the origin. -/
example (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (a : ℝ) (q : Fin 2 → ℝ) :
    runChart3 2 two_ne_zero A a q (Fin.cons a q) 0 = 0 ∧
      Fin.tail (runChart3 2 two_ne_zero A a q (Fin.cons a q)) = 0 := by
  rw [runChart3_apply_zero, tail_runChart3, runChart_apply]
  simp

/-- The thin filling of a run reduces to its normal form. -/
example (h : StackRunThinFillingNormal) : StackRunThinFilling :=
  stackRunThinFilling_of_normal h

end FCT.Geometry
