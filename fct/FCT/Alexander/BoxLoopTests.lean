module

public import FCT.Alexander.BoxLoop

/-!
# Checks for the walled stacks of the loops of a pinched stack

Tests for `FCT.Alexander.BoxLoop` (session 34a): the top walled stack, the flip, the box boundary
off a top segment, the bottom sides of the loops, and the rotation of a loop to the front.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 34a -/

/-- The top walled polygon is the outer path followed by the two crossing points. -/
example (P w : ℕ → Fin 2 → ℝ) (δ t : ℝ) :
    stackPolygon 4 (topWallBase P 2 δ) (topWallDir P w 2 5) t =
      [stackVertex P w t 0, stackVertex P w t 1,
        stackVertex (topWallBase P 2 δ) (topWallDir P w 2 5) t 2,
        stackVertex (topWallBase P 2 δ) (topWallDir P w 2 5) t 3] := by
  rw [stackPolygon_topWall]; rfl

/-- The crossing points of the top walled stack slide along the cut edges. -/
example {P w : ℕ → Fin 2 → ℝ} {δ t : ℝ} (hP : P 2 = 0) :
    stackVertex (topWallBase P 2 δ) (topWallDir P w 2 5) t 2 = stackVertex P w t 2 +
      ((δ - stackVertex P w t 2 1) / P 1 1) • P 1 :=
  stackVertex_topWall_k hP

/-- The top walled stack of one loop bounds a ball. -/
example {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ} (hb : 0 < b) (hkn : k < n)
    (hpl : IsStackPlanar n P w) (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0) (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) 0)) Da →
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) δ)) Db →
      ∃ B, IsPLBallFilling 3
        (stackSphere (k + 2) (topWallBase P k δ) (topWallDir P w k n) 0 δ Da Db) B :=
  exists_loopTopWalledStack_filling hb hkn hpl hsimple hPk hPn hM hd₁ hd₂ hw

/-- The flip of the plane. -/
example : flipEquiv ![3, -1] = ![3, 1] := by
  rw [flipEquiv_apply]; ext j; fin_cases j <;> simp

example : ‖flipEquiv ![3, -1]‖ = ‖(![3, -1] : Fin 2 → ℝ)‖ := norm_flipEquiv _

/-- The flip fixes the gap. -/
example : flipEquiv ![(1 : ℝ) / 2, 0] = ![1 / 2, 0] := flipEquiv_gap _

/-- A linear image of a planar stack is planar. -/
example {n : ℕ} {P w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n P w) :
    IsStackPlanar n (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) :=
  hpl.map flipEquiv

/-- The unit box boundary minus a segment of its top side is preconnected. -/
example : IsPreconnected (sphere (0 : Fin 2 → ℝ) 1 \ segment ℝ ![1 / 2, 1] ![-1 / 2, 1]) :=
  isPreconnected_sphere_sdiff_segment one_pos (by simp) (by norm_num [abs_of_pos])
    (by simp) (by norm_num [abs_of_neg])

/-- A steep vector points up or down. -/
example : 4 * |(![1, -5] : Fin 2 → ℝ) 0| ≤ (![1, -5] : Fin 2 → ℝ) 1 ∨
    4 * |(![1, -5] : Fin 2 → ℝ) 0| ≤ -(![1, -5] : Fin 2 → ℝ) 1 :=
  steep_up_or_down (by norm_num)

/-- The bottom side of a loop with both edges pointing up: the filling of the top walled polygon
is the filling of the loop minus the open box. -/
example {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ : ℝ} (h : IsLoopTopWallBox n k P w δ 0)
    (hδ : 0 < δ) (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0)) {D F : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D) (hgap : ![δ, 0] ∉ D)
    (hF : IsPLBallFilling 2
      (polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) 0)) F) :
    D \ ball (0 : Fin 2 → ℝ) δ = F :=
  (h.bottom hδ hPk hPn hM hD hgap hF).2.2

/-- The bottom side of a loop entering from above and leaving below. -/
example {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ : ℝ} (h : IsLoopWallBox n k P w δ 0)
    (hδ : 0 < δ) (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0)) {D F : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D) (hgap : ![δ, 0] ∉ D)
    (hF : IsPLBallFilling 2
      (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) 0)) F) :
    D \ ball (0 : Fin 2 → ℝ) δ = F :=
  (h.bottom hδ hPk hPn hM hD hgap hF).2

/-- Rotating a loop of the normal form to the front puts its two neighbours at the origin. -/
example {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ} {r : ℕ} {α β : ℕ → ℕ}
    (hpl : IsStackPlanar n P w) (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    {m : ℕ} (hm : m < r) :
    P ((β m + 1 - α m + α m) % n) = 0 ∧ P ((n - 1 + α m) % n) = 0 :=
  have h := loopRotate_facts hpl hsimple hq hαβ hsep hoff hw hm
  ⟨h.2.2.2.1, h.2.2.2.2.1⟩

end FCT.Geometry
