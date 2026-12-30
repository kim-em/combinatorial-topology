module

public import FCT.Alexander.BoxGap

/-!
# Checks for the gap arcs, the loop walls and the crossing order

Tests for `FCT.Alexander.BoxGap` (session 35a): the perimeter coordinate of the box boundary,
gap arcs and the four walls, the loop walls in the coordinates of the stack, the crossing order,
and the disjointness of the walled balls.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 35a -/

/-- The perimeter coordinate on the four sides of the unit box. -/
example : boxAngle 1 ![1, 1 / 2] = 1 / 2 := by
  rw [boxAngle_right_up (by simp) (by norm_num)]; simp

example : boxAngle 1 ![0, 1] = 2 := by
  rw [boxAngle_top (by simp)]; simp

example : boxAngle 1 ![-1, 0] = 4 := by
  rw [boxAngle_left one_pos (by simp)]; simp

example : boxAngle 1 ![0, -1] = 6 := by
  rw [boxAngle_bottom one_pos (by simp)]; simp

example : boxAngle 1 ![1, -1 / 2] = 15 / 2 := by
  rw [boxAngle_right_down one_pos (by simp) (by norm_num)]; norm_num

/-- The gap has perimeter coordinate `0`. -/
example : boxAngle 2 ![2, 0] = 0 := boxAngle_gap

/-- The perimeter coordinate is injective on the box boundary. -/
example : InjOn (boxAngle 1) (sphere (0 : Fin 2 → ℝ) 1) := boxAngle_injOn one_pos

/-- The left arc of the unit box from `(0, 1)` to `(0, -1)` is a gap arc. -/
example : boxArc ![0, 1] ![0, -1] (-1) 1 = gapArc 1 ![0, 1] ![0, -1] :=
  boxArc_eq_gapArc one_pos (by simp) (by simp) (by simp) (by simp)

/-- A segment of the top side of the unit box is a gap arc. -/
example : segment ℝ ![-1 / 2, 1] ![1 / 2, 1] = gapArc 1 ![-1 / 2, 1] ![1 / 2, 1] :=
  segment_eq_gapArc one_pos (by simp) (by norm_num [abs_of_neg]) (by simp)
    (by norm_num [abs_of_pos])

/-- Two closed intervals none of whose ends lies in the other are disjoint. -/
example : Disjoint (uIcc (0 : ℝ) 1) (uIcc 2 3) :=
  disjoint_uIcc_of_notMem (by rw [mem_uIcc]; norm_num) (by rw [mem_uIcc]; norm_num)
    (by rw [mem_uIcc]; norm_num) (by rw [mem_uIcc]; norm_num)

/-- A continuous function without zeros keeps its sign. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + t :=
  pos_of_forall_ne_zero (continuous_const.add continuous_id).continuousOn
    (fun t ht => by linarith [ht.1]) (by norm_num)

/-- The vertex before `0` in a cycle of five vertices is `4`. -/
example : (0 + 5 - 1) % 5 = 4 := by norm_num

example : cycSucc 5 ((0 + 5 - 1) % 5) = 0 := cycSucc_prev (by norm_num)

/-- The walls of all loops of the normal form at one common small `δ`. -/
example {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b g : ℝ} {r : ℕ} {α β : ℕ → ℕ} (hb : 0 < b)
    (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m))
    (hloop : ∀ m < r, IsSimplePolygon (stackLoop P w 0 0 (α m) (β m)))
    (hsteep : ∀ m < r, 4 * |P (α m) 0| ≤ |P (α m) 1| ∧ 4 * |P (β m) 0| ≤ |P (β m) 1|)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) (hg : 0 < g)
    (hgap : ∀ m < r, ∀ D : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) D →
      ∀ ε ∈ Ioc 0 g, ![ε, 0] ∉ D) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ m < r,
      ∃ N Q R x x', IsLoopWall n P w (α m) (β m) δ N Q R x x' :=
  exists_isLoopWall_all hb hpl hsimple hq hαβ hsep hoff hloop hsteep hw hg hgap

/-- At the bottom, every filling of a loop meets the box boundary in its gap arc. -/
example {n N : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ} {δ : ℝ} {x x' : ℝ → Fin 2 → ℝ}
    (h : IsLoopWall n P w a c δ N Q R x x') {D : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 a c)) D) :
    D ∩ sphere (0 : Fin 2 → ℝ) δ = gapArc δ (x 0) (x' 0) :=
  (h.bottom D hD).1

/-- At the top, every filling of the walled polygon meets the closed box in its gap arc. -/
example {n N : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ} {δ : ℝ} {x x' : ℝ → Fin 2 → ℝ}
    (h : IsLoopWall n P w a c δ N Q R x x') {D E : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 a c)) D)
    (hE : IsPLBallFilling 2 (polygonSet (stackPolygon N Q R δ)) E) :
    E ∩ closedBall (0 : Fin 2 → ℝ) δ = gapArc δ (x δ) (x' δ) :=
  h.top_inter_closedBall hD hE

/-- The crossing points of a loop wall lie on the box boundary. -/
example {n N : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ} {δ : ℝ} {x x' : ℝ → Fin 2 → ℝ}
    (h : IsLoopWall n P w a c δ N Q R x x') : x δ ∈ sphere (0 : Fin 2 → ℝ) δ :=
  h.x_mem_sphere ⟨h.pos.le, le_rfl⟩

/-- The walled balls of different loops are disjoint. -/
example {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
    {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) (F E : ℕ → Set (Fin 2 → ℝ))
    (hF : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) 0)) (F m))
    (hE : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) δ)) (E m))
    (B : ℕ → Set (Fin 3 → ℝ))
    (hB : ∀ m < r, IsPLBallFilling 3 (stackSphere (N m) (Q m) (R m) 0 δ (F m) (E m)) (B m))
    {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') : Disjoint (B m) (B m') :=
  disjoint_walledBall hsimple hq hαβ hsep hoff hw hδb hW D hD hDd F E hF hE B hB hm hm' hmm

end FCT.Geometry
