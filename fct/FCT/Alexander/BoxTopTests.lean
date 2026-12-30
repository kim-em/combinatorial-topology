module

public import FCT.Alexander.BoxTop

/-!
# Checks for the top of the box

Tests for `FCT.Alexander.BoxTop` (session 36a): gap arcs are arcs, planar complements and
Janiszewski's theorem, the split of the level polygon off the open box, and the top caps inside the
filling of the level polygon, and the excised set of the pinch bounding a ball.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 36a -/

/-- The closed formula for the box boundary agrees with `boxPoint` on the top side. -/
example : boxPoint 1 2 = boxPath 1 2 := boxPoint_eq_boxPath one_pos (by norm_num) (by norm_num)

example : boxPath 1 2 = ![0, 1] := by
  ext j; fin_cases j <;> norm_num [boxPath]

/-- Gap arcs are preconnected. -/
example : IsPreconnected (gapArc 1 ![0, 1] ![0, -1]) :=
  isPreconnected_gapArc one_pos ((mem_sphere_zero_two one_pos).2 ⟨⟨by simp, by simp⟩,
    Or.inr (by simp)⟩) ((mem_sphere_zero_two one_pos).2 ⟨⟨by simp, by simp⟩, Or.inr (by simp)⟩)

/-- The complement of the box does not separate the plane. -/
example : IsPreconnected (closedBall (0 : Fin 2 → ℝ) 2)ᶜ := isPreconnected_compl_closedBall two_pos

/-- The complement of the unit cube of the plane, a filling, is preconnected. -/
example : IsPreconnected (closedDisk 2)ᶜ := (isPLBallFilling_closedDisk 2).isPreconnected_compl

/-- Janiszewski: two boxes sharing a point do not separate the plane. -/
example : IsPreconnected (closedBall (0 : Fin 2 → ℝ) 1 ∪ closedBall ![2, 0] 1)ᶜ := by
  refine isPreconnected_compl_union (isCompact_closedBall _ _) (isCompact_closedBall _ _) ?_
    (isPreconnected_compl_closedBall one_pos) ?_
  · exact ((convex_closedBall _ _).inter (convex_closedBall _ _)).isPreconnected
  · have h := (isPreconnected_compl_closedBall (δ := 1) one_pos).image (fun y => y + ![2, 0])
      (continuous_id.add continuous_const).continuousOn
    have himg : (fun y => y + ![2, 0]) '' (closedBall (0 : Fin 2 → ℝ) 1)ᶜ =
        (closedBall ![2, 0] 1)ᶜ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_right]
          using hz
      · intro hy
        refine ⟨y - ![2, 0], ?_, sub_add_cancel _ _⟩
        simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_zero] using hy
    exact himg ▸ h

/-- A point of a segment splits it. -/
example : (1 : ℝ) ∈ segment ℝ (0 : ℝ) 3 → (2 : ℝ) ∈ segment ℝ (0 : ℝ) 3 →
    (2 : ℝ) ∈ segment ℝ (0 : ℝ) 1 ∨ (2 : ℝ) ∈ segment ℝ (1 : ℝ) 3 :=
  mem_segment_or_mem_segment

/-- The top caps lie in the filling of the level polygon, which off the open box is their
union. -/
example {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
    {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδ : 0 < δ) (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) (E : ℕ → Set (Fin 2 → ℝ))
    (hE : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) δ)) (E m))
    {Dδ : Set (Fin 2 → ℝ)} (hDδ : IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ) :
    (∀ m < r, E m ⊆ Dδ) ∧ Dδ \ ball (0 : Fin 2 → ℝ) δ = ⋃ m < r, E m :=
  top_subset_and_sdiff_ball_eq hsimple hq hαβ hsep hoff hw hδ hδb hW D hD hDd E hE hDδ

/-- Off the open box, the level polygon is the union of the outer paths. -/
example {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ t : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
    {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδ : 0 < δ)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (ht : t ∈ Icc 0 δ) :
    polygonSet (stackPolygon n P w t) \ ball (0 : Fin 2 → ℝ) δ ⊆
      ⋃ m < r, pathSet (loopOuter P w (α m) (β m) t (x m t) (x' m t)) := fun y ⟨hy, hyb⟩ => by
  obtain ⟨m, hm, hym⟩ := polygonSet_subset_loopOuter hq hαβ hsep hoff hw hδ hW ht hy hyb
  exact mem_iUnion₂.2 ⟨m, hm, hym⟩

/-- The excised set of the pinch bounds a ball. -/
example {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
    {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ} (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδ : 0 < δ) (hδb : δ < b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0})
    {Dδ Ds : Set (Fin 2 → ℝ)} (hDδ : IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ)
    (hDs : IsPLBallFilling 2 (polygonSet (stackPolygon n P w b)) Ds) :
    ∃ B, IsPLBallFilling 3 ((stackSphere n P w 0 b (⋃ m < r, D m) Ds \ ball 0 δ) ∪
      runLid δ Dδ (fun t => ⋃ m < r, polygonSet (stackPolygon (N m) (Q m) (R m) t))) B :=
  exists_filling_sdiff_union_pinch hpl hsimple hq hαβ hsep hoff hw hδ hδb hW D hD hDd hDδ hDs

end FCT.Geometry
