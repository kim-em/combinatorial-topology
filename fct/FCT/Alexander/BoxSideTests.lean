module

public import FCT.Alexander.BoxSide

/-!
# Checks for the sides of a box cut

Tests for `FCT.Alexander.BoxSide` (session 30a): arcs of the box boundary, the sector dichotomy
and the walled fillings of a box cut, side consistency for a run, and the lid chart.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 30a -/

/-- The unit box boundary is covered by the arcs between the midpoints of the top and bottom
sides. -/
example : sphere (0 : Fin 2 → ℝ) 1 ⊆ boxArc ![0, 1] ![0, -1] 1 1 ∪ boxArc ![0, 1] ![0, -1] (-1) 1 :=
  sphere_subset_boxArc_union one_pos (by simp) (by simp) (by simp) (by simp)

/-- The two arcs meet only in the two midpoints. -/
example : boxArc ![0, 1] ![0, -1] 1 1 ∩ boxArc ![0, 1] ![0, -1] (-1) 1 ⊆ {![0, 1], ![0, -1]} :=
  boxArc_inter_boxArc one_pos (by simp) (by simp) (by simp) (by simp)

/-- The open left arc is preconnected. -/
example : IsPreconnected (boxArc ![0, 1] ![0, -1] (-1) 1 \ {![0, 1], ![0, -1]}) :=
  (isPreconnected_boxArc_sdiff (by simp) (by simp) (by simp) (by simp) (by simp)).1

/-- The midpoint of the right side lies on the open right arc. -/
example : ![(1 : ℝ), 0] ∈ boxArc ![0, 1] ![0, -1] 1 1 \ {![0, 1], ![0, -1]} :=
  mem_boxArc_right_sdiff one_pos (by simp) (by simp)

/-- The frontier of a closed disk minus a concentric smaller open disk is the two circles. -/
example : frontier (closedBall (0 : Fin 2 → ℝ) 2 \ ball 0 1) =
    (frontier (closedBall (0 : Fin 2 → ℝ) 2) \ ball 0 1) ∪ (closedBall 0 2 ∩ sphere 0 1) :=
  frontier_sdiff_ball isClosed_closedBall 0 one_ne_zero

/-- A box cut of a planar filling is on one side. -/
example {C O K D : Set (Fin 2 → ℝ)} {x x' : Fin 2 → ℝ} {δ : ℝ} (h : IsBoxCut C O K x x' δ)
    (hD : IsPLBallFilling 2 C D) (φ : PLHomeo C (diskBoundary 2)) :
    IsBoxLeft D x x' δ ∨ IsBoxRight D x x' δ :=
  h.sides hD φ

/-- Side consistency in the normal form of a run, for the two ends of the box slab. -/
example {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ} (hb : 0 < b) (hkn : k < n)
    (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hrun : ∀ i, k ≤ i → i < n → P i = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ -P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ > 0, δ < b ∧ ∀ D Dδ : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D →
      IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ →
      (IsBoxLeft D (wallCross P w k n δ 0) (wallCross' P w k n δ 0) δ ↔
        IsBoxLeft Dδ (wallCross P w k n δ δ) (wallCross' P w k n δ δ) δ) := by
  obtain ⟨δ₀, hδ₀, hδ₀b, h⟩ := exists_wallBox_sides hb hkn hpl hsimple hrun hM hd₁ hd₂ hw
  refine ⟨δ₀, hδ₀, hδ₀b, fun D Dδ hD hDδ => ?_⟩
  have hb0 := ((h δ₀ hδ₀ le_rfl).1 0 ⟨le_rfl, hδ₀.le⟩).isBoxCut_merged hδ₀ hrun
  have hbδ := ((h δ₀ hδ₀ le_rfl).1 δ₀ ⟨hδ₀.le, le_rfl⟩).isBoxCut hδ₀
  -- a filling is not on both sides (the open right arc is nonempty)
  have hboth : ∀ {E : Set (Fin 2 → ℝ)} {x x' : Fin 2 → ℝ}, x 1 = δ₀ → x' 1 = -δ₀ →
      IsBoxLeft E x x' δ₀ → IsBoxRight E x x' δ₀ → False := fun hx hx' hL hR =>
    hL.2 (mem_boxArc_right_sdiff hδ₀ hx hx') (interior_subset (hR.2
      (mem_boxArc_right_sdiff hδ₀ hx hx')))
  rcases (h δ₀ hδ₀ le_rfl).2 D Dδ hD hDδ with ⟨h0, hδ⟩ | ⟨h0, hδ⟩
  · exact ⟨fun _ => hδ, fun _ => h0⟩
  · exact ⟨fun hL => (hboth hb0.x_one hb0.x'_one hL h0).elim,
      fun hL => (hboth hbδ.x_one hbδ.x'_one hL hδ).elim⟩

/-- The lid chart, as used by the box excision. -/
example {S Lid B : Set (Fin 3 → ℝ)} {z : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hS : IsClosed S)
    (hLid : Lid ⊆ sphere z δ) (hLidc : IsClosed Lid) (hL : S ∩ sphere z δ ⊆ Lid)
    (φ : PLHomeo (S ∩ sphere z δ) (diskBoundary 2))
    (hB : IsPLBallFilling 3 ((S \ ball z δ) ∪ Lid) B) (hout : ∃ y ∈ ball z δ, y ∉ B)
    (hq : ∃ q ∈ sphere z δ, q ∉ Lid) (hne : ∃ p ∈ Lid, p ∉ S) :
    ∃ d : PLHomeo Lid (closedDisk 2), chartRim d = S ∩ sphere z δ :=
  hB.exists_chart_lid hδ hS hLid hLidc hL φ hout hq hne

end FCT.Geometry
