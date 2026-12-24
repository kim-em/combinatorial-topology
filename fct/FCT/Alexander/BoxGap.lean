module

public import FCT.Alexander.BoxLoop

/-!
# Gap arcs of the box boundary, the loop walls in original coordinates, and the crossing order

Part of the box-cut plan for the pinched thin fillings of the saddle case of the native Alexander
theorem (`StackPinchThinFillingNormal`, `FCT.Alexander.BoxPinch`).

* **The perimeter coordinate** `boxAngle δ` of the box boundary `‖y‖ = δ`, counterclockwise from
  the gap `(δ, 0)`, with values in `[0, 8δ)` (`boxAngle_mem_Ico`), injective on the boundary
  (`boxAngle_injOn`), and reversed by the flip `y₁ ↦ -y₁` (`boxAngle_flipEquiv`).
* **Gap arcs** (`gapArc δ p q`): the arc of the box boundary between `p` and `q` avoiding the gap.
  The four walls of the loops are gap arcs of their crossing points: the left arc through the two
  left corners (`boxArc_eq_gapArc`), a segment of the top side (`segment_eq_gapArc`), and the
  flips of both (`image_flipEquiv_gapArc`).
* **The wall of each loop in the coordinates of the stack** (`IsLoopWall`, `exists_isLoopWall`,
  `exists_isLoopWall_all`): the walled stack of the loop, its level polygons the outer path of the
  loop closed up by the gap arc of the crossing points, which move affinely along fixed sides; at
  the bottom, the filling of the loop meets the box boundary in the gap arc. The four sign cases
  (`isLoopWall_wall`, `isLoopWall_topWall`, `IsLoopWall.flip`) are rotated back to the loop
  (`IsLoopWall.shift`).
* **The crossing order** (`crossings_ne`, `disjoint_gapArc`): the crossing points of different
  loops never meet, so their perimeter coordinates keep their order and the gap arcs stay
  disjoint at every height; the outer paths (`disjoint_loopOuter`) and walled polygons
  (`disjoint_polygonSet_loopWall`) of different loops are disjoint at every height.
* **The top caps** (`IsLoopWall.top_inter_closedBall`): the filling of the top walled polygon
  meets the closed box exactly in the gap arc; the top caps of different loops are disjoint
  (`disjoint_top`, `disjoint_polygonSet_top`), and so are the **walled balls**
  (`disjoint_walledBall`).

Own proofs; the picture is that of Hatcher, *Notes on Basic 3-Manifold Topology*, proof of
Theorem 1.1. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology
namespace FCT.Geometry

/-! ### The perimeter coordinate of the box boundary -/

section Angle

/-- The **perimeter coordinate** of a point of the boundary of the box `[-δ, δ]²`, counterclockwise
from the gap `(δ, 0)`: `y₁` on the right side above the gap, `2δ - y₀` on the top side, `4δ - y₁` on
the left side, `6δ + y₀` on the bottom side and `8δ + y₁` on the right side below the gap. -/
noncomputable def boxAngle (δ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  if y 0 = δ ∧ 0 ≤ y 1 then y 1
  else if y 1 = δ then 2 * δ - y 0
  else if y 0 = -δ then 4 * δ - y 1
  else if y 1 = -δ then 6 * δ + y 0
  else 8 * δ + y 1

variable {δ : ℝ} {y : Fin 2 → ℝ}

theorem boxAngle_right_up (h0 : y 0 = δ) (h1 : 0 ≤ y 1) : boxAngle δ y = y 1 := by
  simp [boxAngle, h0, h1]

theorem boxAngle_top (h1 : y 1 = δ) : boxAngle δ y = 2 * δ - y 0 := by
  unfold boxAngle
  split_ifs with h
  · linarith [h.1]
  · rfl

theorem boxAngle_left (hδ : 0 < δ) (h0 : y 0 = -δ) : boxAngle δ y = 4 * δ - y 1 := by
  unfold boxAngle
  split_ifs with h h'
  · linarith [h.1]
  · linarith
  · rfl

theorem boxAngle_bottom (hδ : 0 < δ) (h1 : y 1 = -δ) : boxAngle δ y = 6 * δ + y 0 := by
  unfold boxAngle
  split_ifs with h h' h''
  · linarith [h.2]
  · linarith
  · linarith
  · rfl

theorem boxAngle_right_down (hδ : 0 < δ) (h0 : y 0 = δ) (h1 : y 1 < 0) :
    boxAngle δ y = 8 * δ + y 1 := by
  unfold boxAngle
  split_ifs with h h' h'' h'''
  · linarith [h.2]
  · linarith
  · linarith
  · linarith
  · rfl

/-- The five pieces of the box boundary. -/
theorem sphere_cases (hδ : 0 < δ) (hy : y ∈ sphere (0 : Fin 2 → ℝ) δ) :
    (|y 0| ≤ δ ∧ |y 1| ≤ δ) ∧ ((y 0 = δ ∧ 0 ≤ y 1) ∨ y 1 = δ ∨ y 0 = -δ ∨ y 1 = -δ ∨
      (y 0 = δ ∧ y 1 < 0)) := by
  obtain ⟨hle, h⟩ := (mem_sphere_zero_two hδ).1 hy
  refine ⟨hle, ?_⟩
  rcases h with h | h
  · rcases (abs_eq hδ.le).1 h with h | h
    · rcases le_or_gt 0 (y 1) with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases (abs_eq hδ.le).1 h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- The perimeter coordinate takes values in `[0, 8δ)`. -/
theorem boxAngle_mem_Ico (hδ : 0 < δ) (hy : y ∈ sphere (0 : Fin 2 → ℝ) δ) :
    boxAngle δ y ∈ Ico 0 (8 * δ) := by
  obtain ⟨⟨h0, h1⟩, h | h | h | h | h⟩ := sphere_cases hδ hy
  · rw [boxAngle_right_up h.1 h.2]; constructor <;> linarith [(abs_le.1 h1).2, h.2]
  · rw [boxAngle_top h]; constructor <;> linarith [abs_le.1 h0]
  · rw [boxAngle_left hδ h]; constructor <;> linarith [abs_le.1 h1]
  · rw [boxAngle_bottom hδ h]; constructor <;> linarith [abs_le.1 h0]
  · rw [boxAngle_right_down hδ h.1 h.2]; constructor <;> linarith [abs_le.1 h1, h.2]

/-- The point of the box boundary at a given perimeter coordinate. -/
noncomputable def boxPoint (δ θ : ℝ) : Fin 2 → ℝ :=
  if θ ≤ δ then ![δ, θ]
  else if θ ≤ 3 * δ then ![2 * δ - θ, δ]
  else if θ ≤ 5 * δ then ![-δ, 4 * δ - θ]
  else if θ ≤ 7 * δ then ![θ - 6 * δ, -δ]
  else ![δ, θ - 8 * δ]

/-- `boxPoint` inverts the perimeter coordinate on the box boundary. -/
theorem boxPoint_boxAngle (hδ : 0 < δ) (hy : y ∈ sphere (0 : Fin 2 → ℝ) δ) :
    boxPoint δ (boxAngle δ y) = y := by
  obtain ⟨⟨h0, h1⟩, h | h | h | h | h⟩ := sphere_cases hδ hy
  · have := abs_le.1 h1
    rw [boxAngle_right_up h.1 h.2, boxPoint]
    split_ifs <;> first | (exfalso; linarith) | (ext j; fin_cases j <;> simp [h.1])
  · have := abs_le.1 h0
    rw [boxAngle_top h, boxPoint]
    split_ifs <;> first | (exfalso; linarith) | (ext j; fin_cases j <;> simp [h] <;> linarith)
  · have := abs_le.1 h1
    rw [boxAngle_left hδ h, boxPoint]
    split_ifs <;> first | (exfalso; linarith) | (ext j; fin_cases j <;> simp [h] <;> linarith)
  · have := abs_le.1 h0
    rw [boxAngle_bottom hδ h, boxPoint]
    split_ifs <;> first | (exfalso; linarith) | (ext j; fin_cases j <;> simp [h] <;> linarith)
  · have := abs_le.1 h1
    rw [boxAngle_right_down hδ h.1 h.2, boxPoint]
    split_ifs <;> first | (exfalso; linarith) | (ext j; fin_cases j <;> simp [h.1] <;> linarith)

/-- **The perimeter coordinate is injective on the box boundary.** -/
theorem boxAngle_injOn (hδ : 0 < δ) : InjOn (boxAngle δ) (sphere (0 : Fin 2 → ℝ) δ) :=
  fun y hy z hz h => by rw [← boxPoint_boxAngle hδ hy, h, boxPoint_boxAngle hδ hz]

/-- The gap `(δ, 0)` lies on the box boundary. -/
theorem gap_mem_sphere (hδ : 0 < δ) : (![δ, 0] : Fin 2 → ℝ) ∈ sphere (0 : Fin 2 → ℝ) δ :=
  (mem_sphere_zero_two hδ).2 ⟨⟨by simp [abs_of_pos hδ], by simp [hδ.le]⟩,
    Or.inl (by simp [abs_of_pos hδ])⟩

theorem boxAngle_gap : boxAngle δ ![δ, 0] = 0 := by
  simp [boxAngle]

/-- Off the gap the perimeter coordinate is positive. -/
theorem boxAngle_pos (hδ : 0 < δ) (hy : y ∈ sphere (0 : Fin 2 → ℝ) δ) (hyg : y ≠ ![δ, 0]) :
    0 < boxAngle δ y := by
  rcases (boxAngle_mem_Ico hδ hy).1.eq_or_lt with h | h
  · exact absurd (boxAngle_injOn hδ hy (gap_mem_sphere hδ) (by rw [← h, boxAngle_gap])) hyg
  · exact h

/-- **The flip reverses the perimeter coordinate** off the gap. -/
theorem boxAngle_flipEquiv (hδ : 0 < δ) (hy : y ∈ sphere (0 : Fin 2 → ℝ) δ)
    (hyg : y ≠ ![δ, 0]) : boxAngle δ (flipEquiv y) = 8 * δ - boxAngle δ y := by
  obtain ⟨⟨h0, h1⟩, h | h | h | h | h⟩ := sphere_cases hδ hy
  · rcases h.2.eq_or_lt with h2 | h2
    · exact absurd (by ext j; fin_cases j <;> simp [h.1, ← h2]) hyg
    rw [boxAngle_right_up h.1 h.2, boxAngle_right_down hδ (by simp [h.1]) (by simp [h2])]
    simp only [flipEquiv_apply_one]; ring
  · rw [boxAngle_top h, boxAngle_bottom hδ (by simp [h])]; simp only [flipEquiv_apply_zero]; ring
  · rw [boxAngle_left hδ h, boxAngle_left hδ (by simp [h])]; simp only [flipEquiv_apply_one]; ring
  · rw [boxAngle_bottom hδ h, boxAngle_top (by simp [h])]; simp only [flipEquiv_apply_zero]; ring
  · rw [boxAngle_right_down hδ h.1 h.2, boxAngle_right_up (by simp [h.1]) (by simp; linarith)]
    simp only [flipEquiv_apply_one]; ring

end Angle

/-! ### Gap arcs -/

section GapArc

variable {δ : ℝ} {x x' y : Fin 2 → ℝ}

/-- A coordinate along a segment lies between its values at the ends. -/
theorem apply_mem_uIcc_of_mem_segment {a b : Fin 2 → ℝ} (hy : y ∈ segment ℝ a b) (j : Fin 2) :
    y j ∈ uIcc (a j) (b j) := by
  rw [← segment_eq_uIcc]
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hy
  exact ⟨s, u, hs, hu, hsu, by simp⟩

/-- A point with one coordinate equal to that of both ends of a segment, and the other between
theirs, lies on the segment. -/
theorem mem_segment_of_apply_eq {a b : Fin 2 → ℝ} {j : Fin 2} {c : ℝ} (ha : a j = c)
    (hb : b j = c) (hy : y j = c) (hy' : y (1 - j) ∈ uIcc (a (1 - j)) (b (1 - j))) :
    y ∈ segment ℝ a b := by
  rw [← segment_eq_uIcc] at hy'
  obtain ⟨s, u, hs, hu, hsu, he⟩ := hy'
  refine ⟨s, u, hs, hu, hsu, ?_⟩
  ext i
  have hi : i = j ∨ i = 1 - j := by fin_cases i <;> fin_cases j <;> simp
  rcases hi with rfl | rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb, hy]
    rw [← add_mul, hsu, one_mul]
  · simpa using he

/-- The **gap arc** between two points `p`, `q` of the boundary of the box `[-δ, δ]²`: the arc
between them avoiding the gap `(δ, 0)`, the points of the boundary whose perimeter coordinate lies
between those of `p` and `q`. -/
def gapArc (δ : ℝ) (p q : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {y | y ∈ sphere (0 : Fin 2 → ℝ) δ ∧ boxAngle δ y ∈ uIcc (boxAngle δ p) (boxAngle δ q)}

theorem gapArc_comm (δ : ℝ) (p q : Fin 2 → ℝ) : gapArc δ p q = gapArc δ q p := by
  simp only [gapArc, uIcc_comm]

theorem gapArc_subset_sphere (δ : ℝ) (p q : Fin 2 → ℝ) :
    gapArc δ p q ⊆ sphere (0 : Fin 2 → ℝ) δ := fun _ hy => hy.1

theorem left_mem_gapArc {p q : Fin 2 → ℝ} (hp : p ∈ sphere (0 : Fin 2 → ℝ) δ) :
    p ∈ gapArc δ p q := ⟨hp, left_mem_uIcc⟩

theorem right_mem_gapArc {p q : Fin 2 → ℝ} (hq : q ∈ sphere (0 : Fin 2 → ℝ) δ) :
    q ∈ gapArc δ p q := ⟨hq, right_mem_uIcc⟩

/-- **The left arc is a gap arc**: the arc from a point `x` of the open top side through the two
left corners to a point `x'` of the open bottom side. -/
theorem boxArc_eq_gapArc (hδ : 0 < δ) (hx1 : x 1 = δ) (hx0 : |x 0| < δ) (hx'1 : x' 1 = -δ)
    (hx'0 : |x' 0| < δ) : boxArc x x' (-δ) δ = gapArc δ x x' := by
  have hx := abs_lt.1 hx0
  have hx' := abs_lt.1 hx'0
  have hθx := boxAngle_top (δ := δ) hx1
  have hθx' := boxAngle_bottom hδ hx'1
  have hle : boxAngle δ x ≤ boxAngle δ x' := by rw [hθx, hθx']; linarith
  ext y
  constructor
  · intro hy
    refine ⟨boxArc_subset_sphere hδ hx1 hx0 hx'1 hx'0 (by simp [abs_of_pos hδ]) hy, ?_⟩
    rw [uIcc_of_le hle, hθx, hθx']
    rw [boxArc_eq] at hy
    rcases hy with (hy | hy) | hy
    · have h1 := segment_apply_eq hx1 (by simp) hy
      have h0 := apply_mem_uIcc_of_mem_segment hy 0
      rw [uIcc_of_ge (by simp; linarith)] at h0
      simp only [Matrix.cons_val_zero] at h0
      rw [boxAngle_top h1]; constructor <;> linarith [h0.1, h0.2]
    · have h0 := segment_apply_eq (j := 0) (c := -δ) (by simp) (by simp) hy
      have h1 := apply_mem_uIcc_of_mem_segment hy 1
      rw [uIcc_of_ge (by simp; linarith)] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [boxAngle_left hδ h0]; constructor <;> linarith [h1.1, h1.2]
    · have h1 := segment_apply_eq (by simp) hx'1 hy
      have h0 := apply_mem_uIcc_of_mem_segment hy 0
      rw [uIcc_of_le (by simp; linarith)] at h0
      simp only [Matrix.cons_val_zero] at h0
      rw [boxAngle_bottom hδ h1]; constructor <;> linarith [h0.1, h0.2]
  · rintro ⟨hys, hθ⟩
    rw [uIcc_of_le hle, hθx, hθx'] at hθ
    obtain ⟨⟨h0, h1⟩, h | h | h | h | h⟩ := sphere_cases hδ hys
    · rw [boxAngle_right_up h.1 h.2] at hθ
      linarith [hθ.1, (abs_le.1 h1).2]
    · rw [boxAngle_top h] at hθ
      rw [boxArc_eq]
      refine Or.inl (Or.inl (mem_segment_of_apply_eq (j := 1) hx1 (by simp) h ?_))
      rw [uIcc_of_ge (by simp; linarith)]
      simp only [show (1 : Fin 2) - 1 = 0 from rfl, Matrix.cons_val_zero]
      constructor <;> linarith [hθ.1, (abs_le.1 h0).1]
    · rw [boxArc_eq]
      refine Or.inl (Or.inr (mem_segment_of_apply_eq (j := 0) (by simp) (by simp) h ?_))
      rw [uIcc_of_ge (by simp; linarith)]
      simp only [show (1 : Fin 2) - 0 = 1 from rfl, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩
    · rw [boxAngle_bottom hδ h] at hθ
      rw [boxArc_eq]
      refine Or.inr (mem_segment_of_apply_eq (j := 1) (by simp) hx'1 h ?_)
      rw [uIcc_of_le (by simp; linarith)]
      simp only [show (1 : Fin 2) - 1 = 0 from rfl, Matrix.cons_val_zero]
      constructor <;> linarith [hθ.2, (abs_le.1 h0).1]
    · rw [boxAngle_right_down hδ h.1 h.2] at hθ
      linarith [hθ.2, (abs_le.1 h1).1]

/-- **A segment of the top side is a gap arc.** -/
theorem segment_eq_gapArc (hδ : 0 < δ) (hx1 : x 1 = δ) (hx0 : |x 0| < δ) (hx'1 : x' 1 = δ)
    (hx'0 : |x' 0| < δ) : segment ℝ x x' = gapArc δ x x' := by
  have hx := abs_lt.1 hx0
  have hx' := abs_lt.1 hx'0
  have hθx := boxAngle_top (δ := δ) hx1
  have hθx' := boxAngle_top (δ := δ) hx'1
  ext y
  constructor
  · intro hy
    have h1 := segment_apply_eq hx1 hx'1 hy
    have h0 := apply_mem_uIcc_of_mem_segment hy 0
    have hb := (uIcc_subset_Icc (a₁ := x 0) (b₁ := x' 0) ⟨hx.1.le, hx.2.le⟩
      ⟨hx'.1.le, hx'.2.le⟩) h0
    refine ⟨(mem_sphere_zero_two hδ).2 ⟨⟨abs_le.2 hb, by rw [h1, abs_of_pos hδ]⟩,
      Or.inr (by rw [h1, abs_of_pos hδ])⟩, ?_⟩
    rw [boxAngle_top h1, hθx, hθx']
    rw [mem_uIcc] at h0 ⊢
    rcases h0 with h | h
    · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
  · rintro ⟨hys, hθ⟩
    rw [hθx, hθx'] at hθ
    have hθ' : boxAngle δ y ∈ Icc δ (3 * δ) :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ
    obtain ⟨⟨h0, h1⟩, h | h | h | h | h⟩ := sphere_cases hδ hys
    · rw [boxAngle_right_up h.1 h.2] at hθ hθ'
      rw [mem_uIcc] at hθ
      rcases hθ with hθ | hθ <;> linarith [hθ.1, (abs_le.1 h1).2]
    · rw [boxAngle_top h] at hθ
      refine mem_segment_of_apply_eq (j := 1) hx1 hx'1 h ?_
      simp only [show (1 : Fin 2) - 1 = 0 from rfl]
      rw [mem_uIcc] at hθ ⊢
      rcases hθ with hθ | hθ
      · exact Or.inr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      · exact Or.inl ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    · rw [boxAngle_left hδ h] at hθ hθ'
      rw [mem_uIcc] at hθ
      rcases hθ with hθ | hθ <;> linarith [hθ.2, (abs_le.1 h1).2]
    · rw [boxAngle_bottom hδ h] at hθ hθ'
      linarith [hθ'.2, (abs_le.1 h0).1]
    · rw [boxAngle_right_down hδ h.1 h.2] at hθ hθ'
      linarith [hθ'.2, (abs_le.1 h1).1]

/-- Points of a gap arc of two points off the gap are off the gap. -/
theorem ne_gap_of_mem_gapArc (hδ : 0 < δ) {p q : Fin 2 → ℝ} (hp : p ∈ sphere (0 : Fin 2 → ℝ) δ)
    (hpg : p ≠ ![δ, 0]) (hq : q ∈ sphere (0 : Fin 2 → ℝ) δ) (hqg : q ≠ ![δ, 0])
    (hy : y ∈ gapArc δ p q) : y ≠ ![δ, 0] := by
  rintro rfl
  have h := hy.2
  rw [boxAngle_gap, mem_uIcc] at h
  rcases h with h | h
  · linarith [h.1, boxAngle_pos hδ hp hpg]
  · linarith [h.1, boxAngle_pos hδ hq hqg]

/-- **The flip of a gap arc is the gap arc of the flipped ends.** -/
theorem image_flipEquiv_gapArc (hδ : 0 < δ) {p q : Fin 2 → ℝ}
    (hp : p ∈ sphere (0 : Fin 2 → ℝ) δ) (hpg : p ≠ ![δ, 0]) (hq : q ∈ sphere (0 : Fin 2 → ℝ) δ)
    (hqg : q ≠ ![δ, 0]) :
    flipEquiv '' gapArc δ p q = gapArc δ (flipEquiv p) (flipEquiv q) := by
  have hs : ∀ z : Fin 2 → ℝ, z ∈ sphere (0 : Fin 2 → ℝ) δ → flipEquiv z ∈ sphere 0 δ :=
    fun z hz => by
      rw [mem_sphere_zero_iff_norm, norm_flipEquiv]; exact mem_sphere_zero_iff_norm.1 hz
  have hg : ∀ z : Fin 2 → ℝ, z ≠ ![δ, 0] → flipEquiv z ≠ ![δ, 0] := fun z hz h => hz (by
    rw [← flipEquiv_flipEquiv z, h, flipEquiv_gap])
  have hrefl : ∀ a b c : ℝ, 8 * δ - a ∈ uIcc (8 * δ - b) (8 * δ - c) ↔ a ∈ uIcc b c := by
    intro a b c
    simp only [mem_uIcc]
    constructor <;> rintro (h | h) <;>
      first
      | exact Or.inl ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
      | exact Or.inr ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  ext z
  simp only [gapArc, mem_ofPred_eq, boxAngle_flipEquiv hδ hp hpg, boxAngle_flipEquiv hδ hq hqg]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hs y hy.1, ?_⟩
    rw [boxAngle_flipEquiv hδ hy.1 (ne_gap_of_mem_gapArc hδ hp hpg hq hqg hy), hrefl]
    exact hy.2
  · rintro ⟨hz, hθ⟩
    have hzg : z ≠ ![δ, 0] := by
      rintro rfl
      rw [boxAngle_gap, mem_uIcc] at hθ
      have h1 := (boxAngle_mem_Ico hδ hp).2
      have h2 := (boxAngle_mem_Ico hδ hq).2
      rcases hθ with h | h
      · linarith [h.1]
      · linarith [h.1]
    refine ⟨flipEquiv z, ⟨hs z hz, ?_⟩, flipEquiv_flipEquiv z⟩
    rw [← hrefl, ← boxAngle_flipEquiv hδ (hs z hz) (hg z hzg), flipEquiv_flipEquiv]
    exact hθ

end GapArc

/-! ### The walls of the loops in original coordinates -/

section LoopWall

/-- The **outer path of a loop** `a, …, c` at height `t`, from the crossing point `x'` on the edge
into vertex `a` to the crossing point `x` on the edge out of vertex `c`. -/
def loopOuter (P w : ℕ → Fin 2 → ℝ) (a c : ℕ) (t : ℝ) (x x' : Fin 2 → ℝ) : List (Fin 2 → ℝ) :=
  x' :: ((List.range' a (c + 1 - a)).map (stackVertex P w t) ++ [x])

/-- **The wall of one loop, in the coordinates of the stack.** The loop occupies the vertices
`a, …, c` of the stack `P, w` with `n` vertices. Its walled stack `N, Q, R` over `[0, δ]` is
planar, simple at every height, bounds a ball for all fillings of its ends, and has the outer
vertices of the loop as its first vertices. Its level-`t` polygon is the outer path of the loop
closed up by the gap arc between the two crossing points `x t` (on the edge out of `c`) and `x' t`
(on the edge into `a`), which move affinely with `t`, each on a fixed side, top or bottom, of the
box `[-δ, δ]²`, and are distinct; the outer path meets the closed box only in them. At the bottom
every filling `D` of the loop polygon meets the box boundary in the gap arc, and `D` minus the open
box is the filling of the walled polygon. -/
structure IsLoopWall (n : ℕ) (P w : ℕ → Fin 2 → ℝ) (a c : ℕ) (δ : ℝ) (N : ℕ)
    (Q R : ℕ → Fin 2 → ℝ) (x x' : ℝ → Fin 2 → ℝ) : Prop where
  pos : 0 < δ
  planar : IsStackPlanar N Q R
  simple : ∀ t ∈ Icc 0 δ, IsSimplePolygon (stackPolygon N Q R t)
  filling : ∀ Da Db : Set (Fin 2 → ℝ), IsPLBallFilling 2 (polygonSet (stackPolygon N Q R 0)) Da →
    IsPLBallFilling 2 (polygonSet (stackPolygon N Q R δ)) Db →
    ∃ B, IsPLBallFilling 3 (stackSphere N Q R 0 δ Da Db) B
  vertex_eq : ∀ t, ∀ i < c + 1 - a, stackVertex Q R t i = stackVertex P w t (a + i)
  polygonSet_eq : ∀ t ∈ Icc 0 δ, polygonSet (stackPolygon N Q R t) =
    pathSet (loopOuter P w a c t (x t) (x' t)) ∪ gapArc δ (x t) (x' t)
  affine : ∃ u v u' v' : Fin 2 → ℝ, ∀ t, x t = u + t • v ∧ x' t = u' + t • v'
  x_side : (∀ t ∈ Icc 0 δ, x t 1 = δ) ∨ (∀ t ∈ Icc 0 δ, x t 1 = -δ)
  x'_side : (∀ t ∈ Icc 0 δ, x' t 1 = δ) ∨ (∀ t ∈ Icc 0 δ, x' t 1 = -δ)
  x_zero : ∀ t ∈ Icc 0 δ, |x t 0| < δ
  x'_zero : ∀ t ∈ Icc 0 δ, |x' t 0| < δ
  ne : ∀ t ∈ Icc 0 δ, x t ≠ x' t
  x_seg : ∀ t ∈ Icc 0 δ, x t ∈ segment ℝ (stackVertex P w t c) (stackVertex P w t (c + 1))
  x'_seg : ∀ t ∈ Icc 0 δ,
    x' t ∈ segment ℝ (stackVertex P w t ((a + n - 1) % n)) (stackVertex P w t a)
  far : ∀ t ∈ Icc 0 δ, δ < ‖stackVertex P w t a‖ ∧ δ < ‖stackVertex P w t c‖
  outer : ∀ t ∈ Icc 0 δ, ∀ y ∈ pathSet (loopOuter P w a c t (x t) (x' t)),
    y ∈ closedBall (0 : Fin 2 → ℝ) δ → y = x t ∨ y = x' t
  bottom : ∀ D : Set (Fin 2 → ℝ), IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 a c)) D →
    D ∩ sphere (0 : Fin 2 → ℝ) δ = gapArc δ (x 0) (x' 0) ∧
      ∀ F : Set (Fin 2 → ℝ), IsPLBallFilling 2 (polygonSet (stackPolygon N Q R 0)) F →
        D \ ball (0 : Fin 2 → ℝ) δ = F

variable {n N k : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ} {δ : ℝ} {x x' : ℝ → Fin 2 → ℝ}

/-- The crossing points of a loop wall lie on the box boundary. -/
theorem IsLoopWall.x_mem_sphere (h : IsLoopWall n P w a c δ N Q R x x') {t : ℝ}
    (ht : t ∈ Icc 0 δ) : x t ∈ sphere (0 : Fin 2 → ℝ) δ := by
  have h1 : |x t 1| = δ := by
    rcases h.x_side with h' | h' <;> rw [h' t ht] <;> simp [abs_of_pos h.pos]
  exact (mem_sphere_zero_two h.pos).2 ⟨⟨(h.x_zero t ht).le, h1.le⟩, Or.inr h1⟩

theorem IsLoopWall.x'_mem_sphere (h : IsLoopWall n P w a c δ N Q R x x') {t : ℝ}
    (ht : t ∈ Icc 0 δ) : x' t ∈ sphere (0 : Fin 2 → ℝ) δ := by
  have h1 : |x' t 1| = δ := by
    rcases h.x'_side with h' | h' <;> rw [h' t ht] <;> simp [abs_of_pos h.pos]
  exact (mem_sphere_zero_two h.pos).2 ⟨⟨(h.x'_zero t ht).le, h1.le⟩, Or.inr h1⟩

/-- A loop on the left of a box cut meets the box boundary in the left arc. -/
theorem IsBoxLeft.inter_sphere {D : Set (Fin 2 → ℝ)} {y y' : Fin 2 → ℝ}
    (hL : IsBoxLeft D y y' δ) (hy : y ∈ D) (hy' : y' ∈ D) (hδ : 0 < δ) (hy1 : y 1 = δ)
    (hy0 : |y 0| < δ) (hy'1 : y' 1 = -δ) (hy'0 : |y' 0| < δ) :
    D ∩ sphere (0 : Fin 2 → ℝ) δ = boxArc y y' (-δ) δ := by
  ext z
  constructor
  · rintro ⟨hzD, hzs⟩
    rcases sphere_subset_boxArc_union hδ hy1 hy0 hy'1 hy'0 hzs with hz | hz
    · by_cases hzy : z ∈ ({y, y'} : Set (Fin 2 → ℝ))
      · rcases hzy with rfl | rfl
        · exact left_mem_boxArc _
        · exact right_mem_boxArc _
      · exact absurd hzD (hL.2 ⟨hz, hzy⟩)
    · exact hz
  · intro hz
    refine ⟨?_, boxArc_subset_sphere hδ hy1 hy0 hy'1 hy'0 (by simp [abs_of_pos hδ]) hz⟩
    by_cases hzy : z ∈ ({y, y'} : Set (Fin 2 → ℝ))
    · rcases hzy with rfl | rfl
      · exact hy
      · exact hy'
    · exact interior_subset (hL.1 ⟨hz, hzy⟩)

/-- The loop polygon of a loop at the front, as a merged polygon. -/
theorem stackLoop_zero_eq (hk : 1 ≤ k) (hPk : P k = 0) :
    stackLoop P w 0 0 0 (k - 1) = stackPolygon (k + 1) P w 0 := by
  have := stackLoop_zero_eq_stackPolygon P w 0 hk
  rwa [show stackVertex P w 0 k = 0 by simp [stackVertex, hPk]] at this

/-- The outer path of a loop at the front. -/
theorem loopOuter_zero (hk : 1 ≤ k) (t : ℝ) (y y' : Fin 2 → ℝ) :
    loopOuter P w 0 (k - 1) t y y' = y' :: ((List.range k).map (stackVertex P w t) ++ [y]) := by
  rw [loopOuter, show k - 1 + 1 - 0 = k by omega, List.range_eq_range']

/-- The crossing point on the edge `[v (k - 1), v k]` lies on the merged polygon. -/
theorem mem_polygonSet_merged {y : Fin 2 → ℝ} (hk : 1 ≤ k)
    (hy : y ∈ segment ℝ (stackVertex P w 0 (k - 1)) (stackVertex P w 0 k)) :
    y ∈ polygonSet (stackPolygon (k + 1) P w 0) := by
  rw [stackPolygon, polygonSet_map_range _ (by omega)]
  refine mem_iUnion₂.2 ⟨k - 1, Finset.mem_range.2 (by omega), ?_⟩
  simpa only [cycSucc, show k - 1 + 1 = k by omega, show k < k + 1 by omega, ↓reduceIte]

/-- The crossing point on the edge `[v (n - 1), v 0]` lies on the merged polygon. -/
theorem mem_polygonSet_merged' {y : Fin 2 → ℝ} (hk : 1 ≤ k) (hPk : P k = 0)
    (hPn : P (n - 1) = 0)
    (hy : y ∈ segment ℝ (stackVertex P w 0 (n - 1)) (stackVertex P w 0 0)) :
    y ∈ polygonSet (stackPolygon (k + 1) P w 0) := by
  rw [stackPolygon, polygonSet_map_range _ (by omega)]
  refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), ?_⟩
  simp only [cycSucc, show ¬ (k + 1 < k + 1) by omega, ↓reduceIte]
  rwa [show stackVertex P w 0 (n - 1) = stackVertex P w 0 k by simp [stackVertex, hPk, hPn]] at hy

/-- **The wall of a loop entering from above and leaving below**, at the front of the stack. -/
theorem isLoopWall_wall (hδ : 0 < δ) (hbox : ∀ t ∈ Icc 0 δ, IsLoopWallBox n k P w δ t)
    (hpl : IsStackPlanar n P w) (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hfill : ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) 0)) Da →
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) δ)) Db →
      ∃ B, IsPLBallFilling 3 (stackSphere (k + 4) (wallBase P k δ) (wallDir P w k n) 0 δ Da Db) B)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hgap : ∀ D, IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D → ![δ, 0] ∉ D) :
    IsLoopWall n P w 0 (k - 1) δ (k + 4) (wallBase P k δ) (wallDir P w k n)
      (fun t => stackVertex (wallBase P k δ) (wallDir P w k n) t k)
      (fun t => stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)) := by
  have h0 := hbox 0 ⟨le_rfl, hδ.le⟩
  have hk := h0.two_le
  have hn := h0.lt
  have hprev : (0 + n - 1) % n = n - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hδ, hpl.wall (by omega) hn hPk hPn ?_ ?_ δ, fun t ht => (hbox t ht).simple, hfill,
    fun t i hi => by rw [zero_add]; exact stackVertex_wall_of_lt (by omega), fun t ht => ?_,
    ⟨_, _, _, _, fun t => ⟨rfl, rfl⟩⟩, Or.inl fun t ht => (hbox t ht).x_one,
    Or.inr fun t ht => (hbox t ht).x'_one, fun t ht => (hbox t ht).x_zero,
    fun t ht => (hbox t ht).x'_zero, fun t ht he => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ⟨(hbox t ht).norm_below hδ, ?_⟩, fun t ht => ?_, fun D hD => ?_⟩
  · have := h0.above; simp [stackVertex] at this; linarith
  · have := h0.below; simp [stackVertex] at this; linarith
  · have hb := hbox t ht
    rw [hb.polygonSet_wall, loopOuter_zero (by omega),
      boxArc_eq_gapArc hδ hb.x_one hb.x_zero hb.x'_one hb.x'_zero]
  · have hb := hbox t ht
    have := hb.x_one
    rw [he, hb.x'_one] at this
    linarith
  · rw [show k - 1 + 1 = k by omega]; exact (hbox t ht).mem_seg
  · rw [hprev]; exact (hbox t ht).mem_seg'
  · have hb := hbox t ht
    have := abs_apply_le_norm_two (stackVertex P w t (k - 1)) 1
    rw [abs_of_pos (by linarith [hb.above])] at this
    linarith [hb.above]
  · intro y hy hyb
    rw [loopOuter_zero (by omega)] at hy
    exact (hbox t ht).outer y hy hyb
  · rw [stackLoop_zero_eq (by omega) hPk] at hD
    obtain ⟨F₀, hF₀⟩ := h0.simple.exists_isPLBallFilling
    have hb := h0.bottom hδ hPk hPn hM hD (hgap D hD) hF₀
    have cut := h0.isBoxCut_merged hδ hPk hPn
    refine ⟨?_, fun F hF => (h0.bottom hδ hPk hPn hM hD (hgap D hD) hF).2⟩
    rw [hb.1.inter_sphere (hD.subset cut.mem_left) (hD.subset cut.mem_right) hδ h0.x_one
      h0.x_zero h0.x'_one h0.x'_zero, boxArc_eq_gapArc hδ h0.x_one h0.x_zero h0.x'_one h0.x'_zero]

/-- A filling containing the open segment between two points of the box boundary, and missing the
rest of the boundary, meets the boundary in the segment. -/
theorem inter_sphere_eq_segment {D : Set (Fin 2 → ℝ)} {y y' : Fin 2 → ℝ}
    (hL : openSegment ℝ y y' ⊆ interior D)
    (hR : sphere (0 : Fin 2 → ℝ) δ \ segment ℝ y y' ⊆ Dᶜ) (hy : y ∈ D) (hy' : y' ∈ D)
    (hs : segment ℝ y y' ⊆ sphere (0 : Fin 2 → ℝ) δ) :
    D ∩ sphere (0 : Fin 2 → ℝ) δ = segment ℝ y y' := by
  ext z
  constructor
  · rintro ⟨hzD, hzs⟩
    by_contra hz
    exact hR ⟨hzs, hz⟩ hzD
  · intro hz
    refine ⟨?_, hs hz⟩
    by_cases hzy : z = y
    · exact hzy ▸ hy
    by_cases hzy' : z = y'
    · exact hzy' ▸ hy'
    exact interior_subset (hL (mem_openSegment_of_ne_left_right (Ne.symm hzy) (Ne.symm hzy') hz))

/-- **The wall of a loop with both edges pointing up**, at the front of the stack. -/
theorem isLoopWall_topWall (hδ : 0 < δ) (hbox : ∀ t ∈ Icc 0 δ, IsLoopTopWallBox n k P w δ t)
    (hpl : IsStackPlanar n P w) (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hfill : ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) 0)) Da →
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) δ)) Db →
      ∃ B, IsPLBallFilling 3
        (stackSphere (k + 2) (topWallBase P k δ) (topWallDir P w k n) 0 δ Da Db) B)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hgap : ∀ D, IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D → ![δ, 0] ∉ D) :
    IsLoopWall n P w 0 (k - 1) δ (k + 2) (topWallBase P k δ) (topWallDir P w k n)
      (fun t => stackVertex (topWallBase P k δ) (topWallDir P w k n) t k)
      (fun t => stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1)) := by
  have h0 := hbox 0 ⟨le_rfl, hδ.le⟩
  have hk := h0.two_le
  have hn := h0.lt
  have hprev : (0 + n - 1) % n = n - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hδ, hpl.topWall (by omega) hn hPk hPn ?_ ?_ δ, fun t ht => (hbox t ht).simple, hfill,
    fun t i hi => by rw [zero_add]; exact stackVertex_topWall_of_lt (by omega), fun t ht => ?_,
    ⟨_, _, _, _, fun t => ⟨rfl, rfl⟩⟩, Or.inl fun t ht => (hbox t ht).x_one,
    Or.inl fun t ht => (hbox t ht).x'_one, fun t ht => (hbox t ht).x_zero,
    fun t ht => (hbox t ht).x'_zero, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ⟨?_, ?_⟩, fun t ht => ?_, fun D hD => ?_⟩
  · have := h0.above; simp [stackVertex] at this; linarith
  · have := h0.above'; simp [stackVertex] at this; linarith
  · have hb := hbox t ht
    rw [hb.polygonSet_topWall, loopOuter_zero (by omega),
      segment_eq_gapArc hδ hb.x_one hb.x_zero hb.x'_one hb.x'_zero]
  · have hnd := (hbox t ht).simple.nodup
    rw [stackPolygon_topWall] at hnd
    have := (List.nodup_append.1 hnd).2.1
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at this
    exact this
  · rw [show k - 1 + 1 = k by omega]; exact (hbox t ht).mem_seg
  · rw [hprev]; exact (hbox t ht).mem_seg'
  · have hb := hbox t ht
    have := abs_apply_le_norm_two (stackVertex P w t 0) 1
    rw [abs_of_pos (by linarith [hb.above'])] at this
    linarith [hb.above']
  · have hb := hbox t ht
    have := abs_apply_le_norm_two (stackVertex P w t (k - 1)) 1
    rw [abs_of_pos (by linarith [hb.above])] at this
    linarith [hb.above]
  · intro y hy hyb
    rw [loopOuter_zero (by omega)] at hy
    exact (hbox t ht).outer y hy hyb
  · rw [stackLoop_zero_eq (by omega) hPk] at hD
    obtain ⟨F₀, hF₀⟩ := h0.simple.exists_isPLBallFilling
    have hb := h0.bottom hδ hPk hPn hM hD (hgap D hD) hF₀
    refine ⟨?_, fun F hF => (h0.bottom hδ hPk hPn hM hD (hgap D hD) hF).2.2⟩
    have hs := segment_eq_gapArc hδ h0.x_one h0.x_zero h0.x'_one h0.x'_zero
    rw [inter_sphere_eq_segment hb.1 hb.2.1
      (hD.subset (mem_polygonSet_merged (by omega) h0.mem_seg))
      (hD.subset (mem_polygonSet_merged' (by omega) hPk hPn h0.mem_seg'))
      (hs ▸ gapArc_subset_sphere _ _ _), hs]

/-- The flip of a point on a flipped segment lies on the segment. -/
theorem flipEquiv_mem_segment {y p q : Fin 2 → ℝ}
    (hy : y ∈ segment ℝ (flipEquiv p) (flipEquiv q)) : flipEquiv y ∈ segment ℝ p q := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hy
  exact ⟨s, u, hs, hu, hsu, by simp only [map_add, map_smul, flipEquiv_flipEquiv]⟩

theorem pathSet_map_flipEquiv (l : List (Fin 2 → ℝ)) :
    pathSet (l.map flipEquiv) = flipEquiv '' pathSet l :=
  pathSet_map flipEquiv.toLinearMap.toAffineMap l

theorem image_flipEquiv_sphere (δ : ℝ) :
    flipEquiv '' sphere (0 : Fin 2 → ℝ) δ = sphere 0 δ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_flipEquiv]
    exact mem_sphere_zero_iff_norm.1 hz
  · intro hy
    refine ⟨flipEquiv y, ?_, flipEquiv_flipEquiv y⟩
    rw [mem_sphere_zero_iff_norm, norm_flipEquiv]
    exact mem_sphere_zero_iff_norm.1 hy

theorem image_flipEquiv_image (S : Set (Fin 2 → ℝ)) : flipEquiv '' (flipEquiv '' S) = S := by
  rw [image_image]; simp

theorem loopOuter_flip (P w : ℕ → Fin 2 → ℝ) (a c : ℕ) (t : ℝ) (y y' : Fin 2 → ℝ) :
    (loopOuter (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) a c t y y').map flipEquiv =
      loopOuter P w a c t (flipEquiv y) (flipEquiv y') := by
  simp only [loopOuter, List.map_cons, List.map_append, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp [stackVertex_map]

theorem stackLoop_flip (P w : ℕ → Fin 2 → ℝ) (a c : ℕ) :
    stackLoop (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) 0 0 a c =
      (stackLoop P w 0 0 a c).map flipEquiv := by
  simp only [stackLoop, List.map_append, List.map_map, List.map_singleton, map_zero]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [stackVertex_map]

/-- A crossing point on the top or bottom side is off the gap. -/
theorem ne_gap_of_side {y : Fin 2 → ℝ} (hδ : 0 < δ) (h : y 1 = δ ∨ y 1 = -δ) :
    y ≠ ![δ, 0] := by
  rintro rfl
  rcases h with h | h <;> simp at h <;> linarith

/-- **The flip of a loop wall** is a loop wall of the flipped stack. -/
theorem IsLoopWall.flip
    (h : IsLoopWall n (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) a c δ N Q R x x') :
    IsLoopWall n P w a c δ N (fun j => flipEquiv (Q j)) (fun j => flipEquiv (R j))
      (fun t => flipEquiv (x t)) (fun t => flipEquiv (x' t)) := by
  have hδ := h.pos
  have he : ∀ S : Set (Fin 2 → ℝ), runChart flipEquiv 0 '' S = flipEquiv '' S := fun S =>
    image_congr fun y _ => runChart_flipEquiv_apply y
  have hv : ∀ t i, flipEquiv (stackVertex (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j))
      t i) = stackVertex P w t i := fun t i => by rw [stackVertex_map, flipEquiv_flipEquiv]
  have hxg : ∀ t ∈ Icc 0 δ, x t ≠ ![δ, 0] := fun t ht => ne_gap_of_side hδ (by
    rcases h.x_side with h' | h'
    · exact Or.inl (h' t ht)
    · exact Or.inr (h' t ht))
  have hx'g : ∀ t ∈ Icc 0 δ, x' t ≠ ![δ, 0] := fun t ht => ne_gap_of_side hδ (by
    rcases h.x'_side with h' | h'
    · exact Or.inl (h' t ht)
    · exact Or.inr (h' t ht))
  have hO : ∀ t, pathSet (loopOuter P w a c t (flipEquiv (x t)) (flipEquiv (x' t))) =
      flipEquiv '' pathSet (loopOuter (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) a c t
        (x t) (x' t)) := fun t => by
    rw [← loopOuter_flip, pathSet_map_flipEquiv]
  obtain ⟨u, v, u', v', huv⟩ := h.affine
  refine ⟨hδ, h.planar.map flipEquiv, fun t ht => (h.simple t ht).map_stackPolygon flipEquiv,
    fun Da Db hDa hDb => exists_stackSphere_filling_map flipEquiv h.filling Da Db hDa hDb,
    fun t i hi => by rw [stackVertex_map, h.vertex_eq t i hi, hv], fun t ht => ?_,
    ⟨flipEquiv u, flipEquiv v, flipEquiv u', flipEquiv v', fun t => by
      rw [(huv t).1, (huv t).2, map_add, map_smul, map_add, map_smul]; exact ⟨rfl, rfl⟩⟩,
    ?_, ?_, fun t ht => by simpa using h.x_zero t ht, fun t ht => by simpa using h.x'_zero t ht,
    fun t ht he' => h.ne t ht (flipEquiv.injective he'), fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht y hy hyb => ?_, fun D hD => ?_⟩
  · rw [polygonSet_stackPolygon_map, he, h.polygonSet_eq t ht, image_union, hO,
      image_flipEquiv_gapArc hδ (h.x_mem_sphere ht) (hxg t ht) (h.x'_mem_sphere ht) (hx'g t ht)]
  · rcases h.x_side with h' | h'
    · exact Or.inr fun t ht => by simp [h' t ht]
    · exact Or.inl fun t ht => by simp [h' t ht]
  · rcases h.x'_side with h' | h'
    · exact Or.inr fun t ht => by simp [h' t ht]
    · exact Or.inl fun t ht => by simp [h' t ht]
  · rw [← hv t c, ← hv t (c + 1)]
    exact flipEquiv_mem_segment (by
      rw [flipEquiv_flipEquiv, flipEquiv_flipEquiv]; exact h.x_seg t ht)
  · rw [← hv, ← hv]
    exact flipEquiv_mem_segment (by
      rw [flipEquiv_flipEquiv, flipEquiv_flipEquiv]; exact h.x'_seg t ht)
  · rw [← hv, ← hv, norm_flipEquiv, norm_flipEquiv]; exact h.far t ht
  · rw [hO] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzb : z ∈ closedBall (0 : Fin 2 → ℝ) δ := by
      rw [mem_closedBall_zero_iff, ← norm_flipEquiv]; exact mem_closedBall_zero_iff.1 hyb
    rcases h.outer t ht z hz hzb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hD' : IsPLBallFilling 2 (polygonSet (stackLoop (fun j => flipEquiv (P j))
        (fun j => flipEquiv (w j)) 0 0 a c)) (runChart flipEquiv 0 '' D) := by
      rw [stackLoop_flip]
      have := hD.image (runChart flipEquiv 0)
      rw [← polygonSet_map_runChart] at this
      convert this using 2
      exact List.map_congr_left fun y _ => (runChart_flipEquiv_apply y).symm
    obtain ⟨h1, h2⟩ := h.bottom _ hD'
    rw [he] at h1
    have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
    refine ⟨?_, fun F hF => ?_⟩
    · have := congrArg (flipEquiv '' ·) h1
      rwa [image_inter flipEquiv.injective, image_flipEquiv_image, image_flipEquiv_sphere,
        image_flipEquiv_gapArc hδ (h.x_mem_sphere h0) (hxg 0 h0) (h.x'_mem_sphere h0)
          (hx'g 0 h0)] at this
    · have hF' : IsPLBallFilling 2 (polygonSet (stackPolygon N Q R 0))
          (runChart flipEquiv 0 '' F) := by
        have := hF.image (runChart flipEquiv 0)
        rw [polygonSet_stackPolygon_map] at this
        simpa only [he, image_flipEquiv_image] using this
      exact flip_sdiff_ball_eq (h2 _ hF')

theorem map_range'_shift {P' w' : ℕ → Fin 2 → ℝ} {s c : ℕ} {t : ℝ}
    (hv : ∀ i ≤ c, stackVertex P' w' t i = stackVertex P w t (s + i)) :
    (List.range' 0 (c + 1 - 0)).map (stackVertex P' w' t) =
      (List.range' s (s + c + 1 - s)).map (stackVertex P w t) := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map,
    show c + 1 - 0 = c + 1 by omega, show s + c + 1 - s = c + 1 by omega]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  simp only [Function.comp_apply, zero_add]
  exact hv i (by omega)

/-- **Translating a loop wall** from a rotated copy of the stack, with the loop at the front, to
the stack itself, with the loop at the vertices `s, …, s + c`. -/
theorem IsLoopWall.shift {P' w' : ℕ → Fin 2 → ℝ} {s : ℕ}
    (h : IsLoopWall n P' w' 0 c δ N Q R x x')
    (hv : ∀ t, ∀ i ≤ c + 1, stackVertex P' w' t i = stackVertex P w t (s + i))
    (hprev : ∀ t, stackVertex P' w' t ((0 + n - 1) % n) = stackVertex P w t ((s + n - 1) % n)) :
    IsLoopWall n P w s (s + c) δ N Q R x x' := by
  have hO : ∀ t y y', loopOuter P' w' 0 c t y y' = loopOuter P w s (s + c) t y y' :=
    fun t y y' => by
      simp only [loopOuter]
      rw [map_range'_shift fun i hi => hv t i (by omega)]
  have hL : stackLoop P' w' 0 0 0 c = stackLoop P w 0 0 s (s + c) := by
    simp only [stackLoop]
    rw [map_range'_shift fun i hi => hv 0 i (by omega)]
  refine ⟨h.pos, h.planar, h.simple, h.filling, fun t i hi => ?_, fun t ht => ?_, h.affine,
    h.x_side, h.x'_side, h.x_zero, h.x'_zero, h.ne, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun D hD => ?_⟩
  · rw [h.vertex_eq t i (by omega), zero_add, hv t i (by omega)]
  · rw [h.polygonSet_eq t ht, hO]
  · rw [show s + c + 1 = s + (c + 1) by omega, ← hv t c (by omega), ← hv t (c + 1) le_rfl]
    exact h.x_seg t ht
  · have e0 : stackVertex P' w' t 0 = stackVertex P w t s := hv t 0 (by omega)
    rw [← hprev, ← e0]
    exact h.x'_seg t ht
  · have e0 : stackVertex P' w' t 0 = stackVertex P w t s := hv t 0 (by omega)
    rw [← e0, ← hv t c (by omega)]
    exact h.far t ht
  · intro y hy hyb
    rw [← hO] at hy
    exact h.outer t ht y hy hyb
  · rw [← hL] at hD
    exact h.bottom D hD

/-- The walls at the front of the stack, when the edge out of the loop points up. -/
theorem exists_isLoopWall_front_up {b g : ℝ} (hb : 0 < b) (hkn : k < n)
    (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0) (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ |P 0 1|)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) (hg : 0 < g)
    (hgap : ∀ D, IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D →
      ∀ ε ∈ Ioc 0 g, ![ε, 0] ∉ D) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ N Q R x x', IsLoopWall n P w 0 (k - 1) δ N Q R x x' := by
  rcases steep_up_or_down hd₂ with hd₂ | hd₂
  · obtain ⟨δ₀, hδ₀, hδb, hbox⟩ :=
      exists_loopTopWallBox hb hkn hpl hsimple hPk hPn hM hd₁ hd₂ hw
    obtain ⟨δ₁, hδ₁, hfill⟩ :=
      exists_loopTopWalledStack_filling hb hkn hpl hsimple hPk hPn hM hd₁ hd₂ hw
    refine ⟨min δ₀ (min δ₁ g), lt_min hδ₀ (lt_min hδ₁ hg), (min_le_left _ _).trans_lt hδb,
      fun δ hδ hδδ₀ => ⟨_, _, _, _, _, isLoopWall_topWall hδ
        (hbox δ hδ (hδδ₀.trans (min_le_left _ _))) hpl hPk hPn
        (hfill δ hδ (hδδ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))) hM
        fun D hD => hgap D hD δ ⟨hδ, hδδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))⟩⟩⟩
  · obtain ⟨δ₀, hδ₀, hδb, hbox⟩ :=
      exists_loopWallBox hb hkn hpl hsimple hPk hPn hM hd₁ hd₂ hw
    obtain ⟨δ₁, hδ₁, hfill⟩ :=
      exists_loopWalledStack_filling hb hkn hpl hsimple hPk hPn hM hd₁ hd₂ hw
    refine ⟨min δ₀ (min δ₁ g), lt_min hδ₀ (lt_min hδ₁ hg), (min_le_left _ _).trans_lt hδb,
      fun δ hδ hδδ₀ => ⟨_, _, _, _, _, isLoopWall_wall hδ
        (hbox δ hδ (hδδ₀.trans (min_le_left _ _))) hpl hPk hPn
        (hfill δ hδ (hδδ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))) hM
        fun D hD => hgap D hD δ ⟨hδ, hδδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))⟩⟩⟩

/-- **The walls of a loop at the front of the stack**, in all four sign cases: the two cases with
the edge out of the loop pointing down are the flips of the two others. -/
theorem exists_isLoopWall_front {b g : ℝ} (hb : 0 < b) (hkn : k < n)
    (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0) (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ |P (k - 1) 1|) (hd₂ : 4 * |P 0 0| ≤ |P 0 1|)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) (hg : 0 < g)
    (hgap : ∀ D, IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D →
      ∀ ε ∈ Ioc 0 g, ![ε, 0] ∉ D) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ N Q R x x', IsLoopWall n P w 0 (k - 1) δ N Q R x x' := by
  rcases steep_up_or_down hd₁ with hd₁ | hd₁
  · exact exists_isLoopWall_front_up hb hkn hpl hsimple hPk hPn hM hd₁ hd₂ hw hg hgap
  obtain ⟨hpl', hsimple', hPk', hPn', hM', hw'⟩ := flip_loop_facts hpl hsimple hPk hPn hM hw
  have hgap' : ∀ D, IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1)
      (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) 0)) D →
      ∀ ε ∈ Ioc 0 g, ![ε, 0] ∉ D := fun D hD ε hε hεD => by
    have := hD.image (runChart flipEquiv 0)
    rw [polygonSet_stackPolygon_map, image_runChart_flipEquiv_image] at this
    refine hgap _ this ε hε ⟨_, hεD, ?_⟩
    rw [runChart_flipEquiv_apply, flipEquiv_gap]
  obtain ⟨δ₀, hδ₀, hδb, H⟩ := exists_isLoopWall_front_up hb hkn hpl' hsimple' hPk' hPn' hM'
    (by simpa using hd₁) (by simpa using hd₂) hw' hg hgap'
  refine ⟨δ₀, hδ₀, hδb, fun δ hδ hδδ₀ => ?_⟩
  obtain ⟨N, Q, R, x, x', h⟩ := H δ hδ hδδ₀
  exact ⟨_, _, _, _, _, h.flip⟩

/-- **The wall of each loop of the normal form** (`StackPinchThinFillingNormal`), in the
coordinates of the stack: for all small `δ` the loop `m` has a wall as in `IsLoopWall`. The proof
rotates the loop to the front (`loopRotate_facts`), takes the wall of the right sign case
(`exists_isLoopWall_front`) and translates it back (`IsLoopWall.shift`). -/
theorem exists_isLoopWall {b g : ℝ} {r : ℕ} {α β : ℕ → ℕ} (hb : 0 < b)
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
      ∀ ε ∈ Ioc 0 g, ![ε, 0] ∉ D) {m : ℕ} (hm : m < r) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ N Q R x x', IsLoopWall n P w (α m) (β m) δ N Q R x x' := by
  obtain ⟨hkn, hpl', hsimple', hPk', hPn', hloop', hPk1, hP0, hw'⟩ :=
    loopRotate_facts hpl hsimple hq hαβ hsep hoff hw hm
  obtain ⟨hab, hbn⟩ := hαβ m hm
  have hn : 0 < n := by omega
  have hM := hloop' ▸ hloop m hm
  obtain ⟨δ₀, hδ₀, hδb, H⟩ := exists_isLoopWall_front hb hkn hpl' hsimple' hPk' hPn' hM
    (by rw [hPk1]; exact (hsteep m hm).2) (by rw [hP0]; exact (hsteep m hm).1) hw' hg
    (fun D hD => by rw [hloop'] at hD; exact hgap m hm D hD)
  refine ⟨δ₀, hδ₀, hδb, fun δ hδ hδδ₀ => ?_⟩
  obtain ⟨N, Q, R, x, x', h⟩ := H δ hδ hδδ₀
  have h' := h.shift (P := P) (w := w) (s := α m) (fun t i hi => by
      simp only [stackVertex]
      rw [show i + α m = α m + i by omega, Nat.mod_eq_of_lt (by omega)])
    (fun t => by
      simp only [stackVertex]
      rw [show (0 + n - 1) % n + α m = α m + n - 1 by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega])
  rw [show α m + (β m + 1 - α m - 1) = β m by omega] at h'
  exact ⟨N, Q, R, x, x', h'⟩

/-- A finite family of properties each holding for all small `δ` holds simultaneously for all
small `δ`. -/
theorem exists_forall_lt_of_forall_lt {r : ℕ} {p : ℕ → ℝ → Prop} {b : ℝ} (hb : 0 < b)
    (h : ∀ m < r, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → p m δ) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ m < r, p m δ := by
  induction r with
  | zero => exact ⟨b / 2, by linarith, by linarith, fun _ _ _ m hm => absurd hm (by omega)⟩
  | succ r ih =>
    obtain ⟨δ₁, hδ₁, hδ₁b, H₁⟩ := ih fun m hm => h m (by omega)
    obtain ⟨δ₂, hδ₂, H₂⟩ := h r (by omega)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans_lt hδ₁b,
      fun δ hδ hδδ₀ m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact H₁ δ hδ (hδδ₀.trans (min_le_left _ _)) m hm
    · exact H₂ δ hδ (hδδ₀.trans (min_le_right _ _))

/-- **The walls of all loops of the normal form** at one common small `δ`. -/
theorem exists_isLoopWall_all {b g : ℝ} {r : ℕ} {α β : ℕ → ℕ} (hb : 0 < b)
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
  exists_forall_lt_of_forall_lt hb fun m hm => by
    obtain ⟨δ₀, hδ₀, -, H⟩ :=
      exists_isLoopWall hb hpl hsimple hq hαβ hsep hoff hloop hsteep hw hg hgap hm
    exact ⟨δ₀, hδ₀, H⟩

end LoopWall

/-! ### The crossing order -/

section Order

/-- **A continuous function without zeros keeps its sign** on an interval `[0, δ]`. -/
theorem pos_of_forall_ne_zero {φ : ℝ → ℝ} {δ : ℝ} (hφ : ContinuousOn φ (Icc 0 δ))
    (hne : ∀ t ∈ Icc 0 δ, φ t ≠ 0) (h0 : 0 < φ 0) : ∀ t ∈ Icc 0 δ, 0 < φ t := by
  intro t ht
  by_contra hle
  push Not at hle
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 (hφ.mono (Icc_subset_Icc le_rfl ht.2))
    ⟨hle, h0.le⟩
  exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0

theorem mem_uIcc_iff_mul_nonpos {a c d : ℝ} : a ∈ uIcc c d ↔ (a - c) * (a - d) ≤ 0 := by
  rw [mem_uIcc, mul_nonpos_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
  · rintro (h | h)
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **A moving point stays off a moving interval** if it never meets the ends. -/
theorem notMem_uIcc_of_forall_ne {a c d : ℝ → ℝ} {δ : ℝ} (ha : ContinuousOn a (Icc 0 δ))
    (hc : ContinuousOn c (Icc 0 δ)) (hd : ContinuousOn d (Icc 0 δ))
    (hac : ∀ t ∈ Icc 0 δ, a t ≠ c t) (had : ∀ t ∈ Icc 0 δ, a t ≠ d t)
    (h0 : a 0 ∉ uIcc (c 0) (d 0)) : ∀ t ∈ Icc 0 δ, a t ∉ uIcc (c t) (d t) := by
  have key := pos_of_forall_ne_zero (φ := fun t => (a t - c t) * (a t - d t))
    ((ha.sub hc).mul (ha.sub hd))
    (fun t ht => mul_ne_zero (sub_ne_zero.2 (hac t ht)) (sub_ne_zero.2 (had t ht)))
    (by rw [mem_uIcc_iff_mul_nonpos] at h0; push Not at h0; exact h0)
  intro t ht hmem
  rw [mem_uIcc_iff_mul_nonpos] at hmem
  exact absurd (key t ht) (not_lt.2 hmem)

/-- Two closed intervals none of whose ends lies in the other are disjoint. -/
theorem disjoint_uIcc_of_notMem {a b c d : ℝ} (ha : a ∉ uIcc c d) (hb : b ∉ uIcc c d)
    (hc : c ∉ uIcc a b) (hd : d ∉ uIcc a b) : Disjoint (uIcc a b) (uIcc c d) := by
  rw [Set.disjoint_left]
  intro θ h₁ h₂
  have hab : a ⊓ b = a ∨ a ⊓ b = b := by
    rcases le_total a b with h | h
    · exact Or.inl (inf_eq_left.2 h)
    · exact Or.inr (inf_eq_right.2 h)
  have hcd : c ⊓ d = c ∨ c ⊓ d = d := by
    rcases le_total c d with h | h
    · exact Or.inl (inf_eq_left.2 h)
    · exact Or.inr (inf_eq_right.2 h)
  rcases le_total (a ⊓ b) (c ⊓ d) with h | h
  · have hL : c ⊓ d ∈ uIcc a b := ⟨h, h₂.1.trans h₁.2⟩
    rcases hcd with e | e <;> rw [e] at hL
    · exact hc hL
    · exact hd hL
  · have hL : a ⊓ b ∈ uIcc c d := ⟨h, h₁.1.trans h₂.2⟩
    rcases hab with e | e <;> rw [e] at hL
    · exact ha hL
    · exact hb hL

/-- The perimeter coordinate of a crossing point moving affinely along one side of the box is
affine. -/
theorem boxAngle_affine_of_side {δ : ℝ} (hδ : 0 < δ) {y : ℝ → Fin 2 → ℝ} {u v : Fin 2 → ℝ}
    (hy : ∀ t, y t = u + t • v)
    (hside : (∀ t ∈ Icc 0 δ, y t 1 = δ) ∨ (∀ t ∈ Icc 0 δ, y t 1 = -δ)) :
    ∃ A B : ℝ, ∀ t ∈ Icc 0 δ, boxAngle δ (y t) = A + t * B := by
  rcases hside with hs | hs
  · exact ⟨2 * δ - u 0, -v 0, fun t ht => by
      rw [boxAngle_top (hs t ht), hy]; simp; ring⟩
  · exact ⟨6 * δ + u 0, v 0, fun t ht => by
      rw [boxAngle_bottom hδ (hs t ht), hy]; simp; ring⟩

/-- **The perimeter coordinates of the crossing points of a loop wall are affine** in the
height. -/
theorem IsLoopWall.exists_boxAngle_affine {n N : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ} {δ : ℝ}
    {x x' : ℝ → Fin 2 → ℝ} (h : IsLoopWall n P w a c δ N Q R x x') :
    ∃ A B A' B' : ℝ, ∀ t ∈ Icc 0 δ,
      boxAngle δ (x t) = A + t * B ∧ boxAngle δ (x' t) = A' + t * B' := by
  obtain ⟨u, v, u', v', huv⟩ := h.affine
  obtain ⟨A, B, hA⟩ := boxAngle_affine_of_side h.pos (fun t => (huv t).1) h.x_side
  obtain ⟨A', B', hA'⟩ := boxAngle_affine_of_side h.pos (fun t => (huv t).2) h.x'_side
  exact ⟨A, B, A', B', fun t ht => ⟨hA t ht, hA' t ht⟩⟩

/-- The perimeter coordinates of the crossing points of a loop wall, as continuous functions of
the height. -/
theorem IsLoopWall.exists_boxAngle_continuous {n N : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ}
    {δ : ℝ} {x x' : ℝ → Fin 2 → ℝ} (h : IsLoopWall n P w a c δ N Q R x x') :
    ∃ f f' : ℝ → ℝ, ContinuousOn f (Icc 0 δ) ∧ ContinuousOn f' (Icc 0 δ) ∧ ∀ t ∈ Icc 0 δ,
      boxAngle δ (x t) = f t ∧ boxAngle δ (x' t) = f' t := by
  obtain ⟨A, B, A', B', hA⟩ := h.exists_boxAngle_affine
  exact ⟨fun t => A + t * B, fun t => A' + t * B',
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn,
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn, hA⟩

/-- **Points inside two different edges of a simple polygon differ.** -/
theorem IsSimplePolygon.ne_of_mem_edge {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {f : ℕ → E} (h : IsSimplePolygon ((List.range n).map f)) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) {y z : E} (hy : y ∈ segment ℝ (f i) (f (cycSucc n i))) (hy₁ : y ≠ f i)
    (hy₂ : y ≠ f (cycSucc n i)) (hz : z ∈ segment ℝ (f j) (f (cycSucc n j))) : y ≠ z := by
  rintro rfl
  have he := (mem_cycleEdges_map_range (f := f) (by omega)).2 ⟨i, hi, rfl⟩
  have hf := (mem_cycleEdges_map_range (f := f) (by omega)).2 ⟨j, hj, rfl⟩
  have hne : (f i, f (cycSucc n i)) ≠ (f j, f (cycSucc n j)) := fun e =>
    hij (List.inj_on_of_nodup_map h.nodup (List.mem_range.2 hi) (List.mem_range.2 hj)
      (Prod.mk.inj e).1)
  rcases (h.segment_inter_subset _ he _ hf hne ⟨hy, hz⟩).1 with e | e
  · exact hy₁ e
  · exact hy₂ e

/-- The vertex before `a` in a cycle of `n` vertices. -/
theorem prev_mod_eq {a n : ℕ} (ha : a < n) :
    (a + n - 1) % n = if a = 0 then n - 1 else a - 1 := by
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show a + n - 1 = (a - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cycSucc_prev {a n : ℕ} (ha : a < n) : cycSucc n ((a + n - 1) % n) = a := by
  rw [prev_mod_eq ha, cycSucc]
  split_ifs <;> omega

/-- The vertices next to the loops of the normal form sit at the origin. -/
theorem loop_ends_zero {n r : ℕ} {P : ℕ → Fin 2 → ℝ} {α β : ℕ → ℕ} (hq : P (n - 1) = 0)
    (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) {m : ℕ} (hm : m < r) :
    P (β m + 1) = 0 ∧ P ((α m + n - 1) % n) = 0 := by
  obtain ⟨hab, hbn⟩ := hαβ m hm
  have hfree : ∀ i < n, (∀ m' < r, ¬ (α m' ≤ i ∧ i ≤ β m')) → P i = 0 := fun i hi h =>
    not_not.1 fun h' => by
      obtain ⟨m', hm', h1⟩ := (hoff i hi).1 h'
      exact h m' hm' h1
  refine ⟨hfree _ hbn fun m' hm' ⟨h1, h2⟩ => ?_, ?_⟩
  · rcases lt_trichotomy m m' with h | rfl | h
    · have := hsep m hm m' hm' h; omega
    · omega
    · have := hsep m' hm' m hm h; omega
  · rw [prev_mod_eq (by omega)]
    split_ifs with h0
    · exact hq
    · refine hfree _ (by omega) fun m' hm' ⟨h1, h2⟩ => ?_
      rcases lt_trichotomy m m' with h | rfl | h
      · have := hsep m hm m' hm' h; omega
      · omega
      · have := hsep m' hm' m hm h; omega

theorem norm_stackVertex_lt {P w : ℕ → Fin 2 → ℝ} {δ t : ℝ} {i : ℕ} (hδ : 0 < δ)
    (ht : t ∈ Icc 0 δ) (hP : P i = 0) (hw : 4 * ‖w i‖ ≤ 1) : ‖stackVertex P w t i‖ < δ := by
  rw [stackVertex, hP, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  nlinarith [ht.1, ht.2, norm_nonneg (w i)]

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
  {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}

/-- **The crossing points of different loops differ** at every height: above the bottom they lie
inside different edges of the simple level polygon, and at the bottom they lie in the fillings of
different loops, which meet only at the pinch. -/
theorem crossings_ne
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0})
    {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') {t : ℝ} (ht : t ∈ Icc 0 δ) :
    x m t ≠ x m' t ∧ x m t ≠ x' m' t ∧ x' m t ≠ x m' t ∧ x' m t ≠ x' m' t := by
  have h := hW m hm
  have h' := hW m' hm'
  have hδ := h.pos
  rcases ht.1.eq_or_lt with ht0 | ht0
  · -- at the bottom: the fillings of different loops meet only at the pinch
    subst ht0
    have hs : ∀ y ∈ D m ∩ D m', y ∉ sphere (0 : Fin 2 → ℝ) δ := fun y hy hys => by
      have := hDd m hm m' hm' hmm hy
      rw [mem_singleton_iff] at this
      rw [this, mem_sphere_zero_iff_norm, norm_zero] at hys
      exact hδ.ne hys
    have hin : ∀ {l : ℕ} (hl : l < r), x l 0 ∈ D l ∧ x' l 0 ∈ D l := fun {l} hl => by
      have hb := ((hW l hl).bottom _ (hD l hl)).1
      have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
      have e1 := left_mem_gapArc (q := x' l 0) ((hW l hl).x_mem_sphere h0)
      have e2 := right_mem_gapArc (p := x l 0) ((hW l hl).x'_mem_sphere h0)
      rw [← hb] at e1 e2
      exact ⟨e1.1, e2.1⟩
    refine ⟨fun e => hs _ ⟨(hin hm).1, e ▸ (hin hm').1⟩ (h.x_mem_sphere ht),
      fun e => hs _ ⟨(hin hm).1, e ▸ (hin hm').2⟩ (h.x_mem_sphere ht),
      fun e => hs _ ⟨(hin hm).2, e ▸ (hin hm').1⟩ (h.x'_mem_sphere ht),
      fun e => hs _ ⟨(hin hm).2, e ▸ (hin hm').2⟩ (h.x'_mem_sphere ht)⟩
  · -- above the bottom: different edges of the simple level polygon
    have hP := hsimple t ⟨ht0, ht.2.trans hδb⟩
    have hrun : ∀ {l : ℕ}, l < r → P (β l) ≠ 0 := fun hl =>
      (hoff _ (by have := hαβ _ hl; omega)).2 ⟨_, hl, (hαβ _ hl).1, le_rfl⟩
    -- the edge of each crossing point and its ends
    have hxe : ∀ {l : ℕ} (hl : l < r), x l t ∈ segment ℝ (stackVertex P w t (β l))
        (stackVertex P w t (cycSucc n (β l))) ∧ x l t ≠ stackVertex P w t (β l) ∧
        x l t ≠ stackVertex P w t (cycSucc n (β l)) := fun {l} hl => by
      have hW' := hW l hl
      have hsucc : cycSucc n (β l) = β l + 1 := by
        simp only [cycSucc, (hαβ l hl).2, ↓reduceIte]
      rw [hsucc]
      have hn := norm_stackVertex_lt (P := P) (w := w) hδ ht (loop_ends_zero hq hαβ hsep hoff hl).1
        (hw _ (hαβ _ hl).2)
      have hx := mem_sphere_zero_iff_norm.1 (hW'.x_mem_sphere ht)
      refine ⟨hW'.x_seg t ht, fun e => ?_, fun e => ?_⟩
      · have := (hW'.far t ht).2; rw [← e, hx] at this; exact lt_irrefl _ this
      · rw [e] at hx; rw [hx] at hn; exact lt_irrefl _ hn
    have hxe' : ∀ {l : ℕ} (hl : l < r), x' l t ∈ segment ℝ
        (stackVertex P w t ((α l + n - 1) % n))
        (stackVertex P w t (cycSucc n ((α l + n - 1) % n))) ∧
        x' l t ≠ stackVertex P w t ((α l + n - 1) % n) ∧
        x' l t ≠ stackVertex P w t (cycSucc n ((α l + n - 1) % n)) := fun hl => by
      have hW' := hW _ hl
      rw [cycSucc_prev (by have := hαβ _ hl; omega)]
      have hn := norm_stackVertex_lt (P := P) (w := w) hδ ht (loop_ends_zero hq hαβ hsep hoff hl).2
        (hw _ (Nat.mod_lt _ (by have := hαβ _ hl; omega)))
      have hx := mem_sphere_zero_iff_norm.1 (hW'.x'_mem_sphere ht)
      refine ⟨hW'.x'_seg t ht, fun e => ?_, fun e => ?_⟩
      · rw [e] at hx; rw [hx] at hn; exact lt_irrefl _ hn
      · have := (hW'.far t ht).1; rw [← e, hx] at this; exact lt_irrefl _ this
    -- the edges are different
    have hββ : β m ≠ β m' := by
      rcases lt_or_gt_of_ne hmm with h1 | h1
      · have := hsep m hm m' hm' h1; have := hαβ m' hm'; omega
      · have := hsep m' hm' m hm h1; have := hαβ m hm; omega
    have hαα : (α m + n - 1) % n ≠ (α m' + n - 1) % n := by
      have hne : α m ≠ α m' := by
        rcases lt_or_gt_of_ne hmm with h1 | h1
        · have := hsep m hm m' hm' h1; have := hαβ m hm; omega
        · have := hsep m' hm' m hm h1; have := hαβ m' hm'; omega
      have ha := hαβ m hm
      have ha' := hαβ m' hm'
      rw [prev_mod_eq (a := α m) (by omega), prev_mod_eq (a := α m') (by omega)]
      split_ifs <;> omega
    have hβα : ∀ {l l' : ℕ}, l < r → l' < r → β l ≠ (α l' + n - 1) % n := fun hl hl' e =>
      hrun hl (e ▸ (loop_ends_zero hq hαβ hsep hoff hl').2)
    have hβn : ∀ {l : ℕ}, l < r → β l < n := fun hl => by have := hαβ _ hl; omega
    have hαn : ∀ {l : ℕ}, l < r → (α l + n - 1) % n < n := fun hl =>
      Nat.mod_lt _ (by have := hαβ _ hl; omega)
    exact ⟨hP.ne_of_mem_edge (hβn hm) (hβn hm') hββ (hxe hm).1 (hxe hm).2.1 (hxe hm).2.2
        (hxe hm').1,
      hP.ne_of_mem_edge (hβn hm) (hαn hm') (hβα hm hm') (hxe hm).1 (hxe hm).2.1 (hxe hm).2.2
        (hxe' hm').1,
      hP.ne_of_mem_edge (hαn hm) (hβn hm') (fun e => hβα hm' hm e.symm) (hxe' hm).1
        (hxe' hm).2.1 (hxe' hm).2.2 (hxe hm').1,
      hP.ne_of_mem_edge (hαn hm) (hαn hm') hαα (hxe' hm).1 (hxe' hm).2.1 (hxe' hm).2.2
        (hxe' hm').1⟩

/-- **The gap arcs of different loops are disjoint at every height.** At the bottom they lie in
the fillings of the loops, which meet only at the pinch. The perimeter coordinates of the
crossing points move affinely and never agree (`crossings_ne`), so no crossing point of one loop
ever enters the gap arc of another, and the arcs stay disjoint. -/
theorem disjoint_gapArc
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0})
    {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') {t : ℝ} (ht : t ∈ Icc 0 δ) :
    Disjoint (gapArc δ (x m t) (x' m t)) (gapArc δ (x m' t) (x' m' t)) := by
  have h := hW m hm
  have h' := hW m' hm'
  have hδ := h.pos
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  obtain ⟨a, a', ca, ca', hA⟩ := h.exists_boxAngle_continuous
  obtain ⟨c, c', cc, cc', hC⟩ := h'.exists_boxAngle_continuous
  have hne := fun {s : ℝ} (hs : s ∈ Icc 0 δ) =>
    crossings_ne hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm hm' hmm hs
  have hang : ∀ {y z : Fin 2 → ℝ}, y ∈ sphere (0 : Fin 2 → ℝ) δ → z ∈ sphere 0 δ → y ≠ z →
      boxAngle δ y ≠ boxAngle δ z := fun hy hz hyz e => hyz (boxAngle_injOn hδ hy hz e)
  -- the angles never agree
  have h1 : ∀ s ∈ Icc 0 δ, a s ≠ c s := fun s hs => by
    rw [← (hA s hs).1, ← (hC s hs).1]
    exact hang (h.x_mem_sphere hs) (h'.x_mem_sphere hs) (hne hs).1
  have h2 : ∀ s ∈ Icc 0 δ, a s ≠ c' s := fun s hs => by
    rw [← (hA s hs).1, ← (hC s hs).2]
    exact hang (h.x_mem_sphere hs) (h'.x'_mem_sphere hs) (hne hs).2.1
  have h3 : ∀ s ∈ Icc 0 δ, a' s ≠ c s := fun s hs => by
    rw [← (hA s hs).2, ← (hC s hs).1]
    exact hang (h.x'_mem_sphere hs) (h'.x_mem_sphere hs) (hne hs).2.2.1
  have h4 : ∀ s ∈ Icc 0 δ, a' s ≠ c' s := fun s hs => by
    rw [← (hA s hs).2, ← (hC s hs).2]
    exact hang (h.x'_mem_sphere hs) (h'.x'_mem_sphere hs) (hne hs).2.2.2
  -- at the bottom no crossing point lies in the other gap arc
  have hb := (h.bottom _ (hD m hm)).1
  have hb' := (h'.bottom _ (hD m' hm')).1
  have hout : ∀ y, y ∈ gapArc δ (x m 0) (x' m 0) → y ∉ gapArc δ (x m' 0) (x' m' 0) :=
    fun y hy hy' => by
      have hyD : y ∈ D m := (hb.symm ▸ hy : y ∈ D m ∩ _).1
      have hyD' : y ∈ D m' := (hb'.symm ▸ hy' : y ∈ D m' ∩ _).1
      have := hDd m hm m' hm' hmm ⟨hyD, hyD'⟩
      rw [mem_singleton_iff] at this
      have hys := hy.1
      rw [this, mem_sphere_zero_iff_norm, norm_zero] at hys
      exact hδ.ne hys
  have e0 := hA 0 h0
  have f0 := hC 0 h0
  have ha0 : a 0 ∉ uIcc (c 0) (c' 0) := fun hmem => hout _ (left_mem_gapArc (h.x_mem_sphere h0))
    ⟨h.x_mem_sphere h0, by rw [e0.1, f0.1, f0.2]; exact hmem⟩
  have ha'0 : a' 0 ∉ uIcc (c 0) (c' 0) := fun hmem =>
    hout _ (right_mem_gapArc (h.x'_mem_sphere h0))
      ⟨h.x'_mem_sphere h0, by rw [e0.2, f0.1, f0.2]; exact hmem⟩
  have hc0 : c 0 ∉ uIcc (a 0) (a' 0) := fun hmem =>
    hout _ ⟨h'.x_mem_sphere h0, by rw [e0.1, e0.2, f0.1]; exact hmem⟩
      (left_mem_gapArc (h'.x_mem_sphere h0))
  have hc'0 : c' 0 ∉ uIcc (a 0) (a' 0) := fun hmem =>
    hout _ ⟨h'.x'_mem_sphere h0, by rw [e0.1, e0.2, f0.2]; exact hmem⟩
      (right_mem_gapArc (h'.x'_mem_sphere h0))
  -- so none does at any height
  have hI := disjoint_uIcc_of_notMem
    (notMem_uIcc_of_forall_ne ca cc cc' h1 h2 ha0 t ht)
    (notMem_uIcc_of_forall_ne ca' cc cc' h3 h4 ha'0 t ht)
    (notMem_uIcc_of_forall_ne cc ca ca'
      (fun s hs => (h1 s hs).symm) (fun s hs => (h3 s hs).symm) hc0 t ht)
    (notMem_uIcc_of_forall_ne cc' ca ca'
      (fun s hs => (h2 s hs).symm) (fun s hs => (h4 s hs).symm) hc'0 t ht)
  rw [Set.disjoint_left]
  rintro y ⟨-, hy⟩ ⟨-, hy'⟩
  rw [(hA t ht).1, (hA t ht).2] at hy
  rw [(hC t ht).1, (hC t ht).2] at hy'
  exact Set.disjoint_left.1 hI hy hy'

/-- A point of a path through a mapped range lies on one of its edges. -/
theorem mem_pathSet_map_range {E : Type*} [AddCommGroup E] [Module ℝ E] {g : ℕ → E} {k : ℕ}
    {y : E} (hy : y ∈ pathSet ((List.range (k + 2)).map g)) :
    ∃ i < k + 1, y ∈ segment ℝ (g i) (g (i + 1)) := by
  have hl : (List.range (k + 2)).map g = g 0 :: g 1 :: (List.range k).map (fun i => g (i + 2)) := by
    rw [List.range_succ_eq_map, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]
  rw [hl, mem_pathSet_iff, ← hl, pathEdges_map_range g (k + 1)] at hy
  obtain ⟨e, he, hye⟩ := hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  exact ⟨i, List.mem_range.1 hi, hye⟩

/-- **The outer path of a loop lies on the edges of the level polygon** next to the loop: the
edge into vertex `a` and the edges out of the vertices `a, …, c`. -/
theorem mem_edge_of_mem_loopOuter {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {a c : ℕ} {t : ℝ}
    {z z' y : Fin 2 → ℝ} (hac : a ≤ c) (hcn : c + 1 < n)
    (hz : z ∈ segment ℝ (stackVertex P w t c) (stackVertex P w t (c + 1)))
    (hz' : z' ∈ segment ℝ (stackVertex P w t ((a + n - 1) % n)) (stackVertex P w t a))
    (hy : y ∈ pathSet (loopOuter P w a c t z z')) :
    ∃ i, (i = (a + n - 1) % n ∨ (a ≤ i ∧ i ≤ c)) ∧
      y ∈ segment ℝ (stackVertex P w t i) (stackVertex P w t (cycSucc n i)) := by
  set v := stackVertex P w t
  set k := c + 1 - a with hk
  set g : ℕ → Fin 2 → ℝ := fun j => if j = 0 then z' else if j ≤ k then v (a + (j - 1)) else z
  have hl : loopOuter P w a c t z z' = (List.range (k + 2)).map g := by
    rw [map_range_eq_cons_append g k, loopOuter, List.range'_eq_map_range, List.map_map]
    simp only [g, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega, show k + 1 ≠ 0 by omega]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    simp [show i + 1 ≤ k by omega, v]
  rw [hl] at hy
  obtain ⟨i, hi, hyi⟩ := mem_pathSet_map_range hy
  have hcs : ∀ j, j < c + 1 → cycSucc n j = j + 1 := fun j hj => by
    simp only [cycSucc, show j + 1 < n by omega, ↓reduceIte]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · refine ⟨(a + n - 1) % n, Or.inl rfl, ?_⟩
    rw [cycSucc_prev (by omega)]
    simp only [g, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show 1 ≤ k by omega, zero_add,
      Nat.sub_self, add_zero] at hyi
    exact (convex_segment _ _).segment_subset hz' (right_mem_segment ℝ _ _) hyi
  · rcases Nat.lt_or_ge i k with hik | hik
    · refine ⟨a + (i - 1), Or.inr ⟨by omega, by omega⟩, ?_⟩
      rw [hcs _ (by omega)]
      simp only [g, show i ≠ 0 by omega, show i ≤ k by omega, show i + 1 ≠ 0 by omega,
        show i + 1 ≤ k by omega, ↓reduceIte, Nat.add_sub_cancel] at hyi
      rwa [show a + (i - 1) + 1 = a + i by omega]
    · have hik' : i = k := by omega
      subst hik'
      refine ⟨c, Or.inr ⟨hac, le_rfl⟩, ?_⟩
      rw [hcs c (by omega)]
      simp only [g, show k ≠ 0 by omega, le_rfl, show k + 1 ≠ 0 by omega,
        show ¬ (k + 1 ≤ k) by omega, ↓reduceIte] at hyi
      rw [show a + (k - 1) = c by omega] at hyi
      exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hz hyi

/-- **The outer paths of different loops are disjoint at every height.** Above the bottom they lie
on disjoint sets of edges of the simple level polygon, and a common vertex of two such edges is
either a vertex of both loops, impossible, or a vertex near the pinch, inside the box; at the
bottom they lie in the fillings of different loops, which meet only at the pinch. -/
theorem disjoint_loopOuter
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0})
    {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') {t : ℝ} (ht : t ∈ Icc 0 δ) :
    Disjoint (pathSet (loopOuter P w (α m) (β m) t (x m t) (x' m t)))
      (pathSet (loopOuter P w (α m') (β m') t (x m' t) (x' m' t))) := by
  have h := hW m hm
  have h' := hW m' hm'
  have hδ := h.pos
  -- a point of an outer path inside the box is a crossing point, on the box boundary
  have hball : ∀ {l : ℕ} (hl : l < r) {y : Fin 2 → ℝ},
      y ∈ pathSet (loopOuter P w (α l) (β l) t (x l t) (x' l t)) → ‖y‖ < δ → False :=
    fun {l} hl {y} hy hyn => by
      rcases (hW l hl).outer t ht y hy (mem_closedBall_zero_iff.2 hyn.le) with rfl | rfl
      · rw [mem_sphere_zero_iff_norm.1 ((hW l hl).x_mem_sphere ht)] at hyn; exact lt_irrefl _ hyn
      · rw [mem_sphere_zero_iff_norm.1 ((hW l hl).x'_mem_sphere ht)] at hyn; exact lt_irrefl _ hyn
  rw [Set.disjoint_left]
  intro y hy hy'
  rcases ht.1.eq_or_lt with ht0 | ht0
  · -- at the bottom
    subst ht0
    have hsub : ∀ {l : ℕ} (hl : l < r), pathSet (loopOuter P w (α l) (β l) 0 (x l 0) (x' l 0)) ⊆
        D l := fun {l} hl z hz => by
      obtain ⟨F, hF⟩ := ((hW l hl).simple 0 ht).exists_isPLBallFilling
      have he := ((hW l hl).bottom _ (hD l hl)).2 F hF
      have hzF : z ∈ F := hF.subset (by rw [(hW l hl).polygonSet_eq 0 ht]; exact Or.inl hz)
      rw [← he] at hzF
      exact hzF.1
    have := hDd m hm m' hm' hmm ⟨hsub hm hy, hsub hm' hy'⟩
    rw [mem_singleton_iff] at this
    subst this
    exact hball hm hy (by rw [norm_zero]; exact hδ)
  · -- above the bottom
    have hP := hsimple t ⟨ht0, ht.2.trans hδb⟩
    obtain ⟨hab, hbn⟩ := hαβ m hm
    obtain ⟨hab', hbn'⟩ := hαβ m' hm'
    obtain ⟨i, hi, hyi⟩ := mem_edge_of_mem_loopOuter hab hbn (h.x_seg t ht) (h.x'_seg t ht) hy
    obtain ⟨j, hj, hyj⟩ := mem_edge_of_mem_loopOuter hab' hbn' (h'.x_seg t ht) (h'.x'_seg t ht) hy'
    have hn : 0 < n := by omega
    have hin : ∀ {l : ℕ}, l < r → ∀ {i : ℕ}, (i = (α l + n - 1) % n ∨ (α l ≤ i ∧ i ≤ β l)) →
        i < n := fun {l} hl {i} hi => by
      have := hαβ l hl
      rcases hi with rfl | hi
      · exact Nat.mod_lt _ hn
      · omega
    -- a nonzero vertex of an edge next to a loop is a vertex of the loop
    have hrun : ∀ {l : ℕ}, l < r → ∀ {i s : ℕ}, (i = (α l + n - 1) % n ∨ (α l ≤ i ∧ i ≤ β l)) →
        (s = i ∨ s = cycSucc n i) → P s ≠ 0 → α l ≤ s ∧ s ≤ β l := fun {l} hl {i s} hi hs hPs => by
      have := hαβ l hl
      obtain ⟨hz1, hz2⟩ := loop_ends_zero hq hαβ hsep hoff hl
      rcases hi with rfl | hi
      · rcases hs with rfl | rfl
        · exact absurd hz2 hPs
        · rw [cycSucc_prev (by omega)]; exact ⟨le_rfl, this.1⟩
      · rcases hs with rfl | rfl
        · exact hi
        · rw [show cycSucc n i = i + 1 by simp only [cycSucc, show i + 1 < n by omega,
            ↓reduceIte]] at hPs ⊢
          rcases hi.2.lt_or_eq with hlt | rfl
          · exact ⟨by omega, hlt⟩
          · exact absurd hz1 hPs
    -- the two edges differ
    have hij : i ≠ j := by
      rintro rfl
      have hloc : ∀ s, (s = i ∨ s = cycSucc n i) → P s ≠ 0 → False := fun s hs hPs => by
        have h1 := hrun hm hi hs hPs
        have h2 := hrun hm' hj hs hPs
        rcases lt_or_gt_of_ne hmm with hl | hl
        · have := hsep m hm m' hm' hl; omega
        · have := hsep m' hm' m hm hl; omega
      -- an edge next to two loops has both ends at the origin; so the point is in the box
      have hPi : P i = 0 := not_not.1 fun hPs => hloc i (Or.inl rfl) hPs
      have hPi' : P (cycSucc n i) = 0 := not_not.1 fun hPs => hloc _ (Or.inr rfl) hPs
      have hn1 := norm_stackVertex_lt (w := w) hδ ht hPi (hw _ (hin hm hi))
      have hn2 := norm_stackVertex_lt (w := w) hδ ht hPi' (hw _ (cycSucc_lt (by omega)))
      have : ‖y‖ < δ := by
        have := (convex_ball (0 : Fin 2 → ℝ) δ).segment_subset (mem_ball_zero_iff.2 hn1)
          (mem_ball_zero_iff.2 hn2) hyi
        exact mem_ball_zero_iff.1 this
      exact hball hm hy this
    -- so the point is a common vertex
    have hmapi := (mem_cycleEdges_map_range (f := stackVertex P w t) (by omega)).2
      ⟨i, hin hm hi, rfl⟩
    have hmapj := (mem_cycleEdges_map_range (f := stackVertex P w t) (by omega)).2
      ⟨j, hin hm' hj, rfl⟩
    have hne : (stackVertex P w t i, stackVertex P w t (cycSucc n i)) ≠
        (stackVertex P w t j, stackVertex P w t (cycSucc n j)) := fun e =>
      hij (List.inj_on_of_nodup_map hP.nodup (List.mem_range.2 (hin hm hi))
        (List.mem_range.2 (hin hm' hj)) (Prod.mk.inj e).1)
    obtain ⟨hv1, hv2⟩ := hP.segment_inter_subset _ hmapi _ hmapj hne ⟨hyi, hyj⟩
    have hvert : ∀ {s s' : ℕ}, s < n → s' < n → y = stackVertex P w t s →
        y = stackVertex P w t s' → s = s' := fun hs hs' e e' =>
      List.inj_on_of_nodup_map hP.nodup (List.mem_range.2 hs) (List.mem_range.2 hs')
        (e.symm.trans e')
    obtain ⟨s, hs, hys⟩ : ∃ s, (s = i ∨ s = cycSucc n i) ∧ y = stackVertex P w t s := by
      rcases hv1 with e | e
      · exact ⟨i, Or.inl rfl, e⟩
      · exact ⟨_, Or.inr rfl, e⟩
    obtain ⟨s', hs', hys'⟩ : ∃ s', (s' = j ∨ s' = cycSucc n j) ∧ y = stackVertex P w t s' := by
      rcases hv2 with e | e
      · exact ⟨j, Or.inl rfl, e⟩
      · exact ⟨_, Or.inr rfl, e⟩
    have hsn : s < n := by
      rcases hs with rfl | rfl
      · exact hin hm hi
      · exact cycSucc_lt (by omega)
    have hsn' : s' < n := by
      rcases hs' with rfl | rfl
      · exact hin hm' hj
      · exact cycSucc_lt (by omega)
    have hss := hvert hsn hsn' hys hys'
    subst hss
    by_cases hPs : P s = 0
    · exact hball hm hy (by rw [hys]; exact norm_stackVertex_lt hδ ht hPs (hw _ hsn))
    · have h1 := hrun hm hi hs hPs
      have h2 := hrun hm' hj hs' hPs
      rcases lt_or_gt_of_ne hmm with hl | hl
      · have := hsep m hm m' hm' hl; omega
      · have := hsep m' hm' m hm hl; omega

/-- **The walled polygons of different loops are disjoint at every height**: the gap arcs are
disjoint (`disjoint_gapArc`), so are the outer paths (`disjoint_loopOuter`), and an outer path
meets the box only in its own crossing points, which lie on its own gap arc. -/
theorem disjoint_polygonSet_loopWall
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0})
    {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') {t : ℝ} (ht : t ∈ Icc 0 δ) :
    Disjoint (polygonSet (stackPolygon (N m) (Q m) (R m) t))
      (polygonSet (stackPolygon (N m') (Q m') (R m') t)) := by
  have hG := fun {l l'} (hl : l < r) (hl' : l' < r) (hll : l ≠ l') =>
    disjoint_gapArc hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hl hl' hll ht
  have hO := disjoint_loopOuter hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm hm' hmm ht
  -- an outer path misses the gap arcs of the other loops
  have hOG : ∀ {l l'} (hl : l < r) (hl' : l' < r), l ≠ l' →
      Disjoint (pathSet (loopOuter P w (α l) (β l) t (x l t) (x' l t)))
        (gapArc δ (x l' t) (x' l' t)) := fun {l l'} hl hl' hll => by
    rw [Set.disjoint_left]
    intro y hy hy'
    have hyb : y ∈ closedBall (0 : Fin 2 → ℝ) δ :=
      sphere_subset_closedBall (gapArc_subset_sphere _ _ _ hy')
    rcases (hW l hl).outer t ht y hy hyb with rfl | rfl
    · exact Set.disjoint_left.1 (hG hl hl' hll) (left_mem_gapArc ((hW l hl).x_mem_sphere ht)) hy'
    · exact Set.disjoint_left.1 (hG hl hl' hll) (right_mem_gapArc ((hW l hl).x'_mem_sphere ht))
        hy'
  rw [(hW m hm).polygonSet_eq t ht, (hW m' hm').polygonSet_eq t ht]
  exact Disjoint.union_left (Disjoint.union_right hO (hOG hm hm' hmm))
    (Disjoint.union_right (hOG hm' hm (Ne.symm hmm)).symm (hG hm hm' hmm))

/-- **The walled spheres of different loops are disjoint below the top**: the sides and bottom
caps of the walled stacks of different loops are disjoint. The sides are disjoint level by level
(`disjoint_polygonSet_loopWall`); the bottom caps are the fillings of the loops minus the open box
(`IsLoopWall.bottom`), which meet only at the pinch, inside the box. (The top caps are not compared
here.) -/
theorem disjoint_walledSide
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) (F : ℕ → Set (Fin 2 → ℝ))
    (hF : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) 0)) (F m))
    {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') :
    Disjoint (prism {0} (F m) ∪ stackSide (N m) (Q m) (R m) 0 δ)
      (prism {0} (F m') ∪ stackSide (N m') (Q m') (R m') 0 δ) := by
  have hδ := (hW m hm).pos
  have hFF : ∀ {l l'} (hl : l < r) (hl' : l' < r), l ≠ l' → Disjoint (F l) (F l') :=
    fun {l l'} hl hl' hll => by
      rw [Set.disjoint_left]
      intro y hy hy'
      rw [← ((hW l hl).bottom _ (hD l hl)).2 _ (hF l hl)] at hy
      rw [← ((hW l' hl').bottom _ (hD l' hl')).2 _ (hF l' hl')] at hy'
      have := hDd l hl l' hl' hll ⟨hy.1, hy'.1⟩
      rw [mem_singleton_iff] at this
      exact hy.2 (this ▸ mem_ball_self hδ)
  have hcap : ∀ {l l'} (hl : l < r) (hl' : l' < r), l ≠ l' →
      Disjoint (prism {0} (F l)) (stackSide (N l') (Q l') (R l') 0 δ) := fun {l l'} hl hl' hll => by
    rw [Set.disjoint_left]
    rintro p ⟨hp0, hpF⟩ ⟨-, hpW⟩
    rw [mem_singleton_iff.1 hp0] at hpW
    exact Set.disjoint_left.1 (hFF hl hl' hll) hpF ((hF l' hl').subset hpW)
  have hside : Disjoint (stackSide (N m) (Q m) (R m) 0 δ) (stackSide (N m') (Q m') (R m') 0 δ) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp0, hpW⟩ ⟨-, hpW'⟩
    exact Set.disjoint_left.1
      (disjoint_polygonSet_loopWall hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm hm' hmm hp0)
      hpW hpW'
  refine Disjoint.union_left (Disjoint.union_right ?_ (hcap hm hm' hmm))
    (Disjoint.union_right (hcap hm' hm (Ne.symm hmm)).symm hside)
  rw [Set.disjoint_left]
  rintro p ⟨-, hpF⟩ ⟨-, hpF'⟩
  exact Set.disjoint_left.1 (hFF hm hm' hmm) hpF hpF'

end Order

/-! ### The top caps of the walled stacks -/

section Top

/-- No point of the open box lies on a walled polygon. -/
theorem IsLoopWall.notMem_polygonSet_of_mem_ball {n N : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ}
    {δ : ℝ} {x x' : ℝ → Fin 2 → ℝ} (h : IsLoopWall n P w a c δ N Q R x x') {t : ℝ}
    (ht : t ∈ Icc 0 δ) {y : Fin 2 → ℝ} (hy : y ∈ ball (0 : Fin 2 → ℝ) δ) :
    y ∉ polygonSet (stackPolygon N Q R t) := by
  have hyn := mem_ball_zero_iff.1 hy
  rw [h.polygonSet_eq t ht]
  rintro (hyO | hyG)
  · rcases h.outer t ht y hyO (ball_subset_closedBall hy) with rfl | rfl
    · rw [mem_sphere_zero_iff_norm.1 (h.x_mem_sphere ht)] at hyn; exact lt_irrefl _ hyn
    · rw [mem_sphere_zero_iff_norm.1 (h.x'_mem_sphere ht)] at hyn; exact lt_irrefl _ hyn
  · rw [mem_sphere_zero_iff_norm.1 (gapArc_subset_sphere _ _ _ hyG)] at hyn
    exact lt_irrefl _ hyn

/-- **The top cap of a walled stack meets the closed box in the gap arc** (the vertical test of
§40a item 4 (a)). A point of the open box lies on no walled polygon, and it misses the bottom cap,
the filling of the loop minus the open box; so it misses the top cap too, by the vertical segment
over it in the walled ball (`IsPLBallFilling.mem_iff_mem_of_stackSphere`). A point of the top cap
on the box boundary off its frontier would be an interior point next to the open box. -/
theorem IsLoopWall.top_inter_closedBall {n N : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ} {δ : ℝ}
    {x x' : ℝ → Fin 2 → ℝ} (h : IsLoopWall n P w a c δ N Q R x x') {D E : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 a c)) D)
    (hE : IsPLBallFilling 2 (polygonSet (stackPolygon N Q R δ)) E) :
    E ∩ closedBall (0 : Fin 2 → ℝ) δ = gapArc δ (x δ) (x' δ) := by
  have hδ := h.pos
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  obtain ⟨F, hF⟩ := (h.simple 0 ⟨le_rfl, hδ.le⟩).exists_isPLBallFilling
  have hFD := (h.bottom D hD).2 F hF
  obtain ⟨B, hB⟩ := h.filling F E hF hE
  have hball : ∀ y ∈ ball (0 : Fin 2 → ℝ) δ, y ∉ E := fun y hy hyE => by
    have hiff := IsPLBallFilling.mem_iff_mem_of_stackSphere hδ h.planar hF hE hB
      (fun t ht => h.notMem_polygonSet_of_mem_ball ht hy)
    rw [← hFD] at hiff
    exact (hiff.2 hyE).2 hy
  have hW := h.polygonSet_eq δ hδ'
  ext y
  constructor
  · rintro ⟨hyE, hyb⟩
    have hys : y ∈ sphere (0 : Fin 2 → ℝ) δ := by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm (mem_closedBall_zero_iff.1 hyb) (not_lt.1 fun hlt => ?_)
      exact hball y (mem_ball_zero_iff.2 hlt) hyE
    by_cases hyW : y ∈ polygonSet (stackPolygon N Q R δ)
    · rw [hW] at hyW
      rcases hyW with hyO | hyG
      · rcases h.outer δ hδ' y hyO hyb with rfl | rfl
        · exact left_mem_gapArc (h.x_mem_sphere hδ')
        · exact right_mem_gapArc (h.x'_mem_sphere hδ')
      · exact hyG
    · exfalso
      have hyi : y ∈ interior E := by rw [hE.interior_eq]; exact ⟨hyE, hyW⟩
      have hcl : y ∈ closure (ball (0 : Fin 2 → ℝ) δ) := by
        rw [closure_ball _ hδ.ne']; exact hyb
      obtain ⟨z, hzi, hzb⟩ := mem_closure_iff.1 hcl _ isOpen_interior hyi
      exact hball z hzb (interior_subset hzi)
  · intro hy
    refine ⟨hE.subset (by rw [hW]; exact Or.inr hy),
      sphere_subset_closedBall (gapArc_subset_sphere _ _ _ hy)⟩

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
  {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}

/-- **The top cap of one loop misses the walled polygons of the others.** The gap arc of another
loop lies in the box and misses the gap arc of the loop; its outer path is connected, misses the
frontier of the top cap, and has its end in the box, off the top cap. -/
theorem disjoint_polygonSet_top
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) {m m' : ℕ} (hm : m < r)
    (hm' : m' < r) (hmm : m ≠ m') {E : Set (Fin 2 → ℝ)}
    (hE : IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) δ)) E) :
    Disjoint (polygonSet (stackPolygon (N m') (Q m') (R m') δ)) E := by
  have h := hW m hm
  have h' := hW m' hm'
  have hδ' : δ ∈ Icc 0 δ := ⟨h.pos.le, le_rfl⟩
  have htop := h.top_inter_closedBall (hD m hm) hE
  have hG := disjoint_gapArc hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm' hm (Ne.symm hmm) hδ'
  -- a point of the box in the top cap lies on the gap arc of the loop
  have hbox : ∀ y ∈ gapArc δ (x m' δ) (x' m' δ), y ∉ E := fun y hy hyE => by
    have : y ∈ E ∩ closedBall (0 : Fin 2 → ℝ) δ :=
      ⟨hyE, sphere_subset_closedBall (gapArc_subset_sphere _ _ _ hy)⟩
    rw [htop] at this
    exact Set.disjoint_left.1 hG hy this
  have hO : pathSet (loopOuter P w (α m') (β m') δ (x m' δ) (x' m' δ)) ⊆ Eᶜ := by
    have hWW := disjoint_polygonSet_loopWall hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm' hm
      (Ne.symm hmm) hδ'
    rcases hE.subset_or_subset (isPreconnected_pathSet _) (fun y hy hyS => by
        refine Set.disjoint_left.1 hWW ?_ hyS
        rw [h'.polygonSet_eq δ hδ']; exact Or.inl hy) with hsub | hsub
    · exfalso
      have hx' : x' m' δ ∈ pathSet (loopOuter P w (α m') (β m') δ (x m' δ) (x' m' δ)) :=
        mem_pathSet_of_mem (by simp [loopOuter])
      exact hbox _ (right_mem_gapArc (h'.x'_mem_sphere hδ')) (interior_subset (hsub hx'))
    · exact hsub
  rw [h'.polygonSet_eq δ hδ', Set.disjoint_union_left]
  exact ⟨Set.disjoint_left.2 fun y hy => hO hy, Set.disjoint_left.2 hbox⟩

/-- **The top caps of different loops are disjoint**: their frontiers are disjoint walled
polygons, each outside the other top cap (`disjoint_polygonSet_top`). -/
theorem disjoint_top
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) {m m' : ℕ} (hm : m < r)
    (hm' : m' < r) (hmm : m ≠ m') {E E' : Set (Fin 2 → ℝ)}
    (hE : IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) δ)) E)
    (hE' : IsPLBallFilling 2 (polygonSet (stackPolygon (N m') (Q m') (R m') δ)) E') :
    Disjoint E E' := by
  have hδ' : δ ∈ Icc 0 δ := ⟨(hW m hm).pos.le, le_rfl⟩
  have h1 := disjoint_polygonSet_top hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm hm' hmm hE
  have h2 := disjoint_polygonSet_top hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm' hm
    (Ne.symm hmm) hE'
  have hx : x m δ ∈ polygonSet (stackPolygon (N m) (Q m) (R m) δ) := by
    rw [(hW m hm).polygonSet_eq δ hδ']; exact Or.inr (left_mem_gapArc ((hW m hm).x_mem_sphere hδ'))
  have hx' : x m' δ ∈ polygonSet (stackPolygon (N m') (Q m') (R m') δ) := by
    rw [(hW m' hm').polygonSet_eq δ hδ']
    exact Or.inr (left_mem_gapArc ((hW m' hm').x_mem_sphere hδ'))
  exact hE.disjoint_of_disjoint_frontier hE' le_rfl
    (disjoint_polygonSet_loopWall hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm hm' hmm hδ')
    hx (Set.disjoint_left.1 h2 hx) hx' (Set.disjoint_left.1 h1 hx')

/-- **The walled balls of different loops are disjoint.** Their spheres are disjoint: below the
top by `disjoint_walledSide`, and at the top by `disjoint_top` and `disjoint_polygonSet_top`. A
walled ball lies above the bottom level and meets it only in its sphere, so a point of the bottom
cap of one loop lies outside the walled ball of another
(`IsPLBallFilling.disjoint_of_disjoint_frontier`). -/
theorem disjoint_walledBall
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
    {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') : Disjoint (B m) (B m') := by
  have hδ := (hW m hm).pos
  -- the spheres are disjoint
  have hS : ∀ {l l'} (hl : l < r) (hl' : l' < r), l ≠ l' →
      Disjoint (stackSphere (N l) (Q l) (R l) 0 δ (F l) (E l))
        (stackSphere (N l') (Q l') (R l') 0 δ (F l') (E l')) := fun {l l'} hl hl' hll => by
    have hlow := disjoint_walledSide hsimple hq hαβ hsep hoff hw hδb hW D hD hDd F hF hl hl' hll
    have htop : ∀ {i j} (hi : i < r) (hj : j < r), i ≠ j →
        Disjoint (prism {δ} (E i)) (prism {0} (F j) ∪ stackSide (N j) (Q j) (R j) 0 δ ∪
          prism {δ} (E j)) := fun {i j} hi hj hij => by
      rw [Set.disjoint_left]
      rintro p ⟨hp0, hpE⟩ ((⟨hp0', -⟩ | ⟨-, hpW⟩) | ⟨-, hpE'⟩)
      · rw [mem_singleton_iff.1 hp0] at hp0'
        exact hδ.ne' (mem_singleton_iff.1 hp0')
      · rw [mem_singleton_iff.1 hp0] at hpW
        exact Set.disjoint_left.1 (disjoint_polygonSet_top hsimple hq hαβ hsep hoff hw hδb hW D
          hD hDd hi hj hij (hE i hi)) hpW hpE
      · exact Set.disjoint_left.1 (disjoint_top hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hi hj
          hij (hE i hi) (hE j hj)) hpE hpE'
    unfold stackSphere
    rw [Set.disjoint_union_left, Set.disjoint_union_right]
    exact ⟨⟨hlow, (htop hl' hl (Ne.symm hll)).symm.mono_left subset_union_left⟩,
      htop hl hl' hll⟩
  -- the walled balls lie above the bottom level and meet it in their spheres
  have hlow : ∀ {l} (hl : l < r), ∀ p ∈ stackSphere (N l) (Q l) (R l) 0 δ (F l) (E l), 0 ≤ p 0 :=
    fun {l} hl p hp => by
      rcases hp with (⟨hp0, -⟩ | ⟨hp0, -⟩) | ⟨hp0, -⟩
      · rw [mem_singleton_iff.1 hp0]
      · exact hp0.1
      · rw [mem_singleton_iff.1 hp0]; exact hδ.le
  have hwit : ∀ {l l'} (hl : l < r) (hl' : l' < r), l ≠ l' →
      ∃ p ∈ stackSphere (N l) (Q l) (R l) 0 δ (F l) (E l), p ∉ B l' := fun {l l'} hl hl' hll => by
    obtain ⟨y, hy⟩ := (hF l hl).interior_nonempty
    refine ⟨Fin.cons 0 y, Or.inl (Or.inl ⟨by simp, by simpa using interior_subset hy⟩),
      fun hp => ?_⟩
    have hpS := (hB l' hl').mem_of_ge ((hB l' hl').ge_of_forall_ge (hlow hl')) hp (by simp)
    exact Set.disjoint_left.1 (hS hl hl' hll)
      (Or.inl (Or.inl ⟨by simp, by simpa using interior_subset hy⟩)) hpS
  obtain ⟨p, hp, hpB⟩ := hwit hm hm' hmm
  obtain ⟨p', hp', hpB'⟩ := hwit hm' hm (Ne.symm hmm)
  exact (hB m hm).disjoint_of_disjoint_frontier (hB m' hm') (by norm_num) (hS hm hm' hmm) hp hpB
    hp' hpB'

end Top

end FCT.Geometry
