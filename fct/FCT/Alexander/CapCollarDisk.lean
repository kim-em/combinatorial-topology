module

public import FCT.Alexander.CapCollar
public import FCT.Alexander.LocalCollar

/-!
# The collar of a flat cap from the complementary disk

This file proves `CapCollarCircleAt` (`FCT.Alexander.CapCollar`) outright, and with it the collar
and push steps for flat caps (`PetalCapCollarSideAt`, `PetalCapPushAt`). No triangulation is
used: the cutting circle is read off in a disk chart of the other side of the cap.

* **The other side of a disk** (`PLHomeo.exists_sphere_complement_disk`): a PL disk `E` in a PL
  2-sphere `S` has a complementary PL disk `D`, with `E ∪ D = S` and `E ∩ D` the rim of `E`. The
  rim cuts `S` into two disks (`PLHomeo.hasDiskCut`), `E` lies in one of them, and a disk inside a
  disk with the same rim is all of it (`PLHomeo.subset_of_chartRim_eq`, invariance of domain in
  the square).
* **Moving a rim point to a corner** (`PLHomeo.exists_chartRim_eq_corner`): a bi-PL self-map of
  the square boundary taking the point to the corner `(1, -1)` (`CircleArc`) extends over the
  square.
* **The wedge polygon** (`exists_squareWedge`): a compact set `Z` of the square meeting its
  boundary at most in the corner `q₀ = (1, -1)`, and a local cone there, lies, apart from `q₀`,
  in the interior of a convex polygon `D₀` of the square meeting the boundary only in `Z ∩ {q₀}`:
  the square shrunk by a margin and cut near `q₀` by a wedge `κ s ≤ t`, `κ t ≤ s` in the corner
  coordinates `s = 1 - y₀`, `t = 1 + y₁`. The directions of `Z` at `q₀` stay away from the two
  edges at the corner, by compactness of the link of `Z` and the cone property. The frontier of
  `D₀` is a PL circle (pseudo-radial projection, `exists_plHomeo_frontier_diskBoundary`).
* **`capCollarCircleAt`**: the bad set `Z` of `D` (the points far above the level, the closures of
  the points below it and of the points at it off the rim, and the cone caps) is polyhedral and
  meets the rim at most in `p` (by the side and slice hypotheses). In a chart of `D` sending `p`
  to the corner, the region is `E` together with the part of `D` outside the open wedge polygon,
  and the cutting circle is the frontier of the polygon.
* The unconditional steps: `petalCapCircleSideAt`, `petalCapCollarSideAt`, `petalCapPushAt`.

The triangulation route of `PetalCapFrontierCircleAt` is no longer needed.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Convex polygons in the square -/

section Polygon

/-- The linear form `y ↦ a * y 0 + b * y 1` of the plane. -/
noncomputable def planeForm (a b : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

theorem planeForm_apply (a b : ℝ) (y : Fin 2 → ℝ) : planeForm a b y = a * y 0 + b * y 1 := by
  simp [planeForm]

theorem mem_closedDisk_two_iff (y : Fin 2 → ℝ) : y ∈ closedDisk 2 ↔ |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
  simp [closedDisk, pi_norm_le_iff_of_nonneg, Fin.forall_fin_two, Real.norm_eq_abs]

theorem abs_sub_le_norm_sub (y z : Fin 2 → ℝ) (i : Fin 2) : |y i - z i| ≤ ‖y - z‖ := by
  have := norm_le_pi_norm (y - z) i
  rwa [Pi.sub_apply, Real.norm_eq_abs] at this

/-- **A convex polygon given by finitely many inequalities inside the square**: its frontier is a
PL circle, it is closed, and the strict inequalities give interior points. -/
theorem polygon_of_ineqs {J : Type*} [Fintype J] (a b c : J → ℝ) (hc : ∀ j, 0 < c j)
    (hsub : {y : Fin 2 → ℝ | ∀ j, a j * y 0 + b j * y 1 ≤ c j} ⊆ closedDisk 2) :
    Nonempty (PLHomeo (frontier {y : Fin 2 → ℝ | ∀ j, a j * y 0 + b j * y 1 ≤ c j})
      (diskBoundary 2)) ∧ IsClosed {y : Fin 2 → ℝ | ∀ j, a j * y 0 + b j * y 1 ≤ c j} ∧
      {y : Fin 2 → ℝ | ∀ j, a j * y 0 + b j * y 1 < c j} ⊆
        interior {y : Fin 2 → ℝ | ∀ j, a j * y 0 + b j * y 1 ≤ c j} := by
  set ℓ : J → (Fin 2 → ℝ) →L[ℝ] ℝ := fun j => planeForm (a j / c j) (b j / c j)
  have hℓ : ∀ j y, ℓ j y ≤ 1 ↔ a j * y 0 + b j * y 1 ≤ c j := fun j y => by
    simp only [ℓ, planeForm_apply]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_one (hc j)]
  have heq : {y : Fin 2 → ℝ | ∀ j, a j * y 0 + b j * y 1 ≤ c j} = {y | ∀ j, ℓ j y ≤ 1} := by
    ext y
    simp only [mem_ofPred_eq, hℓ]
  have hb : Bornology.IsBounded {y : Fin 2 → ℝ | ∀ j, ℓ j y ≤ 1} :=
    heq ▸ isBounded_closedBall.subset hsub
  refine ⟨heq ▸ ⟨(exists_plHomeo_frontier_diskBoundary hb).choose⟩, ?_, ?_⟩
  · simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  · refine interior_maximal (fun y hy j => (hy j).le) ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

/-- On a compact part of the square missing its boundary, the coordinates keep a margin. -/
theorem exists_margin {K : Set (Fin 2 → ℝ)} (hKc : IsCompact K) (hK : K ⊆ closedDisk 2)
    (hKb : ∀ y ∈ K, y ∉ diskBoundary 2) :
    ∃ τ, 0 < τ ∧ τ < 1 ∧ ∀ y ∈ K, |y 0| ≤ 1 - τ ∧ |y 1| ≤ 1 - τ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun y hy => hy.elim⟩
  obtain ⟨y₀, hy₀, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
  have hlt : ‖y₀‖ < 1 := by
    have h1 : ‖y₀‖ ≤ 1 := mem_closedBall_zero_iff.1 (hK hy₀)
    have h2 : ‖y₀‖ ≠ 1 := fun h => hKb y₀ hy₀ (mem_sphere_zero_iff_norm.2 h)
    exact lt_of_le_of_ne h1 h2
  refine ⟨(1 - ‖y₀‖) / 2, by linarith, by linarith [norm_nonneg y₀], fun y hy => ?_⟩
  have hy : ‖y‖ ≤ ‖y₀‖ := hmax hy
  have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
  have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
  constructor <;> linarith

/-- **The wedge polygon.** A compact set `Z` of the square meeting the boundary at most in the
corner `q₀ = (1, -1)`, and a local cone at `q₀`, lies apart from `q₀` in the interior of a closed
set `D₀ ⊆ closedDisk 2` whose frontier is a PL circle and which meets the boundary of the square
only in points of `Z`. -/
theorem exists_squareWedge {Z : Set (Fin 2 → ℝ)} (hZc : IsCompact Z) (hZ : Z ⊆ closedDisk 2)
    (hZb : Z ∩ diskBoundary 2 ⊆ {![1, -1]}) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hcone : IsLocalCone Z ![1, -1] ρ₀) :
    ∃ D₀ : Set (Fin 2 → ℝ), Nonempty (PLHomeo (frontier D₀) (diskBoundary 2)) ∧ IsClosed D₀ ∧
      D₀ ⊆ closedDisk 2 ∧ D₀ ∩ diskBoundary 2 ⊆ Z ∧ Z \ {![1, -1]} ⊆ interior D₀ := by
  set q₀ : Fin 2 → ℝ := ![1, -1] with hq₀
  have hq0 : q₀ 0 = 1 := rfl
  have hq1 : q₀ 1 = -1 := rfl
  have hbd : ∀ y ∈ closedDisk 2, y 0 = 1 ∨ y 1 = -1 → y ∈ diskBoundary 2 := by
    intro y hy h
    obtain ⟨h0, h1⟩ := (mem_closedDisk_two_iff y).1 hy
    refine (mem_diskBoundary_two_iff y).2 ⟨⟨h0, h1⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl (by rw [h, abs_one])
    · exact Or.inr (by rw [h, abs_neg, abs_one])
  have hext : ∀ y : Fin 2 → ℝ, y 0 = 1 → y 1 = -1 → y = q₀ := fun y h0 h1 => by
    ext i; fin_cases i <;> simp [q₀, h0, h1]
  by_cases hq : q₀ ∈ Z
  swap
  · -- no corner: the square shrunk by a margin
    obtain ⟨τ, hτ, hτ1, hmar⟩ := exists_margin hZc hZ fun y hy hyb => hq (by
      have := hZb ⟨hy, hyb⟩
      rw [mem_singleton_iff] at this
      exact this ▸ hy)
    set c : ℝ := 1 - τ / 2
    have hc1 : c < 1 := by simp only [c]; linarith
    have hc0 : 0 < c := by simp only [c]; linarith
    have hsub : {y : Fin 2 → ℝ | ∀ j, ![1, -1, 0, 0] j * y 0 + ![0, 0, 1, -1] j * y 1 ≤
        (fun _ => c) j} = {y | y 0 ≤ c ∧ -y 0 ≤ c ∧ y 1 ≤ c ∧ -y 1 ≤ c} := by
      ext y; simp [Fin.forall_fin_succ]
    have hsubs : {y : Fin 2 → ℝ | ∀ j, ![1, -1, 0, 0] j * y 0 + ![0, 0, 1, -1] j * y 1 <
        (fun _ => c) j} = {y | y 0 < c ∧ -y 0 < c ∧ y 1 < c ∧ -y 1 < c} := by
      ext y; simp [Fin.forall_fin_succ]
    have hD : {y : Fin 2 → ℝ | y 0 ≤ c ∧ -y 0 ≤ c ∧ y 1 ≤ c ∧ -y 1 ≤ c} ⊆ closedDisk 2 :=
      fun y ⟨h1, h2, h3, h4⟩ => (mem_closedDisk_two_iff y).2
        ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨hφ, hcl, hint⟩ := polygon_of_ineqs ![1, -1, 0, 0] ![0, 0, 1, -1] (fun _ => c)
      (fun _ => hc0) (hsub ▸ hD)
    rw [hsub] at hφ hcl hint
    rw [hsubs] at hint
    refine ⟨_, hφ, hcl, hD, fun y ⟨hy, hyb⟩ => ?_, fun y hy => hint ?_⟩
    · exfalso
      obtain ⟨h1, h2, h3, h4⟩ := hy
      rcases ((mem_diskBoundary_two_iff y).1 hyb).2 with h | h
      · rcases le_abs'.1 h with h | h <;> linarith
      · rcases le_abs'.1 h with h | h <;> linarith
    · obtain ⟨h0, h1⟩ := hmar y hy.1
      rw [abs_le] at h0 h1
      simp only [c] at hc1 ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- the corner is in `Z`: the link of `Z` near `q₀` stays away from the two edges
  set ρ : ℝ := min ρ₀ 1 / 2
  have hρ : 0 < ρ := by positivity
  have hρρ₀ : ρ ≤ ρ₀ := by have := min_le_left ρ₀ 1; simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by have := min_le_right ρ₀ 1; simp only [ρ]; linarith
  have hLpos : ∀ y ∈ Z ∩ sphere q₀ ρ, 0 < 1 - y 0 ∧ 0 < 1 + y 1 := by
    rintro y ⟨hyZ, hyρ⟩
    obtain ⟨h0, h1⟩ := (mem_closedDisk_two_iff y).1 (hZ hyZ)
    rw [abs_le] at h0 h1
    have hne : y ≠ q₀ := by
      rintro rfl
      rw [mem_sphere, dist_self] at hyρ
      exact hρ.ne hyρ
    have hnb : y ∉ diskBoundary 2 := fun hb => hne (hZb ⟨hyZ, hb⟩)
    constructor
    · by_contra h
      exact hnb (hbd y (hZ hyZ) (Or.inl (by linarith)))
    · by_contra h
      exact hnb (hbd y (hZ hyZ) (Or.inr (by linarith)))
  obtain ⟨m, hm, hmL⟩ : ∃ m, 0 < m ∧ ∀ y ∈ Z ∩ sphere q₀ ρ, m ≤ 1 - y 0 ∧ m ≤ 1 + y 1 := by
    rcases (Z ∩ sphere q₀ ρ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => (he ▸ hy : y ∈ (∅ : Set _)).elim⟩
    obtain ⟨y₀, hy₀, hmin⟩ := (hZc.inter_right isClosed_sphere).exists_isMinOn hne
      (f := fun y : Fin 2 → ℝ => min (1 - y 0) (1 + y 1)) (by fun_prop)
    obtain ⟨h0, h1⟩ := hLpos y₀ hy₀
    refine ⟨min (1 - y₀ 0) (1 + y₀ 1), lt_min h0 h1, fun y hy => ?_⟩
    have := hmin hy
    simp only [mem_ofPred_eq] at this
    exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  -- the margin away from the corner
  obtain ⟨τ, hτ, hτ1, hmar⟩ := exists_margin (hZc.diff isOpen_ball) (sdiff_subset.trans hZ)
    fun y (hy' : y ∈ Z \ ball q₀ ρ) hy => hy'.2 (by
      have := hZb ⟨hy'.1, hy⟩
      rw [mem_singleton_iff] at this
      rw [this]
      exact mem_ball_self hρ)
  set κ : ℝ := min (m / (2 * ρ)) (τ / 4)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκm : κ ≤ m / (2 * ρ) := min_le_left _ _
  have hκτ : κ ≤ τ / 4 := min_le_right _ _
  have hκm' : 2 * ρ * κ ≤ m := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).1 hκm
    linarith
  set c₁ : ℝ := 1 - τ / 2
  set c₂ : ℝ := 1 - κ
  set A : Set (Fin 2 → ℝ) :=
    {y | -y 0 ≤ c₁ ∧ y 1 ≤ c₁ ∧ -κ * y 0 - y 1 ≤ c₂ ∧ y 0 + κ * y 1 ≤ c₂}
  have hsub : {y : Fin 2 → ℝ | ∀ j, ![-1, 0, -κ, 1] j * y 0 + ![0, 1, -1, κ] j * y 1 ≤
      ![c₁, c₁, c₂, c₂] j} = A := by
    ext y; simp [A, Fin.forall_fin_succ, sub_eq_add_neg, neg_mul]
  have hsubs : {y : Fin 2 → ℝ | ∀ j, ![-1, 0, -κ, 1] j * y 0 + ![0, 1, -1, κ] j * y 1 <
      ![c₁, c₁, c₂, c₂] j} =
      {y | -y 0 < c₁ ∧ y 1 < c₁ ∧ -κ * y 0 - y 1 < c₂ ∧ y 0 + κ * y 1 < c₂} := by
    ext y; simp [Fin.forall_fin_succ, sub_eq_add_neg, neg_mul]
  -- the polygon lies in the square, with the corner coordinates nonnegative
  have hA : ∀ y ∈ A, -c₁ ≤ y 0 ∧ y 0 ≤ 1 ∧ -1 ≤ y 1 ∧ y 1 ≤ c₁ := by
    rintro y ⟨h1, h2, h3, h4⟩
    have hκ1 : κ < 1 := by linarith
    have e3 : κ * (1 - y 0) ≤ 1 + y 1 := by simp only [c₂] at h3; nlinarith
    have e4 : κ * (1 + y 1) ≤ 1 - y 0 := by simp only [c₂] at h4; nlinarith
    have hs : 0 ≤ 1 - y 0 := by
      by_contra hs
      push Not at hs
      have ht : 1 + y 1 < 0 := by
        by_contra ht; push Not at ht; nlinarith [mul_nonneg hκ.le ht]
      nlinarith [mul_pos (sub_pos.2 hκ1) (neg_pos.2 ht), mul_pos (sub_pos.2 hκ1) (neg_pos.2 hs)]
    have ht : 0 ≤ 1 + y 1 := by
      by_contra ht
      push Not at ht
      nlinarith [mul_nonneg hκ.le hs]
    exact ⟨by linarith, by linarith, by linarith, h2⟩
  have hc₁ : c₁ < 1 := by simp only [c₁]; linarith
  have hAD : A ⊆ closedDisk 2 := fun y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := hA y hy
    exact (mem_closedDisk_two_iff y).2 ⟨abs_le.2 ⟨by linarith, h2⟩, abs_le.2 ⟨h3, by linarith⟩⟩
  obtain ⟨hφ, hcl, hint⟩ := polygon_of_ineqs ![-1, 0, -κ, 1] ![0, 1, -1, κ] ![c₁, c₁, c₂, c₂]
    (fun j => by fin_cases j <;> simp [c₁, c₂] <;> linarith) (hsub ▸ hAD)
  rw [hsub] at hφ hcl hint
  rw [hsubs] at hint
  refine ⟨A, hφ, hcl, hAD, fun y ⟨hy, hyb⟩ => ?_, fun y ⟨hyZ, hyq⟩ => hint ?_⟩
  · -- the polygon meets the boundary only in the corner
    obtain ⟨h1, h2, h3, h4⟩ := hA y hy
    obtain ⟨-, -, h5, h6⟩ := hy
    have hy' : y = q₀ := by
      rcases ((mem_diskBoundary_two_iff y).1 hyb).2 with h | h
      · rcases le_abs'.1 h with h | h
        · linarith
        · have h0 : y 0 = 1 := by linarith
          exact hext y h0 (by nlinarith)
      · rcases le_abs'.1 h with h | h
        · have h1' : y 1 = -1 := by linarith
          exact hext y (by nlinarith) h1'
        · linarith
    exact hy' ▸ hq
  · -- points of `Z` other than the corner are interior
    rw [mem_singleton_iff] at hyq
    by_cases hyρ : ‖y - q₀‖ < ρ
    · set r := ‖y - q₀‖
      have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hyq)
      have hs : |y 0 - 1| ≤ r := abs_sub_le_norm_sub y q₀ 0
      have ht : |y 1 + 1| ≤ r := by
        have := abs_sub_le_norm_sub y q₀ 1
        rwa [hq1, sub_neg_eq_add] at this
      rw [abs_le] at hs ht
      -- scale out to the link
      set w := y - q₀
      have hz := hcone w (le_trans hyρ.le hρρ₀) (ρ / r) (by positivity) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr.ne']
        exact hρρ₀) (by simp only [w, add_sub_cancel]; exact hyZ)
      have hzs : q₀ + (ρ / r) • w ∈ sphere q₀ ρ := by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr.ne']
      obtain ⟨hm0, hm1⟩ := hmL _ ⟨hz, hzs⟩
      have e0 : (q₀ + (ρ / r) • w) 0 = 1 + ρ / r * (y 0 - 1) := by
        simp [w, hq0]
      have e1 : (q₀ + (ρ / r) • w) 1 = -1 + ρ / r * (y 1 + 1) := by
        simp [w, hq1]
      rw [e0] at hm0
      rw [e1] at hm1
      have hm0' : m * r ≤ ρ * (1 - y 0) := by
        have := mul_le_mul_of_nonneg_right hm0 hr.le
        calc m * r ≤ (1 - (1 + ρ / r * (y 0 - 1))) * r := this
          _ = ρ * (1 - y 0) := by field_simp; ring
      have hm1' : m * r ≤ ρ * (1 + y 1) := by
        have := mul_le_mul_of_nonneg_right hm1 hr.le
        calc m * r ≤ (1 + (-1 + ρ / r * (y 1 + 1))) * r := this
          _ = ρ * (1 + y 1) := by field_simp; ring
      have hmr : 0 < m * r := mul_pos hm hr
      have k1 : ρ * (κ * r) < ρ * (1 + y 1) := by nlinarith
      have k2 : ρ * (κ * r) < ρ * (1 - y 0) := by nlinarith
      have k1' : κ * r < 1 + y 1 := lt_of_mul_lt_mul_left k1 hρ.le
      have k2' : κ * r < 1 - y 0 := lt_of_mul_lt_mul_left k2 hρ.le
      have hc₁0 : 0 < c₁ := by simp only [c₁]; linarith
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · have : κ * (1 - y 0) ≤ κ * r := mul_le_mul_of_nonneg_left (by linarith) hκ.le
        simp only [c₂]; linarith
      · have : κ * (1 + y 1) ≤ κ * r := mul_le_mul_of_nonneg_left (by linarith) hκ.le
        simp only [c₂]; linarith
    · obtain ⟨h0, h1⟩ := hmar y ⟨hyZ, fun h => hyρ (by rwa [mem_ball, dist_eq_norm] at h)⟩
      rw [abs_le] at h0 h1
      refine ⟨by simp only [c₁]; linarith, by simp only [c₁]; linarith, ?_, ?_⟩
      · have : κ * (1 - y 0) ≤ κ * 2 := mul_le_mul_of_nonneg_left (by linarith) hκ.le
        simp only [c₂]; linarith
      · have : κ * (1 + y 1) ≤ κ * 2 := mul_le_mul_of_nonneg_left (by linarith) hκ.le
        simp only [c₂]; linarith

end Polygon

/-! ### The other side of a disk in a sphere -/

section Complement

/-- **A disk inside a disk with the same rim is all of it** (invariance of domain in the square). -/
theorem PLHomeo.subset_of_chartRim_eq {E D : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
    (d : PLHomeo D (closedDisk 2)) (hED : E ⊆ D) (hrim : chartRim d = chartRim Ψ) : D ⊆ E := by
  set X := d.imageSet E
  let χ : PLHomeo X (closedDisk 2) := (d.restrictImage hED).symm.trans Ψ
  have hXc : IsClosed X := (χ.isCompact (isCompact_closedDisk 2)).isClosed
  have hXD : X ⊆ closedDisk 2 := d.imageSet_subset E
  have hball : interior (closedDisk 2) = ball (0 : Fin 2 → ℝ) 1 :=
    interior_closedBall (0 : Fin 2 → ℝ) one_ne_zero
  have hint : ∀ y ∈ X, y ∈ ball (0 : Fin 2 → ℝ) 1 → y ∈ interior X := by
    intro y hyX hyb
    refine (χ.coe_apply_mem_interior_iff ⟨y, hyX⟩).1 ?_
    rw [hball]
    set x : D := d.homeo.symm ⟨y, hXD hyX⟩
    have hxE : (x : Fin 3 → ℝ) ∈ E := hyX.2
    have hχ : (χ.homeo ⟨y, hyX⟩ : Fin 2 → ℝ) = Ψ.homeo ⟨x, hxE⟩ := rfl
    rw [hχ]
    have hmem : (Ψ.homeo ⟨x, hxE⟩ : Fin 2 → ℝ) ∈ closedDisk 2 := (Ψ.homeo ⟨x, hxE⟩).2
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hmem) fun h => ?_)
    have hxJ : (x : Fin 3 → ℝ) ∈ chartRim d := hrim ▸ ⟨hxE, mem_sphere_zero_iff_norm.2 h⟩
    obtain ⟨hxD, hb⟩ := hxJ
    have : (d.homeo ⟨x, hxD⟩ : Fin 2 → ℝ) = y := by simp [x]
    rw [this] at hb
    exact (mem_ball_zero_iff.1 hyb).ne (mem_sphere_zero_iff_norm.1 hb)
  have hsub : ball (0 : Fin 2 → ℝ) 1 ⊆ interior X := by
    refine (convex_ball (0 : Fin 2 → ℝ) 1).isPreconnected.subset_left_of_subset_union
      isOpen_interior hXc.isOpen_compl
      (Set.disjoint_left.2 fun y hy hy' => hy' (interior_subset hy)) (fun y hy => ?_) ?_
    · by_cases hyX : y ∈ X
      · exact Or.inl (hint y hyX hy)
      · exact Or.inr hyX
    · refine ⟨_, ?_, χ.symm_zero_mem_interior⟩
      rw [← hball]
      exact interior_mono hXD χ.symm_zero_mem_interior
  have hDX : closedDisk 2 ⊆ X := by
    rw [closedDisk, ← closure_ball (0 : Fin 2 → ℝ) one_ne_zero]
    exact closure_minimal (hsub.trans interior_subset) hXc
  intro x hx
  exact (d.mem_imageSet E ⟨x, hx⟩).1 (hDX (d.homeo ⟨x, hx⟩).2)

/-- **The complementary disk.** A PL disk `E` in a PL 2-sphere `S` has a complementary PL disk
`D`: `E ∪ D = S`, and `E ∩ D` is the rim of `E`, which is also the rim of `D`. -/
theorem PLHomeo.exists_sphere_complement_disk {S E : Set (Fin 3 → ℝ)}
    (R : PLHomeo S (diskBoundary 3))
    (Ψ : PLHomeo E (closedDisk 2)) (hES : E ⊆ S) :
    ∃ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)),
      chartRim d = chartRim Ψ ∧ E ∪ D = S ∧ E ∩ D = chartRim Ψ := by
  set e₀ : E := Ψ.homeo.symm ⟨0, mem_closedBall_self zero_le_one⟩
  have he₀ : (e₀ : Fin 3 → ℝ) ∉ chartRim Ψ := by
    rintro ⟨h, hb⟩
    have : (Ψ.homeo ⟨e₀, h⟩ : Fin 2 → ℝ) = 0 := by simp [e₀]
    rw [this] at hb
    simp [diskBoundary] at hb
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hI⟩ :=
    R.hasDiskCut Ψ.rimChart ((chartRim_subset Ψ).trans hES) (hES e₀.2) he₀
  have hcl₁ : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hcl₂ : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  have key : ∀ (D D' : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)), chartRim d = chartRim Ψ →
      E \ chartRim Ψ ⊆ D → D = E := fun D D' d hd h => by
    have hE : E ⊆ D := fun x hx => by
      by_cases hxJ : x ∈ chartRim Ψ
      · exact chartRim_subset d (hd ▸ hxJ)
      · exact h ⟨hx, hxJ⟩
    exact Subset.antisymm (Ψ.subset_of_chartRim_eq d hE hd) hE
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_sdiff_chartRim Ψ) D₁ D₂
      hcl₁ hcl₂ (fun x hx => hU ▸ hES hx.1)
      (eq_empty_of_forall_notMem fun x ⟨hx, h₁x, h₂x⟩ => hx.2 (hI ▸ ⟨h₁x, h₂x⟩)) with h | h
  · have hD₁ := key D₁ D₂ d₁ h₁ h
    refine ⟨D₂, d₂, h₂, ?_, ?_⟩
    · rw [← hD₁]; exact hU
    · rw [hD₁] at hI; exact hI
  · have hD₂ := key D₂ D₁ d₂ h₂ h
    refine ⟨D₁, d₁, h₁, ?_, ?_⟩
    · rw [← hD₂, union_comm]; exact hU
    · rw [hD₂, inter_comm] at hI; exact hI

/-- **A chart sending a rim point to the corner** `(1, -1)` of the square. -/
theorem PLHomeo.exists_chartRim_eq_corner {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2))
    {x : Fin 3 → ℝ} (hx : x ∈ chartRim d) :
    ∃ d' : PLHomeo D (closedDisk 2), chartRim d' = chartRim d ∧
      (d'.homeo ⟨x, chartRim_subset d hx⟩ : Fin 2 → ℝ) = ![1, -1] := by
  obtain ⟨hxD, hxb⟩ := hx
  obtain ⟨ρ, hρ⟩ := exists_plHomeo_diskBoundary_two_eq_squareLoop_zero ⟨_, hxb⟩
  obtain ⟨Φ, hΦb, hΦρ⟩ := (isPLBallFilling_closedDisk 2).exists_extend ρ
  refine ⟨d.trans Φ, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨hz, (hΦb _).1 h⟩
    · rintro ⟨hz, h⟩
      exact ⟨hz, (hΦb _).2 h⟩
  · rw [← squareLoop_zero, ← hρ, ← hΦρ ⟨_, hxb⟩]
    rfl

end Complement

/-! ### Polyhedral helpers -/

section PolyHelpers

variable {m : ℕ}

theorem isPolyhedralSet_biUnion_of_finite {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set (Fin m → ℝ)} (hf : ∀ i ∈ s, IsPolyhedralSet (f i)) :
    IsPolyhedralSet (⋃ i ∈ s, f i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (isPolyhedralSet_empty : IsPolyhedralSet (∅ : Set (Fin m → ℝ)))
  | @insert a s ha hs ih =>
    rw [biUnion_insert]
    exact (hf a (mem_insert a s)).union (ih fun i hi => hf i (mem_insert_of_mem a hi))

theorem IsPolyhedralSet.inter_of_isPolyhedralSet {V W : Set (Fin m → ℝ)} (hV : IsPolyhedralSet V)
    (hW : IsPolyhedralSet W) : IsPolyhedralSet (V ∩ W) := by
  obtain ⟨n, P, hP, rfl⟩ := hW
  rw [inter_iUnion, ← biUnion_univ]
  exact isPolyhedralSet_biUnion_of_finite finite_univ fun i _ => hV.inter (hP i)

theorem isConvexPolyhedron_le_apply (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {x | c ≤ ℓ x} := by
  convert TauCeti.isConvexPolyhedron_setOf_le
    (ContinuousAffineMap.const ℝ (Fin m → ℝ) c - ℓ.toContinuousAffineMap) using 1
  ext x
  simp

theorem isConvexPolyhedron_apply_le (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {x | ℓ x ≤ c} := by
  convert TauCeti.isConvexPolyhedron_setOf_le
    (ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin m → ℝ) c) using 1
  ext x
  simp

theorem isConvexPolyhedron_apply_eq (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {x | ℓ x = c} := by
  convert (isConvexPolyhedron_le_apply ℓ c).inter (isConvexPolyhedron_apply_le ℓ c) using 1
  ext x
  simp [le_antisymm_iff, and_comm]

end PolyHelpers

/-! ### The cutting circle -/

section Circle

theorem squareCorner_mem_diskBoundary : (![1, -1] : Fin 2 → ℝ) ∈ diskBoundary 2 :=
  squareLoop_zero ▸ mapsTo_squareLoop ⟨le_rfl, by norm_num⟩

/-- **The generic cutting circle** (`CapCollarCircleAt`, with finitely many polyhedral cone caps
to avoid), read off in a chart of the complementary disk sending `p` to a corner. -/
theorem capCollarCircleAt : CapCollarCircleAt := by
  intro S E ℓ' p 𝓒 ⟨R⟩ ⟨Ψ⟩ hES hEl hside hcap h𝓒 h𝓒E ε hε
  obtain ⟨D, d₀, hrim₀, hU, hI⟩ := R.exists_sphere_complement_disk Ψ hES
  set J := chartRim Ψ with hJ
  have hJE : J ⊆ E := chartRim_subset Ψ
  have hDS : D ⊆ S := hU ▸ subset_union_right
  have hEc : IsClosed E := (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  set q₀ : Fin 2 → ℝ := ![1, -1] with hq₀
  -- a chart of `D` sending `p` to the corner when `p` is on the rim
  obtain ⟨d, hrim, hdp⟩ : ∃ d : PLHomeo D (closedDisk 2), chartRim d = J ∧
      ∀ (z : Fin 3 → ℝ) (h : z ∈ D), z = p → p ∈ J → (d.homeo ⟨z, h⟩ : Fin 2 → ℝ) = q₀ := by
    by_cases hpJ : p ∈ J
    · obtain ⟨d, h1, h2⟩ := d₀.exists_chartRim_eq_corner (hrim₀ ▸ hpJ : p ∈ chartRim d₀)
      exact ⟨d, h1.trans hrim₀, fun z h hz _ => by subst hz; exact h2⟩
    · exact ⟨d₀, hrim₀, fun _ _ hz h => absurd h hpJ⟩
  have hDc : IsCompact D := d.isCompact (isCompact_closedDisk 2)
  have hDpoly : IsPolyhedralSet D := (d.symm.isPolyhedralSet
    (isConvexPolyhedron_closedDisk 2).isPolyhedralSet (isCompact_closedDisk 2)).1
  have hJpoly : IsPolyhedralSet J := (Ψ.rimChart.symm.isPolyhedralSet
    (isPolyhedralSet_diskBoundary 2) (isCompact_diskBoundary 2)).1
  -- the bad set: far above, below, at the level off the rim, and the cone caps
  set Z : Set (Fin 3 → ℝ) := D ∩ {x | ℓ' p + ε ≤ ℓ' x} ∪ closure (D \ {x | ℓ' p ≤ ℓ' x}) ∪
    closure ((D ∩ {x | ℓ' x = ℓ' p}) \ J) ∪ ⋃ C' ∈ 𝓒, D ∩ C' with hZdef
  have hZD : Z ⊆ D := union_subset (union_subset (union_subset inter_subset_left
    (closure_minimal sdiff_subset hDc.isClosed))
    (closure_minimal (sdiff_subset.trans inter_subset_left) hDc.isClosed))
    (iUnion₂_subset fun _ _ => inter_subset_left)
  have hZpoly : IsPolyhedralSet Z :=
    (((hDpoly.inter (isConvexPolyhedron_le_apply ℓ' _)).union
      (hDpoly.closure_sdiff (isConvexPolyhedron_le_apply ℓ' _).isPolyhedralSet)).union
      ((hDpoly.inter (isConvexPolyhedron_apply_eq ℓ' _)).closure_sdiff hJpoly)).union
      (isPolyhedralSet_biUnion_of_finite h𝓒 fun C' hC' =>
        hDpoly.inter_of_isPolyhedralSet (h𝓒E C' hC').1)
  have hZc : IsCompact Z := hDc.of_isClosed_subset hZpoly.isClosed hZD
  -- the bad set meets the rim at most in `p`
  have hZJ : ∀ x ∈ Z, x ∈ J → x = p := by
    intro x hxZ hxJ
    by_contra hxp
    have hxE := hJE hxJ
    have hxl : ℓ' x = ℓ' p := hEl hxE
    rcases hxZ with ((h | h) | h) | h
    · have := h.2
      simp only [mem_ofPred_eq] at this
      linarith
    · obtain ⟨y, hyN, hyD, hyl⟩ := mem_closure_iff_nhds.1 h _ (hside x hxE hxp)
      simp only [mem_ofPred_eq, not_le] at hyl
      exact (lt_asymm hyl) (hyN (hDS hyD) fun hyE => hyl.ne (hEl hyE))
    · obtain ⟨y, hyN, ⟨hyD, hyl⟩, hyJ⟩ := mem_closure_iff_nhds.1 h _ (hcap x hxE hxp)
      exact hyJ (hI ▸ ⟨hyN (hDS hyD) hyl, hyD⟩)
    · obtain ⟨C', hC', hxD, hxC'⟩ := mem_iUnion₂.1 h
      exact hxp ((h𝓒E C' hC').2 ⟨hxC', hxE⟩)
  -- the bad set in the square
  set Z' := d.imageSet Z
  obtain ⟨hZ'poly, hZ'c⟩ := (d.restrictImage hZD).isPolyhedralSet hZpoly hZc
  have hmemZ' : ∀ (x : Fin 3 → ℝ) (hx : x ∈ D), (d.homeo ⟨x, hx⟩ : Fin 2 → ℝ) ∈ Z' ↔ x ∈ Z :=
    fun x hx => d.mem_imageSet Z ⟨x, hx⟩
  have hrimiff : ∀ (x : Fin 3 → ℝ) (hx : x ∈ D),
      (d.homeo ⟨x, hx⟩ : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ x ∈ J := fun x hx => by
    rw [← hrim]
    exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
  have hZ'b : Z' ∩ diskBoundary 2 ⊆ {q₀} := by
    rintro y ⟨hyZ, hyb⟩
    have hy : y ∈ closedDisk 2 := d.imageSet_subset Z hyZ
    set x : D := d.homeo.symm ⟨y, hy⟩
    have hdx : (d.homeo ⟨x, x.2⟩ : Fin 2 → ℝ) = y := by simp [x]
    have hxZ : (x : Fin 3 → ℝ) ∈ Z := (hmemZ' x x.2).1 (hdx ▸ hyZ)
    have hxJ : (x : Fin 3 → ℝ) ∈ J := (hrimiff x x.2).1 (hdx ▸ hyb)
    have hxp := hZJ x hxZ hxJ
    rw [mem_singleton_iff, ← hdx]
    exact hdp x x.2 hxp (hxp ▸ hxJ)
  obtain ⟨ρ₀, hρ₀, hcone⟩ := hZ'poly.exists_isLocalCone q₀
  obtain ⟨D₀, ⟨φ₀⟩, hD₀c, hD₀sq, hD₀b, hZint⟩ :=
    exists_squareWedge hZ'c (d.imageSet_subset Z) hZ'b hρ₀ hcone
  -- preimages in `D`
  set P : Set (Fin 2 → ℝ) → Set (Fin 3 → ℝ) :=
    fun Y => {x | ∃ h : x ∈ D, (d.homeo ⟨x, h⟩ : Fin 2 → ℝ) ∈ Y} with hP
  have hPD : ∀ Y, P Y ⊆ D := fun Y x ⟨h, _⟩ => h
  have hPc : ∀ Y : Set (Fin 2 → ℝ), IsClosed Y → IsCompact (P Y) := fun Y hY => by
    have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
    have hc : IsCompact ((fun x : D => (d.homeo x : Fin 2 → ℝ)) ⁻¹' Y) :=
      (hY.preimage (continuous_subtypeVal.comp d.homeo.continuous)).isCompact
    convert hc.image continuous_subtypeVal using 1
    ext x
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨⟨x, h⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
  have hball : interior (closedDisk 2) = ball (0 : Fin 2 → ℝ) 1 :=
    interior_closedBall (0 : Fin 2 → ℝ) one_ne_zero
  have hbint : ∀ y ∈ diskBoundary 2, y ∉ interior D₀ := fun y hy hint => by
    have := interior_mono hD₀sq hint
    rw [hball, mem_ball_zero_iff] at this
    exact this.ne (mem_sphere_zero_iff_norm.1 hy)
  set Y₁ : Set (Fin 2 → ℝ) := closedDisk 2 \ interior D₀
  have key : ∀ x ∈ P Y₁, x ∈ Z → x ∈ J ∧ x = p := by
    rintro x ⟨hxD, hy⟩ hxZ
    have hyq : (d.homeo ⟨x, hxD⟩ : Fin 2 → ℝ) = q₀ := by
      by_contra hne
      exact hy.2 (hZint ⟨(hmemZ' x hxD).2 hxZ, hne⟩)
    have hxJ : x ∈ J := (hrimiff x hxD).1 (hyq ▸ squareCorner_mem_diskBoundary)
    exact ⟨hxJ, hZJ x hxZ hxJ⟩
  have hED : ∀ x ∈ E, x ∈ D → x ∈ J := fun x hxE hxD => hI ▸ ⟨hxE, hxD⟩
  refine ⟨E ∪ P Y₁, P (frontier D₀), hEc.union (hPc _ (isClosed_closedBall.sdiff
    isOpen_interior)).isClosed, subset_union_left, union_subset hES ((hPD _).trans hDS), ?_, ?_,
    fun x ⟨hxD, hy⟩ => Or.inr ⟨hxD, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- the region meets the level only in the cap
    rintro x ⟨hxE | hxP, hxl⟩
    · exact hxE
    by_cases hxJ : x ∈ J
    · exact hJE hxJ
    exact absurd (key x hxP (Or.inl (Or.inr (subset_closure ⟨⟨hPD _ hxP, hxl⟩, hxJ⟩)))).1 hxJ
  · -- the region lies in the slab
    rintro x (hxE | hxP)
    · have := hEl hxE
      simp only [mem_ofPred_eq] at this ⊢
      exact ⟨this.ge, by linarith⟩
    by_cases hxJ : x ∈ J
    · have := hEl (hJE hxJ)
      simp only [mem_ofPred_eq] at this ⊢
      exact ⟨this.ge, by linarith⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hxJ (key x hxP (Or.inl (Or.inl (Or.inr (subset_closure ⟨hPD _ hxP, h⟩))))).1
    · by_contra h
      exact hxJ (key x hxP (Or.inl (Or.inl (Or.inl ⟨hPD _ hxP, not_lt.1 h⟩)))).1
  · -- the circle is in the region
    exact ⟨hD₀sq (hD₀c.closure_eq ▸ hy.1), hy.2⟩
  · -- the circle is a PL circle
    have hFr : frontier D₀ ⊆ closedDisk 2 := fun y hy => hD₀sq (hD₀c.closure_eq ▸ hy.1)
    exact ⟨(d.restrictIff (hPD _) hFr fun x => ⟨fun h => ⟨x.2, h⟩, fun ⟨_, h⟩ => h⟩).trans φ₀⟩
  · -- the circle meets the cap at most in `p`
    rintro x ⟨hxE, hxD, hy⟩
    have hxJ := hED x hxE hxD
    have hyD₀ : (d.homeo ⟨x, hxD⟩ : Fin 2 → ℝ) ∈ D₀ := hD₀c.closure_eq ▸ hy.1
    have hxZ : x ∈ Z := (hmemZ' x hxD).1 (hD₀b ⟨hyD₀, (hrimiff x hxD).2 hxJ⟩)
    exact hZJ x hxZ hxJ
  · -- off the circle, the region is a neighbourhood in `S`
    intro x hxW hxC
    have hxK : x ∉ P D₀ := by
      rintro ⟨hxD, hy⟩
      by_cases hyi : (d.homeo ⟨x, hxD⟩ : Fin 2 → ℝ) ∈ interior D₀
      · rcases hxW with hxE | ⟨hxD', hy'⟩
        · exact hbint _ ((hrimiff x hxD).2 (hED x hxE hxD)) hyi
        · exact hy'.2 hyi
      · exact hxC ⟨hxD, (hD₀c.closure_eq.symm ▸ hy : _ ∈ closure D₀), hyi⟩
    filter_upwards [(hPc D₀ hD₀c).isClosed.isOpen_compl.mem_nhds hxK] with z hzK hzS
    rcases (hU.symm ▸ hzS : z ∈ E ∪ D) with hzE | hzD
    · exact Or.inl hzE
    · exact Or.inr ⟨hzD, (d.homeo ⟨z, hzD⟩).2, fun hint => hzK ⟨hzD, interior_subset hint⟩⟩
  · -- the region meets the cone caps at most in `p`
    rintro C' hC' x ⟨hxE | hxP, hxC'⟩
    · exact (h𝓒E C' hC').2 ⟨hxC', hxE⟩
    · exact (key x hxP (Or.inr (mem_iUnion₂.2 ⟨C', hC', hPD _ hxP, hxC'⟩))).2

end Circle

/-! ### The unconditional steps for flat caps -/

section Steps

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The cutting circle around a flat cap**, unconditionally. -/
theorem petalCapCircleSideAt : PetalCapCircleSideAt K₀ ℓ p δ :=
  petalCapCircleSideAt_of_capCollarCircleAt capCollarCircleAt

/-- **The collar of a flat cap on its side**, unconditionally. -/
theorem petalCapCollarSideAt : PetalCapCollarSideAt K₀ ℓ p δ :=
  petalCapCollarSideAt_of_circleSideAt petalCapCircleSideAt

/-- **The push of a flat cap at the level of `p` to a cone cap**, unconditionally. -/
theorem petalCapPushAt (hℓ : ℓ ≠ 0) : PetalCapPushAt K₀ ℓ p δ :=
  petalCapPushAt_of_capCollarCircleAt hℓ capCollarCircleAt

/-- **The cone-cap push of a flat cap at the level of `p`**, unconditionally
(`exists_isConeCapPush_of_petalCapPushAt` with `petalCapPushAt`). -/
theorem IsPetalThinInput.exists_isConeCapPush (hℓ : ℓ ≠ 0) {H : Finset ℝ} {a b c d : ℝ}
    {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) {ε : ℝ} (hε : 0 < ε) (hεa : a ≤ ℓ p - ε) (hεb : ℓ p + ε ≤ b)
    (hεc : c < ℓ p - ε) (hεd : ℓ p + ε < d) :
    ∃ E' S' C, IsConeCapPush ℓ p ε S E E' S' C ∧ Nonempty (PLHomeo S' (diskBoundary 3)) ∧
      Nonempty (PLHomeo C (closedDisk 2)) ∧ S' ⊆ {x | a < ℓ x ∧ ℓ x < b} ∧
      ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ \ {p} ⊆ S' \ C ∧ E₂ ∩ C ⊆ {p} :=
  exists_isConeCapPush_of_petalCapPushAt (petalCapPushAt hℓ) hI hD hE hEl hε hεa hεb hεc hεd

end Steps

end FCT.Geometry
