module

public import FCT.Alexander.Ambient

/-!
# Star moves: moving the centre of a polytope

Let `C = {x | ∀ j, ℓ j x ≤ 1}` be a polyhedron with the origin inside, and `v` a point of its
interior (`ℓ j v < 1` for all `j`). Every point of `C` is `s • y` with `y` on the frontier and
`s = polyGauge ℓ x ∈ [0, 1]`; the **star move** `s • y ↦ s • y + (1 - s) • v` moves the centre
`0` to `v` along the cone structure, keeping every frontier point and every point outside `C`:

  `starPush ℓ v x = x + max 0 (1 - polyGauge ℓ x) • v`.

It is an ambient bi-PL automorphism of `ℝ^ι` (`starMove`), supported in the interior
`{x | polyGauge ℓ x < 1}` (`starMove_isSupportedIn`). Its inverse is the star move of the
translate `C - v` back to `-v`: `C - v` is the polyhedron of the rescaled forms
`(1 - ℓ j v)⁻¹ • ℓ j` (`shiftForm`). It carries each radius `[0, y]` of `C` onto the segment
`[v, y]` (`image_segment_starMove`). Conjugating by a translation gives the star move between two
interior points of a polytope (`starMoveAt`, `image_segment_starMoveAt`). For the cube the gauge
is the sup norm (`polyGauge_cubeForm`), so its star moves are supported in the open unit ball.

This is the planar ear move of the native Alexander theorem (PLAN §5.2 W3, step 5): if `a`, `c`
lie on the frontier of a polygon centred at `b`, the star move from `b` to a point `m` of the
segment `[a, c]` carries the two edges `[a, b] ∪ [b, c]` onto `[a, m] ∪ [m, c] = [a, c]` and fixes
everything off the polygon. In any dimension it is the PL form of Alexander's coning move
(J. W. Alexander, *The combinatorial theory of complexes*, Ann. of Math. 31 (1930); C. P. Rourke
and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972), Chapter 1,
cones).

Only Mathlib and `TauCeti` are imported (with the sibling `FCT.Alexander.Ambient`).
-/

@[expose] public section

open Set Topology

namespace FCT.Geometry

variable {ι J : Type*} [Fintype J]

/-! ### Polyhedral gauges -/

section Gauge

variable {ℓ : J → (ι → ℝ) →L[ℝ] ℝ}

theorem polyGauge_add_le (ℓ : J → (ι → ℝ) →L[ℝ] ℝ) (a b : ι → ℝ) :
    polyGauge ℓ (a + b) ≤ polyGauge ℓ a + polyGauge ℓ b := by
  rw [polyGauge_le_iff]
  exact ⟨add_nonneg (polyGauge_nonneg ℓ a) (polyGauge_nonneg ℓ b), fun i => by
    rw [map_add]; exact add_le_add (le_polyGauge ℓ a i) (le_polyGauge ℓ b i)⟩

theorem polyGauge_lt_one {v : ι → ℝ} (hv : ∀ j, ℓ j v < 1) : polyGauge ℓ v < 1 := by
  unfold polyGauge
  rw [Finset.sup'_lt_iff]
  rintro (_ | i) -
  · simp
  · simpa using hv i

/-- A positive polyhedral gauge is attained by one of the forms. -/
theorem exists_polyGauge_eq {x : ι → ℝ} (hx : 0 < polyGauge ℓ x) : ∃ j, ℓ j x = polyGauge ℓ x := by
  obtain ⟨j, hj⟩ := exists_mem_gaugeRegion (ℓ := ℓ) hx
  exact ⟨j, (polyGauge_eq_of_mem_gaugeRegion hj).symm⟩

/-- The forms cutting out the translate `{x | ∀ j, ℓ j x ≤ 1} - v`. -/
noncomputable def shiftForm (ℓ : J → (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) (j : J) : (ι → ℝ) →L[ℝ] ℝ :=
  (1 - ℓ j v)⁻¹ • ℓ j

omit [Fintype J] in
theorem shiftForm_apply (ℓ : J → (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) (j : J) (x : ι → ℝ) :
    shiftForm ℓ v j x = (1 - ℓ j v)⁻¹ * ℓ j x := rfl

variable {v : ι → ℝ} (hv : ∀ j, ℓ j v < 1)
include hv

omit [Fintype J] in
theorem shiftForm_le_iff (j : J) (x : ι → ℝ) (r : ℝ) :
    shiftForm ℓ v j x ≤ r ↔ ℓ j x ≤ r * (1 - ℓ j v) := by
  rw [shiftForm_apply, inv_mul_le_iff₀ (sub_pos.2 (hv j)), mul_comm]

/-- Pushing `x` towards `-v` by its gauge: the gauge of the translate at `x - g • v` is `g`. -/
theorem polyGauge_shiftForm_sub (x : ι → ℝ) :
    polyGauge (shiftForm ℓ v) (x - polyGauge ℓ x • v) = polyGauge ℓ x := by
  refine le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨polyGauge_nonneg ℓ x, fun i => ?_⟩) ?_
  · rw [shiftForm_le_iff hv, map_sub, map_smul, smul_eq_mul]
    nlinarith [le_polyGauge ℓ x i]
  · rcases (polyGauge_nonneg ℓ x).eq_or_lt with h | h
    · rw [← h]; exact polyGauge_nonneg _ _
    · obtain ⟨j, hj⟩ := exists_polyGauge_eq h
      refine le_trans (le_of_eq ?_) (le_polyGauge _ _ j)
      have hne : (1 - ℓ j v) ≠ 0 := (sub_pos.2 (hv j)).ne'
      rw [shiftForm_apply, map_sub, map_smul, smul_eq_mul, hj]
      field_simp

/-- The gauge of `C` at `y - (1 - s) • v` is `s`, the gauge of the translate at `y - v`. -/
theorem polyGauge_sub_shiftForm (y : ι → ℝ) :
    polyGauge ℓ (y - v + polyGauge (shiftForm ℓ v) (y - v) • v) =
      polyGauge (shiftForm ℓ v) (y - v) := by
  refine le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨polyGauge_nonneg _ _, fun i => ?_⟩) ?_
  · have := (shiftForm_le_iff hv i (y - v) _).1 (le_polyGauge _ (y - v) i)
    rw [map_add, map_smul, smul_eq_mul]
    nlinarith
  · rcases (polyGauge_nonneg (shiftForm ℓ v) (y - v)).eq_or_lt with h | h
    · rw [← h]; exact polyGauge_nonneg _ _
    · obtain ⟨j, hj⟩ := exists_polyGauge_eq h
      refine le_trans (le_of_eq ?_) (le_polyGauge _ _ j)
      have hne : (1 - ℓ j v) ≠ 0 := (sub_pos.2 (hv j)).ne'
      rw [shiftForm_apply] at hj
      rw [map_add, map_smul, smul_eq_mul, ← hj]
      field_simp
      ring

theorem polyGauge_shiftForm_neg_le_one : polyGauge (shiftForm ℓ v) (-v) ≤ 1 := by
  rw [polyGauge_le_iff]
  refine ⟨zero_le_one, fun i => ?_⟩
  rw [shiftForm_le_iff hv, map_neg]
  linarith

end Gauge

/-! ### PL formulas -/

section PL

/-- `x ↦ x + max 0 (f x) • w` is PL when `f` is. -/
theorem isPLOn_add_max_zero_smul {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} (hf : TauCeti.IsPLOn f s)
    (w : ι → ℝ) : TauCeti.IsPLOn (fun x => x + max 0 (f x) • w) s := by
  have habs : TauCeti.IsPLOn (fun x => |f x|) s :=
    (TauCeti.isPLOn_abs univ).comp hf fun _ _ => mem_univ _
  have hp : TauCeti.IsPLOn (fun x => (x, (f x, |f x|))) s :=
    (TauCeti.isPLOn_id s).prodMk (hf.prodMk habs)
  let L : ((ι → ℝ) × ℝ × ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.fst ℝ (ι → ℝ) (ℝ × ℝ) +
      (((1 : ℝ →L[ℝ] ℝ).smulRight w).comp
        ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (ℝ × ℝ))
  refine ((TauCeti.isPLOn_continuousAffineMap L.toContinuousAffineMap univ).comp hp
    fun _ _ => mem_univ _).congr fun x _ => ?_
  have hmax : max 0 (f x) = 1 / 2 * (f x + |f x|) := by
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  simp [L, hmax]
  rw [mul_smul, add_smul, smul_add]

theorem isPLOn_one_sub {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} (hf : TauCeti.IsPLOn f s) :
    TauCeti.IsPLOn (fun x => 1 - f x) s :=
  ((TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ ℝ (1 : ℝ) -
    (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap) univ).comp hf fun _ _ => mem_univ _).congr
      fun x _ => by simp

end PL

/-! ### The star move -/

section StarMove

variable {ℓ : J → (ι → ℝ) →L[ℝ] ℝ} {v : ι → ℝ}

/-- The **star push** `s • y ↦ s • y + (1 - s) • v` (`y` on the frontier, `s` the gauge),
the identity off the interior of `{x | ∀ j, ℓ j x ≤ 1}`. -/
noncomputable def starPush (ℓ : J → (ι → ℝ) →L[ℝ] ℝ) (v x : ι → ℝ) : ι → ℝ :=
  x + max 0 (1 - polyGauge ℓ x) • v

/-- The inverse star push, the star push of the translate back to `-v`. -/
noncomputable def starPull (ℓ : J → (ι → ℝ) →L[ℝ] ℝ) (v y : ι → ℝ) : ι → ℝ :=
  y + max 0 (1 - polyGauge (shiftForm ℓ v) (y - v)) • (-v)

theorem starPush_of_one_le {x : ι → ℝ} (hx : 1 ≤ polyGauge ℓ x) : starPush ℓ v x = x := by
  simp [starPush, max_eq_left (sub_nonpos.2 hx)]

theorem starPush_of_le_one {x : ι → ℝ} (hx : polyGauge ℓ x ≤ 1) :
    starPush ℓ v x = x + (1 - polyGauge ℓ x) • v := by
  rw [starPush, max_eq_right (sub_nonneg.2 hx)]

variable (hv : ∀ j, ℓ j v < 1)
include hv

theorem starPull_starPush (x : ι → ℝ) : starPull ℓ v (starPush ℓ v x) = x := by
  rcases le_or_gt (polyGauge ℓ x) 1 with h | h
  · rw [starPush_of_le_one h, starPull]
    have e : x + (1 - polyGauge ℓ x) • v - v = x - polyGauge ℓ x • v := by
      rw [sub_smul, one_smul]; abel
    rw [e, polyGauge_shiftForm_sub hv, max_eq_right (sub_nonneg.2 h), smul_neg, ← sub_eq_add_neg,
      add_sub_cancel_right]
  · rw [starPush_of_one_le h.le, starPull]
    set s := polyGauge (shiftForm ℓ v) (x - v)
    have hs : 1 ≤ s := by
      by_contra hs
      push Not at hs
      have h1 := polyGauge_sub_shiftForm hv x
      have h2 := polyGauge_add_le ℓ (x - v + s • v) ((1 - s) • v)
      have e : x - v + s • v + (1 - s) • v = x := by rw [sub_smul, one_smul]; abel
      rw [e, h1, RadialTriangulation.polyGauge_smul ℓ (sub_nonneg.2 hs.le)] at h2
      have := polyGauge_lt_one hv
      nlinarith
    rw [max_eq_left (sub_nonpos.2 hs), zero_smul, add_zero]

theorem starPush_starPull (y : ι → ℝ) : starPush ℓ v (starPull ℓ v y) = y := by
  set s := polyGauge (shiftForm ℓ v) (y - v) with hs_def
  rcases le_or_gt s 1 with h | h
  · have hp : starPull ℓ v y = y - v + s • v := by
      rw [starPull, ← hs_def, max_eq_right (sub_nonneg.2 h), smul_neg, sub_smul, one_smul]
      abel
    have hg : polyGauge ℓ (starPull ℓ v y) = s := by rw [hp]; exact polyGauge_sub_shiftForm hv y
    rw [starPush_of_le_one (hg.le.trans h), hg, hp, sub_smul, one_smul]
    abel
  · have hp : starPull ℓ v y = y := by
      rw [starPull, ← hs_def, max_eq_left (sub_nonpos.2 h.le), zero_smul, add_zero]
    rw [hp]
    refine starPush_of_one_le ?_
    by_contra ht
    push Not at ht
    have h1 := polyGauge_shiftForm_sub hv y
    have h2 := polyGauge_add_le (shiftForm ℓ v) (y - polyGauge ℓ y • v)
      ((1 - polyGauge ℓ y) • (-v))
    have e : y - polyGauge ℓ y • v + (1 - polyGauge ℓ y) • (-v) = y - v := by
      rw [smul_neg, sub_smul, one_smul]; abel
    rw [e, h1, RadialTriangulation.polyGauge_smul _ (sub_nonneg.2 ht.le)] at h2
    have := polyGauge_shiftForm_neg_le_one hv
    nlinarith [polyGauge_nonneg ℓ y]

/-- The **star move** of `{x | ∀ j, ℓ j x ≤ 1}` from the origin to the interior point `v`, as an
ambient bi-PL automorphism. -/
noncomputable def starMove : PLAuto (ι → ℝ) where
  toEquiv :=
    { toFun := starPush ℓ v
      invFun := starPull ℓ v
      left_inv := starPull_starPush hv
      right_inv := starPush_starPull hv }
  isPLOn := isPLOn_add_max_zero_smul (isPLOn_one_sub (isPLOn_polyGauge ℓ univ)) v
  isPLOn_symm := isPLOn_add_max_zero_smul (isPLOn_one_sub ((isPLOn_polyGauge (shiftForm ℓ v) univ).comp
    (TauCeti.isPLOn_continuousAffineMap ((ContinuousLinearMap.id ℝ (ι → ℝ)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (ι → ℝ) v) univ) (fun _ _ => mem_univ _) |>.congr
        fun _ _ => by simp [sub_eq_add_neg])) (-v)

theorem starMove_apply (x : ι → ℝ) : starMove hv x = starPush ℓ v x := rfl

theorem starMove_zero : starMove hv 0 = v := by
  rw [starMove_apply, starPush_of_le_one (by rw [RadialTriangulation.polyGauge_zero]; exact
    zero_le_one), RadialTriangulation.polyGauge_zero]
  simp

/-- The star move is the identity off the interior `{x | polyGauge ℓ x < 1}`. -/
theorem starMove_isSupportedIn : (starMove hv).IsSupportedIn {x | polyGauge ℓ x < 1} :=
  fun _ hx => starPush_of_one_le (not_lt.1 hx)

/-- The star move carries the radius `[0, y]` to `[v, y]` pointwise along the gauge. -/
theorem starMove_smul {y : ι → ℝ} (hy : polyGauge ℓ y = 1) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    starMove hv (s • y) = (1 - s) • v + s • y := by
  have hg : polyGauge ℓ (s • y) = s := by
    rw [RadialTriangulation.polyGauge_smul ℓ hs₀, hy, mul_one]
  rw [starMove_apply, starPush_of_le_one (hg.le.trans hs₁), hg, add_comm]

/-- **The star move straightens radii**: it carries the segment `[0, y]` from the centre to a
frontier point `y` onto the segment `[v, y]`. -/
theorem image_segment_starMove {y : ι → ℝ} (hy : polyGauge ℓ y = 1) :
    starMove hv '' segment ℝ 0 y = segment ℝ v y := by
  rw [segment_eq_image, segment_eq_image, image_image]
  refine image_congr fun s hs => ?_
  simp only [smul_zero, zero_add]
  exact starMove_smul hv hy hs.1 hs.2

/-- The **star move at a centre `c`**: the star move conjugated by the translation to `c`, from
`c` to `c + v`, the identity off `{x | polyGauge ℓ (x - c) < 1}`. -/
noncomputable def starMoveAt (c : ι → ℝ) : PLAuto (ι → ℝ) :=
  (PLAuto.ofContinuousAffineEquiv (ContinuousAffineEquiv.constVAdd ℝ (ι → ℝ) (-c))).trans
    ((starMove hv).trans (PLAuto.ofContinuousAffineEquiv (ContinuousAffineEquiv.constVAdd ℝ
      (ι → ℝ) c)))

theorem starMoveAt_apply (c x : ι → ℝ) : starMoveAt hv c x = c + starPush ℓ v (x - c) := by
  change c +ᵥ starPush ℓ v (-c +ᵥ x) = _
  rw [vadd_eq_add, vadd_eq_add, neg_add_eq_sub]

theorem starMoveAt_isSupportedIn (c : ι → ℝ) :
    (starMoveAt hv c).IsSupportedIn {x | polyGauge ℓ (x - c) < 1} := fun x hx => by
  rw [starMoveAt_apply, starPush_of_one_le (not_lt.1 hx), add_sub_cancel]

/-- The star move at `c` carries the segment `[c, y]` to `[c + v, y]` for `y` on the frontier of
`c + {x | ∀ j, ℓ j x ≤ 1}`. -/
theorem image_segment_starMoveAt (c : ι → ℝ) {y : ι → ℝ} (hy : polyGauge ℓ (y - c) = 1) :
    starMoveAt hv c '' segment ℝ c y = segment ℝ (c + v) y := by
  have hseg : segment ℝ c y = (fun x => c + x) '' segment ℝ 0 (y - c) := by
    rw [segment_translate_image, add_zero, add_sub_cancel]
  have hseg' : segment ℝ (c + v) y = (fun x => c + x) '' segment ℝ v (y - c) := by
    rw [segment_translate_image, add_sub_cancel]
  rw [hseg, hseg', image_image, ← image_segment_starMove hv hy, image_image]
  refine image_congr fun x _ => ?_
  rw [starMoveAt_apply, add_sub_cancel_left, starMove_apply]

end StarMove

/-- The polyhedral gauge of the cube is the sup norm. -/
theorem polyGauge_cubeForm {n : ℕ} (x : Fin n → ℝ) : polyGauge (cubeForm n) x = ‖x‖ := by
  rw [← gauge_setOf_forall_le_one, ← closedDisk_eq_setOf, closedDisk,
    gauge_closedBall zero_le_one, div_one]

end FCT.Geometry
