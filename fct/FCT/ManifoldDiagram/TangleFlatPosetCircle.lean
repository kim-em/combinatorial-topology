module

public import FCT.ManifoldDiagram.TangleFlatCircle
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Poset circles are standard PL circles

A finite poset `S` whose order complex is a topological `1`-sphere (`IsPosetSphere S 2`,
MD arXiv:2208.13758 Term. 3.1.17: `|Δ S| ≃ₜ ∂[-1,1]²`) spans a standard PL circle
(`IsPosetSphere.standardSpherePair_two`).  This discharges the remaining hypothesis of
`spherePairStandard_circle` and `IsTangleTruss.isTangle_of_plCircle` (`TangleFlatCircle`), so Wei
tangles and MD tangle trusses agree unconditionally in codimension one for `m ≤ 2`.

## Strategy

* **Charts of the square boundary.**  At `y ∈ ∂[-1,1]²` the slope `(y × z) / (y · z)`
  (`sqChart`) is injective on the boundary near `y`, since each ray from `0` meets the boundary
  once, and takes values of both signs arbitrarily close to `y`.  With the intermediate value
  theorem this gives `1`-dimensional invariance of domain for the circle: an arc is a
  neighbourhood of its interior points (`exists_forall_mem_arc`), and the end of an arc is not an
  interior point (`exists_not_mem_endArc`).
* **Local structure of the order complex.**  Let `h : |Δ S| ≃ₜ ∂[-1,1]²`.  An arc through a point
  together with a path leaving the arc at once is impossible (`not_branch_of_homeomorph`); so
  `S` has no chains `a < b < c` (the path from `b` into the triangle) and no element with three
  comparable elements (a third edge).  Every element has a comparable element (else its vertex
  is isolated) and a second one (else its open star is a half-open arc,
  `not_end_of_homeomorph`).  The cells spanned by a connected component of the comparability
  graph are clopen, so the graph is connected.
* **Graph theory.**  A finite connected `2`-regular graph is a cycle (Mathlib
  `IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`); without chains of length
  `3` it has length `k ≥ 4` (`exists_cycle_of_homeomorph`).
* **The PL map.**  The linear map `cycleMap` sends the `i`th vertex of the cycle to
  `squareLoop tᵢ`, with knots `0, 2, 4, 6` at the corners and the others in `[6, 8]`
  (`cycleKnot`).  Each edge then goes affinely onto an arc of one side, so `cycleMap` is a PL
  bijection of `spanned S` onto `∂[-1,1]²` (`injOn_squareLoop`, `image_squareLoop`), and
  `standardSpherePair_of_cone` gives the chart (`IsCycleEnum.standardSpherePair`).

## Main results

* `exists_forall_mem_arc`, `exists_not_mem_endArc`: invariance of domain on the square boundary.
* `not_lt_lt_of_homeomorph`, `not_three_neighbours_of_homeomorph`,
  `exists_neighbour_of_homeomorph`, `exists_second_neighbour_of_homeomorph`,
  `compGraph_preconnected_of_homeomorph`, `compGraph_isCycles_of_homeomorph`,
  **`exists_cycle_of_homeomorph`**: the order complex of a poset circle is a cycle graph.
* **`IsCycleEnum.standardSpherePair`**, **`StandardSpherePair.of_homeomorph_two`**,
  **`IsPosetSphere.standardSpherePair_two`**: poset circles span standard PL circles.
* `spherePairStandard_three_two`, **`LSTower.standardLinkPairAt_of_three`** (`n - k = 3`,
  `m - k = 2`, unconditional), `LSTower.hasStandardLinkPairs_two`,
  **`LSTower.IsTangleTruss.isTangle_two`**, **`LSTower.isTangle_iff_isTangleTruss_of_codim_one`**
  and its normal-form version (Wei ⇔ MD for `n = m + 1`, `m ≤ 2`), and
  **`Torus.isTangle_movie_of_isTangleTruss`** (the torus movie via the truss route).
-/

@[expose] public section

open Set Metric Function TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

/-! ### Local charts of the boundary of the square -/

section SquareChart

/-- **A local chart of the boundary of the square at `y`**: the slope `(y × z) / (y · z)` of `z`
seen from `y` (cross product over dot product).  It is injective near `y` on the boundary, since
each ray from the origin meets the boundary once. -/
noncomputable def sqChart (y z : Fin 2 → ℝ) : ℝ :=
  (y 1 * z 0 - y 0 * z 1) / (y 0 * z 0 + y 1 * z 1)

lemma sqChart_self (y : Fin 2 → ℝ) : sqChart y y = 0 := by
  simp [sqChart, mul_comm]

lemma one_le_sq_add_sq {y : Fin 2 → ℝ} (hy : y ∈ diskBoundary 2) : 1 ≤ y 0 ^ 2 + y 1 ^ 2 := by
  obtain ⟨-, h | h⟩ := (mem_diskBoundary_two_iff y).1 hy
  · nlinarith [sq_abs (y 0), sq_nonneg (y 1)]
  · nlinarith [sq_abs (y 1), sq_nonneg (y 0)]

lemma dot_pos_of_dist_lt {y z : Fin 2 → ℝ} (hy : y ∈ diskBoundary 2) (hz : dist z y < 1 / 4) :
    0 < y 0 * z 0 + y 1 * z 1 := by
  have hy1 := (mem_diskBoundary_two_iff y).1 hy
  have h0 : |z 0 - y 0| < 1 / 4 := by
    have := (dist_le_pi_dist z y 0).trans_lt hz; rwa [Real.dist_eq] at this
  have h1 : |z 1 - y 1| < 1 / 4 := by
    have := (dist_le_pi_dist z y 1).trans_lt hz; rwa [Real.dist_eq] at this
  have e0 : |y 0 * (z 0 - y 0)| ≤ 1 / 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg (y 0), abs_nonneg (z 0 - y 0), hy1.1.1]
  have e1 : |y 1 * (z 1 - y 1)| ≤ 1 / 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg (y 1), abs_nonneg (z 1 - y 1), hy1.1.2]
  have := one_le_sq_add_sq hy
  nlinarith [neg_abs_le (y 0 * (z 0 - y 0)), neg_abs_le (y 1 * (z 1 - y 1))]

lemma continuousOn_sqChart {y : Fin 2 → ℝ} (hy : y ∈ diskBoundary 2) :
    ContinuousOn (sqChart y) (ball y (1 / 4)) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  exact (dot_pos_of_dist_lt hy (mem_ball.1 hz)).ne'

/-- The local chart is injective on the boundary near `y`. -/
lemma sqChart_injOn {y : Fin 2 → ℝ} (hy : y ∈ diskBoundary 2) :
    InjOn (sqChart y) (diskBoundary 2 ∩ ball y (1 / 4)) := by
  rintro z ⟨hz, hzb⟩ z' ⟨hz', hzb'⟩ h
  have hα := dot_pos_of_dist_lt hy (mem_ball.1 hzb)
  have hα' := dot_pos_of_dist_lt hy (mem_ball.1 hzb')
  have hN : 0 < y 0 ^ 2 + y 1 ^ 2 := lt_of_lt_of_le one_pos (one_le_sq_add_sq hy)
  unfold sqChart at h
  rw [div_eq_div_iff hα.ne' hα'.ne'] at h
  -- `z'` is the multiple `c • z` with `c = α' / α`.
  have key : ∀ i : Fin 2, z' i * (y 0 * z 0 + y 1 * z 1) = z i * (y 0 * z' 0 + y 1 * z' 1) := by
    intro i
    apply mul_left_cancel₀ hN.ne'
    fin_cases i
    · simp only [Fin.zero_eta]
      linear_combination (-y 1) * h
    · simp only [Fin.mk_one]
      linear_combination (y 0) * h
  set c := (y 0 * z' 0 + y 1 * z' 1) / (y 0 * z 0 + y 1 * z 1) with hc
  have hz'c : z' = c • z := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hc, div_mul_eq_mul_div, eq_div_iff hα.ne', key i, mul_comm]
  have hcpos : 0 < c := div_pos hα' hα
  have hn : ‖z'‖ = c * ‖z‖ := by rw [hz'c, norm_smul, Real.norm_of_nonneg hcpos.le]
  rw [mem_sphere_zero_iff_norm.1 hz, mem_sphere_zero_iff_norm.1 hz', mul_one] at hn
  rw [hz'c, ← hn, one_smul]

lemma sqChart_smul (y z : Fin 2 → ℝ) {c : ℝ} (hc : c ≠ 0) : sqChart y (c • z) = sqChart y z := by
  unfold sqChart
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show y 1 * (c * z 0) - y 0 * (c * z 1) = c * (y 1 * z 0 - y 0 * z 1) by ring,
    show y 0 * (c * z 0) + y 1 * (c * z 1) = c * (y 0 * z 0 + y 1 * z 1) by ring,
    mul_div_mul_left _ _ hc]

/-- **Points on both sides**: arbitrarily close to `y` on the boundary there are points with
negative and with positive chart value. -/
lemma exists_near_sqChart {y : Fin 2 → ℝ} (hy : y ∈ diskBoundary 2) {ε : ℝ} (hε : 0 < ε) :
    (∃ z ∈ diskBoundary 2, dist z y < ε ∧ sqChart y z < 0) ∧
      ∃ z ∈ diskBoundary 2, dist z y < ε ∧ 0 < sqChart y z := by
  have hN : 0 < y 0 ^ 2 + y 1 ^ 2 := lt_of_lt_of_le one_pos (one_le_sq_add_sq hy)
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  set J : Fin 2 → ℝ := ![y 1, -y 0]
  set w : ℝ → Fin 2 → ℝ := fun t => y + t • J
  have hw0 (t : ℝ) : y 0 * w t 0 + y 1 * w t 1 = y 0 ^ 2 + y 1 ^ 2 := by
    simp only [w, J, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hwne (t : ℝ) : w t ≠ 0 := fun h => by
    have := hw0 t; rw [h] at this; simp at this; linarith
  have hchart (t : ℝ) : sqChart y (w t) = t := by
    unfold sqChart
    rw [hw0 t, div_eq_iff hN.ne']
    simp only [w, J, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  set f : ℝ → Fin 2 → ℝ := fun t => ‖w t‖⁻¹ • w t
  have hfS (t : ℝ) : f t ∈ diskBoundary 2 := by
    rw [diskBoundary, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hwne t))]
  have hfc (t : ℝ) : sqChart y (f t) = t := by
    rw [sqChart_smul _ _ (inv_ne_zero (norm_ne_zero_iff.2 (hwne t))), hchart]
  have hf0 : f 0 = y := by simp [f, w, hy1]
  have hfcont : ContinuousAt f 0 := by
    have hwc : Continuous w := by fun_prop
    show ContinuousAt (fun t => ‖w t‖⁻¹ • w t) 0
    exact ContinuousAt.smul (f := fun t => ‖w t‖⁻¹)
      ((hwc.norm.continuousAt).inv₀ (norm_ne_zero_iff.2 (hwne 0))) hwc.continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hfcont ε hε
  have hnear (t : ℝ) (ht : |t| < δ) : dist (f t) y < ε := by
    rw [← hf0]; exact hd (by rwa [Real.dist_eq, sub_zero])
  refine ⟨⟨f (-(δ / 2)), hfS _, hnear _ ?_, by rw [hfc]; linarith⟩,
    ⟨f (δ / 2), hfS _, hnear _ ?_, by rw [hfc]; linarith⟩⟩
  · rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith
  · rw [abs_of_pos (half_pos hδ)]; linarith

/-- A small parameter interval around `0` on which `γ` stays in the chart domain at `γ 0`. -/
lemma exists_chart_interval {γ : ℝ → Fin 2 → ℝ} {a : ℝ} (ha : a < 0 ∨ a = 0)
    (hc : ContinuousOn γ (Icc a 1)) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ u ∈ Icc a 1, |u| ≤ δ → dist (γ u) (γ 0) < 1 / 4 := by
  have h0 : (0 : ℝ) ∈ Icc a 1 := ⟨by rcases ha with h | h <;> linarith, by norm_num⟩
  obtain ⟨δ₀, hδ₀, hd⟩ := Metric.continuousWithinAt_iff.1 (hc 0 h0) (1 / 4) (by norm_num)
  refine ⟨min (δ₀ / 2) (1 / 2), lt_min (half_pos hδ₀) (by norm_num), min_le_right _ _,
    fun u hu hu' => hd hu ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact hu'.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))

/-- **An arc of the boundary of the square is a neighbourhood of its interior points**
(`1`-dimensional invariance of domain for the circle): if `γ` is continuous and injective on
`[-1, 1]` with values in the boundary, every point of the boundary close to `γ 0` lies on `γ`. -/
theorem exists_forall_mem_arc {γ : ℝ → Fin 2 → ℝ} (hc : ContinuousOn γ (Icc (-1) 1))
    (hi : InjOn γ (Icc (-1) 1)) (hS : MapsTo γ (Icc (-1) 1) (diskBoundary 2)) :
    ∃ ε > 0, ∀ z ∈ diskBoundary 2, dist z (γ 0) < ε → z ∈ γ '' Icc (-1) 1 := by
  have hy : γ 0 ∈ diskBoundary 2 := hS ⟨by norm_num, by norm_num⟩
  obtain ⟨δ, hδ, hδ1, hd⟩ := exists_chart_interval (Or.inl (by norm_num : (-1 : ℝ) < 0)) hc
  have hsub : Icc (-δ) δ ⊆ Icc (-1) 1 := Icc_subset_Icc (by linarith) (by linarith)
  have hball (u : ℝ) (hu : u ∈ Icc (-δ) δ) : γ u ∈ diskBoundary 2 ∩ ball (γ 0) (1 / 4) :=
    ⟨hS (hsub hu), mem_ball.2 (hd u (hsub hu) (abs_le.2 hu))⟩
  set g := sqChart (γ 0) ∘ γ
  have hgc : ContinuousOn g (Icc (-δ) δ) :=
    (continuousOn_sqChart hy).comp (hc.mono hsub) fun u hu => (hball u hu).2
  have hgi : InjOn g (Icc (-δ) δ) := fun u hu u' hu' h =>
    hi (hsub hu) (hsub hu') (sqChart_injOn hy (hball u hu) (hball u' hu') h)
  have hg0 : g 0 = 0 := sqChart_self _
  have hm : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hp : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hside : (g (-δ) < 0 ∧ 0 < g δ) ∨ (g δ < 0 ∧ 0 < g (-δ)) := by
    rcases hgc.strictMonoOn_of_injOn_Icc' (by linarith) hgi with h | h
    · exact Or.inl ⟨hg0 ▸ h hm hz (by linarith), hg0 ▸ h hz hp hδ⟩
    · exact Or.inr ⟨hg0 ▸ h hz hp hδ, hg0 ▸ h hm hz (by linarith)⟩
  set m := min |g (-δ)| |g δ|
  have hmpos : 0 < m := by
    rcases hside with h | h <;> exact lt_min (abs_pos.2 (by linarith)) (abs_pos.2 (by linarith))
  have hca : ContinuousAt (sqChart (γ 0)) (γ 0) :=
    (continuousOn_sqChart hy).continuousAt (ball_mem_nhds _ (by norm_num))
  obtain ⟨ε₁, hε₁, hd₁⟩ := Metric.continuousAt_iff.1 hca m hmpos
  refine ⟨min ε₁ (1 / 4), lt_min hε₁ (by norm_num), fun z hzS hz => ?_⟩
  have hzb : z ∈ ball (γ 0) (1 / 4) := mem_ball.2 (hz.trans_le (min_le_right _ _))
  have hψ : |sqChart (γ 0) z| < m := by
    have := hd₁ (hz.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, sqChart_self, sub_zero] at this
  have hmem : sqChart (γ 0) z ∈ uIcc (g (-δ)) (g δ) := by
    have h1 := (abs_lt.1 (hψ.trans_le (min_le_left _ _)))
    have h2 := (abs_lt.1 (hψ.trans_le (min_le_right _ _)))
    rcases hside with h | h
    · rw [abs_of_neg h.1] at h1; rw [abs_of_pos h.2] at h2
      exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · rw [abs_of_pos h.2] at h1; rw [abs_of_neg h.1] at h2
      exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨s, hs, hgs⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le (by linarith : -δ ≤ δ)]) hmem
  rw [uIcc_of_le (by linarith : -δ ≤ δ)] at hs
  exact ⟨s, hsub hs, sqChart_injOn hy (hball s hs) ⟨hzS, hzb⟩ hgs⟩

/-- **An end of an arc is not an interior point** of the boundary of the square: if `γ` is
continuous and injective on `[0, 1]` with values in the boundary, there are points of the
boundary arbitrarily close to `γ 0` off `γ`. -/
theorem exists_not_mem_endArc {γ : ℝ → Fin 2 → ℝ} (hc : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) (hS : MapsTo γ (Icc 0 1) (diskBoundary 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ diskBoundary 2, dist z (γ 0) < ε ∧ z ∉ γ '' Icc 0 1 := by
  have hy : γ 0 ∈ diskBoundary 2 := hS ⟨le_rfl, by norm_num⟩
  obtain ⟨δ, hδ, hδ1, hd⟩ := exists_chart_interval (Or.inr rfl) hc
  have hsub : Icc 0 δ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  have hball (u : ℝ) (hu : u ∈ Icc 0 δ) : γ u ∈ diskBoundary 2 ∩ ball (γ 0) (1 / 4) :=
    ⟨hS (hsub hu), mem_ball.2 (hd u (hsub hu) (by rw [abs_of_nonneg hu.1]; exact hu.2))⟩
  set g := sqChart (γ 0) ∘ γ
  have hgc : ContinuousOn g (Icc 0 δ) :=
    (continuousOn_sqChart hy).comp (hc.mono hsub) fun u hu => (hball u hu).2
  have hgi : InjOn g (Icc 0 δ) := fun u hu u' hu' h =>
    hi (hsub hu) (hsub hu') (sqChart_injOn hy (hball u hu) (hball u' hu') h)
  have hg0 : g 0 = 0 := sqChart_self _
  -- the far part of the arc stays away from `γ 0`
  set K := γ '' Icc δ 1
  have hKc : IsClosed K :=
    (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hδ.le le_rfl))).isClosed
  have hyK : γ 0 ∉ K := by
    rintro ⟨s, hs, e⟩
    have := hi ⟨hδ.le.trans hs.1, hs.2⟩ ⟨le_rfl, by norm_num⟩ e
    linarith [hs.1]
  obtain ⟨d, hd0, hdK⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl (γ 0) hyK
  set η := min ε (min d (1 / 4))
  have hη : 0 < η := lt_min hε (lt_min hd0 (by norm_num))
  obtain ⟨⟨z₁, hz₁, hd₁, hn₁⟩, ⟨z₂, hz₂, hd₂, hp₂⟩⟩ := exists_near_sqChart hy hη
  have hfar (z : Fin 2 → ℝ) (hz : dist z (γ 0) < η) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (e : γ s = z) : s ∈ Icc 0 δ := by
    refine ⟨hs.1, not_lt.1 fun hsδ => hdK (mem_ball.2 (hz.trans_le ?_)) ⟨s, ⟨hsδ.le, hs.2⟩, e⟩⟩
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  rcases hgc.strictMonoOn_of_injOn_Icc' hδ.le hgi with h | h
  · refine ⟨z₁, hz₁, hd₁.trans_le (min_le_left _ _), ?_⟩
    rintro ⟨s, hs, e⟩
    have hs' := hfar z₁ hd₁ s hs e
    have := h.monotoneOn h0 hs' hs'.1
    rw [hg0] at this
    have e' : g s = sqChart (γ 0) z₁ := by simp only [g, comp_apply, e]
    linarith
  · refine ⟨z₂, hz₂, hd₂.trans_le (min_le_left _ _), ?_⟩
    rintro ⟨s, hs, e⟩
    have hs' := hfar z₂ hd₂ s hs e
    have := h.antitoneOn h0 hs' hs'.1
    rw [hg0] at this
    have e' : g s = sqChart (γ 0) z₂ := by simp only [g, comp_apply, e]
    linarith

end SquareChart

/-! ### Spaces homeomorphic to the boundary of the square -/

section Circle

variable {X : Type*} [TopologicalSpace X]

/-- **No branching in a circle**: in a space homeomorphic to the boundary of the square, a path
`β` starting at the midpoint of an arc `γ` cannot leave the arc at once. -/
theorem not_branch_of_homeomorph (h : X ≃ₜ diskBoundary 2) {γ β : ℝ → X} (hγ : Continuous γ)
    (hi : InjOn γ (Icc (-1) 1)) (hβ : Continuous β) (h0 : β 0 = γ 0)
    (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, β t ∉ γ '' Icc (-1) 1) : False := by
  set Γ : ℝ → Fin 2 → ℝ := fun u => (h (γ u) : Fin 2 → ℝ)
  have hΓc : Continuous Γ := continuous_subtypeVal.comp (h.continuous.comp hγ)
  have hΓi : InjOn Γ (Icc (-1) 1) := fun u hu u' hu' e => hi hu hu' (h.injective (Subtype.ext e))
  obtain ⟨ε, hε, hn⟩ := exists_forall_mem_arc hΓc.continuousOn hΓi fun u _ => (h (γ u)).2
  have hBc : Continuous fun t => (h (β t) : Fin 2 → ℝ) :=
    continuous_subtypeVal.comp (h.continuous.comp hβ)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hBc 0 ε hε
  set t := min (δ / 2) (1 / 2)
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hdt : dist (h (β t) : Fin 2 → ℝ) (Γ 0) < ε := by
    have := hd t (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    simpa [Γ, h0] using this
  obtain ⟨s, hs, e⟩ := hn _ (h (β t)).2 hdt
  exact hoff t ht ⟨s, hs, h.injective (Subtype.ext e)⟩

/-- **No ends in a circle**: in a space homeomorphic to the boundary of the square, no open
neighbourhood of the start of an arc lies on the arc. -/
theorem not_end_of_homeomorph (h : X ≃ₜ diskBoundary 2) {γ : ℝ → X} (hγ : Continuous γ)
    (hi : InjOn γ (Icc 0 1)) {U : Set X} (hU : IsOpen U) (hγU : γ 0 ∈ U)
    (hUγ : U ⊆ γ '' Icc 0 1) : False := by
  set Γ : ℝ → Fin 2 → ℝ := fun u => (h (γ u) : Fin 2 → ℝ)
  have hΓc : Continuous Γ := continuous_subtypeVal.comp (h.continuous.comp hγ)
  have hΓi : InjOn Γ (Icc 0 1) := fun u hu u' hu' e => hi hu hu' (h.injective (Subtype.ext e))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (h.isOpenMap U hU) (h (γ 0)) ⟨γ 0, hγU, rfl⟩
  obtain ⟨z, hz, hdz, hnot⟩ :=
    exists_not_mem_endArc hΓc.continuousOn hΓi (fun u _ => (h (γ u)).2) hε
  obtain ⟨x, hxU, hx⟩ := hball (show (⟨z, hz⟩ : diskBoundary 2) ∈ ball (h (γ 0)) ε by
    rw [mem_ball, Subtype.dist_eq]; exact hdz)
  obtain ⟨s, hs, rfl⟩ := hUγ hxU
  exact hnot ⟨s, hs, congrArg Subtype.val hx⟩

/-- A space homeomorphic to the boundary of the square has no isolated points. -/
theorem not_isOpen_singleton_of_homeomorph (h : X ≃ₜ diskBoundary 2) (x : X) :
    ¬ IsOpen ({x} : Set X) := by
  intro hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (h.isOpenMap _ hx) (h x) ⟨x, rfl, rfl⟩
  obtain ⟨⟨z, hz, hdz, hneg⟩, -⟩ := exists_near_sqChart (h x).2 hε
  obtain ⟨x', hx', e⟩ := hball (show (⟨z, hz⟩ : diskBoundary 2) ∈ ball (h x) ε by
    rw [mem_ball, Subtype.dist_eq]; exact hdz)
  rw [mem_singleton_iff] at hx'
  subst hx'
  have hzx : z = (h x' : Fin 2 → ℝ) := by rw [e]
  rw [hzx, sqChart_self] at hneg
  exact lt_irrefl _ hneg

/-- A space homeomorphic to the boundary of the square is connected. -/
theorem connectedSpace_of_homeomorph (h : X ≃ₜ diskBoundary 2) : ConnectedSpace X := by
  have : ConnectedSpace (diskBoundary 2) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by rw [rank_fin_fun]; norm_num) 0
      zero_le_one)
  exact h.symm.surjective.connectedSpace h.symm.continuous

end Circle

/-! ### Points and paths of a finite realisation, from coordinates -/

section Points

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

lemma exists_coords_eq {z : Q → ℝ} (h0 : ∀ i, 0 ≤ z i) (h1 : ∑ i, z i = 1)
    (hc : ∀ i j, z i ≠ 0 → z j ≠ 0 → i ≤ j ∨ j ≤ i) : ∃ x : OrdReal Q, coords x = z := by
  classical
  refine _root_.AbstractSimplicialComplex.mem_range_realization_coe_iff.2 ⟨h0, h1, ?_⟩
  rw [mem_orderComplex_iff']
  refine ⟨?_, fun p hp q hq => hc p q (by simpa using hp) (by simpa using hq)⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
  have hz : ∀ i, z i = 0 := fun i => by
    simpa using DFunLike.congr_fun hne i
  simp [hz] at h1

/-- The point of `|Δ Q|` with given barycentric coordinates (nonnegative, summing to `1`, with
pairwise comparable support). -/
noncomputable def ofCoords (z : Q → ℝ) (h0 : ∀ i, 0 ≤ z i) (h1 : ∑ i, z i = 1)
    (hc : ∀ i j, z i ≠ 0 → z j ≠ 0 → i ≤ j ∨ j ≤ i) : OrdReal Q :=
  (exists_coords_eq h0 h1 hc).choose

@[simp] lemma coords_ofCoords {z : Q → ℝ} (h0 : ∀ i, 0 ≤ z i) (h1 : ∑ i, z i = 1)
    (hc : ∀ i j, z i ≠ 0 → z j ≠ 0 → i ≤ j ∨ j ≤ i) : coords (ofCoords z h0 h1 hc) = z :=
  (exists_coords_eq h0 h1 hc).choose_spec

lemma isEmbedding_coords : Topology.IsEmbedding (coords : OrdReal Q → Q → ℝ) :=
  (OrdReal.isClosedEmbedding_comp_coords (ContinuousLinearMap.id ℝ (Q → ℝ))
    coords_injective).isEmbedding

lemma continuous_ofCoords {z : ℝ → Q → ℝ} (hz : Continuous z) (h0 : ∀ t i, 0 ≤ z t i)
    (h1 : ∀ t, ∑ i, z t i = 1) (hc : ∀ t i j, z t i ≠ 0 → z t j ≠ 0 → i ≤ j ∨ j ≤ i) :
    Continuous fun t => ofCoords (z t) (h0 t) (h1 t) (hc t) :=
  isEmbedding_coords.continuous_iff.2 (by simpa [Function.comp_def] using hz)

end Points

section Weights

variable {Q : Type*} [DecidableEq Q]

/-- Clamping to `[0, 1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _
lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  rw [clamp01, min_eq_right ht.2, max_eq_right ht.1]
lemma continuous_clamp01 : Continuous clamp01 := by unfold clamp01; fun_prop

/-- Clamping to `[-1, 1]`. -/
noncomputable def clampPM (t : ℝ) : ℝ := max (-1) (min 1 t)

lemma abs_clampPM_le (t : ℝ) : |clampPM t| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma clampPM_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : clampPM t = t := by
  rw [clampPM, min_eq_right ht.2, max_eq_right ht.1]
lemma continuous_clampPM : Continuous clampPM := by unfold clampPM; fun_prop

lemma max_add_max_neg (c : ℝ) : max c 0 + max (-c) 0 = |c| := by
  rcases le_total c 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring

lemma max_sub_max_neg (c : ℝ) : max c 0 - max (-c) 0 = c := by
  rcases le_total c 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- The weights of the segment from the vertex `a` to the vertex `b`. -/
noncomputable def vtxSegW (a b : Q) (t : ℝ) : Q → ℝ :=
  fun i => (if i = a then 1 - clamp01 t else 0) + (if i = b then clamp01 t else 0)

lemma vtxSegW_nonneg (a b : Q) (t : ℝ) (i : Q) : 0 ≤ vtxSegW a b t i := by
  unfold vtxSegW
  have := clamp01_nonneg t; have := clamp01_le_one t
  split_ifs <;> linarith

lemma sum_vtxSegW [Fintype Q] (a b : Q) (t : ℝ) : ∑ i, vtxSegW a b t i = 1 := by
  simp [vtxSegW, Finset.sum_add_distrib]

lemma vtxSegW_chain [PartialOrder Q] {a b : Q} (hab : a ≤ b ∨ b ≤ a) (t : ℝ) (i j : Q)
    (hi : vtxSegW a b t i ≠ 0) (hj : vtxSegW a b t j ≠ 0) : i ≤ j ∨ j ≤ i := by
  have hm (k : Q) (hk : vtxSegW a b t k ≠ 0) : k = a ∨ k = b := by
    by_contra h; push Not at h; simp [vtxSegW, h.1, h.2] at hk
  rcases hm i hi with rfl | rfl <;> rcases hm j hj with rfl | rfl
  · exact Or.inl le_rfl
  · exact hab
  · exact hab.symm
  · exact Or.inl le_rfl

/-- The weights of the arc through `a` from `b₁` (at `-1`) to `b₂` (at `1`). -/
noncomputable def arcW (a b₁ b₂ : Q) (u : ℝ) : Q → ℝ :=
  fun i => (if i = a then 1 - |clampPM u| else 0) + (if i = b₁ then max (-clampPM u) 0 else 0) +
    (if i = b₂ then max (clampPM u) 0 else 0)

lemma arcW_nonneg (a b₁ b₂ : Q) (u : ℝ) (i : Q) : 0 ≤ arcW a b₁ b₂ u i := by
  unfold arcW
  have := abs_clampPM_le u
  have := le_max_right (-clampPM u) 0; have := le_max_right (clampPM u) 0
  split_ifs <;> linarith

lemma sum_arcW [Fintype Q] (a b₁ b₂ : Q) (u : ℝ) : ∑ i, arcW a b₁ b₂ u i = 1 := by
  simp only [arcW, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have := max_add_max_neg (clampPM u)
  linarith

lemma arcW_chain [PartialOrder Q] {a b₁ b₂ : Q} (h₁ : a ≤ b₁ ∨ b₁ ≤ a) (h₂ : a ≤ b₂ ∨ b₂ ≤ a)
    (hb : b₁ ≠ b₂) (u : ℝ) (i j : Q) (hi : arcW a b₁ b₂ u i ≠ 0) (hj : arcW a b₁ b₂ u j ≠ 0) :
    i ≤ j ∨ j ≤ i := by
  have hm (k : Q) (hk : arcW a b₁ b₂ u k ≠ 0) :
      k = a ∨ (k = b₁ ∧ max (-clampPM u) 0 ≠ 0) ∨ (k = b₂ ∧ max (clampPM u) 0 ≠ 0) := by
    by_cases hka : k = a
    · exact Or.inl hka
    by_cases hk1 : k = b₁
    · subst hk1
      refine Or.inr (Or.inl ⟨rfl, fun h0 => hk ?_⟩)
      simp [arcW, hka, hb, h0]
    by_cases hk2 : k = b₂
    · subst hk2
      refine Or.inr (Or.inr ⟨rfl, fun h0 => hk ?_⟩)
      simp [arcW, hka, hk1, h0]
    simp [arcW, hka, hk1, hk2] at hk
  have hboth : ¬ (max (-clampPM u) 0 ≠ 0 ∧ max (clampPM u) 0 ≠ 0) := by
    rintro ⟨h1, h2⟩
    rcases le_total (clampPM u) 0 with h | h
    · exact h2 (max_eq_right h)
    · exact h1 (max_eq_right (by linarith))
  rcases hm i hi with hi | ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;>
    rcases hm j hj with hj | ⟨hj, hj'⟩ | ⟨hj, hj'⟩ <;> rw [hi, hj]
  all_goals first
    | exact Or.inl le_rfl
    | exact h₁ | exact h₁.symm | exact h₂ | exact h₂.symm
    | exact (hboth ⟨by assumption, by assumption⟩).elim

/-- The weights of the path from the vertex `b` into the triangle `{a, b, c}`. -/
noncomputable def triW (b a c : Q) (t : ℝ) : Q → ℝ :=
  fun i => (if i = b then 1 - clamp01 t else 0) + (if i = a then clamp01 t / 2 else 0) +
    (if i = c then clamp01 t / 2 else 0)

lemma triW_nonneg (b a c : Q) (t : ℝ) (i : Q) : 0 ≤ triW b a c t i := by
  unfold triW
  have := clamp01_nonneg t; have := clamp01_le_one t
  split_ifs <;> linarith

lemma sum_triW [Fintype Q] (b a c : Q) (t : ℝ) : ∑ i, triW b a c t i = 1 := by
  simp only [triW, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma triW_chain [PartialOrder Q] {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) (t : ℝ) (i j : Q)
    (hi : triW b a c t i ≠ 0) (hj : triW b a c t j ≠ 0) : i ≤ j ∨ j ≤ i := by
  have hm (k : Q) (hk : triW b a c t k ≠ 0) : k = a ∨ k = b ∨ k = c := by
    by_contra h; push Not at h; simp [triW, h.1, h.2.1, h.2.2] at hk
  rcases hm i hi with hi | hi | hi <;> rcases hm j hj with hj | hj | hj <;> rw [hi, hj]
  all_goals first
    | exact Or.inl le_rfl | exact Or.inl hab | exact Or.inr hab | exact Or.inl hbc
    | exact Or.inr hbc | exact Or.inl (hab.trans hbc) | exact Or.inr (hab.trans hbc)

end Weights

section Paths

variable {Q : Type*} [PartialOrder Q] [Fintype Q] [DecidableEq Q]

/-- The **segment** from the vertex `a` to the vertex `b` of a comparable pair, parametrised by
`[0, 1]` (clamped outside). -/
noncomputable def vtxSeg {a b : Q} (hab : a ≤ b ∨ b ≤ a) (t : ℝ) : OrdReal Q :=
  ofCoords (vtxSegW a b t) (vtxSegW_nonneg a b t) (sum_vtxSegW a b t) (vtxSegW_chain hab t)

lemma coords_vtxSeg {a b : Q} (hab : a ≤ b ∨ b ≤ a) (t : ℝ) :
    coords (vtxSeg hab t) = vtxSegW a b t := coords_ofCoords _ _ _

lemma continuous_vtxSeg {a b : Q} (hab : a ≤ b ∨ b ≤ a) : Continuous (vtxSeg hab) := by
  refine continuous_ofCoords ?_ _ _ _
  unfold vtxSegW
  have := continuous_clamp01
  refine continuous_pi fun i => ?_
  split_ifs <;> fun_prop

lemma coords_vtxSeg_right {a b : Q} (hab : a ≤ b ∨ b ≤ a) (hne : a ≠ b) (t : ℝ) :
    coords (vtxSeg hab t) b = clamp01 t := by
  rw [coords_vtxSeg]; simp [vtxSegW, hne.symm]

lemma coords_vtxSeg_left {a b : Q} (hab : a ≤ b ∨ b ≤ a) (hne : a ≠ b) (t : ℝ) :
    coords (vtxSeg hab t) a = 1 - clamp01 t := by
  rw [coords_vtxSeg]; simp [vtxSegW, hne]

lemma coords_vtxSeg_of_ne {a b : Q} (hab : a ≤ b ∨ b ≤ a) (t : ℝ) {i : Q} (ha : i ≠ a)
    (hb : i ≠ b) : coords (vtxSeg hab t) i = 0 := by
  rw [coords_vtxSeg]; simp [vtxSegW, ha, hb]

lemma injOn_vtxSeg {a b : Q} (hab : a ≤ b ∨ b ≤ a) (hne : a ≠ b) :
    InjOn (vtxSeg hab) (Icc 0 1) := by
  intro t ht t' ht' e
  have := congrArg (fun x => coords x b) e
  simp only [coords_vtxSeg_right hab hne, clamp01_of_mem ht, clamp01_of_mem ht'] at this
  exact this

/-- The **arc through `a`** from the vertex `b₁` to the vertex `b₂`, both comparable to `a`,
parametrised by `[-1, 1]` (clamped outside). -/
noncomputable def arcThrough {a b₁ b₂ : Q} (h₁ : a ≤ b₁ ∨ b₁ ≤ a) (h₂ : a ≤ b₂ ∨ b₂ ≤ a)
    (hb : b₁ ≠ b₂) (u : ℝ) : OrdReal Q :=
  ofCoords (arcW a b₁ b₂ u) (arcW_nonneg a b₁ b₂ u) (sum_arcW a b₁ b₂ u) (arcW_chain h₁ h₂ hb u)

section Arc

variable {a b₁ b₂ : Q} (h₁ : a ≤ b₁ ∨ b₁ ≤ a) (h₂ : a ≤ b₂ ∨ b₂ ≤ a) (hb : b₁ ≠ b₂)
  (ha₁ : a ≠ b₁) (ha₂ : a ≠ b₂)

lemma coords_arcThrough (u : ℝ) : coords (arcThrough h₁ h₂ hb u) = arcW a b₁ b₂ u :=
  coords_ofCoords _ _ _

lemma continuous_arcThrough : Continuous (arcThrough h₁ h₂ hb) := by
  refine continuous_ofCoords ?_ _ _ _
  unfold arcW
  have := continuous_clampPM
  refine continuous_pi fun i => ?_
  split_ifs <;> fun_prop

include ha₁ in
lemma coords_arcThrough_left (u : ℝ) :
    coords (arcThrough h₁ h₂ hb u) b₁ = max (-clampPM u) 0 := by
  rw [coords_arcThrough]; simp [arcW, ha₁.symm, hb]

include ha₂ in
lemma coords_arcThrough_right (u : ℝ) :
    coords (arcThrough h₁ h₂ hb u) b₂ = max (clampPM u) 0 := by
  rw [coords_arcThrough]; simp [arcW, ha₂.symm, hb.symm]

lemma coords_arcThrough_of_ne (u : ℝ) {i : Q} (hia : i ≠ a) (hi1 : i ≠ b₁) (hi2 : i ≠ b₂) :
    coords (arcThrough h₁ h₂ hb u) i = 0 := by
  rw [coords_arcThrough]; simp [arcW, hia, hi1, hi2]

include ha₁ ha₂ in
lemma injOn_arcThrough : InjOn (arcThrough h₁ h₂ hb) (Icc (-1) 1) := by
  intro u hu u' hu' e
  have e1 := congrArg (fun x => coords x b₁) e
  have e2 := congrArg (fun x => coords x b₂) e
  simp only [coords_arcThrough_left h₁ h₂ hb ha₁, coords_arcThrough_right h₁ h₂ hb ha₂,
    clampPM_of_mem hu, clampPM_of_mem hu'] at e1 e2
  rw [← max_sub_max_neg u, ← max_sub_max_neg u', e1, e2]

lemma coords_arcThrough_zero : coords (arcThrough h₁ h₂ hb 0) = vtxSegW a b₁ 0 := by
  rw [coords_arcThrough]
  funext i
  simp [arcW, vtxSegW, clampPM, clamp01]

end Arc

/-- A point supported on `{a, b}` lies on the segment from `a` to `b`. -/
lemma coords_eq_vtxSegW {x : OrdReal Q} {a b : Q} (hne : a ≠ b)
    (hsupp : ∀ i, i ≠ a → i ≠ b → coords x i = 0) :
    coords x = vtxSegW a b (coords x b) := by
  have hsum : coords x a + coords x b = 1 := by
    rw [← OrdReal.sum_coords x]
    exact (Finset.sum_eq_add a b hne (fun c _ hc => hsupp c hc.1 hc.2)
      (fun h => (h (Finset.mem_univ _)).elim) (fun h => (h (Finset.mem_univ _)).elim)).symm
  have hb0 := OrdReal.coords_nonneg x b
  have hb1 := OrdReal.coords_le_one x b
  funext i
  by_cases hia : i = a
  · subst hia; simp [vtxSegW, hne, clamp01_of_mem ⟨hb0, hb1⟩]; linarith
  by_cases hib : i = b
  · subst hib; simp [vtxSegW, hia, clamp01_of_mem ⟨hb0, hb1⟩]
  · simp [vtxSegW, hia, hib, hsupp i hia hib]

end Paths

/-! ### The order complex of a poset circle is a cycle graph -/

/-- The **comparability graph** of a poset: distinct comparable elements are adjacent. -/
abbrev compGraph (Q : Type*) [PartialOrder Q] : SimpleGraph Q := SimpleGraph.fromRel (· ≤ ·)

lemma compGraph_adj {Q : Type*} [PartialOrder Q] {a b : Q} :
    (compGraph Q).Adj a b ↔ a ≠ b ∧ (a ≤ b ∨ b ≤ a) := SimpleGraph.fromRel_adj _ _ _

/-- Three pairwise comparable distinct elements contain a chain of length `3`. -/
lemma exists_lt_lt_of_adj {Q : Type*} [PartialOrder Q] {a b c : Q}
    (hab : (compGraph Q).Adj a b) (hbc : (compGraph Q).Adj b c) (hca : (compGraph Q).Adj c a) :
    ∃ x y z : Q, x < y ∧ y < z := by
  rw [compGraph_adj] at hab hbc hca
  obtain ⟨n1, h1 | h1⟩ := hab <;> obtain ⟨n2, h2 | h2⟩ := hbc <;> obtain ⟨n3, h3 | h3⟩ := hca
  · exact ⟨a, b, c, lt_of_le_of_ne h1 n1, lt_of_le_of_ne h2 n2⟩
  · exact ⟨a, b, c, lt_of_le_of_ne h1 n1, lt_of_le_of_ne h2 n2⟩
  · exact ⟨c, a, b, lt_of_le_of_ne h3 n3, lt_of_le_of_ne h1 n1⟩
  · exact ⟨a, c, b, lt_of_le_of_ne h3 n3.symm, lt_of_le_of_ne h2 n2.symm⟩
  · exact ⟨b, c, a, lt_of_le_of_ne h2 n2, lt_of_le_of_ne h3 n3⟩
  · exact ⟨b, a, c, lt_of_le_of_ne h1 n1.symm, lt_of_le_of_ne h3 n3.symm⟩
  · exact ⟨c, b, a, lt_of_le_of_ne h2 n2.symm, lt_of_le_of_ne h1 n1.symm⟩
  · exact ⟨c, b, a, lt_of_le_of_ne h2 n2.symm, lt_of_le_of_ne h1 n1.symm⟩

section PosetCircle

open OrdReal

variable {Q : Type*} [PartialOrder Q] [Fintype Q] [DecidableEq Q]
  (h : OrdReal Q ≃ₜ diskBoundary 2)

local notation "vtx" => AbstractSimplicialComplex.vertex (orderComplex Q)

omit [Fintype Q] in
lemma coords_vtx (a i : Q) : coords (vtx a) i = if i = a then 1 else 0 := by
  unfold coords
  rw [AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]

include h in
/-- **A poset circle has no chains of length `3`**: the midpoint of the edge `{a, c}` of a
triangle `a < b < c` would be a branch point. -/
theorem not_lt_lt_of_homeomorph {a b c : Q} (hab : a < b) (hbc : b < c) : False := by
  have h₁ : b ≤ a ∨ a ≤ b := Or.inr hab.le
  have h₂ : b ≤ c ∨ c ≤ b := Or.inl hbc.le
  have hac : a ≠ c := (hab.trans hbc).ne
  set γ := arcThrough h₁ h₂ hac
  set β : ℝ → OrdReal Q := fun t => ofCoords (triW b a c t) (triW_nonneg b a c t)
    (sum_triW b a c t) (triW_chain hab.le hbc.le t)
  have hβc : Continuous β := by
    refine continuous_ofCoords ?_ _ _ _
    unfold triW
    have := continuous_clamp01
    refine continuous_pi fun i => ?_
    split_ifs <;> fun_prop
  have hβ (t : ℝ) : coords (β t) = triW b a c t := coords_ofCoords _ _ _
  refine not_branch_of_homeomorph h (continuous_arcThrough h₁ h₂ hac)
    (injOn_arcThrough h₁ h₂ hac hab.ne' hbc.ne) hβc ?_ ?_
  · apply coords_injective
    rw [hβ, coords_arcThrough_zero]
    funext i
    simp [triW, vtxSegW, clamp01]
  · rintro t ⟨ht0, ht1⟩ ⟨u, hu, e⟩
    have ea := congrArg (fun x => coords x a) e
    have ec := congrArg (fun x => coords x c) e
    simp only [coords_arcThrough_left h₁ h₂ hac hab.ne', coords_arcThrough_right h₁ h₂ hac hbc.ne,
      hβ, triW, clamp01_of_mem ⟨ht0.le, ht1.le⟩, hab.ne, hbc.ne', hac, hac.symm, ite_true,
      ite_false] at ea ec
    rcases le_total (clampPM u) 0 with hu0 | hu0
    · rw [max_eq_right hu0] at ec; linarith
    · rw [max_eq_right (by linarith : -clampPM u ≤ 0)] at ea; linarith

include h in
/-- **A vertex of a poset circle has at most two neighbours**: a third edge at `a` would branch
off the arc through the first two. -/
theorem not_three_neighbours_of_homeomorph {a b₁ b₂ b₃ : Q} (h₁ : a ≤ b₁ ∨ b₁ ≤ a)
    (h₂ : a ≤ b₂ ∨ b₂ ≤ a) (h₃ : a ≤ b₃ ∨ b₃ ≤ a) (ha₁ : a ≠ b₁) (ha₂ : a ≠ b₂) (ha₃ : a ≠ b₃)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) : False := by
  refine not_branch_of_homeomorph h (continuous_arcThrough h₁ h₂ h12)
    (injOn_arcThrough h₁ h₂ h12 ha₁ ha₂) (continuous_vtxSeg h₃) ?_ ?_
  · apply coords_injective
    rw [coords_vtxSeg, coords_arcThrough_zero]
    funext i
    simp [vtxSegW, clamp01]
  · rintro t ⟨ht0, ht1⟩ ⟨u, hu, e⟩
    have e3 := congrArg (fun x => coords x b₃) e
    simp only [coords_vtxSeg_right h₃ ha₃, clamp01_of_mem ⟨ht0.le, ht1.le⟩,
      coords_arcThrough_of_ne h₁ h₂ h12 u ha₃.symm h13.symm h23.symm] at e3
    linarith

omit [Fintype Q] in
include h in
/-- **Every vertex of a poset circle has a neighbour**: otherwise it would be isolated. -/
theorem exists_neighbour_of_homeomorph (a : Q) : ∃ b, a ≠ b ∧ (a ≤ b ∨ b ≤ a) := by
  by_contra hno
  push Not at hno
  apply not_isOpen_singleton_of_homeomorph h (vtx a)
  have : openStar a = {vtx a} := by
    ext x
    rw [mem_singleton_iff]
    constructor
    · intro hx
      refine AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ x ?_
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_openStar_iff.1 hx, fun p hp => ?_⟩
      by_contra hpa
      have := hno p (Ne.symm hpa)
      rcases le_total_of_mem_openStar hx hp with h' | h'
      · exact this.2 h'
      · exact this.1 h'
    · rintro rfl
      change 0 < coords (vtx a) a
      rw [coords_vtx]; simp
  rw [← this]
  exact isOpen_openStar a

include h in
/-- **Every vertex of a poset circle has a second neighbour**: otherwise its open star would be a
half-open arc, and the vertex an end. -/
theorem exists_second_neighbour_of_homeomorph {a b : Q} (hab : a ≤ b ∨ b ≤ a) (hne : a ≠ b) :
    ∃ c, a ≠ c ∧ c ≠ b ∧ (a ≤ c ∨ c ≤ a) := by
  by_contra hno
  push Not at hno
  refine not_end_of_homeomorph h (continuous_vtxSeg hab) (injOn_vtxSeg hab hne) (isOpen_openStar a)
    ?_ ?_
  · change 0 < coords (vtxSeg hab 0) a
    rw [coords_vtxSeg_left hab hne]; simp [clamp01]
  · intro x hx
    have hsupp (i : Q) (hia : i ≠ a) (hib : i ≠ b) : coords x i = 0 := by
      by_contra hi
      have hi' : i ∈ x.val.support := Finsupp.mem_support_iff.2 hi
      have := hno i (Ne.symm hia) hib
      rcases le_total_of_mem_openStar hx hi' with hle | hle
      · exact this.2 hle
      · exact this.1 hle
    have hb0 := OrdReal.coords_nonneg x b
    have hb1 := OrdReal.coords_le_one x b
    refine ⟨coords x b, ⟨hb0, hb1⟩, coords_injective ?_⟩
    rw [coords_vtxSeg, ← coords_eq_vtxSegW hne hsupp]

include h in
/-- **The comparability graph of a poset circle is connected**: the cells spanned by a
connected component are clopen. -/
theorem compGraph_preconnected_of_homeomorph : (compGraph Q).Preconnected := by
  intro a b
  by_contra hab
  set G := compGraph Q
  set C : Set Q := {c | G.Reachable a c}
  have hpq (x : OrdReal Q) (q : Q) (hq : q ∈ x.val.support) :
      G.Reachable a q ↔ G.Reachable a (leastVertex x) := by
    by_cases hqp : q = leastVertex x
    · rw [hqp]
    have hadj : G.Adj (leastVertex x) q :=
      compGraph_adj.2 ⟨Ne.symm hqp, Or.inl (leastVertex_le x hq)⟩
    exact ⟨fun hr => hr.trans hadj.reachable.symm, fun hr => hr.trans hadj.reachable⟩
  have hsplit (x : OrdReal Q) : x ∈ spanned C ∨ x ∈ spanned Cᶜ := by
    by_cases hp : G.Reachable a (leastVertex x)
    · exact Or.inl fun q hq => (hpq x q hq).2 hp
    · exact Or.inr fun q hq => fun hq' => hp ((hpq x q hq).1 hq')
  have hcompl : (spanned C)ᶜ = spanned Cᶜ := by
    ext x
    refine ⟨fun hx => (hsplit x).resolve_left hx, fun hx hx' => ?_⟩
    obtain ⟨q, hq⟩ := AbstractSimplicialComplex.support_nonempty _ x
    exact hx (Finset.mem_coe.2 hq) (hx' (Finset.mem_coe.2 hq))
  have hclopen : IsClopen (spanned C) :=
    ⟨isClosed_spanned C, by rw [← isClosed_compl_iff, hcompl]; exact isClosed_spanned _⟩
  have := connectedSpace_of_homeomorph h
  have hva : vtx a ∈ spanned C := by
    intro q hq
    rw [Finset.mem_coe, AbstractSimplicialComplex.support_vertex, Finset.mem_singleton] at hq
    rw [hq]; exact SimpleGraph.Reachable.refl a
  have hvb : vtx b ∉ spanned C := fun hb => by
    have := hb (show b ∈ ((vtx b).val.support : Set Q) by
      rw [AbstractSimplicialComplex.support_vertex]; simp)
    exact hab this
  rcases isClopen_iff.1 hclopen with h0 | h1
  · rw [h0] at hva; exact hva
  · rw [h1] at hvb; exact hvb (mem_univ _)

include h in
/-- **The comparability graph of a poset circle is `2`-regular.** -/
theorem compGraph_isCycles_of_homeomorph : (compGraph Q).IsCycles := by
  intro v _
  obtain ⟨b, hvb, hb⟩ := exists_neighbour_of_homeomorph h v
  obtain ⟨c, hvc, hcb, hc⟩ := exists_second_neighbour_of_homeomorph h hb hvb
  refine Set.ncard_eq_two.2 ⟨b, c, hcb.symm, ?_⟩
  ext d
  rw [SimpleGraph.mem_neighborSet, compGraph_adj, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hvd, hd⟩
    by_contra hbd
    push Not at hbd
    exact not_three_neighbours_of_homeomorph h hb hc hd hvb hvc hvd hcb.symm hbd.1.symm hbd.2.symm
  · rintro (rfl | rfl)
    · exact ⟨hvb, hb⟩
    · exact ⟨hvc, hc⟩

include h in
/-- **The order complex of a poset circle is a cycle**: the comparability graph is a cycle
`w 0, …, w (k - 1)` of length `k ≥ 4` through all elements, whose edges are exactly the pairs of
consecutive elements. -/
theorem exists_cycle_of_homeomorph : ∃ k, 4 ≤ k ∧ ∃ w : ℕ → Q,
    (∀ i < k, ∀ j < k, w i = w j → i = j) ∧ w k = w 0 ∧
    (∀ i < k, (compGraph Q).Adj (w i) (w (i + 1))) ∧
    (∀ a b, (compGraph Q).Adj a b →
      ∃ i < k, (w i = a ∧ w (i + 1) = b) ∨ (w i = b ∧ w (i + 1) = a)) ∧
    ∀ a, ∃ i < k, w i = a := by
  classical
  set G := compGraph Q
  obtain ⟨y, hy⟩ : (diskBoundary 2).Nonempty :=
    (NormedSpace.sphere_nonempty (x := (0 : Fin 2 → ℝ))).2 zero_le_one
  set v : Q := leastVertex (h.symm ⟨y, hy⟩)
  have hcyc := compGraph_isCycles_of_homeomorph h
  have hpre := compGraph_preconnected_of_homeomorph h
  obtain ⟨b, hvb, hb⟩ := exists_neighbour_of_homeomorph h v
  have hn : (G.neighborSet v).Nonempty := ⟨b, compGraph_adj.2 ⟨hvb, hb⟩⟩
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) rfl hn
  have hsupp (u : Q) : u ∈ p.support := by
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hverts]
    exact SimpleGraph.ConnectedComponent.eq.2 (hpre u v)
  have h3 := hp.three_le_length
  refine ⟨p.length, ?_, p.getVert, fun i hi j hj e => hp.getVert_injOn' hi hj e,
    by rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero],
    fun i hi => p.adj_getVert_succ hi, ?_, ?_⟩
  · by_contra hk
    have hk3 : p.length = 3 := by omega
    have e3 : p.getVert 3 = p.getVert 0 := by
      rw [← hk3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    have a0 := p.adj_getVert_succ (i := 0) (by omega)
    have a1 := p.adj_getVert_succ (i := 1) (by omega)
    have a2 := p.adj_getVert_succ (i := 2) (by omega)
    simp only [show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
      show (2 : ℕ) + 1 = 3 from rfl, e3] at a0 a1 a2
    obtain ⟨x, y, z, hxy, hyz⟩ := exists_lt_lt_of_adj a0 a1 a2
    exact not_lt_lt_of_homeomorph h hxy hyz
  · intro a b hab
    have heq : p.toSubgraph.neighborSet a = G.neighborSet a :=
      Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a)
        (by rw [hcyc ⟨b, hab⟩, hp.ncard_neighborSet_toSubgraph_eq_two (hsupp a)])
        (Set.toFinite _)
    have hadj : p.toSubgraph.Adj a b := by
      rw [← SimpleGraph.Subgraph.mem_neighborSet, heq]; exact hab
    obtain ⟨i, hi, hlt⟩ := (SimpleGraph.Walk.toSubgraph_adj_iff p).1 hadj
    refine ⟨i, hlt, ?_⟩
    rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · intro a
    obtain ⟨n, hn, hnl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hsupp a)
    rcases hnl.lt_or_eq with hlt | rfl
    · exact ⟨n, hlt, hn⟩
    · refine ⟨0, by omega, ?_⟩
      rw [SimpleGraph.Walk.getVert_zero]
      rw [SimpleGraph.Walk.getVert_length] at hn
      exact hn

end PosetCircle

/-! ### A cycle of edges spans a standard PL circle -/

section Knots

/-- The **knots** `0 = t₀ < t₁ < ⋯ < t_k = 8` of the parametrisation of the square by a
`k`-cycle: the first four are the corners `0, 2, 4, 6` of `squareLoop`, the others divide
`[6, 8]` evenly. -/
noncomputable def cycleKnot (k j : ℕ) : ℝ :=
  if j ≤ 3 then 2 * j else 6 + 2 * ((j : ℝ) - 3) / ((k : ℝ) - 3)

lemma cycleKnot_zero (k : ℕ) : cycleKnot k 0 = 0 := by simp [cycleKnot]

variable {k : ℕ} (hk : 4 ≤ k)

include hk in
lemma cycleKnot_self : cycleKnot k k = 8 := by
  have hpos : (0 : ℝ) < k - 3 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [cycleKnot, ite_eq_right (by omega), mul_sub, show (2 : ℝ) * k - 2 * 3 = 2 * (k - 3) by ring,
    mul_div_assoc, div_self hpos.ne']
  norm_num

include hk in
lemma cycleKnot_lt_succ (j : ℕ) : cycleKnot k j < cycleKnot k (j + 1) := by
  have hpos : (0 : ℝ) < k - 3 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  unfold cycleKnot
  by_cases h1 : j + 1 ≤ 3
  · rw [ite_eq_left (by omega), ite_eq_left h1]; push_cast; linarith
  by_cases h2 : j ≤ 3
  · have hj : j = 3 := by omega
    subst hj
    rw [ite_eq_left le_rfl, ite_eq_right h1]
    push_cast
    have : (0 : ℝ) < 2 * ((3 : ℝ) + 1 - 3) / (k - 3) := div_pos (by norm_num) hpos
    linarith
  · rw [ite_eq_right h2, ite_eq_right h1, add_lt_add_iff_left, mul_div_assoc, mul_div_assoc,
      mul_lt_mul_iff_of_pos_left two_pos, div_lt_div_iff_of_pos_right hpos]
    push_cast; linarith

include hk in
lemma cycleKnot_strictMono : StrictMono (cycleKnot k) :=
  strictMono_nat_of_lt_succ (cycleKnot_lt_succ hk)

include hk in
lemma exists_squareInterval_cycleKnot {j : ℕ} (hj : j < k) :
    ∃ m, cycleKnot k j ∈ squareInterval m ∧ cycleKnot k (j + 1) ∈ squareInterval m := by
  by_cases h3 : j ≤ 2
  · interval_cases j
    · exact ⟨0, by simp [cycleKnot, squareInterval], by norm_num [cycleKnot, squareInterval]⟩
    · exact ⟨1, by norm_num [cycleKnot, squareInterval], by norm_num [cycleKnot, squareInterval]⟩
    · exact ⟨2, by norm_num [cycleKnot, squareInterval], by norm_num [cycleKnot, squareInterval]⟩
  · have h6 : cycleKnot k 3 = 6 := by norm_num [cycleKnot]
    have hm := (cycleKnot_strictMono hk).monotone
    have e3 : squareInterval 3 = Icc 6 8 := rfl
    refine ⟨3, ?_, ?_⟩ <;> rw [e3]
    · exact ⟨h6 ▸ hm (by omega), (hm (by omega : j ≤ k)).trans (cycleKnot_self hk).le⟩
    · exact ⟨h6 ▸ hm (by omega), (hm (by omega : j + 1 ≤ k)).trans (cycleKnot_self hk).le⟩

lemma squareLoop_lineMap {m : Fin 4} {a b : ℝ} (ha : a ∈ squareInterval m)
    (hb : b ∈ squareInterval m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    squareLoop (AffineMap.lineMap a b s) = AffineMap.lineMap (squareLoop a) (squareLoop b) s := by
  have hconv : Convex ℝ (squareInterval m) := by
    fin_cases m <;> exact convex_Icc _ _
  rw [eqOn_squarePiece m (hconv.lineMap_mem ha hb hs), eqOn_squarePiece m ha,
    eqOn_squarePiece m hb]
  exact (squarePiece m).toAffineMap.apply_lineMap a b s

/-- The parameter of the point at fraction `s` of the `i`th edge. -/
noncomputable def cycleKnotParam (k i : ℕ) (s : ℝ) : ℝ :=
  (1 - s) * cycleKnot k i + s * cycleKnot k (i + 1)

include hk in
lemma cycleKnotParam_mem (i : ℕ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    cycleKnot k i ≤ cycleKnotParam k i s ∧ cycleKnotParam k i s < cycleKnot k (i + 1) := by
  have := cycleKnot_lt_succ hk i
  unfold cycleKnotParam
  constructor <;> nlinarith [hs.1, hs.2]

include hk in
lemma cycleKnotParam_mem_Ico {i : ℕ} (hi : i < k) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    cycleKnotParam k i s ∈ Ico (0 : ℝ) 8 := by
  obtain ⟨h1, h2⟩ := cycleKnotParam_mem hk i hs
  have hm := (cycleKnot_strictMono hk).monotone
  refine ⟨(cycleKnot_zero k).symm.le.trans ((hm (Nat.zero_le i)).trans h1), h2.trans_le ?_⟩
  exact (hm (by omega : i + 1 ≤ k)).trans (cycleKnot_self hk).le

include hk in
lemma cycleKnotParam_injective {i i' : ℕ} {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (e : cycleKnotParam k i s = cycleKnotParam k i' s') : i = i' ∧ s = s' := by
  have hsm := cycleKnot_strictMono hk
  have hii : i = i' := by
    by_contra hne
    obtain ⟨a1, a2⟩ := cycleKnotParam_mem hk i hs
    obtain ⟨b1, b2⟩ := cycleKnotParam_mem hk i' hs'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hsm.monotone (show i + 1 ≤ i' by omega); linarith
    · have := hsm.monotone (show i' + 1 ≤ i by omega); linarith
  subst hii
  refine ⟨rfl, ?_⟩
  have := cycleKnot_lt_succ hk i
  unfold cycleKnotParam at e
  have : (s - s') * (cycleKnot k (i + 1) - cycleKnot k i) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

include hk in
lemma exists_cycleKnotParam_eq {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 8) :
    ∃ i < k, ∃ s ∈ Ico (0 : ℝ) 1, cycleKnotParam k i s = u := by
  classical
  have hex : ∃ j, u < cycleKnot k (j + 1) := ⟨k - 1, by
    rw [show k - 1 + 1 = k by omega, cycleKnot_self hk]; exact hu.2⟩
  set i := Nat.find hex
  have hi1 : u < cycleKnot k (i + 1) := Nat.find_spec hex
  have hik : i < k := by
    have := Nat.find_min' hex (show u < cycleKnot k (k - 1 + 1) by
      rw [show k - 1 + 1 = k by omega, cycleKnot_self hk]; exact hu.2)
    omega
  have hi0 : cycleKnot k i ≤ u := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0, cycleKnot_zero]; exact hu.1
    · have := Nat.find_min hex (show i - 1 < i by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact not_lt.1 this
  have hd := cycleKnot_lt_succ hk i
  refine ⟨i, hik, (u - cycleKnot k i) / (cycleKnot k (i + 1) - cycleKnot k i),
    ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
  unfold cycleKnotParam
  field_simp
  ring

end Knots

section Cycle

variable {P : Type*} [PartialOrder P]

/-- A **cyclic enumeration** of a set `S` of a poset as the vertices `v 0, …, v (k - 1)` of a
cycle graph: consecutive elements (with `v k = v 0`) are comparable, every comparable pair of `S`
is consecutive, and `S` has no chains of length `3`. -/
structure IsCycleEnum (S : Set P) (k : ℕ) (v : ℕ → P) : Prop where
  four_le : 4 ≤ k
  mem : ∀ i, v i ∈ S
  inj : ∀ i < k, ∀ j < k, v i = v j → i = j
  last : v k = v 0
  comp : ∀ i < k, v i ≤ v (i + 1) ∨ v (i + 1) ≤ v i
  edge : ∀ a ∈ S, ∀ b ∈ S, a < b →
    ∃ i < k, (v i = a ∧ v (i + 1) = b) ∨ (v i = b ∧ v (i + 1) = a)
  surj : ∀ a ∈ S, ∃ i < k, v i = a
  no_chain : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → False

variable {S : Set P} {k : ℕ} {v : ℕ → P} (hv : IsCycleEnum S k v)

include hv in
lemma IsCycleEnum.succ_ne {i : ℕ} (hi : i < k) : v i ≠ v (i + 1) := by
  have := hv.four_le
  intro e
  by_cases h : i + 1 < k
  · have := hv.inj i hi (i + 1) h e; omega
  · have hk : i + 1 = k := by omega
    rw [hk, hv.last] at e
    have := hv.inj i hi 0 (by omega) e
    omega

variable [Fintype P] [DecidableEq P]

/-- The linear map sending the vertex `v i` to the cycleKnot `squareLoop (cycleKnot k i)`. -/
noncomputable def cycleMap (k : ℕ) (v : ℕ → P) : (P → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ∑ i ∈ Finset.range k, (ContinuousLinearMap.proj (v i)).smulRight (squareLoop (cycleKnot k i))

omit [PartialOrder P] [Fintype P] [DecidableEq P] in
lemma cycleMap_apply (c : P → ℝ) :
    cycleMap k v c = ∑ i ∈ Finset.range k, c (v i) • squareLoop (cycleKnot k i) := by
  simp [cycleMap]

omit [Fintype P] in
include hv in
lemma cycleMap_sum_ite {j : ℕ} (hj : j ≤ k) (x : ℝ) :
    ∑ i ∈ Finset.range k, (if v i = v j then x else 0) • squareLoop (cycleKnot k i) =
      x • squareLoop (cycleKnot k j) := by
  have hk := hv.four_le
  have key {j : ℕ} (hj : j < k) :
      ∑ i ∈ Finset.range k, (if v i = v j then x else 0) • squareLoop (cycleKnot k i) =
        x • squareLoop (cycleKnot k j) := by
    rw [Finset.sum_eq_single j (fun i hi hij => by
      rw [ite_eq_right fun e => hij (hv.inj i (Finset.mem_range.1 hi) j hj e), zero_smul])
      (fun h => (h (Finset.mem_range.2 hj)).elim), ite_eq_left rfl]
  rcases hj.lt_or_eq with hj | rfl
  · exact key hj
  · rw [hv.last, key (by omega), cycleKnot_zero, cycleKnot_self hk, squareLoop_zero,
      squareLoop_eight]

/-- The point at fraction `s` of the `i`th edge. -/
noncomputable def IsCycleEnum.pt {i : ℕ} (hi : i < k) (s : ℝ) : OrdReal P := vtxSeg (hv.comp i hi) s

include hv in
lemma IsCycleEnum.cycleMap_pt {i : ℕ} (hi : i < k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cycleMap k v (coords (hv.pt hi s)) = squareLoop (cycleKnotParam k i s) := by
  have hk := hv.four_le
  have hne := hv.succ_ne hi
  rw [IsCycleEnum.pt, coords_vtxSeg, cycleMap_apply]
  simp only [vtxSegW, clamp01_of_mem hs, add_smul, Finset.sum_add_distrib]
  rw [cycleMap_sum_ite hv hi.le, cycleMap_sum_ite hv (by omega : i + 1 ≤ k)]
  obtain ⟨m, hm1, hm2⟩ := exists_squareInterval_cycleKnot hk hi
  have := squareLoop_lineMap hm1 hm2 hs
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at this
  rw [cycleKnotParam, ← smul_eq_mul, ← smul_eq_mul, this]

include hv in
lemma IsCycleEnum.pt_mem_spanned {i : ℕ} (hi : i < k) (s : ℝ) : hv.pt hi s ∈ spanned S := by
  intro p hp
  have hp' : coords (hv.pt hi s) p ≠ 0 := Finsupp.mem_support_iff.1 hp
  by_contra hpS
  have h1 : p ≠ v i := fun e => hpS (e ▸ hv.mem i)
  have h2 : p ≠ v (i + 1) := fun e => hpS (e ▸ hv.mem (i + 1))
  exact hp' (coords_vtxSeg_of_ne _ s h1 h2)

open OrdReal in
include hv in
/-- **Every point spanned by `S` lies on an edge.** -/
lemma IsCycleEnum.exists_eq_pt {x : OrdReal P} (hx : x ∈ spanned S) :
    ∃ i, ∃ hi : i < k, ∃ s ∈ Ico (0 : ℝ) 1, x = hv.pt hi s := by
  classical
  set p := leastVertex x
  have hpS : p ∈ x.val.support := leastVertex_mem x
  obtain ⟨q, hq⟩ := x.val.support.exists_maximal
    (AbstractSimplicialComplex.support_nonempty _ x)
  have hle (r : P) (hr : r ∈ x.val.support) : p ≤ r ∧ r ≤ q := by
    refine ⟨leastVertex_le x hr, ?_⟩
    rcases (support_isChain x).total (by exact_mod_cast hr) (by exact_mod_cast hq.prop) with h | h
    · exact h
    · exact (hq.eq_of_le hr h).ge
  have hmem (r : P) (hr : r ∈ x.val.support) : r ∈ S := hx (Finset.mem_coe.2 hr)
  have htwo (r : P) (hr : r ∈ x.val.support) : r = p ∨ r = q := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := hle r hr
    exact hv.no_chain p (hmem p hpS) r (hmem r hr) q (hmem q hq.prop)
      (lt_of_le_of_ne h1 (Ne.symm h.1)) (lt_of_le_of_ne h2 h.2)
  -- an edge `{v i, v (i + 1)}` containing the support, with `v i` in the support
  obtain ⟨i, hi, hvi, hsub⟩ : ∃ i < k, v i ∈ x.val.support ∧
      ∀ r ∈ x.val.support, r = v i ∨ r = v (i + 1) := by
    by_cases hpq : p = q
    · obtain ⟨i, hi, e⟩ := hv.surj p (hmem p hpS)
      refine ⟨i, hi, e ▸ hpS, fun r hr => Or.inl ?_⟩
      rcases htwo r hr with h | h
      · rw [h, e]
      · rw [h, ← hpq, e]
    · obtain ⟨i, hi, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hv.edge p (hmem p hpS) q (hmem q hq.prop)
        (lt_of_le_of_ne (hle q hq.prop).1 hpq)
      · refine ⟨i, hi, e1 ▸ hpS, fun r hr => ?_⟩
        rcases htwo r hr with h | h
        · exact Or.inl (h.trans e1.symm)
        · exact Or.inr (h.trans e2.symm)
      · refine ⟨i, hi, e1 ▸ hq.prop, fun r hr => ?_⟩
        rcases htwo r hr with h | h
        · exact Or.inr (h.trans e2.symm)
        · exact Or.inl (h.trans e1.symm)
  have hne := hv.succ_ne hi
  have hc := coords_eq_vtxSegW (x := x) hne fun r h1 h2 =>
    Finsupp.notMem_support_iff.1 fun hr => (hsub r hr).elim h1 h2
  set s := coords x (v (i + 1))
  have hs0 : 0 ≤ s := coords_nonneg x _
  have hs1 : s ≤ 1 := coords_le_one x _
  have hvi' : 0 < coords x (v i) :=
    lt_of_le_of_ne (coords_nonneg x _) (Ne.symm (Finsupp.mem_support_iff.1 hvi))
  have hcv : coords x (v i) = 1 - s := by
    rw [congrFun hc (v i)]; simp [vtxSegW, clamp01_of_mem ⟨hs0, hs1⟩, hne]
  refine ⟨i, hi, s, ⟨hs0, by linarith⟩, coords_injective ?_⟩
  rw [IsCycleEnum.pt, coords_vtxSeg, hc]

include hv in
/-- **A cyclic enumeration spans a standard PL circle**: the linear map `cycleMap` sending `v i`
to the `i`th cycleKnot of `squareLoop` is a PL bijection of `spanned S` onto the boundary of the
square. -/
theorem IsCycleEnum.standardSpherePair : StandardSpherePair (spanned S) ∅ 2 0 := by
  have hk := hv.four_le
  set Λ := cycleMap k v
  have hpar (x : OrdReal P) (hx : x ∈ spanned S) :
      ∃ i, ∃ hi : i < k, ∃ s ∈ Ico (0 : ℝ) 1,
        x = hv.pt hi s ∧ Λ (coords x) = squareLoop (cycleKnotParam k i s) := by
    obtain ⟨i, hi, s, hs, rfl⟩ := hv.exists_eq_pt hx
    exact ⟨i, hi, s, hs, rfl, hv.cycleMap_pt hi ⟨hs.1, hs.2.le⟩⟩
  have hS (x : OrdReal P) (hx : x ∈ spanned S) : Λ (coords x) ∈ diskBoundary 2 := by
    obtain ⟨i, hi, s, hs, -, e⟩ := hpar x hx
    rw [e]
    exact mapsTo_squareLoop (Ico_subset_Icc_self (cycleKnotParam_mem_Ico hk hi hs))
  have hinj (x : OrdReal P) (hx : x ∈ spanned S) (x' : OrdReal P) (hx' : x' ∈ spanned S)
      (e : Λ (coords x) = Λ (coords x')) : x = x' := by
    obtain ⟨i, hi, s, hs, rfl, e1⟩ := hpar x hx
    obtain ⟨i', hi', s', hs', rfl, e2⟩ := hpar x' hx'
    rw [e1, e2] at e
    obtain ⟨rfl, rfl⟩ := cycleKnotParam_injective hk hs hs'
      (injOn_squareLoop (cycleKnotParam_mem_Ico hk hi hs) (cycleKnotParam_mem_Ico hk hi' hs') e)
    rfl
  have hsurj (q : Fin 2 → ℝ) (hq : q ∈ diskBoundary 2) :
      ∃ x ∈ spanned S, Λ (coords x) = q := by
    rw [← image_squareLoop] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    obtain ⟨u', hu', e⟩ : ∃ u' ∈ Ico (0 : ℝ) 8, squareLoop u' = squareLoop u := by
      rcases hu.2.lt_or_eq with h | h
      · exact ⟨u, ⟨hu.1, h⟩, rfl⟩
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, by rw [h, squareLoop_zero, squareLoop_eight]⟩
    obtain ⟨i, hi, s, hs, rfl⟩ := exists_cycleKnotParam_eq hk hu'
    exact ⟨hv.pt hi s, hv.pt_mem_spanned hi s, (hv.cycleMap_pt hi ⟨hs.1, hs.2.le⟩).trans e⟩
  have hnorm (x : OrdReal P) (hx : x ∈ spanned S) : ‖Λ (coords x)‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (hS x hx)
  refine standardSpherePair_of_cone (Λ := ⇑Λ)
    ((TauCeti.isPLOn_continuousAffineMap Λ.toContinuousAffineMap _).congr fun _ _ => rfl)
    (fun y hy h0 => by have := hnorm y hy; rw [h0, norm_zero] at this; exact zero_ne_one this)
    (fun y hy y' hy' c hc e => hinj y hy y' hy' ?_) (fun q hq => ?_) (fun y hy => ?_)
  · have h1 := congrArg norm e
    rw [norm_smul, hnorm y hy, hnorm y' hy', Real.norm_of_nonneg hc.le, mul_one] at h1
    rw [e, ← h1, one_smul]
  · have hq' : ‖q‖⁻¹ • q ∈ diskBoundary 2 := by
      rw [diskBoundary, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
    obtain ⟨x, hx, e⟩ := hsurj _ hq'
    exact ⟨x, hx, ‖q‖⁻¹, inv_pos.2 (norm_pos_iff.2 hq), e⟩
  · refine ⟨fun h => h.elim, fun h => ?_⟩
    have h0 : Λ (coords y) = 0 := funext fun i => h i (Nat.zero_le _)
    have := hnorm y hy
    rw [h0, norm_zero] at this
    exact (zero_ne_one this).elim

end Cycle

/-! ### Poset circles -/

/-- **A finite poset circle spans a standard PL circle**: if the subposet `S` of a finite poset
is a topological `1`-sphere (its order complex is homeomorphic to the boundary of the square),
then `spanned S` is a standard PL circle.  The order complex is a cycle graph
(`exists_cycle_of_homeomorph`), and `IsCycleEnum.standardSpherePair` maps it piecewise linearly
onto the boundary of the square. -/
theorem StandardSpherePair.of_homeomorph_two {P : Type*} [PartialOrder P] [Finite P]
    {S : Set P} (h : OrdReal S ≃ₜ diskBoundary 2) : StandardSpherePair (spanned S) ∅ 2 0 := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨k, hk, w, hinj, hlast, hadj, hedge, hsurj⟩ := exists_cycle_of_homeomorph h
  refine IsCycleEnum.standardSpherePair (v := fun i => (w i : P)) ⟨hk, fun i => (w i).2,
    fun i hi j hj e => hinj i hi j hj (Subtype.ext e), congrArg Subtype.val hlast,
    fun i hi => (compGraph_adj.1 (hadj i hi)).2, fun a ha b hb hab => ?_,
    fun a ha => ?_, fun a ha b hb c hc hab hbc => ?_⟩
  · obtain ⟨i, hi, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hedge ⟨a, ha⟩ ⟨b, hb⟩
      (compGraph_adj.2 ⟨fun e => hab.ne (congrArg Subtype.val e), Or.inl hab.le⟩)
    · exact ⟨i, hi, Or.inl ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩⟩
    · exact ⟨i, hi, Or.inr ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩⟩
  · obtain ⟨i, hi, e⟩ := hsurj ⟨a, ha⟩
    exact ⟨i, hi, congrArg Subtype.val e⟩
  · exact not_lt_lt_of_homeomorph h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) hab hbc

end FCT.Geometry

namespace FCT.Truss

open FCT.Geometry

/-- **A finite poset `1`-sphere spans a standard PL circle** (MD arXiv:2208.13758 Term. 3.1.17 for
`r = 2`): the topological recognition statement needed for the circle-in-`2`-sphere case of the
standard PL pair hypothesis. -/
theorem IsPosetSphere.standardSpherePair_two {P : Type*} [PartialOrder P] [Finite P] {S : Set P}
    (h : IsPosetSphere S 2) : StandardSpherePair (spanned S) ∅ 2 0 :=
  StandardSpherePair.of_homeomorph_two h.some

end FCT.Truss

namespace FCT.Geometry

/-- **The standard PL pair hypothesis for a circle in a PL `2`-sphere holds**: if `spanned T` is
a standard PL `2`-sphere and `S ⊆ T`, then `SpherePairStandard (spanned T) S 3 2` holds with no
further hypothesis (`spherePairStandard_circle` and `IsPosetSphere.standardSpherePair_two`). -/
theorem spherePairStandard_three_two {P : Type*} [PartialOrder P] [Finite P] {T S : Set P}
    (hST : S ⊆ T) (hT : StandardSpherePair (spanned T) ∅ 3 0) :
    SpherePairStandard (spanned T) S 3 2 :=
  spherePairStandard_circle hST hT fun h => h.standardSpherePair_two

end FCT.Geometry

namespace FCT.Truss.LSTower

open FCT.Geometry STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}

/-- **The standard PL pair hypothesis at a circle-in-`2`-sphere cell holds**: for a fibrewise open
tower over a finite point, `StandardLinkPairAt A m x` holds at every cell `x` of total transverse
dimension `k` with `n - k = 3` and `m - k = 2`. -/
theorem standardLinkPairAt_of_three (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (x : A.top) (hn : n - totalDim (A.tdimSig x) = 3) (hm : m - totalDim (A.tdimSig x) = 2) :
    A.StandardLinkPairAt m x := by
  have := (A.localBraceOver x _ rfl).nf.tgt.tower.completion.tower.finite_top
  exact A.standardLinkPairAt_of_circle hA x hn hm fun h => h.standardSpherePair_two

/-- **Standard link pairs for surfaces in `3` dimensions**: an MD `2`-tangle truss of dimension `3`
over a finite point has standard link pairs. -/
theorem hasStandardLinkPairs_two {A : LSTower B 3 Bool} (h : A.IsTangleTruss 2) :
    A.HasStandardLinkPairs 2 :=
  (A.hasStandardLinkPairs_iff h.2.1 h.1).2 fun x _ hk =>
    A.standardLinkPairAt_of_three h.2.1 x (by omega) (by omega)

/-- **MD `2`-tangle trusses of dimension `3` are Wei `2`-tangles**, with no extra hypothesis. -/
theorem IsTangleTruss.isTangle_two {A : LSTower B 3 Bool} (h : A.IsTangleTruss 2) :
    A.IsTangle 2 :=
  h.isTangle (hasStandardLinkPairs_two h)

/-- **Wei tangles of codimension one and dimension at most two are exactly the MD tangle
trusses**: for `n = m + 1` and `m ≤ 2`, a normal fibrewise-open Boolean tower over a finite point
is a Wei `m`-tangle iff it is an MD `m`-tangle truss.  No PL pair hypothesis is needed.  (For
`m = 2` and `n ≥ 4` the hypothesis concerns circles in `S³`, which can be knotted.) -/
theorem isTangle_iff_isTangleTruss_of_codim_one {m : ℕ} {A : LSTower B n Bool}
    (hO : A.tower.IsFibOpen) (hN : A.IsNormal) (hn : n = m + 1) (hm : m ≤ 2) :
    A.IsTangle m ↔ A.IsTangleTruss m := by
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · exact isTangle_iff_isTangleTruss_of_le_one hO hN (by omega)
  · obtain rfl : m = 2 := by omega
    subst hn
    exact ⟨fun h => h.isTangleTruss hO hN, fun h => h.isTangle_two⟩

/-- **The same for normal forms**: for `n = m + 1` and `m ≤ 2`, a fibrewise-open Boolean tower
over a finite point is a Wei `m`-tangle iff its normal form is an MD `m`-tangle truss. -/
theorem isTangle_iff_isTangleTruss_nf_of_codim_one {m : ℕ} {A : LSTower B n Bool}
    (hO : A.tower.IsFibOpen) (hn : n = m + 1) (hm : m ≤ 2) :
    A.IsTangle m ↔ A.nf.tgt.IsTangleTruss m := by
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · exact isTangle_iff_isTangleTruss_nf_of_le_one hO (by omega)
  · obtain rfl : m = 2 := by omega
    subst hn
    rw [isTangle_iff_isTangleTruss_nf hO]
    exact and_iff_left_of_imp hasStandardLinkPairs_two

end FCT.Truss.LSTower

namespace FCT.Truss.Torus

open LSTower

/-- **The torus movie is a Wei `2`-tangle, from its MD tangle truss structure**
(`isTangleTruss_movie` and `IsTangleTruss.isTangle_two`; compare the direct proof
`isTangle_movie`). -/
theorem isTangle_movie_of_isTangleTruss : movie.IsTangle 2 :=
  isTangleTruss_movie.isTangle_two

end FCT.Truss.Torus
