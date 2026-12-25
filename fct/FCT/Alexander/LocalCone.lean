module

public import FCT.Alexander.ConeNbhd

/-!
# Polyhedral sets are locally conical

A polyhedral set (a finite union of convex polyhedra) is, near each of its points `x`, the cone from
`x` over its trace on a small sphere around `x` (for the sup norm of `Fin m → ℝ`, the boundary of a
small cube):

* `IsConvexPolyhedron.eventually_cone`: near a point `x` of a convex polyhedron, only the
  inequalities active at `x` matter, so the polyhedron is stable under scaling from `x` inside a
  small ball;
* `IsPolyhedralSet.eventually_cone`, **`IsPolyhedralSet.exists_cone_nbhd`**: the same for a finite
  union, giving `X ∩ closedBall x δ = insert x (convexJoin ℝ {x} (X ∩ sphere x δ))` for all small
  `δ > 0`.

This is the first input of the local flatness of polyhedral surfaces needed for collars in the
recombination step of the height induction of the native Alexander theorem (PLAN §5.2 W3, step
10; Hatcher, *Notes on Basic 3-Manifold Topology*, Lemma 1.3; Rourke–Sanderson, *Introduction to
Piecewise-Linear Topology*, Ch. 1, stars and links).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

variable {m : ℕ}

/-- The **local cone property** of `X` at `x` within radius `δ`: scaling from `x` keeps `X` inside
the closed ball of radius `δ`. -/
def IsLocalCone (X : Set (Fin m → ℝ)) (x : Fin m → ℝ) (δ : ℝ) : Prop :=
  ∀ w : Fin m → ℝ, ‖w‖ ≤ δ → ∀ t : ℝ, 0 ≤ t → ‖t • w‖ ≤ δ → x + w ∈ X → x + t • w ∈ X

theorem IsLocalCone.mono {X : Set (Fin m → ℝ)} {x : Fin m → ℝ} {δ δ' : ℝ} (h : IsLocalCone X x δ)
    (hδ : δ' ≤ δ) : IsLocalCone X x δ' := fun w hw t ht htw hx =>
  h w (hw.trans hδ) t ht (htw.trans hδ) hx

/-- An antitone property holding at some positive radius holds at all small positive radii. -/
theorem eventually_of_exists_pos {P : ℝ → Prop} (hP : ∀ δ δ', P δ → δ' ≤ δ → P δ')
    (h : ∃ δ > 0, P δ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P δ := by
  obtain ⟨δ, hδ, hPδ⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
  exact hP δ δ' hPδ hδ'.2.le

/-- **Convex polyhedra are locally conical.** -/
theorem IsConvexPolyhedron.eventually_cone {C : Set (Fin m → ℝ)} (hC : TauCeti.IsConvexPolyhedron C)
    {x : Fin m → ℝ} (hx : x ∈ C) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsLocalCone C x δ := by
  classical
  refine eventually_of_exists_pos (fun δ δ' h h' => h.mono h') ?_
  obtain ⟨n, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.1 hC
  -- the inequalities inactive at `x` stay strict near `x`
  have hU : IsOpen {w : Fin m → ℝ | ∀ i, g i x < 0 → g i (x + w) < 0} := by
    have : {w : Fin m → ℝ | ∀ i, g i x < 0 → g i (x + w) < 0} =
        ⋂ i ∈ Finset.univ.filter fun i => g i x < 0, {w | g i (x + w) < 0} := by
      ext w
      simp
    rw [this]
    refine isOpen_biInter_finset fun i _ => isOpen_lt ?_ continuous_const
    exact (g i).continuous.comp (continuous_const.add continuous_id)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 fun i hi => by simpa using hi
  refine ⟨ε / 2, half_pos hε, fun w hw t ht htw hxw => ?_⟩
  have haff : ∀ i (s : ℝ), g i (x + s • w) = s * (g i).linear w + g i x := fun i s => by
    have := (g i).toAffineMap.map_vadd x (s • w)
    simp only [vadd_eq_add, ContinuousAffineMap.coe_toAffineMap, map_smul, smul_eq_mul] at this
    rw [add_comm x, this]
  intro i
  rcases (hx i).lt_or_eq with hlt | heq
  · refine (hball ?_ i hlt).le
    rw [mem_ball_zero_iff]
    linarith
  · have h1 := hxw i
    rw [show x + w = x + (1 : ℝ) • w by rw [one_smul], haff, heq, one_mul, add_zero] at h1
    rw [haff, heq, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ht h1

/-- **Polyhedral sets are locally conical.** -/
theorem IsPolyhedralSet.eventually_cone {X : Set (Fin m → ℝ)} (hX : IsPolyhedralSet X)
    {x : Fin m → ℝ} (hx : x ∈ X) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsLocalCone X x δ := by
  classical
  obtain ⟨n, P, hP, rfl⟩ := hX
  have hi : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsLocalCone (P i) x δ := by
    intro i
    by_cases hxi : x ∈ P i
    · exact IsConvexPolyhedron.eventually_cone (hP i) hxi
    · -- a convex polyhedron missing `x` misses a ball around `x`
      refine eventually_of_exists_pos (fun δ δ' h h' => h.mono h') ?_
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hP i).isClosed.isOpen_compl x hxi
      refine ⟨ε / 2, half_pos hε, fun w hw t ht htw hxw => absurd hxw (hball ?_)⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
  filter_upwards [eventually_all.2 hi] with δ hδ
  intro w hw t ht htw hxw
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hxw
  exact mem_iUnion.2 ⟨i, hδ i w hw t ht htw hxi⟩

/-- A local cone within radius `δ` is the cone from `x` over its trace on the sphere of radius
`δ`. -/
theorem IsLocalCone.inter_closedBall_eq {X : Set (Fin m → ℝ)} {x : Fin m → ℝ} {δ : ℝ}
    (h : IsLocalCone X x δ) (hδ : 0 < δ) (hx : x ∈ X) :
    X ∩ closedBall x δ = insert x (convexJoin ℝ {x} (X ∩ sphere x δ)) := by
  refine Subset.antisymm (fun y ⟨hyX, hyB⟩ => ?_) ?_
  · by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      have hw : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have hwδ : ‖y - x‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hyB
      set t := δ / ‖y - x‖ with ht
      have ht1 : 1 ≤ t := (one_le_div hw).2 hwδ
      have htw : ‖t • (y - x)‖ = δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ht, div_mul_cancel₀ _ hw.ne']
      have hz : x + t • (y - x) ∈ X :=
        h (y - x) hwδ t (by positivity) htw.le (by rwa [add_sub_cancel])
      refine mem_convexJoin_singleton_iff.2 ⟨x + t • (y - x), ⟨hz, ?_⟩, t⁻¹,
        ⟨inv_nonneg.2 (by positivity), inv_le_one_of_one_le₀ ht1⟩, ?_⟩
      · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, htw]
      · have ht0 : t ≠ 0 := by positivity
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul, sub_smul, one_smul]
        abel
  · rintro y (rfl | hy)
    · exact ⟨hx, mem_closedBall_self hδ.le⟩
    · obtain ⟨z, ⟨hzX, hzS⟩, s, hs, rfl⟩ := mem_convexJoin_singleton_iff.1 hy
      have hzδ : ‖z - x‖ = δ := by rwa [mem_sphere, dist_eq_norm] at hzS
      have hsw : ‖s • (z - x)‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hzδ]
        nlinarith [hs.2]
      have heq : (1 - s) • x + s • z = x + s • (z - x) := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [heq]
      refine ⟨h (z - x) hzδ.le s hs.1 hsw (by rwa [add_sub_cancel]), ?_⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hsw

/-- **Cone neighbourhoods of polyhedral sets.** Near each of its points `x`, a polyhedral set `X`
is the cone from `x` over its trace on the sphere of radius `δ` (the boundary of a small cube), for
every small enough `δ > 0`. -/
theorem IsPolyhedralSet.exists_cone_nbhd {X : Set (Fin m → ℝ)} (hX : IsPolyhedralSet X)
    {x : Fin m → ℝ} (hx : x ∈ X) :
    ∃ δ > 0, ∀ δ' ∈ Ioc 0 δ,
      X ∩ closedBall x δ' = insert x (convexJoin ℝ {x} (X ∩ sphere x δ')) := by
  obtain ⟨δ, hδ, hpos⟩ := ((hX.eventually_cone hx).and self_mem_nhdsWithin).exists
  exact ⟨δ, hpos, fun δ' hδ' => (hδ.mono hδ'.2).inter_closedBall_eq hδ'.1 hx⟩

end FCT.Geometry
