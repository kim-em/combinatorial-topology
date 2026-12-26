module

public import FCT.Alexander.FlatMove
public import FCT.Alexander.BoxCut
public import FCT.Alexander.DiskCancel
public import FCT.Alexander.SphereCut
public import FCT.Alexander.LocalLink
public import FCT.Alexander.Cancellation
public import FCT.Alexander.HeightInduction

/-!
# Box excision at a point of a PL sphere, and the nested petals

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10). Box excision
(`IsPLBallFilling.boxExcision`, `FCT.Alexander.BoxCut`) cuts a small sup-norm cube out of a set
that is a cone near the centre of the cube, and closes the hole by a disk of the cube boundary.
For a set already known to be a PL 2-sphere, this file proves both forms of the cut, for either
side of the link in the cube boundary, and applies them to the nested petals (`PetalNestedAt`).

* **The cube cut at a point of a PL sphere** (`PLHomeo.eventually_boxCut`): for every small
  `δ > 0`, the sphere `S` is the cone from `x` over its link `L = S ∩ sphere x δ` inside the cube,
  and `L` cuts the cube boundary into two PL disks with rim `L` (Schoenflies on the cube
  boundary, `PLHomeo.hasDiskCut`; `L` misses a point of the cube boundary by invariance of
  domain). Since the caps of a relaxed thin piece lie in the piece, the cone covers the caps
  through `x`.
* **The excised spheres** (`PLHomeo.exists_chart_sdiff_ball`, `PLHomeo.nonempty_plHomeo_boxCut`):
  `S \ ball x δ` is a PL disk with rim `L`, so `(S \ ball x δ) ∪ D` is a PL sphere for either
  disk `D` of the cut. The disk outside the cube is the piece of the cut of `S` along `L` whose open
  part misses the cube (the open part of the cone is connected).
* **Box excision for PL spheres** (**`PLHomeo.exists_isPLBallFilling_of_boxCut`**): if
  `(S \ ball x δ) ∪ D₁` bounds a ball `B`, for either disk `D₁` of the cut, then `S` bounds a
  ball. If `B` misses a point of the open cube, this is `IsPLBallFilling.boxExcision`. Otherwise
  `B` contains the cube (the **cancellation case**): `closure (B \ closedBall x δ)` has frontier the
  other excised sphere `(S \ ball x δ) ∪ D₂` (near a point of `D₁ \ L`, the part of a small ball
  outside the cube is star-shaped and misses the frontier of `B`, so it misses `B`), and it is a
  ball by cancelling the cube attached along `D₂` (PL Hatcher Lemma 1.3,
  `isPLBallFilling_of_attached`). It misses the open cube, so `boxExcision` applies to `D₂`.
* **The excised nested petals** (`PetalNestBoxAt`, named Prop): the nested-petal configuration of
  `PetalNestedAt` after the box cut at `p`, namely, for some small cube at `p` and some side `D₁` of
  the cut, the excised sphere `(S \ ball p ρ) ∪ D₁` bounds a ball. It holds once Alexander's
  theorem does (`petalNestBoxAt_of_ballFilling`), and **`petalNestedAt_of_petalNestBoxAt`** reduces
  `PetalNestedAt` to it. So Alexander's theorem follows from `RimDiskFillingZero`,
  `RimTouchFillingZero` and `PetalNestBoxAt` (`AlexanderSaddlePetalBoxReduction`,
  `ballFilling_three_of_saddlePetalBoxReduction`).

The excised sphere is not a relaxed thin piece (the disk `D₁` lies on the cube boundary, off
`|K₀|` and the caps), so `PetalNestBoxAt` is to be proved directly: compress the excised sphere
along the free planar disk `D \ (ball p ρ ∪ ⋃ int Eᵢ)`, where `D` is the innermost petal disk and
the `Eᵢ` the caps in it; the pieces are walled rim stacks, the setting of `StackPinchThinFilling`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Cubes -/

section Cube

/-- The sup-norm cube is the cone from its centre over its boundary. -/
theorem closedBall_eq_insert_convexJoin_sphere (x : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    closedBall x δ = insert x (convexJoin ℝ {x} (sphere x δ)) := by
  have h : IsLocalCone (closedBall x δ) x δ := fun w _ t _ htw _ => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact htw
  have := h.inter_closedBall_eq hδ (mem_closedBall_self hδ.le)
  rwa [inter_self, inter_eq_right.2 sphere_subset_closedBall] at this

/-- A sup-norm cube of `ℝ³` is a polyhedral set. -/
theorem isPolyhedralSet_closedBall_cube (x : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsPolyhedralSet (closedBall x δ) := by
  set A : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) :=
    (δ⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).toContinuousAffineMap.comp
      (ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-x)).toContinuousAffineMap
  have e : closedBall x δ = A ⁻¹' closedDisk 3 := by
    ext y
    change _ ↔ δ⁻¹ • (-x + y) ∈ closedBall (0 : Fin 3 → ℝ) 1
    rw [mem_closedBall, mem_closedBall_zero_iff, dist_eq_norm, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hδ, inv_mul_le_iff₀ hδ, mul_one, neg_add_eq_sub]
  rw [e]
  exact ((isConvexPolyhedron_closedDisk 3).preimage A).isPolyhedralSet

/-- A sup-norm cube of `ℝ³` fills its boundary. -/
theorem isPLBallFilling_closedBall (x : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsPLBallFilling 3 (sphere x δ) (closedBall x δ) := by
  set e := cubeChart x hδ.ne'
  have hB : e '' closedBall x δ = closedDisk 3 := by
    refine image_eq_of_forall_mem_iff _ fun y => ?_
    rw [cubeChart_apply, closedDisk, mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ, inv_mul_le_iff₀ hδ, mul_one]
  have h := (isPLBallFilling_closedDisk 3).image e.symm
  rw [← image_cubeChart_sphere x hδ, ← hB, image_image, image_image] at h
  have hid : (fun y => e.symm (e y)) = id := funext fun y => e.symm_apply_apply y
  rwa [hid, image_id, image_id] at h

/-- **Outside a cube, near a point of its boundary, small balls are connected**: the part of a
small ball about `y ∈ sphere x δ` outside the cube is star-shaped about a point pushed radially
out of `y`. -/
theorem eventually_isPreconnected_ball_sdiff_closedBall {x y : Fin 3 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hy : y ∈ sphere x δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPreconnected (ball y ε \ closedBall x δ) := by
  have hj : ∀ j : Fin 3, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ≤ δ ∧ (|y j - x j| < δ → |y j - x j| + ε ≤ δ) := by
    intro j
    by_cases h : |y j - x j| < δ
    · have hpos : 0 < min δ (δ - |y j - x j|) := lt_min hδ (by linarith)
      filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
      exact ⟨hε.2.le.trans (min_le_left _ _),
        fun _ => by linarith [hε.2.le.trans (min_le_right _ _)]⟩
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact ⟨hε.2.le, fun h' => absurd h' h⟩
  filter_upwards [eventually_all.2 hj, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
  have hyx : ‖y - x‖ = δ := by rwa [mem_sphere, dist_eq_norm] at hy
  set s := ε / (2 * δ) with hs
  have hs0 : 0 < s := by positivity
  have hsδ : s * δ = ε / 2 := by rw [hs]; field_simp
  set c := y + s • (y - x) with hc
  have hcy : ‖c - y‖ < ε := by
    rw [hc, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hyx, hsδ]
    linarith
  have hcx : c - x = (1 + s) • (y - x) := by rw [hc]; module
  -- a point outside the cube has a coordinate beyond the cube, on the side of `y`
  have hcoord : ∀ z : Fin 3 → ℝ, ‖z - y‖ < ε → δ < ‖z - x‖ → ∃ j : Fin 3,
      (y j - x j = δ ∧ δ < z j - x j) ∨ (y j - x j = -δ ∧ z j - x j < -δ) := by
    intro z hzy hzx
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, δ < |z j - x j| := by
      by_contra hno
      push Not at hno
      refine not_le.2 hzx ((pi_norm_le_iff_of_nonneg hδ.le).2 fun j => ?_)
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact hno j
    have hzyj : |z j - y j| < ε := by
      have := (norm_le_pi_norm (z - y) j).trans_lt hzy
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have hyxj : |y j - x j| ≤ δ := by
      have := norm_le_pi_norm (y - x) j
      rwa [Pi.sub_apply, Real.norm_eq_abs, hyx] at this
    rcases hyxj.lt_or_eq with hlt | heq
    · have := (hε j).2 hlt
      have htri : |z j - x j| ≤ |z j - y j| + |y j - x j| := by
        have := abs_add_le (z j - y j) (y j - x j)
        rwa [sub_add_sub_cancel] at this
      linarith
    · refine ⟨j, ?_⟩
      have hεδ := (hε j).1
      rcases abs_eq hδ.le |>.1 heq with h | h
      · left
        refine ⟨h, ?_⟩
        rcases abs_lt.1 hzyj with ⟨h1, -⟩
        rcases lt_abs.1 hj with h2 | h2
        · exact h2
        · linarith
      · right
        refine ⟨h, ?_⟩
        rcases abs_lt.1 hzyj with ⟨-, h1⟩
        rcases lt_abs.1 hj with h2 | h2
        · linarith
        · linarith
  have hcV : c ∈ ball y ε \ closedBall x δ := by
    refine ⟨mem_ball.2 (by rwa [dist_eq_norm]), fun h => ?_⟩
    rw [mem_closedBall, dist_eq_norm, hcx, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), hyx] at h
    nlinarith
  refine (StarConvex.isPathConnected (a := c) ?_ hcV).isConnected.isPreconnected
  rintro z ⟨hzb, hzc⟩ a b ha hb hab
  have hzy : ‖z - y‖ < ε := by rwa [mem_ball, dist_eq_norm] at hzb
  have hzx : δ < ‖z - x‖ := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hzc
    exact hzc
  refine ⟨(convex_ball y ε) (mem_ball.2 (by rwa [dist_eq_norm])) hzb ha hb hab, fun hm => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hm
  obtain ⟨j, hj⟩ := hcoord z hzy hzx
  have hmj : |(a • c + b • z) j - x j| ≤ δ := by
    have := (norm_le_pi_norm (a • c + b • z - x) j).trans hm
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have hval : (a • c + b • z) j - x j = a * ((1 + s) * (y j - x j)) + b * (z j - x j) := by
    have hcj : c j - x j = (1 + s) * (y j - x j) := by
      have := congrFun hcx j
      simpa using this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hcj + (x j) * hab
  rw [hval] at hmj
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hmj
    have := (abs_le.1 hmj).2
    rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0] at hab
      have hb1 : b = 1 := by linarith
      rw [← ha0, hb1] at this
      linarith
    · nlinarith [mul_pos ha0 (mul_pos hs0 hδ), mul_nonneg hb (sub_nonneg.2 h2.le)]
  · rw [h1] at hmj
    have := (abs_le.1 hmj).1
    rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0] at hab
      have hb1 : b = 1 := by linarith
      rw [← ha0, hb1] at this
      linarith
    · nlinarith [mul_pos ha0 (mul_pos hs0 hδ),
        mul_nonneg hb (by linarith : (0:ℝ) ≤ -(z j - x j) - δ)]

/-- The cone from the centre of a cube over a subset `L` of its boundary, minus `L`, is
connected (star-shaped about the centre). -/
theorem isPreconnected_insert_convexJoin_sdiff {x : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {L : Set (Fin 3 → ℝ)} (hL : L ⊆ sphere x δ) :
    IsPreconnected (insert x (convexJoin ℝ {x} L) \ L) := by
  have hxL : x ∉ L := fun h => by
    have := hL h
    rw [mem_sphere, dist_self] at this
    exact hδ.ne this
  refine (StarConvex.isPathConnected (a := x) (s := insert x (convexJoin ℝ {x} L) \ L) ?_
    ⟨mem_insert x _, hxL⟩).isConnected.isPreconnected
  rintro z ⟨hz, hzL⟩ a b ha hb hab
  have hzs : z ∉ sphere x δ := fun h => hzL (insert_convexJoin_inter_sphere_subset hδ hL ⟨hz, h⟩)
  have hzc : ‖z - x‖ < δ := by
    have := insert_convexJoin_subset_closedBall hδ.le hL hz
    rw [mem_closedBall, dist_eq_norm] at this
    rw [mem_sphere, dist_eq_norm] at hzs
    exact lt_of_le_of_ne this hzs
  have hm : a • x + b • z - x = b • (z - x) := by
    rw [show a = 1 - b by linarith]
    module
  refine ⟨?_, fun h => ?_⟩
  · rcases hz with rfl | hz
    · rw [← add_smul, hab, one_smul]
      exact mem_insert _ _
    · obtain ⟨w, hw, t, ht, rfl⟩ := mem_convexJoin_singleton_iff.1 hz
      refine Or.inr (mem_convexJoin_singleton_iff.2 ⟨w, hw, b * t, ⟨by nlinarith [ht.1],
        by nlinarith [ht.1, ht.2]⟩, ?_⟩)
      rw [show a = 1 - b by linarith]
      module
  · have := hL h
    rw [mem_sphere, dist_eq_norm, hm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at this
    have hb1 : b ≤ 1 := by linarith
    nlinarith [norm_nonneg (z - x)]

end Cube

/-! ### The cube cut at a point of a PL sphere -/

section Cut

variable {S : Set (Fin 3 → ℝ)}

/-- **The cube cut at a point of a PL sphere.** For every small `δ > 0`, a PL 2-sphere `S ⊆ ℝ³`
is, inside the cube `closedBall x δ` about one of its points, the cone from `x` over its link
`S ∩ sphere x δ`, and the link cuts the cube boundary into two PL disks. -/
theorem PLHomeo.eventually_boxCut (φ : PLHomeo S (diskBoundary 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (S ∩ sphere x δ)) ∧
        HasDiskCut (sphere x δ) (S ∩ sphere x δ) := by
  filter_upwards [φ.eventually_link_plHomeo hx, self_mem_nhdsWithin] with δ ⟨hcone, ⟨ψ⟩⟩
    (hδ : 0 < δ)
  refine ⟨hcone, ?_⟩
  have hq : ∃ q ∈ sphere x δ, q ∉ S := by
    by_contra hno
    push Not at hno
    have heq := (isLocallyPlanar_of_homeomorph_diskBoundary (sphereChart x hδ).homeo).eq_of_subset
      (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo) hno isClosed_sphere
      φ.isPreconnected_of_diskBoundary_three (NormedSpace.sphere_nonempty.2 hδ.le)
    have : x ∈ sphere x δ := heq ▸ hx
    rw [mem_sphere, dist_self] at this
    exact hδ.ne this
  obtain ⟨q, hq, hqS⟩ := hq
  exact (sphereChart x hδ).hasDiskCut ψ inter_subset_right hq fun h => hqS h.1

/-- **A PL sphere minus a small open cube is a PL disk.** If `S` is the cone from `x` over its
link `L = S ∩ sphere x δ` inside the cube, and `L` is a PL circle, then `S \ ball x δ` is a PL
disk with rim `L`. -/
theorem PLHomeo.exists_chart_sdiff_ball (φ : PLHomeo S (diskBoundary 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (S ∩ sphere x δ)))
    (ψ : PLHomeo (S ∩ sphere x δ) (diskBoundary 2)) :
    ∃ d : PLHomeo (S \ ball x δ) (closedDisk 2), chartRim d = S ∩ sphere x δ := by
  set L := S ∩ sphere x δ with hLdef
  have hxL : x ∉ L := fun h => by
    have := h.2
    rw [mem_sphere, dist_self] at this
    exact hδ.ne this
  obtain ⟨Da, Db, da, db, ha, hb, hU, hI⟩ := φ.hasDiskCut ψ inter_subset_left hx hxL
  have hDa : Da ⊆ S := hU ▸ subset_union_left
  have hDb : Db ⊆ S := hU ▸ subset_union_right
  -- each open part lies inside or outside the cube
  have hside : ∀ (D : Set (Fin 3 → ℝ)) (dd : PLHomeo D (closedDisk 2)), chartRim dd = L →
      D ⊆ S → D \ L ⊆ ball x δ ∨ D \ L ⊆ (closedBall x δ)ᶜ := by
    intro D dd hdd hDS
    have hpre := isPreconnected_sdiff_chartRim dd
    rw [hdd] at hpre
    refine hpre.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) ?_
    rintro z ⟨hzD, hzL⟩
    have hzs : z ∉ sphere x δ := fun h => hzL ⟨hDS hzD, h⟩
    rcases lt_trichotomy (dist z x) δ with h | h | h
    · exact Or.inl (mem_ball.2 h)
    · exact absurd (mem_sphere.2 h) hzs
    · exact Or.inr fun h' => (not_le.2 h) (mem_closedBall.1 h')
  -- the disk whose open part lies outside is `S \ ball x δ`
  have key : ∀ (D D' : Set (Fin 3 → ℝ)) (dd : PLHomeo D (closedDisk 2)), chartRim dd = L →
      D ∪ D' = S → D' \ L ⊆ ball x δ → D \ L ⊆ (closedBall x δ)ᶜ → D = S \ ball x δ := by
    intro D D' dd hdd hDD' h' h
    ext z
    constructor
    · intro hz
      refine ⟨hDD' ▸ Or.inl hz, fun hzb => ?_⟩
      by_cases hzL : z ∈ L
      · exact (ne_of_lt (mem_ball.1 hzb)) hzL.2
      · exact h ⟨hz, hzL⟩ (ball_subset_closedBall hzb)
    · rintro ⟨hzS, hzb⟩
      by_cases hzL : z ∈ L
      · exact chartRim_subset dd (hdd ▸ hzL)
      · rw [← hDD'] at hzS
        rcases hzS with hz | hz
        · exact hz
        · exact absurd (h' ⟨hz, hzL⟩) hzb
  have hDac : IsClosed Da := (da.isCompact (isCompact_closedDisk 2)).isClosed
  have hDbc : IsClosed Db := (db.isCompact (isCompact_closedDisk 2)).isClosed
  rcases hside Da da ha hDa with ha' | ha' <;> rcases hside Db db hb hDb with hb' | hb'
  · -- both open parts inside: `S` is the cone, whose open part is connected
    exfalso
    have hScB : S ⊆ closedBall x δ := by
      intro z hz
      by_cases hzL : z ∈ L
      · exact sphere_subset_closedBall hzL.2
      · rw [← hU] at hz
        rcases hz with hz | hz
        · exact ball_subset_closedBall (ha' ⟨hz, hzL⟩)
        · exact ball_subset_closedBall (hb' ⟨hz, hzL⟩)
    have hSc : S = insert x (convexJoin ℝ {x} L) := by
      rw [← hcone, inter_eq_left.2 hScB]
    have hpre := isPreconnected_insert_convexJoin_sdiff hδ (inter_subset_right : L ⊆ _)
    rw [← hSc] at hpre
    obtain ⟨za, hza, hzar⟩ := nonempty_sdiff_chartRim da
    obtain ⟨zb, hzb, hzbr⟩ := nonempty_sdiff_chartRim db
    rw [ha] at hzar
    rw [hb] at hzbr
    obtain ⟨z, ⟨-, hzL⟩, hz⟩ := isPreconnected_closed_iff.1 hpre Da Db hDac hDbc
      (fun z hz => hU.symm ▸ hz.1) ⟨za, ⟨hDa hza, hzar⟩, hza⟩ ⟨zb, ⟨hDb hzb, hzbr⟩, hzb⟩
    exact hzL (hI.subset hz)
  · have := key Db Da db hb (by rw [union_comm]; exact hU) ha' hb'
    subst this
    exact ⟨db, hb⟩
  · have := key Da Db da ha hU hb' ha'
    subst this
    exact ⟨da, ha⟩
  · -- both open parts outside: but `x` is in one of them
    exfalso
    have hxS := hx
    rw [← hU] at hxS
    rcases hxS with h | h
    · exact ha' ⟨h, hxL⟩ (mem_closedBall_self hδ.le)
    · exact hb' ⟨h, hxL⟩ (mem_closedBall_self hδ.le)

/-- **The excised spheres are PL spheres.** Cutting a small open cube out of a PL sphere `S` and
closing the hole by a PL disk `D` of the cube boundary with rim the link gives a PL sphere. -/
theorem PLHomeo.nonempty_plHomeo_boxCut (φ : PLHomeo S (diskBoundary 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (S ∩ sphere x δ)))
    {D : Set (Fin 3 → ℝ)} (dd : PLHomeo D (closedDisk 2)) (hD : D ⊆ sphere x δ)
    (hdd : chartRim dd = S ∩ sphere x δ) :
    Nonempty (PLHomeo ((S \ ball x δ) ∪ D) (diskBoundary 3)) := by
  obtain ⟨d, hd⟩ := φ.exists_chart_sdiff_ball hx hδ hcone
    ((PLHomeo.ofEq hdd.symm).trans dd.rimChart)
  refine exists_plHomeo_union d dd (hd.trans hdd.symm) ?_
  rw [hd]
  ext z
  constructor
  · rintro ⟨hz, hzD⟩
    exact ⟨hz.1, hD hzD⟩
  · intro hz
    have hz' : z ∈ chartRim d := hd ▸ hz
    exact ⟨chartRim_subset d hz', chartRim_subset dd (hdd ▸ hz)⟩

/-- **Box excision at a point of a PL sphere, for either side.** Let `S ⊆ ℝ³` be a PL 2-sphere
which, inside the cube `closedBall x δ` about one of its points, is the cone from `x` over its link
`L = S ∩ sphere x δ`, and let `D₁ ∪ D₂` be a cut of the cube boundary along `L` into two PL disks.
If the excised sphere `(S \ ball x δ) ∪ D₁` bounds a ball, so does `S`.

If the ball misses a point of the open cube, this is `IsPLBallFilling.boxExcision`. Otherwise it
contains the cube; then `closure (B \ closedBall x δ)` fills the other excised sphere
`(S \ ball x δ) ∪ D₂` (cancelling the cube attached along `D₂`, `isPLBallFilling_of_attached`) and
misses the open cube, and `boxExcision` applies to `D₂`. -/
theorem PLHomeo.exists_isPLBallFilling_of_boxCut {D₁ D₂ B : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) {x : Fin 3 → ℝ} (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (S ∩ sphere x δ)))
    (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (h₁ : chartRim d₁ = S ∩ sphere x δ) (h₂ : chartRim d₂ = S ∩ sphere x δ)
    (hU : D₁ ∪ D₂ = sphere x δ) (hI : D₁ ∩ D₂ = S ∩ sphere x δ)
    (hB : IsPLBallFilling 3 ((S \ ball x δ) ∪ D₁) B) : ∃ B', IsPLBallFilling 3 S B' := by
  have hD₁ : D₁ ⊆ sphere x δ := hU ▸ subset_union_left
  have hD₂ : D₂ ⊆ sphere x δ := hU ▸ subset_union_right
  by_cases hout : ∃ y ∈ ball x δ, y ∉ B
  · refine ⟨_, hB.boxExcision hδ d₁ hD₁ (by rw [h₁]; exact hcone) ?_ hout⟩
    rw [h₁]
    exact fun y hy => ⟨hy.2, hD₁ hy.1⟩
  -- the cancellation case: the ball contains the cube
  push Not at hout
  have hBc := hB.isClosed
  have hcB : closedBall x δ ⊆ B := by
    rw [← closure_ball x hδ.ne']
    exact closure_minimal hout hBc
  have hfr := hB.frontier_eq
  set T := S \ ball x δ with hT
  set M := closure (B \ closedBall x δ) with hM
  have hMB : M ⊆ B := closure_minimal sdiff_subset hBc
  have hMball : Disjoint (ball x δ) M :=
    (disjoint_left.2 fun z hz (hz' : z ∈ B \ closedBall x δ) =>
      hz'.2 (ball_subset_closedBall hz)).closure_right isOpen_ball
  have hT₂ : ∀ y ∈ T, y ∈ sphere x δ → y ∈ D₁ ∩ D₂ := fun y hy hys => hI ▸ ⟨hy.1, hys⟩
  have hTc : IsClosed T := φ.isPolyhedralSet_of_diskBoundary.2.isClosed.sdiff isOpen_ball
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  -- near a point of `D₁ \ D₂`, the filling lies in the cube
  have ha : ∀ y ∈ D₁, y ∉ D₂ → ∃ ε > 0, Disjoint (ball y ε) M := by
    intro y hy1 hy2
    have hyT : y ∉ T ∪ D₂ := fun h => h.elim (fun h' => hy2 (hT₂ y h' (hD₁ hy1)).2) hy2
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 (hTc.union hD₂c).isOpen_compl y hyT
    obtain ⟨ε, hpre, hε, hεle⟩ :=
      ((eventually_isPreconnected_ball_sdiff_closedBall hδ (hD₁ hy1)).and
        (Ioo_mem_nhdsGT hε₁)).exists
    have hVS : ∀ z ∈ ball y ε \ closedBall x δ, z ∉ T ∪ D₁ := by
      rintro z ⟨hzb, hzc⟩ (hzT | hzD)
      · exact hball (ball_subset_ball hεle.le hzb) (Or.inl hzT)
      · exact hzc (sphere_subset_closedBall (hD₁ hzD))
    rcases hB.subset_or_subset hpre (fun z hz hzS => hVS z hz (hfr ▸ hzS)) with h | h
    · exfalso
      have hsub : ball y ε ⊆ B := fun z hz => by
        by_cases hzc : z ∈ closedBall x δ
        · exact hcB hzc
        · exact interior_subset (h ⟨hz, hzc⟩)
      have hyi : y ∈ interior B := interior_maximal hsub isOpen_ball |>.trans subset_rfl
        (mem_ball_self hε)
      have hyf : y ∈ frontier B := hfr ▸ Or.inr hy1
      exact hyf.2 hyi
    · refine ⟨ε, hε, (disjoint_left.2 fun z hz hz' => ?_).closure_right isOpen_ball⟩
      exact h ⟨hz, hz'.2⟩ hz'.1
  -- a point of `D₂ \ D₁` is a limit of interior points of the filling outside the cube
  have hb : ∀ y ∈ D₂, y ∉ D₁ → y ∈ closure (interior M) := by
    intro y hy2 hy1
    have hyS : y ∉ T ∪ D₁ := fun h => h.elim (fun h' => hy1 (hT₂ y h' (hD₂ hy2)).1) hy1
    have hyi : y ∈ interior B := by
      rw [hB.interior_eq]
      exact ⟨hcB (sphere_subset_closedBall (hD₂ hy2)), hyS⟩
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 isOpen_interior y hyi
    have hW : ball y ε ∩ (closedBall x δ)ᶜ ⊆ interior M :=
      interior_maximal (fun z ⟨hz, hzc⟩ => subset_closure ⟨interior_subset (hεB hz), hzc⟩)
        (isOpen_ball.inter isClosed_closedBall.isOpen_compl)
    have hyc : y ∈ closure (closedBall x δ)ᶜ := by
      have : y ∈ frontier (closedBall x δ) := by
        rw [frontier_closedBall x hδ.ne']
        exact hD₂ hy2
      rw [frontier_eq_closure_inter_closure] at this
      exact this.2
    exact closure_mono hW (isOpen_ball.inter_closure ⟨mem_ball_self hε, hyc⟩)
  have hD₂i : D₂ ⊆ closure (interior M) := by
    intro y hy
    by_cases hy1 : y ∈ D₁
    · have hI₂ : D₁ ∩ D₂ = chartRim d₂ := hI.trans h₂.symm
      have hyr : y ∈ chartRim d₂ := hI₂.subset ⟨hy1, hy⟩
      refine closure_minimal (fun z (hz : z ∈ D₂ \ chartRim d₂) =>
        hb z hz.1 fun hz1 => hz.2 (hI₂.subset ⟨hz1, hz.1⟩)) isClosed_closure
        (chartRim_subset_closure d₂ hyr)
    · exact hb y hy hy1
  have hD₂M : D₂ ⊆ M := hD₂i.trans (closure_minimal interior_subset isClosed_closure)
  -- the frontier of the filling outside the cube is the other excised sphere
  have hMfr : frontier M = T ∪ D₂ := by
    ext z
    rcases lt_trichotomy (dist z x) δ with hz | hz | hz
    · have hz' : z ∈ ball x δ := hz
      constructor
      · intro h
        exact absurd (isClosed_closure.frontier_subset h) (disjoint_left.1 hMball hz')
      · rintro (h | h)
        · exact absurd hz' h.2
        · exact absurd (hD₂ h) (ne_of_lt hz)
    · have hzs : z ∈ sphere x δ := hz
      constructor
      · intro h
        by_cases hz2 : z ∈ D₂
        · exact Or.inr hz2
        have hz1 : z ∈ D₁ := by
          rw [← hU] at hzs
          exact hzs.resolve_right hz2
        obtain ⟨ε, hε, hdis⟩ := ha z hz1 hz2
        exact absurd (isClosed_closure.frontier_subset h) (disjoint_left.1 hdis (mem_ball_self hε))
      · intro h
        have hz2 : z ∈ D₂ := h.elim (fun h' => (hT₂ z h' hzs).2) id
        refine ⟨subset_closure (hD₂M hz2), fun hzi => ?_⟩
        have hzc : z ∈ closure (ball x δ) := by
          rw [closure_ball x hδ.ne']
          exact sphere_subset_closedBall hzs
        obtain ⟨w, hwi, hwb⟩ := mem_closure_iff.1 hzc _ isOpen_interior hzi
        exact disjoint_left.1 hMball hwb (interior_subset hwi)
    · have hU' : IsOpen (closedBall x δ)ᶜ := isClosed_closedBall.isOpen_compl
      have hzU : z ∈ (closedBall x δ)ᶜ := fun h => not_le.2 hz (mem_closedBall.1 h)
      have hMU : M ∩ (closedBall x δ)ᶜ = B ∩ (closedBall x δ)ᶜ :=
        Subset.antisymm (inter_subset_inter_left _ hMB) fun w ⟨hwB, hw⟩ =>
          ⟨subset_closure ⟨hwB, hw⟩, hw⟩
      have e : frontier M ∩ (closedBall x δ)ᶜ = frontier B ∩ (closedBall x δ)ᶜ := by
        rw [← frontier_inter_open_inter hU', hMU, frontier_inter_open_inter hU']
      have hiff := Set.ext_iff.1 e z
      simp only [mem_inter_iff, and_iff_left hzU] at hiff
      rw [hiff, hfr]
      have hz1 : z ∉ D₁ := fun h => hzU (sphere_subset_closedBall (hD₁ h))
      have hz2 : z ∉ D₂ := fun h => hzU (sphere_subset_closedBall (hD₂ h))
      simp only [mem_union]
      tauto
  -- cancel the cube, attached along `D₂`
  obtain ⟨dT, hdT⟩ := φ.exists_chart_sdiff_ball hx hδ hcone
    ((PLHomeo.ofEq h₂.symm).trans d₂.rimChart)
  have hTD₂ : T ∩ D₂ = chartRim dT := by
    rw [hdT]
    ext z
    constructor
    · rintro ⟨hz, hzD⟩
      exact ⟨hz.1, hD₂ hzD⟩
    · intro hz
      have hz' : z ∈ chartRim dT := hdT ▸ hz
      exact ⟨chartRim_subset dT hz', chartRim_subset d₂ (h₂ ▸ hz)⟩
  obtain ⟨χ⟩ := exists_plHomeo_union dT d₂ (hdT.trans h₂.symm) hTD₂
  have hpl := χ.isPolyhedralSet_of_diskBoundary
  have hMp : IsPolyhedralSet M :=
    hB.isPolyhedralSet.closure_sdiff (isPolyhedralSet_closedBall_cube x hδ)
  have hball : Nonempty (PLHomeo (M ∪ closedBall x δ) (closedDisk 3)) := by
    have : M ∪ closedBall x δ = B := by
      refine Subset.antisymm (union_subset hMB hcB) fun z hz => ?_
      by_cases hzc : z ∈ closedBall x δ
      · exact Or.inr hzc
      · exact Or.inl (subset_closure ⟨hz, hzc⟩)
    rw [this]
    obtain ⟨-, f, -⟩ := hB
    exact ⟨f⟩
  have hMW : M ∩ closedBall x δ ⊆ D₂ := by
    rintro z ⟨hzM, hzc⟩
    have hzs : z ∈ sphere x δ := by
      rw [mem_sphere]
      rw [mem_closedBall] at hzc
      exact le_antisymm hzc (not_lt.1 fun hlt => disjoint_left.1 hMball (mem_ball.2 hlt) hzM)
    by_contra hz2
    have hz1 : z ∈ D₁ := by
      rw [← hU] at hzs
      exact hzs.resolve_right hz2
    obtain ⟨ε, hε, hdis⟩ := ha z hz1 hz2
    exact disjoint_left.1 hdis (mem_ball_self hε) hzM
  have hM := isPLBallFilling_of_attached hMp hMfr
    (isLocallyPlanar_of_homeomorph_diskBoundary χ.homeo) hpl.1 hpl.2 d₂ subset_union_right hD₂i
    hball (isPLBallFilling_closedBall x hδ) hD₂ hMW
  refine ⟨_, hM.boxExcision hδ d₂ hD₂ (by rw [h₂]; exact hcone) ?_
    ⟨x, mem_ball_self hδ, disjoint_left.1 hMball (mem_ball_self hδ)⟩⟩
  rw [h₂]
  exact fun y hy => ⟨hy.2, hD₂ hy.1⟩

end Cut

/-! ### The excised nested petals -/

section Petal

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The excised nested petals** (named Prop). For the nested-petal configuration of
`PetalNestedAt` (a relaxed thin piece `S` with level data, every flat level cap through `p`, a
blocked innermost petal), there are a cube `closedBall p ρ` inside which `S` is the cone from `p`
over its link `S ∩ sphere p ρ`, a cut `D₁ ∪ D₂` of the cube boundary along the link into two PL
disks, and a ball filling of the excised sphere `(S \ ball p ρ) ∪ D₁`.

`PetalNestedAt` follows (`petalNestedAt_of_petalNestBoxAt`), for either side `D₁`, by box
excision with cancellation (`PLHomeo.exists_isPLBallFilling_of_boxCut`). Small cubes with such a
cut exist (`PLHomeo.eventually_boxCut`) and the excised spheres are PL spheres
(`PLHomeo.nonempty_plHomeo_boxCut`), so the Prop holds once Alexander's theorem does
(`petalNestBoxAt_of_ballFilling`). In the excised sphere the innermost petal disk minus the cube
and the caps is a free planar compression disk. -/
def PetalNestBoxAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    (∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → p ∈ E) →
    (∃ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p}) →
    (∀ l ∈ L ∪ P, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = ℓ p} → chartRim Ψ = polygonSet l → E ∩ S ≠ chartRim Ψ) →
    (∃ l₀ ∈ P, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)),
      D ⊆ {x | ℓ x = ℓ p} ∧ chartRim Ψ = polygonSet l₀ ∧
      ∀ l ∈ L ∪ P, ∀ x ∈ polygonSet l, x ∈ D → x ∈ chartRim Ψ) →
    (∀ H' c' d' S' 𝓔' (L' P' : Finset (List (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' →
      IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L' P' →
      thinPieceCount S' 𝓔' ℓ p < thinPieceCount S 𝓔 ℓ p → ∃ B', IsPLBallFilling 3 S' B') →
    ∃ ρ > 0, S ∩ closedBall p ρ = insert p (convexJoin ℝ {p} (S ∩ sphere p ρ)) ∧
      ∃ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
        chartRim d₁ = S ∩ sphere p ρ ∧ chartRim d₂ = S ∩ sphere p ρ ∧
        D₁ ∪ D₂ = sphere p ρ ∧ D₁ ∩ D₂ = S ∩ sphere p ρ ∧
        ∃ B, IsPLBallFilling 3 ((S \ ball p ρ) ∪ D₁) B

/-- The vertex lies on a relaxed thin piece with a petal. -/
theorem IsVertexLevelData.mem_of_petal {S A : Set (Fin 3 → ℝ)} {L P : Finset (List (Fin 3 → ℝ))}
    (hD : IsVertexLevelData S A ℓ p L P) {l₀ : List (Fin 3 → ℝ)} (hl₀ : l₀ ∈ P) : p ∈ S :=
  hD.subset l₀ (Finset.mem_union_right _ hl₀) (hD.petals l₀ hl₀).2

/-- **The nested petals from the excised nested petals**, by box excision at `p` with
cancellation (`PLHomeo.exists_isPLBallFilling_of_boxCut`). -/
theorem petalNestedAt_of_petalNestBoxAt (h : PetalNestBoxAt K₀ ℓ p δ) : PetalNestedAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD hcap hE hblock hinn ih
  obtain ⟨ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, B, hB⟩ :=
    h H a b c d S 𝓔 L P hI hD hcap hE hblock hinn ih
  obtain ⟨l₀, hl₀, -⟩ := hinn
  exact hI.sphere.some.exists_isPLBallFilling_of_boxCut (hD.mem_of_petal hl₀) hρ hcone d₁ d₂ h₁ h₂
    hU hII hB

/-- The excised nested petals hold once Alexander's theorem does. -/
theorem petalNestBoxAt_of_ballFilling (hB : BallFilling 3) : PetalNestBoxAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD _ _ _ hinn _
  obtain ⟨l₀, hl₀, -⟩ := hinn
  have hp := hD.mem_of_petal hl₀
  obtain ⟨ρ, ⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII⟩, hρ⟩ :=
    ((hI.sphere.some.eventually_boxCut hp).and self_mem_nhdsWithin).exists
  have hD₁ : D₁ ⊆ sphere p ρ := hU ▸ subset_union_left
  exact ⟨ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII,
    hB (hI.sphere.some.nonempty_plHomeo_boxCut hp hρ hcone d₁ hD₁ h₁)⟩

/-- **The petal-box reduction**: the rim-disk case (`RimDiskFillingZero`), the touching rim case
(`RimTouchFillingZero`), and at every saddle vertex the excised nested petals (`PetalNestBoxAt`),
for one radius. -/
def AlexanderSaddlePetalBoxReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalNestBoxAt K₀ ℓ p δ

/-- The petal-box reduction gives the petal-nest reduction. -/
theorem alexanderSaddlePetalNestReduction_of_petalBoxReduction
    (h : AlexanderSaddlePetalBoxReduction) : AlexanderSaddlePetalNestReduction :=
  ⟨h.1, h.2.1, fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
    obtain ⟨δ, hδ, hn⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
    exact ⟨δ, hδ, petalNestedAt_of_petalNestBoxAt hn⟩⟩

/-- **Alexander's theorem from the petal-box reduction.** -/
theorem ballFilling_three_of_saddlePetalBoxReduction (h : AlexanderSaddlePetalBoxReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddlePetalNestReduction
    (alexanderSaddlePetalNestReduction_of_petalBoxReduction h)

end Petal

end FCT.Geometry
