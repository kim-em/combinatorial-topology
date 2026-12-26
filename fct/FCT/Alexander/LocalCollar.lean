module

public import FCT.Alexander.CollarPush
public import FCT.Alexander.LocalSide

/-!
# Local product collars of a disk in the frontier of a polyhedron

Input for the push argument of `FCT.Alexander.CollarPush`: near a point `x` of a polyhedral PL
2-sphere `S = frontier M`, the local ball `M ∩ closedBall x δ` (`eventually_local_side`) is carried
by a bi-PL automorphism `σ` of `ℝ³` onto the solid "tent" `T = {0 ≤ u 0, u 0 + ‖tail u‖ ≤ 1}`, with
`S ∩ closedBall x δ` onto the base `u 0 = 0` (the cube chart, the standard-disk self-map of the cube
boundary extended radially onto the solid pyramid, and the shear `u 0 = w 0 - ‖tail w‖`). A disk
`Δ ⊆ S` charted by `dΔ` has, over every compact polyhedral `K` with `dΔ⁻¹ K` inside the open
ball, the product collar `c (s, y) = σ⁻¹ (λ s + ‖κ y‖, κ y)` with `κ y = tail (σ (dΔ⁻¹ y))`
(in pyramid coordinates), a `LocalCollar` in the sense of `FCT.Alexander.CollarPush`, with rest
`closure (M \ c([0, 1] × K))`.

* `IsPolyhedralSet.closure_sdiff`: the closure of the difference of two polyhedral sets is
  polyhedral (a convex polyhedron meets an open convex polyhedron in a set whose closure is again a
  convex polyhedron).
* `exists_plAuto_pyramid`, **`eventually_isPyramidChart`**: pyramid charts (`IsPyramidChart`) of all
  small radii, a bi-PL automorphism of `ℝ³` carrying `M ∩ closedBall x δ` onto the solid pyramid,
  `S ∩ closedBall x δ` onto its lateral surface, and scaling the distance from `x` by `δ⁻¹` (the
  radial extension of the standard-disk map, after the affine cube chart).
* **`IsPyramidChart.nonempty_localCollar`**: the local collar over `K`. The rest meets the collar
  only over the top and the frontier of `K`: over interior points of `K` the collar is a
  neighbourhood in `M`, since `κ` keeps interior points of `K` interior (invariance of domain).
* **`IsPyramidChart.exists_plHomeo`**, **`eventually_cancel`**: single-chart cancellation; every disk
  of `S` close enough to `x` along which a ball is attached to `M` cancels.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Closures of differences of polyhedral sets -/

section ClosureSdiff

variable {m : ℕ}

/-- A convex polyhedron cut by finitely many strict affine inequalities has a convex polyhedron as
closure. -/
theorem isConvexPolyhedron_closure_inter_setOf_lt {P : Set (Fin m → ℝ)}
    (hP : TauCeti.IsConvexPolyhedron P) {ι : Type*} [Finite ι] (h : ι → (Fin m → ℝ) →ᴬ[ℝ] ℝ) :
    TauCeti.IsConvexPolyhedron (closure (P ∩ {x | ∀ i, 0 < h i x})) := by
  rcases (P ∩ {x | ∀ i, 0 < h i x}).eq_empty_or_nonempty with he | ⟨p, hpP, hp⟩
  · rw [he, closure_empty]
    have := TauCeti.isConvexPolyhedron_setOf_le
      (ContinuousAffineMap.const ℝ (Fin m → ℝ) (1 : ℝ))
    convert this using 1
    ext x; simp
  · have e : closure (P ∩ {x | ∀ i, 0 < h i x}) = P ∩ {x | ∀ i, -h i x ≤ 0} := by
      apply Subset.antisymm
      · refine closure_minimal (fun x ⟨hx, hx'⟩ => ⟨hx, fun i => by linarith [hx' i]⟩) ?_
        have : {x : Fin m → ℝ | ∀ i, -h i x ≤ 0} = ⋂ i, {x | -h i x ≤ 0} := by ext; simp
        rw [this]
        exact hP.isClosed.inter (isClosed_iInter fun i =>
          isClosed_le ((h i).continuous.neg) continuous_const)
      · rintro z ⟨hz, hz'⟩
        have hlim : Tendsto (fun t : ℝ => AffineMap.lineMap p z t) (𝓝[<] 1) (𝓝 z) := by
          have hc : Continuous (fun t : ℝ => AffineMap.lineMap p z t) :=
            AffineMap.lineMap_continuous
          have := hc.tendsto 1
          rw [AffineMap.lineMap_apply_one] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        refine ⟨hP.convex.lineMap_mem hpP hz ⟨ht.1.le, ht.2.le⟩, fun i => ?_⟩
        have hh : h i (AffineMap.lineMap p z t) = (1 - t) • h i p + t • h i z := by
          rw [show h i (AffineMap.lineMap p z t) = (h i).toAffineMap (AffineMap.lineMap p z t)
            from rfl, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]; rfl
        rw [hh]
        have h1 := hp i
        have h2 : 0 ≤ h i z := by linarith [hz' i]
        simp only [smul_eq_mul]
        nlinarith [ht.1, ht.2]
    rw [e]
    exact hP.inter (TauCeti.isConvexPolyhedron_setOf_forall fun i => -h i)

/-- **The closure of the difference of two polyhedral sets is polyhedral.** -/
theorem IsPolyhedralSet.closure_sdiff {X Y : Set (Fin m → ℝ)} (hX : IsPolyhedralSet X)
    (hY : IsPolyhedralSet Y) : IsPolyhedralSet (closure (X \ Y)) := by
  classical
  obtain ⟨n, P, hP, rfl⟩ := hX
  obtain ⟨k, Q, hQ, rfl⟩ := hY
  choose a g hg using fun j => TauCeti.isConvexPolyhedron_iff.1 (hQ j)
  have e : (⋃ i, P i) \ ⋃ j, Q j =
      ⋃ p : Fin n × ((j : Fin k) → Fin (a j)), P p.1 ∩ {x | ∀ j, 0 < g j (p.2 j) x} := by
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, not_exists, mem_inter_iff, mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi⟩, hx⟩
      have : ∀ j, ∃ l, 0 < g j l x := fun j => by
        have := hx j
        rw [hg j] at this
        simp only [mem_ofPred_eq, not_forall, not_le] at this
        exact this
      choose f hf using this
      exact ⟨i, f, hi, hf⟩
    · rintro ⟨i, f, hi, hf⟩
      refine ⟨⟨i, hi⟩, fun j hj => ?_⟩
      rw [hg j] at hj
      exact (not_le.2 (hf j)) (hj (f j))
  rw [e, closure_iUnion_of_finite]
  exact isPolyhedralSet_iUnion fun p =>
    isConvexPolyhedron_closure_inter_setOf_lt (hP p.1) fun j => g j (p.2 j)

end ClosureSdiff

/-! ### The pyramid chart of a local ball -/

section PyramidChart

/-- The lateral surface of the solid pyramid. -/
def lateralSet : Set (Fin 3 → ℝ) := {w | w 0 ≤ 1 ∧ ‖Fin.tail w‖ = w 0}

/-- The radial extension of a map of the cube boundary carries cones from the origin to cones. -/
theorem image_radialExtend_cone {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {X : Set (Fin 3 → ℝ)}
    (hX : X ⊆ diskBoundary 3) :
    radialExtend (closedDisk 3) f '' insert 0 (convexJoin ℝ {0} X) =
      insert 0 (convexJoin ℝ {0} (f '' X)) := by
  have hC := isPLConvexBody_closedDisk 3
  have hfr := frontier_closedDisk 3
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_insert_convexJoin_zero] at hv ⊢
    rcases hv with rfl | ⟨z, hz, s, hs, rfl⟩
    · exact Or.inl radialExtend_zero
    · exact Or.inr ⟨f z, mem_image_of_mem f hz, s, hs,
        radialExtend_smul_of_mem_frontier hC f (by rw [hfr]; exact hX hz) hs.1⟩
  · intro hw
    rw [mem_insert_convexJoin_zero] at hw
    rcases hw with rfl | ⟨_, ⟨z, hz, rfl⟩, s, hs, rfl⟩
    · exact ⟨0, mem_insert _ _, radialExtend_zero⟩
    · refine ⟨s • z, ?_, radialExtend_smul_of_mem_frontier hC f (by rw [hfr]; exact hX hz) hs.1⟩
      rw [mem_insert_convexJoin_zero]
      exact Or.inr ⟨z, hz, s, hs, rfl⟩

/-- The ambient extension of a self-map of the cube boundary carries a set onto its image. -/
theorem image_eq_of_plHomeo_diskBoundary (H : PLHomeo (diskBoundary 3) (diskBoundary 3))
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hfH : ∀ x : diskBoundary 3, f x = H.homeo x)
    {X Y : Set (Fin 3 → ℝ)} (hX : X ⊆ diskBoundary 3) (hY : Y ⊆ diskBoundary 3)
    (h : ∀ x : diskBoundary 3, (H.homeo x : Fin 3 → ℝ) ∈ Y ↔ (x : Fin 3 → ℝ) ∈ X) : f '' X = Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hfH ⟨x, hX hx⟩]
    exact (h _).2 hx
  · intro hy
    refine ⟨H.homeo.symm ⟨y, hY hy⟩, (h _).1 ?_, ?_⟩
    · rw [Homeomorph.apply_symm_apply]; exact hy
    · rw [hfH, Homeomorph.apply_symm_apply]

theorem prism_one_diskBoundary_subset :
    FCT.Geometry.prism {1} (diskBoundary 2) ⊆ diskBoundary 3 := fun _ ⟨h₁, h₂⟩ =>
  topFace_subset_diskBoundary ⟨h₁, sphere_subset_closedBall h₂⟩

/-- **The pyramid chart of a cone over a disk of the cube boundary.** A bi-PL automorphism of `ℝ³`
preserving the sup norm carries the cone over the disk onto the solid pyramid and the cone over its
rim onto the lateral surface. -/
theorem exists_plAuto_pyramid {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2))
    (hD : D ⊆ diskBoundary 3) :
    ∃ σ : PLAuto (Fin 3 → ℝ), (∀ w, ‖σ w‖ = ‖w‖) ∧
      σ '' insert 0 (convexJoin ℝ {0} D) = pyramid 2 ∧
      σ '' insert 0 (convexJoin ℝ {0} (chartRim d)) = lateralSet := by
  obtain ⟨H, hH₁, hH₂⟩ := isStandardDisk d hD
  obtain ⟨⟨f, hf, hfH⟩, ⟨g, hg, hgH⟩⟩ := H.isPLEquiv
  have hC := isPLConvexBody_closedDisk 3
  have hfr := frontier_closedDisk 3
  have hfm : MapsTo f (frontier (closedDisk 3)) (frontier (closedDisk 3)) := fun y hy => by
    rw [hfr] at hy ⊢
    rw [hfH ⟨y, hy⟩]
    exact (H.homeo ⟨y, hy⟩).2
  have hgm : MapsTo g (frontier (closedDisk 3)) (frontier (closedDisk 3)) := fun y hy => by
    rw [hfr] at hy ⊢
    rw [hgH ⟨y, hy⟩]
    exact (H.homeo.symm ⟨y, hy⟩).2
  have hgf : ∀ y ∈ frontier (closedDisk 3), g (f y) = y := fun y hy => by
    rw [hfr] at hy
    rw [hfH ⟨y, hy⟩, hgH (H.homeo ⟨y, hy⟩), Homeomorph.symm_apply_apply]
  have hfg : ∀ y ∈ frontier (closedDisk 3), f (g y) = y := fun y hy => by
    rw [hfr] at hy
    rw [hgH ⟨y, hy⟩, hfH (H.homeo.symm ⟨y, hy⟩), Homeomorph.apply_symm_apply]
  set σ : PLAuto (Fin 3 → ℝ) :=
    ⟨⟨radialExtend (closedDisk 3) f, radialExtend (closedDisk 3) g,
      fun w => radialExtend_radialExtend hC hC hfm hgf w,
      fun w => radialExtend_radialExtend hC hC hgm hfg w⟩,
      isPLOn_radialExtend hC (by rw [hfr]; exact hf), isPLOn_radialExtend hC (by rw [hfr]; exact hg)⟩
    with hσ
  have hσf : ⇑σ = radialExtend (closedDisk 3) f := rfl
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro w
    have := gauge_radialExtend hC hC hfm w
    rwa [closedDisk, gauge_closedBall zero_le_one, gauge_closedBall zero_le_one, div_one,
      div_one] at this
  · rw [hσf, image_radialExtend_cone hD, image_eq_of_plHomeo_diskBoundary H hfH hD
      topFace_subset_diskBoundary hH₁, insert_convexJoin_topFace]
  · rw [hσf, image_radialExtend_cone ((chartRim_subset d).trans hD),
      image_eq_of_plHomeo_diskBoundary H hfH ((chartRim_subset d).trans hD)
        prism_one_diskBoundary_subset hH₂, insert_convexJoin_topRim]
    rfl

/-- A **pyramid chart** of `(M, S)` at `x` of radius `δ`: a bi-PL automorphism of `ℝ³` carrying
`M ∩ closedBall x δ` onto the solid pyramid, `S ∩ closedBall x δ` onto its lateral surface, and
scaling the sup distance from `x` by `δ⁻¹`. -/
def IsPyramidChart (M S : Set (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (δ : ℝ) (σ : PLAuto (Fin 3 → ℝ)) :
    Prop :=
  0 < δ ∧ σ '' (M ∩ closedBall x δ) = pyramid 2 ∧ σ '' (S ∩ closedBall x δ) = lateralSet ∧
    ∀ z, ‖σ z‖ = ‖z - x‖ / δ

/-- **Pyramid charts exist at all small radii** at a point of a polyhedral PL 2-sphere `S` that is
the frontier of a polyhedron `M` (and a limit of interior points of `M`). -/
theorem eventually_isPyramidChart {M S : Set (Fin 3 → ℝ)} (hMp : IsPolyhedralSet M)
    (hMS : frontier M = S) (hS : IsLocallyPlanar S) (hSp : IsPolyhedralSet S) (hSc : IsCompact S)
    {x : Fin 3 → ℝ} (hx : x ∈ S) (hxi : x ∈ closure (interior M)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ σ, IsPyramidChart M S x δ σ := by
  filter_upwards [eventually_local_side hMp hMS hS hSp hSc hx hxi,
    hS.eventually_link_plHomeo hSp hSc hx, self_mem_nhdsWithin] with δ hside hlink hδ
  obtain ⟨D, d, hMD, hrim, hcone, -⟩ := hside
  have hδ' : (0 : ℝ) < δ := hδ
  set c := cubeChart x hδ'.ne'
  have hDs : D ⊆ sphere x δ := hMD ▸ inter_subset_right
  have hD' : c '' D ⊆ diskBoundary 3 := by
    rw [← image_cubeChart_sphere x hδ']
    exact image_mono hDs
  set d₀ := (PLHomeo.ofContinuousAffineEquiv c D).symm.trans d
  obtain ⟨σ, hσn, hσM, hσS⟩ := exists_plAuto_pyramid d₀ hD'
  refine ⟨(PLAuto.ofContinuousAffineEquiv c).trans σ, hδ', ?_, ?_, fun z => ?_⟩
  · rw [PLAuto.image_trans, PLAuto.ofContinuousAffineEquiv, hcone]
    change σ '' (c '' insert x (convexJoin ℝ {x} D)) = _
    rw [image_cubeChart_cone, hσM]
  · rw [PLAuto.image_trans, hlink.1, ← hrim]
    change σ '' (c '' insert x (convexJoin ℝ {x} (chartRim d))) = _
    rw [image_cubeChart_cone, ← chartRim_ofContinuousAffineEquiv_trans, hσS]
  · rw [PLAuto.trans_apply, hσn, PLAuto.ofContinuousAffineEquiv_apply, cubeChart_apply, norm_smul,
      norm_inv, Real.norm_eq_abs, abs_of_pos hδ', inv_mul_eq_div]

end PyramidChart

/-! ### Local collars from pyramid charts -/

section OfChart

theorem norm_tail_le (w : Fin 3 → ℝ) : ‖Fin.tail w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => norm_le_pi_norm w j.succ

theorem norm_cons_le {a : ℝ} {t : Fin 2 → ℝ} {r : ℝ} (ha : |a| ≤ r) (ht : ‖t‖ ≤ r) :
    ‖(Fin.cons a t : Fin 3 → ℝ)‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg a).trans ha)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using (norm_le_pi_norm t j).trans ht

theorem norm_cons_lt {a : ℝ} {t : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) (ha : |a| < r) (ht : ‖t‖ < r) :
    ‖(Fin.cons a t : Fin 3 → ℝ)‖ < r := by
  refine (pi_norm_lt_iff hr).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using (norm_le_pi_norm t j).trans_lt ht

theorem isPLOn_cons {s : Set (Fin 3 → ℝ)} {a : (Fin 3 → ℝ) → ℝ} {b : (Fin 3 → ℝ) → Fin 2 → ℝ}
    (ha : TauCeti.IsPLOn a s) (hb : TauCeti.IsPLOn b s) :
    TauCeti.IsPLOn (fun w => (Fin.cons (a w) (b w) : Fin 3 → ℝ)) s := by
  refine isPLOn_pi_fin fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ha.congr fun w _ => by simp
  · exact (hb.clm_comp (ContinuousLinearMap.proj j)).congr fun w _ => by simp

variable {M S Δ : Set (Fin 3 → ℝ)} {dΔ : PLHomeo Δ (closedDisk 2)} {x : Fin 3 → ℝ} {δ : ℝ}
  {σ : PLAuto (Fin 3 → ℝ)}

/-- **A local product collar from a pyramid chart.** If `σ` is a pyramid chart of `(M, S)` at `x`
of radius `δ`, the disk `Δ ⊆ S` is charted by `dΔ`, and `dΔ⁻¹` carries the compact polyhedral
`K ⊆ closedDisk 2` into the open ball, then `M` has a local collar of `Δ` over `K`, fixed over
any `L` containing the frontier of `K` off the boundary of the square. -/
theorem IsPyramidChart.nonempty_localCollar (hσ : IsPyramidChart M S x δ σ)
    (hMp : IsPolyhedralSet M) (hΔS : Δ ⊆ S) {K L : Set (Fin 2 → ℝ)} (hKp : IsPolyhedralSet K)
    (hKc : IsCompact K) (hK : K ⊆ closedDisk 2)
    (hKb : ∀ y (hy : y ∈ K), (dΔ.homeo.symm ⟨y, hK hy⟩ : Fin 3 → ℝ) ∈ ball x δ)
    (hfr : frontier K ⊆ L ∪ diskBoundary 2) : Nonempty (LocalCollar M Δ dΔ K L) := by
  classical
  obtain ⟨hδ, hσM, hσS, hσn⟩ := hσ
  obtain ⟨⟨dd, hdd, hddΔ⟩, ⟨e, he, heΔ⟩⟩ := dΔ.isPLEquiv
  have heΔ' : ∀ y (hy : y ∈ closedDisk 2), e y = dΔ.homeo.symm ⟨y, hy⟩ := fun y hy => heΔ ⟨y, hy⟩
  have hemem : ∀ y ∈ closedDisk 2, e y ∈ Δ := fun y hy => by rw [heΔ' y hy]; exact Subtype.prop _
  have hdde : ∀ y ∈ closedDisk 2, dd (e y) = y := fun y hy => by
    have h := hddΔ ⟨e y, hemem y hy⟩
    simp only at h
    rw [h, show (⟨e y, hemem y hy⟩ : Δ) = dΔ.homeo.symm ⟨y, hy⟩ from Subtype.ext (heΔ' y hy),
      Homeomorph.apply_symm_apply]
  -- points of `M ∩ closedBall x δ` and `S ∩ closedBall x δ` through the chart
  have hball : ∀ z, z ∈ closedBall x δ ↔ ‖σ z‖ ≤ 1 := fun z => by
    rw [hσn, mem_closedBall, dist_eq_norm, div_le_one hδ]
  have hM : ∀ z, σ z ∈ pyramid 2 → z ∈ M ∧ z ∈ closedBall x δ := fun z hz => by
    rw [← hσM] at hz
    obtain ⟨z', hz', e'⟩ := hz
    rw [← σ.injective e']; exact hz'
  have hS : ∀ z ∈ S, z ∈ closedBall x δ → σ z ∈ lateralSet := fun z hz hb => by
    rw [← hσS]; exact mem_image_of_mem σ ⟨hz, hb⟩
  -- the horizontal picture `κ` of the disk
  set κ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => Fin.tail (σ (e y)) with hκ
  have heb : ∀ y ∈ K, e y ∈ ball x δ := fun y hy => by rw [heΔ' y (hK hy)]; exact hKb y hy
  have hlat : ∀ y ∈ K, σ (e y) = Fin.cons ‖κ y‖ (κ y) := fun y hy => by
    have h := hS _ (hΔS (hemem y (hK hy))) (ball_subset_closedBall (heb y hy))
    conv_lhs => rw [← Fin.cons_self_tail (σ (e y))]
    rw [h.2]
  have hκ1 : ∀ y ∈ K, ‖κ y‖ < 1 := fun y hy => by
    have h := heb y hy
    rw [mem_ball, dist_eq_norm] at h
    have h' : ‖σ (e y)‖ < 1 := by rw [hσn, div_lt_one hδ]; exact h
    exact (norm_tail_le _).trans_lt h'
  have hecont : ContinuousOn e K := (he.mono hK).continuousOn
  have hκcont : ContinuousOn κ K :=
    (continuous_tail.comp σ.continuous).comp_continuousOn hecont
  obtain ⟨lam, hlam, hlamK⟩ : ∃ lam : ℝ, 0 < lam ∧ ∀ y ∈ K, ‖κ y‖ + lam ≤ 1 := by
    rcases K.eq_empty_or_nonempty with hK0 | hne
    · exact ⟨1, one_pos, fun y hy => by rw [hK0] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀, hmax⟩ := hKc.exists_isMaxOn hne (continuous_norm.comp_continuousOn hκcont)
      refine ⟨1 - ‖κ y₀‖, by linarith [hκ1 y₀ hy₀], fun y hy => ?_⟩
      have := hmax hy
      simp only [mem_ofPred_eq, Function.comp_apply] at this
      linarith
  have hκinj : InjOn κ K := fun y hy y' hy' h => by
    have h' : σ (e y) = σ (e y') := by rw [hlat y hy, hlat y' hy', h]
    rw [← hdde y (hK hy), ← hdde y' (hK hy'), σ.injective h']
  -- the collar map and its inverse
  set I := Icc (0 : ℝ) 1
  set P := FCT.Geometry.prism I K with hPdef
  set c : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w =>
    σ.symm (Fin.cons (lam * w 0 + ‖κ (Fin.tail w)‖) (κ (Fin.tail w))) with hc
  set cinv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z =>
    Fin.cons (((σ z) 0 - ‖Fin.tail (σ z)‖) / lam)
      (dd (σ.symm (Fin.cons ‖Fin.tail (σ z)‖ (Fin.tail (σ z))))) with hcinv
  have hσc : ∀ w, σ (c w) = Fin.cons (lam * w 0 + ‖κ (Fin.tail w)‖) (κ (Fin.tail w)) := fun w =>
    σ.apply_symm_apply _
  have hcinvc : ∀ w ∈ P, cinv (c w) = w := fun w hw => by
    simp only [hcinv, hσc, Fin.cons_zero, Fin.tail_cons]
    rw [← hlat _ hw.2, σ.symm_apply_apply, hdde _ (hK hw.2)]
    conv_rhs => rw [← Fin.cons_self_tail w]
    congr 1
    field_simp
    ring
  set A := c '' P with hA
  have hccinv : ∀ z ∈ A, c (cinv z) = z := fun z ⟨w, hw, hwz⟩ => by rw [← hwz, hcinvc w hw]
  have htK : ∀ w ∈ P, Fin.tail w ∈ K := fun w hw => hw.2
  have hκPL : TauCeti.IsPLOn (fun w : Fin 3 → ℝ => κ (Fin.tail w)) P :=
    (isPLOn_tail univ).comp (σ.isPLOn.comp
      ((he.mono hK).comp (isPLOn_tail P) htK) fun _ _ => mem_univ _) fun _ _ => mem_univ _
  have hcPL : TauCeti.IsPLOn c P :=
    σ.symm.isPLOn.comp
      (isPLOn_cons (((isPLOn_apply 0 P).const_mul lam).add
        ((isPLOn_norm_fin univ).comp hκPL fun _ _ => mem_univ _)) hκPL) fun _ _ => mem_univ _
  have hinner : ∀ z ∈ A, σ.symm (Fin.cons ‖Fin.tail (σ z)‖ (Fin.tail (σ z))) ∈ Δ := by
    rintro z ⟨w, hw, rfl⟩
    rw [hσc, Fin.tail_cons, ← hlat _ hw.2, σ.symm_apply_apply]
    exact hemem _ (hK hw.2)
  have hσPL : TauCeti.IsPLOn σ A := σ.isPLOn.mono (subset_univ _)
  have hcinvPL : TauCeti.IsPLOn cinv A := by
    have h₁ : TauCeti.IsPLOn (fun z => Fin.tail (σ z)) A :=
      (isPLOn_tail univ).comp hσPL fun _ _ => mem_univ _
    refine isPLOn_cons ((((isPLOn_apply 0 univ).comp hσPL fun _ _ => mem_univ _).sub
      ((isPLOn_norm_fin univ).comp h₁ fun _ _ => mem_univ _)).const_mul lam⁻¹ |>.congr
        fun z _ => by simp only [Function.comp_apply]; ring) ?_
    exact hdd.comp (σ.symm.isPLOn.comp
      (isPLOn_cons ((isPLOn_norm_fin univ).comp h₁ fun _ _ => mem_univ _) h₁)
        fun _ _ => mem_univ _) hinner
  have hcinvm : MapsTo cinv A P := by
    rintro z ⟨w, hw, rfl⟩; rw [hcinvc w hw]; exact hw
  set chart : PLHomeo P A := PLHomeo.ofIsPLOn c cinv hcPL hcinvPL (fun w hw => ⟨w, hw, rfl⟩)
    hcinvm hcinvc hccinv with hchart
  -- the collar lies in `M` and in the closed ball
  have hcpyr : ∀ w ∈ P, σ (c w) ∈ pyramid 2 := fun w hw => by
    rw [hσc]
    have h1 := hlamK _ hw.2
    have h0 := hw.1
    refine ⟨?_, ?_⟩
    · simp only [Fin.cons_zero]; nlinarith [h0.1, h0.2]
    · simp only [Fin.cons_zero, Fin.tail_cons]; nlinarith [h0.1]
  have hAM : A ⊆ M := by rintro z ⟨w, hw, rfl⟩; exact (hM _ (hcpyr w hw)).1
  have hPp : IsPolyhedralSet P := by
    rw [hPdef, prism_Icc_eq_graphRegion]
    exact isPolyhedralSet_graphRegion hKp hKc (isPLOn_const _ _) (isPLOn_const _ _)
  have hPc : IsCompact P := by
    rw [hPdef, prism_Icc_eq_graphRegion]
    exact isCompact_graphRegion hKc continuousOn_const continuousOn_const
  have hAp : IsPolyhedralSet A := (chart.isPolyhedralSet hPp hPc).1
  have hMc : IsClosed M := hMp.isClosed
  refine ⟨⟨A, closure (M \ A), chart, hK, hAM, fun y hy => ?_, fun w hw => ?_,
    hMp.closure_sdiff hAp, ?_, fun w hw => ?_⟩⟩
  · -- the bottom is the disk
    change σ.symm (Fin.cons (lam * (Fin.cons 0 y : Fin 3 → ℝ) 0 + ‖κ (Fin.tail (Fin.cons 0 y : Fin 3 → ℝ))‖)
      (κ (Fin.tail (Fin.cons 0 y : Fin 3 → ℝ)))) = _
    simp only [Fin.cons_zero, Fin.tail_cons, mul_zero, zero_add]
    rw [← hlat y hy, σ.symm_apply_apply, heΔ' y (hK hy)]
  · -- points of the collar in the disk are at the bottom
    have hwP := w.2
    change c w ∈ Δ at hw
    have hb : c (w : Fin 3 → ℝ) ∈ closedBall x δ := (hM _ (hcpyr _ hwP)).2
    have h := (hS _ (hΔS hw) hb).2
    rw [hσc] at h
    simp only [Fin.cons_zero, Fin.tail_cons] at h
    have : lam * (w : Fin 3 → ℝ) 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hlam.ne'
  · -- the rest and the collar cover `M`
    apply Subset.antisymm
    · exact union_subset (closure_minimal sdiff_subset hMc) hAM
    · intro z hz
      by_cases hzA : z ∈ A
      · exact Or.inr hzA
      · exact Or.inl (subset_closure ⟨hz, hzA⟩)
  · -- the rest meets the collar only over the top and the frontier of `K`
    change c w ∈ closure (M \ A) at hw
    have hwP := w.2
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨hw1, hwL⟩ := hcon
    have hw1' : (w : Fin 3 → ℝ) 0 < 1 := lt_of_le_of_ne hwP.1.2 hw1
    have hint : Fin.tail (w : Fin 3 → ℝ) ∈ interior K := by
      by_contra h
      exact hwL (hfr ⟨subset_closure hwP.2, h⟩)
    -- `κ` is a homeomorphism of `K` onto its image, so it keeps interior points interior
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    set kK : K ≃ₜ (κ '' K) := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn κ K hκinj)
      (by exact hκcont.mapsToRestrict (mapsTo_image κ K)) with hkK
    set y₀ := Fin.tail (w : Fin 3 → ℝ)
    set s₀ := (w : Fin 3 → ℝ) 0
    have hmemint : κ y₀ ∈ interior (κ '' K) :=
      (Homeomorph.coe_apply_mem_interior_iff (E := Fin 2 → ℝ) (F := Fin 2 → ℝ) kK rfl
        ⟨y₀, hwP.2⟩).2 hint
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 isOpen_interior _ hmemint
    set U : Set (Fin 3 → ℝ) := {z | ‖z - x‖ < δ} ∩
      ({z | |σ z 0 - ‖Fin.tail (σ z)‖ - lam * s₀| < lam * (1 - s₀)} ∩
        {z | Fin.tail (σ z) ∈ ball (κ y₀) r}) with hU
    have hUo : IsOpen U := by
      refine (isOpen_lt (continuous_norm.comp (continuous_sub_right x)) continuous_const).inter
        ((isOpen_lt ?_ continuous_const).inter
          (isOpen_ball.preimage (continuous_tail.comp σ.continuous)))
      exact continuous_abs.comp ((((continuous_apply 0).comp σ.continuous).sub
        (continuous_norm.comp (continuous_tail.comp σ.continuous))).sub continuous_const)
    have hσcw := hσc w
    have hk1 := hlamK _ hwP.2
    have hκ0 := norm_nonneg (κ y₀)
    have hs₀ := hwP.1
    have hcwU : c w ∈ U := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ‖σ (c w)‖ < 1 := by
          rw [hσcw]
          refine norm_cons_lt one_pos ?_ (hκ1 _ hwP.2)
          rw [abs_of_nonneg (by nlinarith [hs₀.1])]
          nlinarith
        rw [hσn, div_lt_one hδ] at h1
        exact h1
      · change |σ (c w) 0 - ‖Fin.tail (σ (c w))‖ - lam * s₀| < lam * (1 - s₀)
        rw [hσcw]
        simp only [Fin.cons_zero, Fin.tail_cons]
        rw [show lam * s₀ + ‖κ y₀‖ - ‖κ y₀‖ - lam * s₀ = 0 by ring, abs_zero]
        nlinarith
      · change Fin.tail (σ (c w)) ∈ ball (κ y₀) r
        rw [hσcw, Fin.tail_cons]
        exact mem_ball_self hr
    obtain ⟨z, ⟨hzx, hz₁, hz₂⟩, hzM, hzA⟩ := mem_closure_iff.1 hw U hUo hcwU
    have hzb : z ∈ closedBall x δ := by
      rw [mem_closedBall, dist_eq_norm]; exact hzx.le
    have hzp : σ z ∈ pyramid 2 := by rw [← hσM]; exact mem_image_of_mem σ ⟨hzM, hzb⟩
    obtain ⟨y', hy', hy't⟩ := interior_subset (hrsub hz₂)
    have hzp1 : ‖Fin.tail (σ z)‖ ≤ σ z 0 := hzp.2
    change |σ z 0 - ‖Fin.tail (σ z)‖ - lam * s₀| < lam * (1 - s₀) at hz₁
    rw [abs_lt] at hz₁
    set s' := (σ z 0 - ‖Fin.tail (σ z)‖) / lam with hs'
    have hs'0 : 0 ≤ s' := div_nonneg (by linarith) hlam.le
    have hs'1 : s' ≤ 1 := by rw [hs', div_le_one hlam]; linarith
    have hw'P : (Fin.cons s' y' : Fin 3 → ℝ) ∈ P := ⟨⟨by simpa using hs'0, by simpa using hs'1⟩,
      by simpa using hy'⟩
    refine hzA ⟨_, hw'P, ?_⟩
    change σ.symm (Fin.cons (lam * (Fin.cons s' y' : Fin 3 → ℝ) 0 +
      ‖κ (Fin.tail (Fin.cons s' y' : Fin 3 → ℝ))‖) (κ (Fin.tail (Fin.cons s' y' : Fin 3 → ℝ)))) = z
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [hy't, hs', mul_div_cancel₀ _ hlam.ne', sub_add_cancel, Fin.cons_self_tail,
      σ.symm_apply_apply]

end OfChart

/-! ### Single-chart cancellation -/

section SingleChart

variable {M S W Δ S₂ : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {δ : ℝ} {σ : PLAuto (Fin 3 → ℝ)}

/-- **Single-chart cancellation.** Let `σ` be a pyramid chart of `(M, S)` at `x` of radius `δ`, and
`Δ ⊆ S` a PL disk inside the open ball. If a ball `W` filling `S₂ ⊇ Δ` meets `M` only in `Δ` and
`M ∪ W` is a PL ball, then `M` is a PL ball. -/
theorem IsPyramidChart.exists_plHomeo (hσ : IsPyramidChart M S x δ σ) (hMp : IsPolyhedralSet M)
    (dΔ : PLHomeo Δ (closedDisk 2)) (hΔS : Δ ⊆ S) (hΔb : Δ ⊆ ball x δ)
    (hB : Nonempty (PLHomeo (M ∪ W) (closedDisk 3))) (hW : IsPLBallFilling 3 S₂ W)
    (hΔ₂ : Δ ⊆ S₂) (hMW : M ∩ W ⊆ Δ) : Nonempty (PLHomeo M (closedDisk 3)) := by
  have hfr : frontier (closedDisk 2) ⊆ ∅ ∪ diskBoundary 2 := by
    rw [frontier_closedDisk, empty_union]
  obtain ⟨C⟩ := hσ.nonempty_localCollar (dΔ := dΔ) hMp hΔS
    (isConvexPolyhedron_closedDisk 2).isPolyhedralSet (isCompact_closedDisk 2) subset_rfl
    (fun y _ => hΔb (Subtype.prop _)) hfr
  exact C.exists_plHomeo hB hW hΔ₂ hMW

/-- **Small disks cancel.** At a point `x` of the polyhedral PL 2-sphere `S = frontier M` (a limit
of interior points of `M`), for all small `δ`: every PL disk `Δ ⊆ S` inside the open ball of
radius `δ` about `x` along which a ball `W` is attached to `M` (`M ∩ W ⊆ Δ ⊆ frontier W`, `M ∪ W` a
PL ball) can be cancelled: `M` is a PL ball. -/
theorem eventually_cancel {M S : Set (Fin 3 → ℝ)} (hMp : IsPolyhedralSet M)
    (hMS : frontier M = S) (hS : IsLocallyPlanar S) (hSp : IsPolyhedralSet S) (hSc : IsCompact S)
    {x : Fin 3 → ℝ} (hx : x ∈ S) (hxi : x ∈ closure (interior M)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {W Δ S₂ : Set (Fin 3 → ℝ)} (_ : PLHomeo Δ (closedDisk 2)),
      Δ ⊆ S → Δ ⊆ ball x δ → Nonempty (PLHomeo (M ∪ W) (closedDisk 3)) →
        IsPLBallFilling 3 S₂ W → Δ ⊆ S₂ → M ∩ W ⊆ Δ → Nonempty (PLHomeo M (closedDisk 3)) := by
  filter_upwards [eventually_isPyramidChart hMp hMS hS hSp hSc hx hxi] with δ ⟨σ, hσ⟩
  intro W Δ S₂ dΔ hΔS hΔb hB hW hΔ₂ hMW
  exact hσ.exists_plHomeo hMp dΔ hΔS hΔb hB hW hΔ₂ hMW

end SingleChart

end FCT.Geometry
