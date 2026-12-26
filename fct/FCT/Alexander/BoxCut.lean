module

public import FCT.Alexander.LocalSide
public import FCT.Alexander.CompressionSide
public import FCT.Alexander.Stack
public import FCT.Alexander.RimRun

/-!
# Box excision at a cone point

Part of the box-cut plan for the thin fillings of the saddle case of the native Alexander theorem
(PLAN §5.2 W3, step 10). Let `S ⊆ ℝ³` be a set that, inside a small sup-norm cube
`closedBall z δ` about one of its points `z`, is the cone from `z` over its trace `L` on the cube
boundary. Cut the cube out and close the hole by a PL disk `D` of the cube boundary with rim `L`:
if the resulting set `(S \ ball z δ) ∪ D` bounds a ball missing a point of the open cube, then
`S` bounds the union of that ball and the cone from `z` over `D`.

* **Cones over disks of the cube boundary fill their boundary**
  (`isPLBallFilling_cone_of_subset_diskBoundary`, `isPLBallFilling_cone_sphere`): the cone from
  the centre over a PL disk `D` of the cube boundary fills `D` together with the cone over the rim
  of `D`. The ball is `nonempty_plHomeo_cone_of_subset_diskBoundary`
  (`FCT.Alexander.LocalSide`); the frontier is read off the pyramid through the radial extension
  of a standard-disk map (`isStandardDisk`), by invariance of domain.
* **Balls missing a point of a cube they do not meet the boundary of**
  (`IsPLBallFilling.disjoint_ball`): if the frontier of a filling misses the open cube and the
  filling misses one of its points, it misses the whole open cube (the open cube is connected).
* **Box excision** (`IsPLBallFilling.boxExcision`): the gluing along the disk `D`
  (`IsPLBallFilling.union`, which accepts any PL disk, planar or not).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Cones over disks of the cube boundary -/

section Cone

/-- **The cone from the centre over a PL disk of the cube boundary fills the disk together with
the cone over its rim.** -/
theorem isPLBallFilling_cone_of_subset_diskBoundary {D : Set (Fin 3 → ℝ)}
    (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ diskBoundary 3) :
    IsPLBallFilling 3 (D ∪ insert 0 (convexJoin ℝ {0} (chartRim d)))
      (insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} D)) := by
  obtain ⟨H, hH, hHr⟩ := isStandardDisk d hD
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
  have hF := isPLOn_radialExtend hC (by rw [hfr]; exact hf)
  have hG := isPLOn_radialExtend hC (by rw [hfr]; exact hg)
  -- the face map on the disk and on its rim
  have htop : ∀ z ∈ D, f z ∈ FCT.Geometry.prism {1} (closedDisk 2) := fun z hz => by
    rw [hfH ⟨z, hD hz⟩]
    exact (hH ⟨z, hD hz⟩).2 hz
  have hrim : ∀ z ∈ D, (f z ∈ FCT.Geometry.prism {1} (diskBoundary 2) ↔ z ∈ chartRim d) :=
    fun z hz => by
      rw [hfH ⟨z, hD hz⟩]
      exact hHr ⟨z, hD hz⟩
  have hsm : ∀ z ∈ D, ∀ s : ℝ, 0 ≤ s → radialExtend (closedDisk 3) f (s • z) = s • f z :=
    fun z hz s hs => radialExtend_smul_of_mem_frontier hC f (by rw [hfr]; exact hD hz) hs
  have hFmap : MapsTo (radialExtend (closedDisk 3) f) (insert 0 (convexJoin ℝ {0} D))
      (pyramid 2) := by
    rw [← insert_convexJoin_topFace]
    intro w hw
    rw [mem_insert_convexJoin_zero] at hw ⊢
    rcases hw with rfl | ⟨z, hz, s, hs, rfl⟩
    · exact Or.inl radialExtend_zero
    · exact Or.inr ⟨f z, htop z hz, s, hs, hsm z hz s hs.1⟩
  have hGmap : MapsTo (radialExtend (closedDisk 3) g) (pyramid 2)
      (insert 0 (convexJoin ℝ {0} D)) := by
    rw [← insert_convexJoin_topFace]
    intro w hw
    rw [mem_insert_convexJoin_zero] at hw ⊢
    rcases hw with rfl | ⟨u, hu, s, hs, rfl⟩
    · exact Or.inl radialExtend_zero
    · right
      have hub := topFace_subset_diskBoundary hu
      refine ⟨g u, ?_, s, hs, radialExtend_smul_of_mem_frontier hC g (by rw [hfr]; exact hub) hs.1⟩
      rw [hgH ⟨u, hub⟩]
      refine (hH _).1 ?_
      rw [Homeomorph.apply_symm_apply]
      exact hu
  let Ψ : PLHomeo (insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} D)) (pyramid 2) :=
    PLHomeo.ofIsPLOn _ _ (hF.mono (subset_univ _)) (hG.mono (subset_univ _)) hFmap hGmap
      (fun w _ => radialExtend_radialExtend hC hC hfm hgf w)
      (fun w _ => radialExtend_radialExtend hC hC hgm hfg w)
  obtain ⟨-, Φ, -⟩ := (isSolidPolytope_pyramid (n := 2)).isPLBallFilling
  have hK := (Ψ.trans Φ).isPLBallFilling_frontier
  have hKc : IsClosed (insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} D)) :=
    ((Ψ.trans Φ).isCompact (isCompact_closedDisk 3)).isClosed
  -- the frontier, read off the pyramid
  have hmemfr : ∀ w (hw : w ∈ insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} D)),
      (w ∈ frontier (insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} D)) ↔
        radialExtend (closedDisk 3) f w ∈ frontier (pyramid 2)) := fun w hw =>
    (Ψ.coe_apply_mem_frontier_iff ⟨w, hw⟩).symm
  have htail : ∀ (s : ℝ) (v : Fin 3 → ℝ), Fin.tail (s • v) = s • Fin.tail v := fun _ _ => rfl
  convert hK using 1
  ext w
  constructor
  · intro hw
    have hwK : w ∈ insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} D) := by
      rcases hw with hw | hw
      · exact mem_insert_convexJoin_zero.2 (Or.inr ⟨w, hw, 1, ⟨zero_le_one, le_rfl⟩, (one_smul _ _).symm⟩)
      · rw [mem_insert_convexJoin_zero] at hw ⊢
        rcases hw with rfl | ⟨z, hz, s, hs, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨z, chartRim_subset d hz, s, hs, rfl⟩
    rw [hmemfr w hwK, frontier_pyramid]
    refine ⟨hFmap hwK, ?_⟩
    rcases hw with hw | hw
    · left
      have := hsm w hw 1 zero_le_one
      rw [one_smul, one_smul] at this
      rw [this]
      exact (htop w hw).1
    · rw [mem_insert_convexJoin_zero] at hw
      rcases hw with rfl | ⟨z, hz, s, hs, rfl⟩
      · right
        rw [radialExtend_zero, show Fin.tail (0 : Fin 3 → ℝ) = 0 from rfl]
        simp
      · right
        have hzD := chartRim_subset d hz
        obtain ⟨h0, h1⟩ := (hrim z hzD).2 hz
        rw [hsm z hzD s hs.1, htail, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        have h1' : ‖Fin.tail (f z)‖ = 1 := mem_sphere_zero_iff_norm.1 h1
        rw [h1', mul_one]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mem_singleton_iff.1 h0, mul_one]
  · intro hw
    have hwK := hKc.frontier_subset hw
    rw [hmemfr w hwK, frontier_pyramid] at hw
    obtain ⟨-, hw⟩ := hw
    rcases mem_insert_convexJoin_zero.1 hwK with rfl | ⟨z, hz, s, hs, rfl⟩
    · exact Or.inr (mem_insert _ _)
    · rw [hsm z hz s hs.1] at hw
      obtain ⟨h0, h1⟩ := htop z hz
      have h0' : f z 0 = 1 := mem_singleton_iff.1 h0
      have e0 : (s • f z) 0 = s := by simp [h0']
      rw [e0, htail, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hw
      rcases hw with rfl | hw
      · left
        rw [one_smul]
        exact hz
      · rcases hs.1.eq_or_lt with rfl | hs0
        · right
          rw [zero_smul]
          exact mem_insert _ _
        · right
          have hn : ‖Fin.tail (f z)‖ = 1 := by
            have := hw.trans (mul_one s).symm
            exact mul_left_cancel₀ hs0.ne' this
          have hzr := (hrim z hz).1 ⟨h0, mem_sphere_zero_iff_norm.2 hn⟩
          exact mem_insert_convexJoin_zero.2 (Or.inr ⟨z, hzr, s, hs, rfl⟩)

/-- **The cone from the centre of a small cube over a PL disk of its boundary fills the disk
together with the cone over its rim.** -/
theorem isPLBallFilling_cone_sphere {x : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ) {D : Set (Fin 3 → ℝ)}
    (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ sphere x δ) :
    IsPLBallFilling 3 (D ∪ insert x (convexJoin ℝ {x} (chartRim d)))
      (insert x (convexJoin ℝ {x} D)) := by
  set e := cubeChart x hδ.ne'
  have hD' : e '' D ⊆ diskBoundary 3 := by
    rw [← image_cubeChart_sphere x hδ]
    exact image_mono hD
  have h := (isPLBallFilling_cone_of_subset_diskBoundary
    ((PLHomeo.ofContinuousAffineEquiv e D).symm.trans d) hD').image e.symm
  rw [chartRim_ofContinuousAffineEquiv_trans, ← image_cubeChart_cone, ← image_cubeChart_cone,
    ← image_union, image_image, image_image] at h
  have hid : (fun y => e.symm (e y)) = id := funext fun y => e.symm_apply_apply y
  rwa [hid, image_id, image_id] at h

/-- The cone from the centre of a cube over a subset of its boundary lies in the cube. -/
theorem insert_convexJoin_subset_closedBall {x : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {D : Set (Fin 3 → ℝ)} (hD : D ⊆ sphere x δ) :
    insert x (convexJoin ℝ {x} D) ⊆ closedBall x δ := by
  refine insert_subset (mem_closedBall_self hδ) fun y hy => ?_
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_convexJoin_singleton_iff.1 hy
  exact convex_closedBall x δ (mem_closedBall_self hδ) (sphere_subset_closedBall (hD hr))
    (by linarith [hs.2]) hs.1 (by ring)

/-- The cone from the centre of a cube over a subset `D` of its boundary meets the boundary only
in `D`. -/
theorem insert_convexJoin_inter_sphere_subset {x : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {D : Set (Fin 3 → ℝ)} (hD : D ⊆ sphere x δ) :
    insert x (convexJoin ℝ {x} D) ∩ sphere x δ ⊆ D := by
  rintro y ⟨hy, hys⟩
  rcases hy with rfl | hy
  · rw [mem_sphere, dist_self] at hys
    exact absurd hys hδ.ne
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_convexJoin_singleton_iff.1 hy
  have hrs : dist r x = δ := hD hr
  rw [mem_sphere, dist_eq_norm] at hys
  rw [dist_eq_norm] at hrs
  have e : (1 - s) • x + s • r - x = s • (r - x) := by module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hrs] at hys
  have hs1 : s = 1 := by
    have := hys.trans (one_mul δ).symm
    exact mul_right_cancel₀ hδ.ne' this
  rw [hs1, sub_self, zero_smul, one_smul, zero_add]
  exact hr

end Cone

/-! ### Box excision -/

section Excision

/-- **A ball whose frontier misses an open cube, and which misses one of its points, misses the
whole open cube.** -/
theorem IsPLBallFilling.disjoint_ball {S B : Set (Fin 3 → ℝ)} (h : IsPLBallFilling 3 S B)
    {z : Fin 3 → ℝ} {δ : ℝ} (hS : ∀ y ∈ ball z δ, y ∉ S) (hout : ∃ y ∈ ball z δ, y ∉ B) :
    ∀ y ∈ ball z δ, y ∉ B := by
  rcases h.subset_or_subset (convex_ball z δ).isPreconnected hS with h' | h'
  · obtain ⟨y, hy, hyB⟩ := hout
    exact absurd (interior_subset (h' hy)) hyB
  · exact fun y hy => h' hy

/-- **Box excision at a cone point.** Let `S ⊆ ℝ³` be, inside the sup-norm cube `closedBall z δ`,
the cone from `z` over the rim of a PL disk `D` of the cube boundary, and let `D` meet `S` only in
its rim. If the set `(S \ ball z δ) ∪ D`, obtained by cutting out the open cube and closing the
hole by `D`, bounds a ball `B` missing some point of the open cube, then `S` bounds the union of
`B` and the cone from `z` over `D`. The gluing is along the disk `D`, which need not be planar
(`IsPLBallFilling.union`). -/
theorem IsPLBallFilling.boxExcision {S D B : Set (Fin 3 → ℝ)} {z : Fin 3 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ sphere z δ)
    (hcone : S ∩ closedBall z δ = insert z (convexJoin ℝ {z} (chartRim d)))
    (hDS : D ∩ S ⊆ chartRim d) (hB : IsPLBallFilling 3 ((S \ ball z δ) ∪ D) B)
    (hout : ∃ y ∈ ball z δ, y ∉ B) :
    IsPLBallFilling 3 S (B ∪ insert z (convexJoin ℝ {z} D)) := by
  have hK := isPLBallFilling_cone_sphere hδ d hD
  have hDb : ∀ y ∈ D, y ∉ ball z δ := fun y hy hyb =>
    (ne_of_lt (mem_ball.1 hyb)) (mem_sphere.1 (hD hy))
  have hmiss := hB.disjoint_ball (fun y hy hyS => by
    rcases hyS with ⟨-, hyb⟩ | hyD
    · exact hyb hy
    · exact hDb y hyD hy) hout
  have hBK : B ∩ insert z (convexJoin ℝ {z} D) = D := by
    refine Subset.antisymm (fun y ⟨hyB, hyK⟩ => ?_) fun y hy =>
      ⟨hB.subset (Or.inr hy), hK.subset (Or.inl hy)⟩
    have hyc := insert_convexJoin_subset_closedBall hδ.le hD hyK
    have hys : y ∈ sphere z δ := by
      rw [mem_sphere]
      rw [mem_closedBall] at hyc
      refine le_antisymm hyc (not_lt.1 fun hlt => hmiss y (mem_ball.2 hlt) hyB)
    exact insert_convexJoin_inter_sphere_subset hδ hD ⟨hyK, hys⟩
  have hrimS : chartRim d ⊆ S := fun y hy => by
    have : y ∈ insert z (convexJoin ℝ {z} (chartRim d)) :=
      Or.inr (mem_convexJoin_singleton_iff.2 ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by
        rw [sub_self, zero_smul, one_smul, zero_add]⟩)
    rw [← hcone] at this
    exact this.1
  have hU := hB.union hK d (fun _ hy => Or.inr hy) (fun _ hy => Or.inl hy) hBK
  convert hU using 1
  ext y
  simp only [mem_union, Set.mem_sdiff]
  constructor
  · intro hyS
    by_cases hyc : y ∈ closedBall z δ
    · have hyK : y ∈ insert z (convexJoin ℝ {z} (chartRim d)) := hcone ▸ ⟨hyS, hyc⟩
      exact ⟨Or.inr (Or.inr hyK), fun ⟨hyD, hyr⟩ => hyr (hDS ⟨hyD, hyS⟩)⟩
    · refine ⟨Or.inl (Or.inl ⟨hyS, fun hyb => hyc (ball_subset_closedBall hyb)⟩), fun h' =>
        hyc (sphere_subset_closedBall (hD h'.1))⟩
  · rintro ⟨(⟨hyS, -⟩ | hyD) | hyD | hyK, hn⟩
    · exact hyS
    · exact hrimS (not_not.1 fun hr => hn ⟨hyD, hr⟩)
    · exact hrimS (not_not.1 fun hr => hn ⟨hyD, hr⟩)
    · rw [← hcone] at hyK
      exact hyK.1

end Excision

/-! ### Gluing along part of a level -/

section Level

/-- **Gluing two balls along a disk of a level.** Let `B₁` fill `S₁` below the level `c` and
`B₂` fill `S₂` above it, and let `{c} × E` be a planar disk (filling the polygon `C`) contained in
both spheres, with `S₁` meeting the level only in it. Then `B₁ ∪ B₂` fills the union of the two
spheres with the open disk `{c} × (E \ C)` removed. `S₂` may meet the level in more than `E`; this
is the gluing of a walled stack below a level onto a full stack above it
(`IsPLBallFilling.stack_union` is the case where both meet the level in `E`). -/
theorem IsPLBallFilling.union_level {S₁ S₂ B₁ B₂ : Set (Fin 3 → ℝ)} {C E : Set (Fin 2 → ℝ)}
    {c : ℝ} (h₁ : IsPLBallFilling 3 S₁ B₁) (h₂ : IsPLBallFilling 3 S₂ B₂)
    (hE : IsPLBallFilling 2 C E) (hS₁ : ∀ x ∈ S₁, x 0 ≤ c) (hS₂ : ∀ x ∈ S₂, c ≤ x 0)
    (hlev : ∀ x ∈ S₁, x 0 = c → x ∈ FCT.Geometry.prism {c} E)
    (hE₁ : FCT.Geometry.prism {c} E ⊆ S₁) (hE₂ : FCT.Geometry.prism {c} E ⊆ S₂) :
    IsPLBallFilling 3 ((S₁ ∪ S₂) \ FCT.Geometry.prism {c} (E \ C)) (B₁ ∪ B₂) := by
  have hCE : C ⊆ E := hE.frontier_eq ▸ hE.isCompact.isClosed.frontier_subset
  have hB₁ := h₁.le_of_forall_le hS₁
  have hB₂ := h₂.ge_of_forall_ge hS₂
  have hinter : B₁ ∩ B₂ = FCT.Geometry.prism {c} E := by
    refine Subset.antisymm (fun x ⟨hx₁, hx₂⟩ => ?_) fun x hx =>
      ⟨h₁.subset (hE₁ hx), h₂.subset (hE₂ hx)⟩
    have hxc : x 0 = c := le_antisymm (hB₁ x hx₁) (hB₂ x hx₂)
    exact hlev x (h₁.mem_of_le hB₁ hx₁ hxc) hxc
  obtain ⟨-, Φ, hΦ⟩ := hE
  have hU := h₁.union h₂ ((PLHomeo.levelPrism c E).trans Φ) hE₁ hE₂ hinter
  rw [chartRim_levelPrism c Φ hΦ hCE] at hU
  convert hU using 2
  ext x
  simp only [Set.mem_sdiff, mem_prism, mem_singleton_iff]
  tauto

end Level

/-! ### Several runs at one point -/

section Pinch

/-- The **merged loop** of the bottom of a stack over an interval `[α, β]` of indices: the
vertices `α, …, β` at height `a`, closed up through the pinch point `q`. -/
def stackLoop (P w : ℕ → Fin 2 → ℝ) (a : ℝ) (q : Fin 2 → ℝ) (α β : ℕ) : List (Fin 2 → ℝ) :=
  (List.range' α (β + 1 - α)).map (stackVertex P w a) ++ [q]

/-- With one run `k, …, n - 1` at the end, the merged loop over `[0, k - 1]` is the merged
polygon `stackPolygon (k + 1)` of `StackRunThinFilling`. -/
theorem stackLoop_zero_eq_stackPolygon (P w : ℕ → Fin 2 → ℝ) (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    stackLoop P w a (stackVertex P w a k) 0 (k - 1) = stackPolygon (k + 1) P w a := by
  rw [stackLoop, stackPolygon, show k - 1 + 1 - 0 = k by omega, ← List.range_eq_range',
    List.range_succ, List.map_append, List.map_singleton]

/-- **The thin filling of a stack pinched at one point** (named Prop). A planar stack whose
polygons are simple at all heights in `(a, b]` has a bottom polygon that visits the point `q` in
several cyclic runs: the vertices off `q` are exactly those in the index intervals
`[α m, β m]` (`m < r`), which are ordered and separated by vertices at `q`, and the last vertex is
at `q`. Each interval gives a merged loop through `q` (`stackLoop`), assumed simple. Then the
stack bounds a ball over some thin slab `[a, s]`, capped above by the filling of the level-`s`
polygon and below by the union of fillings of the merged loops, whenever these fillings meet
pairwise only in `q`.

This is the general form of the box-cut statement (`IsPLBallFilling.boxExcision`): near `(a, q)`
the side of the stack is a cone, and outside a small box the stack splits into walled stacks, one
per loop, simple at every height. The one-run case is `StackRunThinFilling`
(`stackRunThinFilling_of_stackPinchThinFilling`); the case of several caps touching at the vertex
(`RimTouchFillingZero`) has one run per cap. It is a statement about planar stacks only, not of the
form "true given `BallFilling 3`". -/
def StackPinchThinFilling : Prop :=
  ∀ (n : ℕ) (P w : ℕ → Fin 2 → ℝ) (a b : ℝ) (q : Fin 2 → ℝ) (r : ℕ) (α β : ℕ → ℕ),
    0 < n → a < b → IsStackPlanar n P w →
    (∀ t ∈ Ioc a b, IsSimplePolygon (stackPolygon n P w t)) →
    stackVertex P w a (n - 1) = q →
    (∀ m < r, α m ≤ β m ∧ β m + 1 < n) →
    (∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m') →
    (∀ i < n, (stackVertex P w a i ≠ q ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) →
    (∀ m < r, IsSimplePolygon (stackLoop P w a q (α m) (β m))) →
    ∃ s ∈ Ioc a b, ∀ (D : ℕ → Set (Fin 2 → ℝ)) (Ds : Set (Fin 2 → ℝ)),
      (∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w a q (α m) (β m))) (D m)) →
      (∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {q}) →
      IsPLBallFilling 2 (polygonSet (stackPolygon n P w s)) Ds →
      ∃ B, IsPLBallFilling 3 (stackSphere n P w a s (⋃ m < r, D m) Ds) B

/-- **One run is a special pinch**: `StackRunThinFilling` is the case `r = 1` of
`StackPinchThinFilling`, with the interval `[0, k - 1]` and `q` the common vertex of the run. -/
theorem stackRunThinFilling_of_stackPinchThinFilling (h : StackPinchThinFilling) :
    StackRunThinFilling := by
  intro n k P w a b hkn hab hpl hsimple hrun hmerged
  have hk1 : 1 ≤ k := by
    have := hmerged.three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  set q := stackVertex P w a k with hq
  have hloop := stackLoop_zero_eq_stackPolygon P w a hk1
  have hne : ∀ i < k, stackVertex P w a i ≠ q := fun i hi he =>
    absurd (List.inj_on_of_nodup_map hmerged.nodup (List.mem_range.2 (by omega))
      (List.mem_range.2 (by omega)) he) (by omega)
  obtain ⟨s, hs, hfill⟩ := h n P w a b q 1 (fun _ => 0) (fun _ => k - 1) (by omega) hab hpl
    hsimple (hrun (n - 1) (by omega) (by omega)) (fun _ _ => ⟨by omega, by omega⟩)
    (fun _ _ _ _ hmm => by omega)
    (fun i hi => ⟨fun hiq => ⟨0, one_pos, Nat.zero_le _, by
        by_contra hik
        exact hiq (hrun i (by omega) hi)⟩,
      fun ⟨_, _, _, hik⟩ => hne i (by omega)⟩)
    (fun _ _ => hloop ▸ hmerged)
  refine ⟨s, hs, fun D Ds hD hDs => ?_⟩
  have hU : (⋃ m < 1, (fun _ : ℕ => D) m) = D := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨0, one_pos, hx⟩⟩
  have := hfill (fun _ => D) Ds (fun _ _ => hloop ▸ hD) (fun m hm m' hm' hmm => by omega) hDs
  rwa [hU] at this

end Pinch

end FCT.Geometry
