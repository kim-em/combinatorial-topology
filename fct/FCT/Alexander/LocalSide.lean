module

public import FCT.Alexander.LocalLink
public import FCT.Alexander.SphereCut

/-!
# The local side of a polyhedral region at a boundary point

Let `M ⊆ ℝ³` be a polyhedral set whose frontier `S` is a compact, locally planar polyhedral set
(e.g. a PL 2-sphere), and `x ∈ S` a point in the closure of the interior of `M`. Then for every
small `δ > 0` the trace `M ∩ sphere x δ` of `M` on the boundary of the cube of radius `δ` about `x`
is a PL disk whose rim is the link `S ∩ sphere x δ`, and `M ∩ closedBall x δ` is the cone from `x`
over it, a PL ball (`eventually_local_side`, `PLHomeo.eventually_local_side`). This is step C of
the collar plan for the cancellation lemma of the native Alexander theorem (PLAN §5.2 W3, step 10;
Hatcher, *Notes on Basic 3-Manifold Topology*, Lemma 1.3; Rourke–Sanderson, *Introduction to
Piecewise-Linear Topology*, Ch. 1–3).

* **Cones over disks in a cube boundary are balls** (`nonempty_plHomeo_cone_of_subset_diskBoundary`,
  `nonempty_plHomeo_cone_sphere`): a PL disk `D` of the cube boundary is standard (`isStandardDisk`:
  a bi-PL self-map of the cube boundary carries it onto the top face); the radial extension of
  that self-map (`radialExtend`, which commutes with scaling, `radialExtend_smul_of_mem_frontier`)
  carries the cone over `D` onto the cone over the top face, which is the solid pyramid
  (`insert_convexJoin_topFace`).
* **The two sides** (`eventually_local_side`): the link is a PL circle in the small cube boundary
  (`IsLocallyPlanar.eventually_link_plHomeo`), so it cuts the cube boundary into two PL disks
  (`PLHomeo.hasDiskCut`; the missing point is a radial push of an interior point of `M`, interior by
  `IsLocalCone.mem_interior`). The open part of each disk is connected and misses the frontier of
  `M`, so it lies in the interior of `M` or outside `M`; the disk containing the pushed interior
  point is inside, and the other is outside, since otherwise the whole cube would lie in `M` and
  `x` would be interior.
* **The local ball** (`eventually_local_ball`): the lateral surface `S ∩ closedBall x δ` is the cone
  over the link, a PL disk (`lateralChart`, `exists_plHomeo_cone_rim_sphere`) whose rim is the
  link; it meets the outer disk `D = M ∩ sphere x δ` exactly in the link, and `D ∪ (S ∩
  closedBall x δ)` is the frontier of the ball `M ∩ closedBall x δ` (`IsPLBallFilling`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Radial extensions commute with scaling -/

theorem radialExtend_smul_of_mem_frontier {ι κ : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (hC : IsPLConvexBody C) (f : (ι → ℝ) → κ → ℝ) {y : ι → ℝ} (hy : y ∈ frontier C) {s : ℝ}
    (hs : 0 ≤ s) : radialExtend C f (s • y) = s • f y := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_smul, zero_smul, radialExtend_zero]
  · have hg : gauge C (s • y) = s := by
      rw [gauge_smul_of_nonneg hs.le, hC.gauge_eq_one_iff.2 hy, smul_eq_mul, mul_one]
    rw [radialExtend, hg, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-! ### Cones from the origin -/

theorem mem_insert_convexJoin_zero {m : ℕ} {A : Set (Fin m → ℝ)} {w : Fin m → ℝ} :
    w ∈ insert (0 : Fin m → ℝ) (convexJoin ℝ {0} A) ↔
      w = 0 ∨ ∃ z ∈ A, ∃ s ∈ Icc (0 : ℝ) 1, w = s • z := by
  rw [mem_insert_iff, mem_convexJoin_singleton_iff]
  simp only [smul_zero, zero_add]

/-- The cone from the origin over the top face of the cube is the solid pyramid. -/
theorem insert_convexJoin_topFace :
    insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} (FCT.Geometry.prism {1} (closedDisk 2))) =
      pyramid 2 := by
  ext w
  rw [mem_insert_convexJoin_zero]
  constructor
  · rintro (rfl | ⟨z, ⟨hz0, hzt⟩, s, hs, rfl⟩)
    · refine ⟨by simp, ?_⟩
      simp only [Pi.zero_apply]
      exact le_of_eq (by rw [norm_eq_zero]; rfl)
    · have hz0' : z 0 = 1 := hz0
      have hzt' : ‖Fin.tail z‖ ≤ 1 := by
        simpa [closedDisk, mem_closedBall_zero_iff] using hzt
      have htail : Fin.tail (s • z) = s • Fin.tail z := rfl
      refine ⟨?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, hz0', mul_one]
        exact hs.2
      · rw [htail, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        simp only [Pi.smul_apply, smul_eq_mul, hz0', mul_one]
        nlinarith [hs.1]
  · rintro ⟨hw0, hwt⟩
    rcases ((norm_nonneg _).trans hwt).eq_or_lt with h | h
    · left
      have ht : Fin.tail w = 0 := norm_le_zero_iff.1 (h ▸ hwt)
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h.symm
      · exact congrFun ht j
    · right
      refine ⟨(w 0)⁻¹ • w, ⟨?_, ?_⟩, w 0, ⟨h.le, hw0⟩, ?_⟩
      · change ((w 0)⁻¹ • w) 0 = 1
        simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h.ne']
      · have htail : Fin.tail ((w 0)⁻¹ • w) = (w 0)⁻¹ • Fin.tail w := rfl
        rw [closedDisk, mem_closedBall_zero_iff, htail, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h, mul_one]
        exact hwt
      · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- **The cone from the centre over a PL disk of the cube boundary is a PL ball.** -/
theorem nonempty_plHomeo_cone_of_subset_diskBoundary {D : Set (Fin 3 → ℝ)}
    (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ diskBoundary 3) :
    Nonempty (PLHomeo (insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} D)) (closedDisk 3)) := by
  obtain ⟨H, hH, -⟩ := isStandardDisk d hD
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
  have hFmap : MapsTo (radialExtend (closedDisk 3) f) (insert 0 (convexJoin ℝ {0} D))
      (pyramid 2) := by
    rw [← insert_convexJoin_topFace]
    intro w hw
    rw [mem_insert_convexJoin_zero] at hw ⊢
    rcases hw with rfl | ⟨z, hz, s, hs, rfl⟩
    · exact Or.inl radialExtend_zero
    · right
      have hzb := hD hz
      refine ⟨f z, ?_, s, hs, radialExtend_smul_of_mem_frontier hC f (by rw [hfr]; exact hzb) hs.1⟩
      rw [hfH ⟨z, hzb⟩]
      exact (hH ⟨z, hzb⟩).2 hz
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
  obtain ⟨-, Φ, -⟩ := (isSolidPolytope_pyramid (n := 2)).isPLBallFilling
  exact ⟨(PLHomeo.ofIsPLOn _ _ (hF.mono (subset_univ _)) (hG.mono (subset_univ _)) hFmap hGmap
    (fun w _ => radialExtend_radialExtend hC hC hfm hgf w)
    (fun w _ => radialExtend_radialExtend hC hC hgm hfg w)).trans Φ⟩

/-! ### The affine chart of a small cube -/

/-- The affine chart `y ↦ δ⁻¹ • (y - x)` carrying the cube of radius `δ` about `x` onto the unit
cube. -/
noncomputable def cubeChart (x : Fin 3 → ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
  (ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-x)).trans
    (LinearEquiv.smulOfNeZero ℝ (Fin 3 → ℝ) δ⁻¹ (inv_ne_zero hδ)).toContinuousLinearEquiv.toContinuousAffineEquiv

theorem cubeChart_apply (x : Fin 3 → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (y : Fin 3 → ℝ) :
    cubeChart x hδ y = δ⁻¹ • (y - x) := by
  change δ⁻¹ • (-x + y) = δ⁻¹ • (y - x)
  rw [neg_add_eq_sub]

theorem image_eq_of_forall_mem_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (e : E ≃ᴬ[ℝ] E) {A B : Set E} (h : ∀ y, e y ∈ B ↔ y ∈ A) : e '' A = B := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).2 hy
  · intro hz
    exact ⟨e.symm z, (h _).1 (by rwa [ContinuousAffineEquiv.apply_symm_apply]),
      ContinuousAffineEquiv.apply_symm_apply e z⟩

theorem image_cubeChart_sphere (x : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    cubeChart x hδ.ne' '' sphere x δ = diskBoundary 3 := by
  refine image_eq_of_forall_mem_iff _ fun y => ?_
  rw [cubeChart_apply, diskBoundary, mem_sphere_zero_iff_norm, mem_sphere, dist_eq_norm, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hδ, inv_mul_eq_one₀ hδ.ne', eq_comm]

theorem cubeChart_combo (x : Fin 3 → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) (z : Fin 3 → ℝ) :
    cubeChart x hδ ((1 - s) • x + s • z) = s • cubeChart x hδ z := by
  rw [cubeChart_apply, cubeChart_apply, smul_comm s]
  congr 1
  module

theorem image_cubeChart_cone (x : Fin 3 → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (D : Set (Fin 3 → ℝ)) :
    cubeChart x hδ '' insert x (convexJoin ℝ {x} D) =
      insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} (cubeChart x hδ '' D)) := by
  set e := cubeChart x hδ
  have hex : e x = 0 := by rw [cubeChart_apply, sub_self, smul_zero]
  refine image_eq_of_forall_mem_iff e fun y => ?_
  rw [mem_insert_convexJoin_zero, mem_insert_iff, mem_convexJoin_singleton_iff]
  constructor
  · rintro (h | ⟨_, ⟨z, hz, rfl⟩, s, hs, h⟩)
    · exact Or.inl (e.injective (h.trans hex.symm))
    · exact Or.inr ⟨z, hz, s, hs, e.injective (by rw [h, cubeChart_combo])⟩
  · rintro (rfl | ⟨z, hz, s, hs, rfl⟩)
    · exact Or.inl hex
    · exact Or.inr ⟨e z, mem_image_of_mem e hz, s, hs, cubeChart_combo x hδ s z⟩

/-- The boundary of the cube of radius `δ` about `x` is a PL sphere. -/
noncomputable def sphereChart (x : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    PLHomeo (sphere x δ) (diskBoundary 3) :=
  (PLHomeo.ofContinuousAffineEquiv (cubeChart x hδ.ne') _).trans
    (PLHomeo.ofEq (image_cubeChart_sphere x hδ))

/-- **The cone from the centre of a small cube over a PL disk of its boundary is a PL ball.** -/
theorem nonempty_plHomeo_cone_sphere {x : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ) {D : Set (Fin 3 → ℝ)}
    (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ sphere x δ) :
    Nonempty (PLHomeo (insert x (convexJoin ℝ {x} D)) (closedDisk 3)) := by
  set e := cubeChart x hδ.ne'
  have hD' : e '' D ⊆ diskBoundary 3 := by
    rw [← image_cubeChart_sphere x hδ]
    exact image_mono hD
  obtain ⟨Φ⟩ := nonempty_plHomeo_cone_of_subset_diskBoundary
    ((PLHomeo.ofContinuousAffineEquiv e D).symm.trans d) hD'
  exact ⟨((PLHomeo.ofContinuousAffineEquiv e _).trans
    (PLHomeo.ofEq (image_cubeChart_cone x hδ.ne' D))).trans Φ⟩

/-! ### Interior points of local cones -/

/-- Scaling from the apex keeps interior points of a local cone interior. -/
theorem IsLocalCone.mem_interior {M : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {R : ℝ}
    (h : IsLocalCone M x R) {z : Fin 3 → ℝ} (hz : z ∈ interior M) (hzR : ‖z - x‖ < R) {t : ℝ}
    (ht : 0 < t) (htR : t * ‖z - x‖ < R) : x + t • (z - x) ∈ interior M := by
  set U := interior M ∩ {w | ‖w - x‖ < R} ∩ {w | t * ‖w - x‖ < R} with hU
  have hcw : Continuous fun w : Fin 3 → ℝ => ‖w - x‖ := continuous_norm.comp (continuous_id.sub
    continuous_const)
  have hUo : IsOpen U := (isOpen_interior.inter (isOpen_lt hcw continuous_const)).inter
    (isOpen_lt (continuous_const.mul hcw) continuous_const)
  set hom : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w => x + t • (w - x) with hh
  have hho : IsOpenMap hom := by
    have : hom = (Homeomorph.addLeft x) ∘ (Homeomorph.smulOfNeZero t ht.ne') ∘
        (Homeomorph.subRight x) := by
      funext w
      simp [hh]
    rw [this]
    exact (Homeomorph.addLeft x).isOpenMap.comp
      ((Homeomorph.smulOfNeZero t ht.ne').isOpenMap.comp (Homeomorph.subRight x).isOpenMap)
  have hsub : hom '' U ⊆ M := by
    rintro _ ⟨w, ⟨⟨hwM, hwR⟩, hwt⟩, rfl⟩
    refine h (w - x) (le_of_lt hwR) t ht.le ?_ (by rw [add_sub_cancel]; exact interior_subset hwM)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact le_of_lt hwt
  exact interior_maximal hsub (hho U hUo) ⟨z, ⟨⟨hz, hzR⟩, htR⟩, rfl⟩

/-! ### Open parts of disks are connected -/

theorem isPreconnected_sdiff_chartRim {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)) :
    IsPreconnected (D \ chartRim d) := by
  obtain ⟨g, hg, hgd⟩ := d.isPLEquiv.pl_symm
  have hball : D \ chartRim d = g '' ball 0 1 := by
    ext y
    constructor
    · rintro ⟨hy, hyr⟩
      have hz := (d.homeo ⟨y, hy⟩).2
      refine ⟨d.homeo ⟨y, hy⟩, ?_, ?_⟩
      · replace hz : ‖(d.homeo ⟨y, hy⟩ : Fin 2 → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
        rw [mem_ball_zero_iff]
        refine lt_of_le_of_ne hz fun h1 => hyr ⟨hy, ?_⟩
        rw [diskBoundary, mem_sphere_zero_iff_norm]
        exact h1
      · rw [hgd, Homeomorph.symm_apply_apply]
    · rintro ⟨z, hz, rfl⟩
      have hzD : z ∈ closedDisk 2 := ball_subset_closedBall hz
      rw [hgd ⟨z, hzD⟩]
      refine ⟨(d.homeo.symm ⟨z, hzD⟩).2, ?_⟩
      rintro ⟨h, hr⟩
      have : d.homeo ⟨_, h⟩ = ⟨z, hzD⟩ := by
        rw [show (⟨_, h⟩ : D) = d.homeo.symm ⟨z, hzD⟩ from rfl, Homeomorph.apply_symm_apply]
      rw [this, diskBoundary, mem_sphere_zero_iff_norm] at hr
      rw [mem_ball_zero_iff, hr] at hz
      exact lt_irrefl _ hz
  rw [hball]
  exact (convex_ball 0 1).isPreconnected.image g (hg.continuousOn.mono ball_subset_closedBall)

/-! ### The local side -/

/-- **The local side of a polyhedral region.** Let `M ⊆ ℝ³` be polyhedral with frontier `S`, a
compact, locally planar polyhedral set, and `x ∈ S` in the closure of the interior of `M`. For all
small `δ > 0`, `M ∩ sphere x δ` is a PL disk with rim the link `S ∩ sphere x δ`, `M ∩ closedBall x δ`
is the cone from `x` over it, and that cone is a PL ball. -/
theorem eventually_local_side {M S : Set (Fin 3 → ℝ)} (hMp : IsPolyhedralSet M)
    (hMS : frontier M = S) (hS : IsLocallyPlanar S) (hSp : IsPolyhedralSet S) (hSc : IsCompact S)
    {x : Fin 3 → ℝ} (hx : x ∈ S) (hxi : x ∈ closure (interior M)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)),
      M ∩ sphere x δ = D ∧ chartRim d = S ∩ sphere x δ ∧
      M ∩ closedBall x δ = insert x (convexJoin ℝ {x} D) ∧
      Nonempty (PLHomeo (M ∩ closedBall x δ) (closedDisk 3)) := by
  have hMc : IsClosed M := hMp.isClosed
  have hSM : S ⊆ M := hMS ▸ hMc.frontier_subset
  have hxM : x ∈ M := hSM hx
  have hxint : x ∉ interior M := by
    rw [← hMS] at hx
    exact hx.2
  obtain ⟨δ₁, hcone₁, hδ₁⟩ := ((hMp.eventually_cone hxM).and self_mem_nhdsWithin).exists
  filter_upwards [hS.eventually_link_plHomeo hSp hSc hx, Ioo_mem_nhdsGT hδ₁] with δ hlink hδI
  obtain ⟨hδ, hδδ₁⟩ := hδI
  obtain ⟨φ⟩ := hlink.2
  have hcone : IsLocalCone M x δ := hcone₁.mono hδδ₁.le
  set L := S ∩ sphere x δ with hL
  -- a point of the sphere in the interior of `M`
  obtain ⟨y, hyi, hyx⟩ := Metric.mem_closure_iff.1 hxi δ hδ
  have hyx' : y ≠ x := fun h => hxint (h ▸ hyi)
  have hy0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx')
  have hyδ : ‖y - x‖ < δ := by rw [← dist_eq_norm, dist_comm]; exact hyx
  set q := x + (δ / ‖y - x‖) • (y - x) with hq
  have hqi : q ∈ interior M :=
    hcone₁.mem_interior hyi (hyδ.trans hδδ₁) (div_pos hδ hy0)
      (by rw [div_mul_cancel₀ _ hy0.ne']; exact hδδ₁)
  have hqs : q ∈ sphere x δ := by
    rw [mem_sphere, dist_eq_norm, hq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hδ hy0), div_mul_cancel₀ _ hy0.ne']
  have hqL : q ∉ L := fun h => by
    have : q ∈ frontier M := hMS ▸ h.1
    exact this.2 hqi
  -- the disk cut of the small sphere along the link
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hI⟩ :=
    (sphereChart x hδ).hasDiskCut φ inter_subset_right hqs hqL
  have hD₁s : D₁ ⊆ sphere x δ := hU ▸ subset_union_left
  have hD₂s : D₂ ⊆ sphere x δ := hU ▸ subset_union_right
  have hLD₁ : L ⊆ D₁ := h₁ ▸ chartRim_subset d₁
  -- points of the sphere off the link are interior to `M` or outside `M`
  have hoff : sphere x δ \ L ⊆ interior M ∪ Mᶜ := by
    rintro p ⟨hps, hpL⟩
    by_cases hpM : p ∈ M
    · left
      by_contra hpi
      exact hpL ⟨hMS ▸ ⟨subset_closure hpM, hpi⟩, hps⟩
    · exact Or.inr hpM
  have hside : ∀ {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)), chartRim d = L →
      D ⊆ sphere x δ → D \ L ⊆ interior M ∨ D \ L ⊆ Mᶜ := by
    intro D d hd hDs
    rw [← hd]
    refine (isPreconnected_sdiff_chartRim d).subset_or_subset isOpen_interior hMc.isOpen_compl
      (Set.disjoint_left.2 fun p hp hp' => hp' (interior_subset hp)) ?_
    rw [hd]
    exact fun p hp => hoff ⟨hDs hp.1, hp.2⟩
  -- the whole cube cannot lie in `M`
  have hnot : ¬ sphere x δ ⊆ M := by
    intro hsM
    apply hxint
    refine mem_interior.2 ⟨ball x δ, fun w hw => ?_, isOpen_ball, mem_ball_self hδ⟩
    by_cases hwx : w = x
    · exact hwx ▸ hxM
    · have hw0 : 0 < ‖w - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hwx)
      have hwδ : ‖w - x‖ < δ := by rw [← dist_eq_norm]; exact hw
      set p := x + (δ / ‖w - x‖) • (w - x) with hp
      have hpx : ‖p - x‖ = δ := by
        rw [hp, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hw0),
          div_mul_cancel₀ _ hw0.ne']
      have hpM : p ∈ M := hsM (by rw [mem_sphere, dist_eq_norm]; exact hpx)
      have key := hcone (p - x) hpx.le (‖w - x‖ / δ) (div_pos hw0 hδ).le
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hw0 hδ), hpx,
          div_mul_cancel₀ _ hδ.ne']; exact hwδ.le) (by rwa [add_sub_cancel])
      have hpw : x + (‖w - x‖ / δ) • (p - x) = w := by
        rw [hp, add_sub_cancel_left, smul_smul,
          show ‖w - x‖ / δ * (δ / ‖w - x‖) = 1 by field_simp, one_smul, add_sub_cancel]
      rwa [hpw] at key
  -- `q` lies on one of the two disks, whose open part is then interior
  have hq12 : q ∈ D₁ ∪ D₂ := hU ▸ hqs
  have main : ∀ {Da Db : Set (Fin 3 → ℝ)} (da : PLHomeo Da (closedDisk 2))
      (db : PLHomeo Db (closedDisk 2)), chartRim da = L → chartRim db = L → Da ∪ Db = sphere x δ →
      q ∈ Da → M ∩ sphere x δ = Da := by
    intro Da Db da db ha hb hab hqa
    have hDas : Da ⊆ sphere x δ := hab ▸ subset_union_left
    have hDbs : Db ⊆ sphere x δ := hab ▸ subset_union_right
    have hLa : L ⊆ Da := ha ▸ chartRim_subset da
    have ha' : Da \ L ⊆ interior M := by
      rcases hside da ha hDas with h | h
      · exact h
      · exact absurd (interior_subset hqi) (h ⟨hqa, hqL⟩)
    have hb' : Db \ L ⊆ Mᶜ := by
      rcases hside db hb hDbs with h | h
      · exfalso
        refine hnot fun p hp => ?_
        rw [← hab] at hp
        by_cases hpL : p ∈ L
        · exact hSM hpL.1
        · rcases hp with hp | hp
          · exact interior_subset (ha' ⟨hp, hpL⟩)
          · exact interior_subset (h ⟨hp, hpL⟩)
      · exact h
    refine Subset.antisymm (fun p ⟨hpM, hps⟩ => ?_) fun p hp => ⟨?_, hDas hp⟩
    · rw [← hab] at hps
      rcases hps with hp | hp
      · exact hp
      · by_cases hpL : p ∈ L
        · exact hLa hpL
        · exact absurd hpM (hb' ⟨hp, hpL⟩)
    · by_cases hpL : p ∈ L
      · exact hSM hpL.1
      · exact interior_subset (ha' ⟨hp, hpL⟩)
  have hfin : ∀ {Da : Set (Fin 3 → ℝ)} (da : PLHomeo Da (closedDisk 2)), chartRim da = L →
      M ∩ sphere x δ = Da → ∃ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)),
        M ∩ sphere x δ = D ∧ chartRim d = S ∩ sphere x δ ∧
        M ∩ closedBall x δ = insert x (convexJoin ℝ {x} D) ∧
        Nonempty (PLHomeo (M ∩ closedBall x δ) (closedDisk 3)) := by
    intro Da da ha he
    have hcl := hcone.inter_closedBall_eq hδ hxM
    rw [he] at hcl
    refine ⟨Da, da, he, ha, hcl, ?_⟩
    rw [hcl]
    exact nonempty_plHomeo_cone_sphere hδ da (he ▸ inter_subset_right)
  rcases hq12 with hq1 | hq2
  · exact hfin d₁ h₁ (main d₁ d₂ h₁ h₂ hU hq1)
  · exact hfin d₂ h₂ (main d₂ d₁ h₂ h₁ (by rw [union_comm]; exact hU) hq2)

/-- **The local side of a region bounded by a PL 2-sphere.** -/
theorem PLHomeo.eventually_local_side {M S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    (hMp : IsPolyhedralSet M) (hMS : frontier M = S) {x : Fin 3 → ℝ} (hx : x ∈ S)
    (hxi : x ∈ closure (interior M)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)),
      M ∩ sphere x δ = D ∧ chartRim d = S ∩ sphere x δ ∧
      M ∩ closedBall x δ = insert x (convexJoin ℝ {x} D) ∧
      Nonempty (PLHomeo (M ∩ closedBall x δ) (closedDisk 3)) :=
  FCT.Geometry.eventually_local_side hMp hMS (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo)
    φ.isPolyhedralSet_of_diskBoundary.1 φ.isPolyhedralSet_of_diskBoundary.2 hx hxi

/-! ### The trace on the surface is a disk -/

/-- The cone from the origin over the rim of the top face is the lateral surface of the pyramid. -/
theorem insert_convexJoin_topRim :
    insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} (FCT.Geometry.prism {1} (diskBoundary 2))) =
      {w : Fin 3 → ℝ | w 0 ≤ 1 ∧ ‖Fin.tail w‖ = w 0} := by
  ext w
  rw [mem_insert_convexJoin_zero]
  constructor
  · rintro (rfl | ⟨z, ⟨hz0, hzt⟩, s, hs, rfl⟩)
    · refine ⟨by simp, ?_⟩
      simp only [Pi.zero_apply]
      rw [norm_eq_zero]
      rfl
    · have hz0' : z 0 = 1 := hz0
      have hzt' : ‖Fin.tail z‖ = 1 := by
        simpa [diskBoundary, mem_sphere_zero_iff_norm] using hzt
      have htail : Fin.tail (s • z) = s • Fin.tail z := rfl
      refine ⟨?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, hz0', mul_one]
        exact hs.2
      · rw [htail, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hzt']
        simp [hz0']
  · rintro ⟨hw0, hwt⟩
    rcases ((norm_nonneg _).trans hwt.le).eq_or_lt with h | h
    · left
      have ht : Fin.tail w = 0 := norm_le_zero_iff.1 (h ▸ hwt.le)
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h.symm
      · exact congrFun ht j
    · right
      refine ⟨(w 0)⁻¹ • w, ⟨?_, ?_⟩, w 0, ⟨h.le, hw0⟩, ?_⟩
      · change ((w 0)⁻¹ • w) 0 = 1
        simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h.ne']
      · have htail : Fin.tail ((w 0)⁻¹ • w) = (w 0)⁻¹ • Fin.tail w := rfl
        rw [diskBoundary, mem_sphere_zero_iff_norm, htail, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 h), hwt, inv_mul_cancel₀ h.ne']
      · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- The lateral surface of the pyramid is a PL disk (a graph over the square), with rim its top
rim. -/
noncomputable def lateralChart :
    PLHomeo {w : Fin 3 → ℝ | w 0 ≤ 1 ∧ ‖Fin.tail w‖ = w 0} (closedDisk 2) := by
  refine PLHomeo.ofIsPLOn (Fin.tail : (Fin 3 → ℝ) → Fin 2 → ℝ) (fun z => Fin.cons ‖z‖ z)
    ((TauCeti.isPLOn_continuousAffineMap
      (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin 2 → Fin 3)).toContinuousLinearMap.toContinuousAffineMap
        _).congr fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_
  · refine isPLOn_pi_fin fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (isPLOn_norm_fin _).congr fun z _ => by simp
    · exact (isPLOn_apply j _).congr fun z _ => by simp
  · rintro w ⟨hw0, hwt⟩
    rw [closedDisk, mem_closedBall_zero_iff, hwt]
    exact hw0
  · intro z hz
    refine ⟨?_, ?_⟩
    · simpa [closedDisk, mem_closedBall_zero_iff] using hz
    · simp
  · rintro w ⟨-, hwt⟩
    rw [hwt]
    exact Fin.cons_self_tail w
  · intro z _
    exact Fin.tail_cons _ _

/-- **The cone from the centre over the rim of a PL disk of the cube boundary is a PL disk**, with
rim its trace on the cube boundary. -/
theorem exists_plHomeo_cone_rim_of_subset_diskBoundary {D : Set (Fin 3 → ℝ)}
    (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ diskBoundary 3) :
    ∃ e : PLHomeo (insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} (chartRim d))) (closedDisk 2),
      ∀ y, (e.homeo y : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (y : Fin 3 → ℝ) ∈ diskBoundary 3 := by
  obtain ⟨H, -, hH⟩ := isStandardDisk d hD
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
  have hrim : chartRim d ⊆ diskBoundary 3 := (chartRim_subset d).trans hD
  have hFmap : MapsTo (radialExtend (closedDisk 3) f) (insert 0 (convexJoin ℝ {0} (chartRim d)))
      {w : Fin 3 → ℝ | w 0 ≤ 1 ∧ ‖Fin.tail w‖ = w 0} := by
    rw [← insert_convexJoin_topRim]
    intro w hw
    rw [mem_insert_convexJoin_zero] at hw ⊢
    rcases hw with rfl | ⟨z, hz, s, hs, rfl⟩
    · exact Or.inl radialExtend_zero
    · right
      have hzb := hrim hz
      refine ⟨f z, ?_, s, hs, radialExtend_smul_of_mem_frontier hC f (by rw [hfr]; exact hzb) hs.1⟩
      rw [hfH ⟨z, hzb⟩]
      exact (hH ⟨z, hzb⟩).2 hz
  have hGmap : MapsTo (radialExtend (closedDisk 3) g)
      {w : Fin 3 → ℝ | w 0 ≤ 1 ∧ ‖Fin.tail w‖ = w 0} (insert 0 (convexJoin ℝ {0} (chartRim d))) := by
    rw [← insert_convexJoin_topRim]
    intro w hw
    rw [mem_insert_convexJoin_zero] at hw ⊢
    rcases hw with rfl | ⟨u, hu, s, hs, rfl⟩
    · exact Or.inl radialExtend_zero
    · right
      have hub : u ∈ diskBoundary 3 := topFace_subset_diskBoundary ⟨hu.1, sphere_subset_closedBall hu.2⟩
      refine ⟨g u, ?_, s, hs, radialExtend_smul_of_mem_frontier hC g (by rw [hfr]; exact hub) hs.1⟩
      rw [hgH ⟨u, hub⟩]
      refine (hH _).1 ?_
      rw [Homeomorph.apply_symm_apply]
      exact hu
  set Ψ := PLHomeo.ofIsPLOn _ _ (hF.mono (subset_univ _)) (hG.mono (subset_univ _)) hFmap hGmap
    (fun w _ => radialExtend_radialExtend hC hC hfm hgf w)
    (fun w _ => radialExtend_radialExtend hC hC hgm hfg w) with hΨ
  refine ⟨Ψ.trans lateralChart, fun y => ?_⟩
  obtain ⟨y, hy⟩ := y
  change Fin.tail (radialExtend (closedDisk 3) f y) ∈ diskBoundary 2 ↔ y ∈ diskBoundary 3
  rcases (mem_insert_convexJoin_zero.1 hy) with rfl | ⟨z, hz, s, hs, rfl⟩
  · rw [radialExtend_zero]
    have h0 : Fin.tail (0 : Fin 3 → ℝ) = 0 := rfl
    simp [diskBoundary, h0]
  · have hzb := hrim hz
    have hfz : f z ∈ FCT.Geometry.prism {1} (diskBoundary 2) := by
      rw [hfH ⟨z, hzb⟩]
      exact (hH ⟨z, hzb⟩).2 hz
    have htz : ‖Fin.tail (f z)‖ = 1 := by simpa [diskBoundary, mem_sphere_zero_iff_norm] using hfz.2
    have hz1 : ‖z‖ = 1 := by simpa [diskBoundary, mem_sphere_zero_iff_norm] using hzb
    rw [radialExtend_smul_of_mem_frontier hC f (by rw [hfr]; exact hzb) hs.1]
    have htail : Fin.tail (s • f z) = s • Fin.tail (f z) := rfl
    rw [htail, diskBoundary, diskBoundary, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      norm_smul, norm_smul, htz, hz1]

theorem chartRim_ofContinuousAffineEquiv_trans (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ))
    {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)) :
    chartRim ((PLHomeo.ofContinuousAffineEquiv e D).symm.trans d) = e '' chartRim d := by
  ext z
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hr⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    have : (PLHomeo.ofContinuousAffineEquiv e D).homeo.symm ⟨e y, y, hy, rfl⟩ = ⟨y, hy⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    change (d.homeo ((PLHomeo.ofContinuousAffineEquiv e D).homeo.symm ⟨e y, y, hy, rfl⟩) :
      Fin 2 → ℝ) ∈ diskBoundary 2 at hr
    rwa [this] at hr
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    have : (PLHomeo.ofContinuousAffineEquiv e D).homeo.symm ⟨e y, y, hy, rfl⟩ = ⟨y, hy⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    change (d.homeo ((PLHomeo.ofContinuousAffineEquiv e D).homeo.symm ⟨e y, y, hy, rfl⟩) :
      Fin 2 → ℝ) ∈ diskBoundary 2
    rwa [this]

theorem cubeChart_mem_diskBoundary_iff (x : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) (y : Fin 3 → ℝ) :
    cubeChart x hδ.ne' y ∈ diskBoundary 3 ↔ y ∈ sphere x δ := by
  rw [← image_cubeChart_sphere x hδ, (cubeChart x hδ.ne').injective.mem_set_image]

/-- **The cone from the centre of a small cube over the rim of a PL disk of its boundary is a PL
disk**, with rim its trace on the cube boundary. -/
theorem exists_plHomeo_cone_rim_sphere {x : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ sphere x δ) :
    ∃ e : PLHomeo (insert x (convexJoin ℝ {x} (chartRim d))) (closedDisk 2),
      ∀ y, (e.homeo y : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (y : Fin 3 → ℝ) ∈ sphere x δ := by
  set c := cubeChart x hδ.ne'
  have hD' : c '' D ⊆ diskBoundary 3 := by
    rw [← image_cubeChart_sphere x hδ]
    exact image_mono hD
  set d₀ := (PLHomeo.ofContinuousAffineEquiv c D).symm.trans d
  obtain ⟨e₀, he₀⟩ := exists_plHomeo_cone_rim_of_subset_diskBoundary d₀ hD'
  have himg : c '' insert x (convexJoin ℝ {x} (chartRim d)) =
      insert (0 : Fin 3 → ℝ) (convexJoin ℝ {0} (chartRim d₀)) := by
    rw [image_cubeChart_cone, chartRim_ofContinuousAffineEquiv_trans]
  refine ⟨((PLHomeo.ofContinuousAffineEquiv c _).trans (PLHomeo.ofEq himg)).trans e₀,
    fun y => ?_⟩
  rw [← cubeChart_mem_diskBoundary_iff x hδ]
  exact he₀ _

/-- **The local ball.** In the situation of `eventually_local_side`, for all small `δ > 0`: the
trace `D = M ∩ sphere x δ` is a PL disk with rim the link `S ∩ sphere x δ`, the trace
`S ∩ closedBall x δ` is a PL disk with the same rim, the two meet exactly in the link, and
`M ∩ closedBall x δ` is a PL ball filling their union. -/
theorem eventually_local_ball {M S : Set (Fin 3 → ℝ)} (hMp : IsPolyhedralSet M)
    (hMS : frontier M = S) (hS : IsLocallyPlanar S) (hSp : IsPolyhedralSet S) (hSc : IsCompact S)
    {x : Fin 3 → ℝ} (hx : x ∈ S) (hxi : x ∈ closure (interior M)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2))
      (e : PLHomeo (S ∩ closedBall x δ) (closedDisk 2)),
      M ∩ sphere x δ = D ∧ chartRim d = S ∩ sphere x δ ∧ chartRim e = S ∩ sphere x δ ∧
      D ∩ (S ∩ closedBall x δ) = S ∩ sphere x δ ∧
      IsPLBallFilling 3 (D ∪ (S ∩ closedBall x δ)) (M ∩ closedBall x δ) := by
  have hSM : S ⊆ M := hMS ▸ hMp.isClosed.frontier_subset
  filter_upwards [eventually_local_side hMp hMS hS hSp hSc hx hxi,
    hS.eventually_link_plHomeo hSp hSc hx, self_mem_nhdsWithin] with δ hside hlink hδ
  obtain ⟨D, d, hMD, hrim, -, ⟨Φ⟩⟩ := hside
  have hDs : D ⊆ sphere x δ := hMD ▸ inter_subset_right
  obtain ⟨e₀, he₀⟩ := exists_plHomeo_cone_rim_sphere hδ d hDs
  have hScone : S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (chartRim d)) := by
    rw [hlink.1, hrim]
  refine ⟨D, d, (PLHomeo.ofEq hScone).trans e₀, hMD, hrim, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨hy, hr⟩
      exact ⟨hy.1, (he₀ _).1 hr⟩
    · rintro ⟨hyS, hys⟩
      exact ⟨⟨hyS, sphere_subset_closedBall hys⟩, (he₀ _).2 hys⟩
  · rw [← hMD]
    ext y
    constructor
    · rintro ⟨⟨-, hys⟩, hyS, -⟩
      exact ⟨hyS, hys⟩
    · rintro ⟨hyS, hys⟩
      exact ⟨⟨hSM hyS, hys⟩, hyS, sphere_subset_closedBall hys⟩
  · -- the frontier of the local ball
    have hfr : frontier (M ∩ closedBall x δ) = D ∪ (S ∩ closedBall x δ) := by
      rw [(hMp.isClosed.inter isClosed_closedBall).frontier_eq, ← hMD]
      ext y
      constructor
      · rintro ⟨⟨hyM, hyB⟩, hyi⟩
        by_cases hys : y ∈ sphere x δ
        · exact Or.inl ⟨hyM, hys⟩
        · right
          refine ⟨?_, hyB⟩
          rw [← hMS, hMp.isClosed.frontier_eq]
          refine ⟨hyM, fun hyiM => hyi ?_⟩
          have hyb : y ∈ ball x δ := by
            rw [mem_ball]
            rw [mem_closedBall] at hyB
            rw [mem_sphere] at hys
            exact lt_of_le_of_ne hyB hys
          rw [interior_inter, interior_closedBall x hδ.ne']
          exact ⟨hyiM, hyb⟩
      · rintro (⟨hyM, hys⟩ | ⟨hyS, hyB⟩)
        · refine ⟨⟨hyM, sphere_subset_closedBall hys⟩, fun hyi => ?_⟩
          rw [interior_inter, interior_closedBall x hδ.ne'] at hyi
          have h2 := hyi.2
          rw [mem_ball] at h2
          rw [mem_sphere] at hys
          linarith
        · refine ⟨⟨hSM hyS, hyB⟩, fun hyi => ?_⟩
          rw [interior_inter] at hyi
          have : y ∈ frontier M := hMS ▸ hyS
          exact this.2 hyi.1
    rw [← hfr]
    exact Φ.isPLBallFilling_frontier

end FCT.Geometry
