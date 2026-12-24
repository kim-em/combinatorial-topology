module

public import FCT.Alexander.PseudoRadial
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Ambient bi-PL automorphisms and PL-standard spheres

The induction of the native Alexander theorem runs on an **ambient** invariant, kept separate from
the exported statement `IsPLBallFilling`: a filling with an intrinsic chart does not determine
frontiers of unions, while ambient automorphisms transport frontiers for free.

* `PLAuto E`: a bijection of the real vector space `E`, PL on all of `E` both ways; it is a
  homeomorphism (`PLAuto.toHomeomorph`) and restricts to bi-PL homeomorphisms of subsets onto
  their images (`PLAuto.restrict`). `PLAuto.IsSupportedIn h W`: `h` is the identity off `W`.
* `IsSolidPolytope P`: a bounded convex polyhedron with nonempty interior. Its frontier is filled
  by `P` unconditionally (`IsSolidPolytope.isPLBallFilling`): after translating an interior point
  to the origin and rescaling the inequalities, `P` is a bounded polyhedron
  `{x | ∀ i, ℓ i x ≤ 1}` (`IsSolidPolytope.exists_eq_image_setOf`), filled by the simplex/cube
  comparison of `FCT.Alexander.PseudoRadial`.
* `IsPLStandard n S`: for every convex open `W ⊇ S` there is an ambient bi-PL automorphism
  supported in `W` carrying `S` onto the frontier of a solid polytope. A PL-standard set has a
  PL ball filling (`IsPLStandard.exists_isPLBallFilling`), frontiers of solid polytopes are
  PL-standard (`IsSolidPolytope.isPLStandard_frontier`), and PL-standardness is invariant under
  affine automorphisms (`IsPLStandard.image`).

The targets are frontiers of arbitrary solid polytopes, not of one standard cube. Carrying one
polytope frontier onto another by an automorphism supported near it needs a taper between nested
polytopes, which is not radial: on a cone where a polyhedral gauge `g` is a linear form `ℓ`, a
radial reparametrisation `x ↦ (τ (ℓ x) / ℓ x) • x` with `τ` affine and `τ 0 ≠ 0` is projective,
not affine. The taper is a pseudo-radial projection on a triangulated collar (C. P. Rourke and
B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972), Chapter 2), and the
filling theorem does not need it, since every solid polytope is filled.

This is the ambient invariant of the native Alexander theorem (PLAN §5.2 W3; compare the
"simply embedded" spheres of J. W. Alexander, *On the subdivision of 3-space by a polyhedron*,
Proc. Nat. Acad. Sci. 10 (1924), and E. E. Moise, *Geometric Topology in Dimensions 2 and 3*,
Springer (1977)).

Only Mathlib and `TauCeti` are imported (with the sibling `FCT.Alexander.PseudoRadial`).
-/

@[expose] public section

open Set Topology Bornology

namespace FCT.Geometry

/-! ### Ambient bi-PL automorphisms -/

section PLAuto

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- An **ambient bi-PL automorphism** of a real vector space `E`: a bijection of `E` that is PL on
all of `E` both ways. -/
structure PLAuto where
  /-- The underlying bijection. -/
  toEquiv : E ≃ E
  /-- It is PL. -/
  isPLOn : TauCeti.IsPLOn toEquiv univ
  /-- Its inverse is PL. -/
  isPLOn_symm : TauCeti.IsPLOn toEquiv.symm univ

variable {E}

namespace PLAuto

instance : CoeFun (PLAuto E) fun _ => E → E := ⟨fun h => h.toEquiv⟩

variable (h k : PLAuto E)

@[simp]
theorem coe_toEquiv : ⇑h.toEquiv = h := rfl

/-- The identity. -/
def refl : PLAuto E := ⟨Equiv.refl E, TauCeti.isPLOn_id univ, TauCeti.isPLOn_id univ⟩

/-- The inverse. -/
def symm : PLAuto E := ⟨h.toEquiv.symm, h.isPLOn_symm, h.isPLOn⟩

/-- The composite, `h` first. -/
def trans : PLAuto E :=
  ⟨h.toEquiv.trans k.toEquiv, k.isPLOn.comp h.isPLOn fun _ _ => mem_univ _,
    h.isPLOn_symm.comp k.isPLOn_symm fun _ _ => mem_univ _⟩

@[simp]
theorem refl_apply (x : E) : (refl : PLAuto E) x = x := rfl

@[simp]
theorem trans_apply (x : E) : h.trans k x = k (h x) := rfl

@[simp]
theorem symm_apply_apply (x : E) : h.symm (h x) = x := h.toEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (x : E) : h (h.symm x) = x := h.toEquiv.apply_symm_apply x

@[simp]
theorem symm_symm : h.symm.symm = h := rfl

theorem injective : Function.Injective h := h.toEquiv.injective

theorem continuous : Continuous h := continuousOn_univ.1 h.isPLOn.continuousOn

/-- The underlying homeomorphism. -/
def toHomeomorph : E ≃ₜ E where
  toEquiv := h.toEquiv
  continuous_toFun := h.continuous
  continuous_invFun := h.symm.continuous

@[simp]
theorem coe_toHomeomorph : ⇑h.toHomeomorph = h := rfl

@[simp]
theorem symm_image_image (X : Set E) : h.symm '' (h '' X) = X := by
  rw [image_image]; simp

@[simp]
theorem image_symm_image (X : Set E) : h '' (h.symm '' X) = X := h.symm.symm_image_image X

theorem image_refl (X : Set E) : (refl : PLAuto E) '' X = X := image_id X

theorem image_trans (X : Set E) : h.trans k '' X = k '' (h '' X) := by
  show (fun x => k (h x)) '' X = _
  exact (image_image _ _ _).symm

/-- An ambient automorphism carries frontiers to frontiers. -/
theorem image_frontier (X : Set E) : h '' frontier X = frontier (h '' X) :=
  h.toHomeomorph.image_frontier X

theorem image_interior (X : Set E) : h '' interior X = interior (h '' X) :=
  h.toHomeomorph.image_interior X

/-- A continuous affine automorphism is an ambient bi-PL automorphism. -/
def ofContinuousAffineEquiv (e : E ≃ᴬ[ℝ] E) : PLAuto E :=
  ⟨e.toEquiv, TauCeti.isPLOn_continuousAffineMap e.toContinuousAffineMap univ,
    TauCeti.isPLOn_continuousAffineMap e.symm.toContinuousAffineMap univ⟩

@[simp]
theorem ofContinuousAffineEquiv_apply (e : E ≃ᴬ[ℝ] E) (x : E) :
    ofContinuousAffineEquiv e x = e x := rfl

/-- An ambient automorphism restricts to a bi-PL homeomorphism of a subset onto its image. -/
noncomputable def restrict {X Y : Set E} (hXY : h '' X = Y) : PLHomeo X Y :=
  PLHomeo.ofIsPLOn h h.symm (h.isPLOn.mono (subset_univ _)) (h.isPLOn_symm.mono (subset_univ _))
    (fun x hx => hXY ▸ mem_image_of_mem h hx)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hXY ▸ hy
      rwa [symm_apply_apply])
    (fun x _ => h.symm_apply_apply x) (fun y _ => h.apply_symm_apply y)

@[simp]
theorem restrict_apply {X Y : Set E} (hXY : h '' X = Y) (x : X) :
    ((h.restrict hXY).homeo x : E) = h x := rfl

@[simp]
theorem restrict_symm_apply {X Y : Set E} (hXY : h '' X = Y) (y : Y) :
    ((h.restrict hXY).homeo.symm y : E) = h.symm y := rfl

/-! #### Support -/

/-- `h` is **supported in** `W`: it is the identity off `W`. -/
def IsSupportedIn (W : Set E) : Prop := ∀ x, x ∉ W → h x = x

variable {h k} {W W' : Set E}

theorem isSupportedIn_refl (W : Set E) : (refl : PLAuto E).IsSupportedIn W := fun _ _ => rfl

theorem isSupportedIn_univ : h.IsSupportedIn univ := fun _ hx => (hx (mem_univ _)).elim

theorem IsSupportedIn.mono (hh : h.IsSupportedIn W) (hW : W ⊆ W') : h.IsSupportedIn W' :=
  fun x hx => hh x fun h' => hx (hW h')

theorem IsSupportedIn.symm (hh : h.IsSupportedIn W) : h.symm.IsSupportedIn W := fun x hx => by
  conv_lhs => rw [← hh x hx]
  exact h.symm_apply_apply x

theorem IsSupportedIn.trans (hh : h.IsSupportedIn W) (hk : k.IsSupportedIn W) :
    (h.trans k).IsSupportedIn W := fun x hx => by
  rw [trans_apply, hh x hx, hk x hx]

/-- An automorphism supported in `W` maps `W` into itself. -/
theorem IsSupportedIn.mapsTo (hh : h.IsSupportedIn W) : MapsTo h W W := fun x hx => by
  by_contra hy
  have := h.injective (hh _ hy)
  rw [this] at hy
  exact hy hx

theorem IsSupportedIn.image_eq (hh : h.IsSupportedIn W) : h '' W = W := by
  refine (hh.mapsTo.image_subset).antisymm fun x hx => ⟨h.symm x, hh.symm.mapsTo hx, ?_⟩
  exact h.apply_symm_apply x

end PLAuto

end PLAuto

/-! ### Transport of fillings -/

variable {n : ℕ}

/-- **Ambient transport.** An ambient bi-PL automorphism of `ℝⁿ` carries fillings to fillings. -/
theorem IsPLBallFilling.image_plAuto {S B : Set (Fin n → ℝ)} (hSB : IsPLBallFilling n S B)
    (h : PLAuto (Fin n → ℝ)) : IsPLBallFilling n (h '' S) (h '' B) := by
  obtain ⟨hfr, f, hf⟩ := hSB
  refine ⟨by rw [← h.image_frontier, hfr], (h.restrict rfl).symm.trans f, fun y => ?_⟩
  obtain ⟨_, x, hx, rfl⟩ := y
  have hy : (h.restrict (X := B) rfl).homeo.symm ⟨h x, x, hx, rfl⟩ = ⟨x, hx⟩ :=
    (h.restrict (X := B) rfl).homeo.symm_apply_apply ⟨x, hx⟩
  change (f.homeo ((h.restrict (X := B) rfl).homeo.symm ⟨h x, x, hx, rfl⟩) : Fin n → ℝ) ∈
    diskBoundary n ↔ h x ∈ h '' S
  rw [hy, hf ⟨x, hx⟩]
  exact h.injective.mem_set_image.symm

/-! ### Solid polytopes -/

/-- A **solid polytope** in `ℝⁿ`: a bounded convex polyhedron with nonempty interior. -/
structure IsSolidPolytope (P : Set (Fin n → ℝ)) : Prop where
  isConvexPolyhedron : TauCeti.IsConvexPolyhedron P
  isBounded : IsBounded P
  interior_nonempty : (interior P).Nonempty

/-- An affine inequality valid near an interior point where it is tight has zero linear part. -/
theorem contLinear_eq_zero_of_mem_interior {g : (Fin n → ℝ) →ᴬ[ℝ] ℝ} {c : Fin n → ℝ}
    (hc : c ∈ interior {x | g x ≤ 0}) (hgc : g c = 0) : g.contLinear = 0 := by
  have key (v : Fin n → ℝ) : g.contLinear v ≤ 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
    set t := ε / (2 * (‖v‖ + 1)) with ht_def
    have ht : 0 < t := by positivity
    have htv : t * ‖v‖ < ε := by
      have h1 : t * (‖v‖ + 1) = ε / 2 := by
        rw [ht_def]; field_simp
      nlinarith [norm_nonneg v]
    have hmem : c + t • v ∈ interior {x | g x ≤ 0} := hball (by
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le])
    have hg : g (c + t • v) = t * g.contLinear v := by
      have := g.contLinear_apply_vsub (c + t • v) c
      rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, hgc, sub_zero, map_smul,
        smul_eq_mul] at this
      exact this.symm
    have : t * g.contLinear v ≤ 0 := hg ▸ interior_subset hmem
    nlinarith
  ext v
  exact le_antisymm (key v) (by simpa using key (-v))

theorem constVAdd_apply (c x : Fin n → ℝ) :
    ContinuousAffineEquiv.constVAdd ℝ (Fin n → ℝ) c x = c + x := rfl

/-- A solid polytope is a translate of a bounded polyhedron `{x | ∀ i, ℓ i x ≤ 1}` around the
origin. -/
theorem IsSolidPolytope.exists_eq_image_setOf {P : Set (Fin n → ℝ)} (hP : IsSolidPolytope P) :
    ∃ (m : ℕ) (ℓ : Fin m → (Fin n → ℝ) →L[ℝ] ℝ) (c : Fin n → ℝ),
      IsBounded {x : Fin n → ℝ | ∀ i, ℓ i x ≤ 1} ∧
        P = ContinuousAffineEquiv.constVAdd ℝ (Fin n → ℝ) c '' {x | ∀ i, ℓ i x ≤ 1} := by
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.1 hP.isConvexPolyhedron
  obtain ⟨c, hc⟩ := hP.interior_nonempty
  have hcP : ∀ i, g i c ≤ 0 := interior_subset hc
  have hg (i : Fin m) (x : Fin n → ℝ) : g i (c + x) = (g i).contLinear x + g i c := by
    have := (g i).contLinear_apply_vsub (c + x) c
    rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left] at this
    rw [this]; ring
  let ℓ : Fin m → (Fin n → ℝ) →L[ℝ] ℝ := fun i => (-(g i c))⁻¹ • (g i).contLinear
  have hiff (x : Fin n → ℝ) : (∀ i, g i (c + x) ≤ 0) ↔ ∀ i, ℓ i x ≤ 1 := by
    refine forall_congr' fun i => ?_
    rw [hg]
    change _ ↔ (-(g i c))⁻¹ * (g i).contLinear x ≤ 1
    rcases (hcP i).lt_or_eq with hlt | heq
    · rw [inv_mul_le_iff₀ (neg_pos.2 hlt), mul_one]
      constructor <;> intro h <;> linarith
    · have hL := contLinear_eq_zero_of_mem_interior (interior_mono
        (show {x | ∀ j, g j x ≤ 0} ⊆ {x | g i x ≤ 0} from fun x hx => hx i) hc) heq
      simp [hL, heq]
  have hpre : {x : Fin n → ℝ | ∀ i, ℓ i x ≤ 1} =
      ContinuousAffineEquiv.constVAdd ℝ (Fin n → ℝ) c ⁻¹' {x | ∀ i, g i x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, constVAdd_apply]
    exact (hiff x).symm
  refine ⟨m, ℓ, c, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hP.isBounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨R + ‖c‖, fun x hx => ?_⟩
    rw [hpre] at hx
    have h1 := hR _ hx
    have h2 : ‖x‖ ≤ ‖c + x‖ + ‖c‖ := by
      calc ‖x‖ = ‖(c + x) - c‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖c + x‖ + ‖c‖ := norm_sub_le _ _
    simp only [constVAdd_apply] at h1
    linarith
  · rw [hpre, image_preimage_eq _ (ContinuousAffineEquiv.constVAdd ℝ (Fin n → ℝ) c).surjective]

/-- **Solid polytopes fill their frontiers**, unconditionally. -/
theorem IsSolidPolytope.isPLBallFilling {P : Set (Fin n → ℝ)} (hP : IsSolidPolytope P) :
    IsPLBallFilling n (frontier P) P := by
  obtain ⟨m, ℓ, c, hb, rfl⟩ := hP.exists_eq_image_setOf
  set e := ContinuousAffineEquiv.constVAdd ℝ (Fin n → ℝ) c
  have h := (isPLBallFilling_setOf_forall_le_one hb).image e
  rwa [show e '' frontier {x : Fin n → ℝ | ∀ i, ℓ i x ≤ 1} =
    frontier (e '' {x | ∀ i, ℓ i x ≤ 1}) from e.toHomeomorph.image_frontier _] at h

/-- Continuous affine automorphisms carry solid polytopes to solid polytopes. -/
theorem IsSolidPolytope.image {P : Set (Fin n → ℝ)} (hP : IsSolidPolytope P)
    (e : (Fin n → ℝ) ≃ᴬ[ℝ] (Fin n → ℝ)) : IsSolidPolytope (e '' P) := by
  have himg : e '' P = e.symm ⁻¹' P := e.toEquiv.image_eq_preimage_symm P
  refine ⟨himg ▸ hP.isConvexPolyhedron.preimage e.symm.toContinuousAffineMap, ?_, ?_⟩
  · have hc : IsCompact (closure P) := hP.isBounded.isCompact_closure
    exact ((hc.image e.continuous).isBounded).subset (image_mono subset_closure)
  · rw [show e '' P = e.toHomeomorph '' P from rfl, ← e.toHomeomorph.image_interior]
    exact hP.interior_nonempty.image _

/-- **Simplices are solid polytopes**: so is the convex hull of any finite set whose affine span
is the whole space. -/
theorem isSolidPolytope_convexHull {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (hspan : affineSpan ℝ s = ⊤) : IsSolidPolytope (convexHull ℝ s) :=
  ⟨hs.isConvexPolyhedron_convexHull, (hs.isCompact_convexHull ℝ).isBounded,
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hspan⟩

/-- A bounded polyhedron `{x | ∀ j, ℓ j x ≤ 1}` around the origin is a solid polytope. -/
theorem isSolidPolytope_setOf_forall_le_one {J : Type*} [Fintype J]
    {ℓ : J → (Fin n → ℝ) →L[ℝ] ℝ} (hb : IsBounded {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) :
    IsSolidPolytope {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1} := by
  refine ⟨?_, hb, ⟨0, mem_interior_iff_mem_nhds.2
    (isPLConvexBody_setOf_forall_le_one ℓ hb).mem_nhds⟩⟩
  convert TauCeti.isConvexPolyhedron_setOf_forall (fun j =>
    (ℓ j).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin n → ℝ) 1) using 1
  ext x
  simp

/-- The cube is a solid polytope. -/
theorem isSolidPolytope_closedDisk (n : ℕ) : IsSolidPolytope (closedDisk n) := by
  have hb : IsBounded {x : Fin n → ℝ | ∀ k, cubeForm n k x ≤ 1} := by
    rw [← closedDisk_eq_setOf]; exact Metric.isBounded_closedBall
  rw [closedDisk_eq_setOf]
  exact isSolidPolytope_setOf_forall_le_one hb

/-- A solid polytope is the convex hull of its frontier (in positive dimension): by Krein–Milman
it is the convex hull of its finitely many extreme points, which lie on the frontier. -/
theorem IsSolidPolytope.subset_convexHull_frontier [NeZero n] {P : Set (Fin n → ℝ)}
    (hP : IsSolidPolytope P) : P ⊆ convexHull ℝ (frontier P) := by
  obtain ⟨F, hF⟩ := TauCeti.isConvexPolyhedron_and_isBounded_iff_convexHull.1
    ⟨hP.isConvexPolyhedron, hP.isBounded⟩
  have hext : (P.extremePoints ℝ).Finite :=
    F.finite_toSet.subset (hF ▸ extremePoints_convexHull_subset)
  have hcomp : IsCompact P := hF ▸ F.finite_toSet.isCompact_convexHull ℝ
  have hKM := closure_convexHull_extremePoints hcomp (hF ▸ convex_convexHull ℝ _)
  rw [(hext.isCompact_convexHull ℝ).isClosed.closure_eq] at hKM
  refine hKM.symm.subset.trans (convexHull_mono fun x hx => ?_)
  rw [hP.isConvexPolyhedron.isClosed.frontier_eq]
  exact ⟨hx.1, fun hi => (disjoint_interior_extremePoints P).ne_of_mem hi hx rfl⟩

/-- A convex set containing the frontier of a solid polytope contains the polytope. -/
theorem IsSolidPolytope.subset_of_frontier_subset [NeZero n] {P W : Set (Fin n → ℝ)}
    (hP : IsSolidPolytope P) (hW : Convex ℝ W) (h : frontier P ⊆ W) : P ⊆ W :=
  hP.subset_convexHull_frontier.trans ((hW.convexHull_subset_iff).2 h)

/-! ### PL spheres are compact polyhedral sets -/

/-- The frontier of a bounded polyhedron `{x | ∀ j, ℓ j x ≤ 1}` is the union of its facets. -/
theorem frontier_setOf_forall_le_one_eq_iUnion {J : Type*} [Fintype J]
    {ℓ : J → (Fin n → ℝ) →L[ℝ] ℝ} (hb : IsBounded {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) :
    frontier {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1} = ⋃ j, gaugeFacet ℓ j := by
  rw [frontier_setOf_forall_le_one hb]
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]
  exact ⟨exists_mem_gaugeFacet, fun ⟨_, hj⟩ => polyGauge_eq_one_of_mem_gaugeFacet hj⟩

theorem isPolyhedralSet_frontier_setOf_forall_le_one {J : Type*} [Fintype J]
    {ℓ : J → (Fin n → ℝ) →L[ℝ] ℝ} (hb : IsBounded {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) :
    IsPolyhedralSet (frontier {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) := by
  rw [frontier_setOf_forall_le_one_eq_iUnion hb]
  exact isPolyhedralSet_iUnion fun j => isConvexPolyhedron_gaugeFacet j

/-- The cube boundary is a compact polyhedral set. -/
theorem isPolyhedralSet_diskBoundary (n : ℕ) : IsPolyhedralSet (diskBoundary n) := by
  have hb : IsBounded {x : Fin n → ℝ | ∀ k, cubeForm n k x ≤ 1} := by
    rw [← closedDisk_eq_setOf]; exact Metric.isBounded_closedBall
  rw [← frontier_closedDisk, closedDisk_eq_setOf]
  exact isPolyhedralSet_frontier_setOf_forall_le_one hb

theorem isCompact_diskBoundary (n : ℕ) : IsCompact (diskBoundary n) := isCompact_sphere 0 1

/-- **Bi-PL images of compact polyhedral sets are compact polyhedral sets.** -/
theorem PLHomeo.isPolyhedralSet {ι κ : Type*} [Fintype ι] [Fintype κ] {X : Set (ι → ℝ)}
    {Y : Set (κ → ℝ)} (φ : PLHomeo X Y) (hX : IsPolyhedralSet X) (hc : IsCompact X) :
    IsPolyhedralSet Y ∧ IsCompact Y := by
  obtain ⟨f, hf, hfφ⟩ := φ.isPLEquiv.pl
  have hY : f '' X = Y := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfφ ⟨x, hx⟩]; exact (φ.homeo ⟨x, hx⟩).2
    · intro hy
      refine ⟨_, (φ.homeo.symm ⟨y, hy⟩).2, ?_⟩
      rw [hfφ, Homeomorph.apply_symm_apply]
  rw [← hY]
  exact ⟨hX.image_of_isPLOn hc hf, hc.image_of_continuousOn hf.continuousOn⟩

/-- **PL spheres are compact polyhedra.** A subset of `ℝⁿ` bi-PL homeomorphic to the cube boundary
is a compact polyhedral set. -/
theorem PLHomeo.isPolyhedralSet_of_diskBoundary {S : Set (Fin n → ℝ)}
    (φ : PLHomeo S (diskBoundary n)) : IsPolyhedralSet S ∧ IsCompact S :=
  φ.symm.isPolyhedralSet (isPolyhedralSet_diskBoundary n) (isCompact_diskBoundary n)

/-! ### PL-standard spheres -/

/-- `S ⊆ ℝⁿ` is **PL-standard**: inside every convex open neighbourhood `W` of `S`, an ambient
bi-PL automorphism supported in `W` carries `S` onto the frontier of a solid polytope. -/
def IsPLStandard (n : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ W : Set (Fin n → ℝ), IsOpen W → Convex ℝ W → S ⊆ W →
    ∃ h : PLAuto (Fin n → ℝ), h.IsSupportedIn W ∧
      ∃ P, IsSolidPolytope P ∧ h '' S = frontier P

/-- **PL-standard sets are filled.** If `h` carries `S` onto the frontier of a solid polytope `P`,
then `h⁻¹ '' P` fills `S`. -/
theorem IsPLStandard.exists_isPLBallFilling {S : Set (Fin n → ℝ)} (hS : IsPLStandard n S) :
    ∃ B, IsPLBallFilling n S B := by
  obtain ⟨h, -, P, hP, hSP⟩ := hS univ isOpen_univ convex_univ (subset_univ _)
  refine ⟨h.symm '' P, ?_⟩
  have := hP.isPLBallFilling.image_plAuto h.symm
  rwa [← hSP, h.symm_image_image] at this

/-- **Fillings inside convex neighbourhoods.** A PL-standard set (in positive dimension) has a PL
ball filling inside every convex open neighbourhood. -/
theorem IsPLStandard.exists_isPLBallFilling_subset [NeZero n] {S W : Set (Fin n → ℝ)}
    (hS : IsPLStandard n S) (hW : IsOpen W) (hWc : Convex ℝ W) (hSW : S ⊆ W) :
    ∃ B ⊆ W, IsPLBallFilling n S B := by
  obtain ⟨h, hsupp, P, hP, hSP⟩ := hS W hW hWc hSW
  have hPW : P ⊆ W := hP.subset_of_frontier_subset hWc
    (hSP ▸ hsupp.image_eq ▸ image_mono hSW)
  refine ⟨h.symm '' P, ?_, ?_⟩
  · exact hsupp.symm.image_eq ▸ image_mono hPW
  · have := hP.isPLBallFilling.image_plAuto h.symm
    rwa [← hSP, h.symm_image_image] at this

/-- Frontiers of solid polytopes are PL-standard. -/
theorem IsSolidPolytope.isPLStandard_frontier {P : Set (Fin n → ℝ)} (hP : IsSolidPolytope P) :
    IsPLStandard n (frontier P) := fun W _ _ _ =>
  ⟨PLAuto.refl, PLAuto.isSupportedIn_refl W, P, hP, PLAuto.image_refl _⟩

/-- **Affine invariance.** Continuous affine automorphisms carry PL-standard sets to PL-standard
sets: conjugate the automorphisms. -/
theorem IsPLStandard.image {S : Set (Fin n → ℝ)} (hS : IsPLStandard n S)
    (e : (Fin n → ℝ) ≃ᴬ[ℝ] (Fin n → ℝ)) : IsPLStandard n (e '' S) := by
  intro W hW hWc hSW
  obtain ⟨h, hsupp, P, hP, hSP⟩ := hS (e ⁻¹' W) (hW.preimage e.continuous)
    (hWc.affine_preimage e.toContinuousAffineMap.toAffineMap) (image_subset_iff.1 hSW)
  let E := PLAuto.ofContinuousAffineEquiv e
  refine ⟨E.symm.trans (h.trans E), fun x hx => ?_, e '' P, hP.image e, ?_⟩
  · have hx' : e.symm x ∉ e ⁻¹' W := by simpa using hx
    change e (h (e.symm x)) = x
    rw [hsupp _ hx', ContinuousAffineEquiv.apply_symm_apply]
  · have hE : ∀ X : Set (Fin n → ℝ), E.symm '' (e '' X) = X := fun X =>
      E.symm_image_image X
    rw [PLAuto.image_trans, hE, PLAuto.image_trans, hSP]
    exact E.image_frontier P

end FCT.Geometry
