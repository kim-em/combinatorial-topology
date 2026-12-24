module

public import FCT.Geometry.CollarModel
public import TauCeti.Topology.PL.Cone
public import TauCeti.Topology.PL.Product
public import Mathlib.Analysis.Convex.Gauge

/-!
# Radial extension of bi-PL maps of convex frontiers

Let `C ⊆ ℝ^ι` and `D ⊆ ℝ^κ` be compact convex neighbourhoods of the origin whose gauges
(Minkowski functionals) are PL. Every point `x ≠ 0` of `C` is uniquely `t • y` with
`t = gauge C x ∈ (0, 1]` and `y` on the frontier of `C`. A bi-PL homeomorphism
`φ : frontier C ≃ frontier D` therefore extends radially, `t • y ↦ t • φ y`, to a homeomorphism
`C ≃ D` fixing the origin (`IsPLConvexBody.exists_plHomeo`). It is again bi-PL: in cone coordinates
`x ↦ (x, gauge C x)` it is Tau Ceti's PL cone `TauCeti.coneMap` of an ambient formula of `φ`, and
the inverse is the radial extension of `φ⁻¹`. It carries the frontier of `C` exactly onto the
frontier of `D`, since the gauge of `D` at the image is the gauge of `C` at the source.

The gauge of a bounded polyhedron `{x | ∀ i, ℓ i x ≤ 1}` is `max 0 (maxᵢ ℓ i x)`
(`gauge_setOf_forall_le_one`), a maximum of finitely many linear forms, hence PL
(`isPLOn_polyGauge`). So such polyhedra are PL convex bodies (`isPLConvexBody_setOf_forall_le_one`),
and among them is the sup-norm cube `closedDisk n` (`isPLConvexBody_closedDisk`).

This is the "convex polytope frontier" step of the native Alexander theorem (PLAN §5.2 W3): the
convex case of the PL ball filling of `FCT.Alexander.Filling`. Compare C. P. Rourke and
B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972), Chapter 1 ("Joins
and Cones") and Chapter 2 ("Pseudo-Radial Projection"), where cells are identified with balls by
the same coning.

Only Mathlib and `TauCeti` are imported (with the sibling `FCT.Geometry.CollarModel` for the
bi-PL homeomorphisms `PLHomeo`).
-/

@[expose] public section

open Set Topology Filter Metric

namespace FCT.Geometry

/-! ### Maxima of linear forms and gauges of polyhedra -/

section PolyGauge

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The maximum of finitely many continuous linear forms is PL. -/
theorem isPLOn_finsetSup'_linear {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (ℓ : ι → E →L[ℝ] ℝ) (s : Set E) :
    TauCeti.IsPLOn (fun v => t.sup' ht fun i => ℓ i v) s := by
  classical
  let C : t → Set E := fun i =>
    {v | ∀ j : t, ((ℓ j - ℓ i : E →L[ℝ] ℝ).toContinuousAffineMap) v ≤ 0}
  have eC (i j : t) (v : E) :
      ((ℓ j - ℓ i : E →L[ℝ] ℝ).toContinuousAffineMap) v = ℓ j v - ℓ i v := rfl
  refine (TauCeti.isPiecewiseAffineOn_of_finite (C := C)
    (A := fun i => (ℓ i).toContinuousAffineMap) (fun i => TauCeti.isConvexPolyhedron_setOf_forall _)
    (fun v _ => ?_) (fun i v hv => ?_)).isPLOn
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' ht fun i => ℓ i v
    refine mem_iUnion.2 ⟨⟨i, hi⟩, fun j => ?_⟩
    rw [eC, sub_nonpos, ← heq]
    exact Finset.le_sup' (fun i => ℓ i v) j.2
  · change t.sup' ht (fun i => ℓ i v) = ℓ i v
    refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) (Finset.le_sup' (fun i => ℓ i v) i.2)
    have := hv.2 ⟨j, hj⟩
    rw [eC, sub_nonpos] at this
    exact this

variable {ι : Type*} [Fintype ι]

/-- The **polyhedral gauge** `max 0 (maxᵢ ℓ i v)` of finitely many linear forms. -/
noncomputable def polyGauge (ℓ : ι → E →L[ℝ] ℝ) (v : E) : ℝ :=
  (Finset.univ : Finset (Option ι)).sup' Finset.univ_nonempty fun o =>
    (o.elim 0 ℓ : E →L[ℝ] ℝ) v

theorem isPLOn_polyGauge (ℓ : ι → E →L[ℝ] ℝ) (s : Set E) : TauCeti.IsPLOn (polyGauge ℓ) s :=
  isPLOn_finsetSup'_linear (Finset.univ : Finset (Option ι)) Finset.univ_nonempty
    (fun o : Option ι => (o.elim 0 ℓ : E →L[ℝ] ℝ)) s

theorem polyGauge_le_iff (ℓ : ι → E →L[ℝ] ℝ) (v : E) (r : ℝ) :
    polyGauge ℓ v ≤ r ↔ 0 ≤ r ∧ ∀ i, ℓ i v ≤ r := by
  unfold polyGauge
  rw [Finset.sup'_le_iff]
  refine ⟨fun h => ⟨by simpa using h none (Finset.mem_univ _),
    fun i => by simpa using h (some i) (Finset.mem_univ _)⟩, fun h o _ => ?_⟩
  rcases o with _ | i
  · simpa using h.1
  · simpa using h.2 i

theorem le_polyGauge (ℓ : ι → E →L[ℝ] ℝ) (v : E) (i : ι) : ℓ i v ≤ polyGauge ℓ v :=
  ((polyGauge_le_iff ℓ v _).1 le_rfl).2 i

theorem polyGauge_nonneg (ℓ : ι → E →L[ℝ] ℝ) (v : E) : 0 ≤ polyGauge ℓ v :=
  ((polyGauge_le_iff ℓ v _).1 le_rfl).1

/-- The gauge of the polyhedron `{x | ∀ i, ℓ i x ≤ 1}` is the polyhedral gauge of the `ℓ i`. -/
theorem gauge_setOf_forall_le_one [ContinuousSMul ℝ E] (ℓ : ι → E →L[ℝ] ℝ) (v : E) :
    gauge {x | ∀ i, ℓ i x ≤ 1} v = polyGauge ℓ v := by
  set P := polyGauge ℓ v
  have hset : {r ∈ Ioi (0 : ℝ) | r⁻¹ • v ∈ {x | ∀ i, ℓ i x ≤ 1}} = Ioi 0 ∩ Ici P := by
    ext r
    simp only [mem_ofPred_eq, mem_Ioi, mem_inter_iff, mem_Ici, map_smul, smul_eq_mul]
    refine and_congr_right fun hr => ?_
    rw [polyGauge_le_iff]
    simp only [hr.le, true_and]
    refine forall_congr' fun i => ?_
    rw [inv_mul_le_iff₀ hr, mul_one]
  rw [gauge_def', hset]
  rcases (polyGauge_nonneg ℓ v).eq_or_lt with h | h
  · rw [← show (0 : ℝ) = P from h, inter_eq_left.2 Ioi_subset_Ici_self, csInf_Ioi]
  · rw [inter_eq_right.2 fun r hr => h.trans_le hr, csInf_Ici]

end PolyGauge

/-! ### PL convex bodies -/

variable {ι κ : Type*}

/-- A **PL convex body** in `ℝ^ι`: a compact convex neighbourhood of the origin whose gauge is
PL. Bounded polyhedra around the origin are the examples (`isPLConvexBody_setOf_forall_le_one`). -/
structure IsPLConvexBody (C : Set (ι → ℝ)) : Prop where
  convex : Convex ℝ C
  isCompact : IsCompact C
  mem_nhds : C ∈ 𝓝 0
  isPLOn_gauge : TauCeti.IsPLOn (gauge C) univ

namespace IsPLConvexBody

variable {C : Set (ι → ℝ)} {D : Set (κ → ℝ)}

theorem zero_mem (hC : IsPLConvexBody C) : (0 : ι → ℝ) ∈ C := mem_of_mem_nhds hC.mem_nhds

theorem frontier_subset (hC : IsPLConvexBody C) : frontier C ⊆ C :=
  hC.isCompact.isClosed.frontier_subset

theorem isCompact_frontier (hC : IsPLConvexBody C) : IsCompact (frontier C) :=
  hC.isCompact.of_isClosed_subset isClosed_frontier hC.frontier_subset

theorem gauge_eq_zero_iff [Fintype ι] (hC : IsPLConvexBody C) {x : ι → ℝ} : gauge C x = 0 ↔ x = 0 :=
  gauge_eq_zero (absorbent_nhds_zero hC.mem_nhds)
    (NormedSpace.isVonNBounded_of_isBounded ℝ hC.isCompact.isBounded)

theorem gauge_le_one_iff (hC : IsPLConvexBody C) {x : ι → ℝ} : gauge C x ≤ 1 ↔ x ∈ C := by
  rw [gauge_le_one_iff_mem_closure hC.convex hC.mem_nhds, hC.isCompact.isClosed.closure_eq]

theorem gauge_eq_one_iff (hC : IsPLConvexBody C) {x : ι → ℝ} :
    gauge C x = 1 ↔ x ∈ frontier C :=
  gauge_eq_one_iff_mem_frontier hC.convex hC.mem_nhds

/-- The radial projection of a nonzero point onto the frontier. -/
theorem inv_gauge_smul_mem_frontier [Fintype ι] (hC : IsPLConvexBody C) {x : ι → ℝ} (hx : x ≠ 0) :
    (gauge C x)⁻¹ • x ∈ frontier C := by
  have hpos : 0 < gauge C x := (gauge_nonneg x).lt_of_ne' (hC.gauge_eq_zero_iff.not.2 hx)
  rw [← hC.gauge_eq_one_iff, gauge_smul_of_nonneg (inv_nonneg.2 hpos.le), smul_eq_mul,
    inv_mul_cancel₀ hpos.ne']

/-- Every point, with its gauge as height, lies in the geometric cone on the frontier. -/
theorem mem_cone_frontier [Fintype ι] (hC : IsPLConvexBody C) (x : ι → ℝ) :
    (x, gauge C x) ∈ (frontier C).cone ℝ := by
  refine Set.mem_cone.2 ?_
  by_cases hx : x = 0
  · left
    rw [hx, gauge_zero]
    rfl
  · exact Or.inr ⟨(gauge_nonneg x).lt_of_ne' (hC.gauge_eq_zero_iff.not.2 hx),
      hC.inv_gauge_smul_mem_frontier hx⟩

end IsPLConvexBody

/-! ### Radial extension -/

/-- The **radial extension** of an ambient map `f` of the frontier of `C`:
`x ↦ gauge C x • f ((gauge C x)⁻¹ • x)`, the first component of Tau Ceti's cone map at
`(x, gauge C x)`. -/
noncomputable def radialExtend (C : Set (ι → ℝ)) (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : κ → ℝ :=
  gauge C x • f ((gauge C x)⁻¹ • x)

variable {C : Set (ι → ℝ)} {D : Set (κ → ℝ)} {f : (ι → ℝ) → (κ → ℝ)} {g : (κ → ℝ) → (ι → ℝ)}

theorem radialExtend_eq_coneMap (x : ι → ℝ) :
    radialExtend C f x = (TauCeti.coneMap ℝ f (x, gauge C x)).1 :=
  (TauCeti.coneMap_fst f (x, gauge C x)).symm

@[simp]
theorem radialExtend_zero : radialExtend C f 0 = 0 := by
  simp [radialExtend, gauge_zero]

theorem radialExtend_of_mem_frontier (hC : IsPLConvexBody C) {x : ι → ℝ} (hx : x ∈ frontier C) :
    radialExtend C f x = f x := by
  rw [radialExtend, hC.gauge_eq_one_iff.2 hx, inv_one, one_smul, one_smul]

/-- The radial extension of a map PL on the frontier is PL. -/
theorem isPLOn_radialExtend [Fintype ι] (hC : IsPLConvexBody C) (hf : TauCeti.IsPLOn f (frontier C)) :
    TauCeti.IsPLOn (radialExtend C f) univ := by
  have hcone := hf.coneMap hC.isCompact_frontier
  have hin : TauCeti.IsPLOn (fun x : ι → ℝ => (x, gauge C x)) univ :=
    (TauCeti.isPLOn_id univ).prodMk hC.isPLOn_gauge
  exact (TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (κ → ℝ) ℝ).toContinuousAffineMap univ).comp
      (hcone.comp hin fun x _ => hC.mem_cone_frontier x) (fun _ _ => mem_univ _) |>.congr
      fun x _ => radialExtend_eq_coneMap x

/-- Radial extension of a map of frontiers preserves the gauge. -/
theorem gauge_radialExtend [Fintype ι] (hC : IsPLConvexBody C) (hD : IsPLConvexBody D)
    (hf : MapsTo f (frontier C) (frontier D)) (x : ι → ℝ) :
    gauge D (radialExtend C f x) = gauge C x := by
  by_cases hx : x = 0
  · rw [hx, radialExtend_zero, gauge_zero, gauge_zero]
  · rw [radialExtend, gauge_smul_of_nonneg (gauge_nonneg x), smul_eq_mul,
      hD.gauge_eq_one_iff.2 (hf (hC.inv_gauge_smul_mem_frontier hx)), mul_one]

/-- Radial extensions of mutually inverse maps of frontiers are mutually inverse. -/
theorem radialExtend_radialExtend [Fintype ι] (hC : IsPLConvexBody C) (hD : IsPLConvexBody D)
    (hf : MapsTo f (frontier C) (frontier D)) (hgf : ∀ y ∈ frontier C, g (f y) = y)
    (x : ι → ℝ) : radialExtend D g (radialExtend C f x) = x := by
  by_cases hx : x = 0
  · rw [hx, radialExtend_zero, radialExtend_zero]
  · have hpos : 0 < gauge C x := (gauge_nonneg x).lt_of_ne' (hC.gauge_eq_zero_iff.not.2 hx)
    have hy := hC.inv_gauge_smul_mem_frontier hx
    have hx' : radialExtend C f x = gauge C x • f ((gauge C x)⁻¹ • x) := rfl
    have key : radialExtend D g (radialExtend C f x) =
        gauge D (radialExtend C f x) • g ((gauge D (radialExtend C f x))⁻¹ • radialExtend C f x) :=
      rfl
    rw [key, gauge_radialExtend hC hD hf, hx', inv_smul_smul₀ hpos.ne', hgf _ hy,
      smul_inv_smul₀ hpos.ne']

/-- **Radial extension of bi-PL maps of convex frontiers.** A bi-PL homeomorphism of the
frontiers of two PL convex bodies extends to a bi-PL homeomorphism of the bodies that carries the
frontier exactly onto the frontier and fixes the origin. -/
theorem IsPLConvexBody.exists_plHomeo [Fintype ι] [Fintype κ] (hC : IsPLConvexBody C) (hD : IsPLConvexBody D)
    (φ : PLHomeo (frontier C) (frontier D)) :
    ∃ Φ : PLHomeo C D,
      (∀ x : C, (Φ.homeo x : κ → ℝ) ∈ frontier D ↔ (x : ι → ℝ) ∈ frontier C) ∧
      (∀ x : frontier C, (Φ.homeo ⟨x, hC.frontier_subset x.2⟩ : κ → ℝ) = φ.homeo x) ∧
      (Φ.homeo ⟨0, hC.zero_mem⟩ : κ → ℝ) = 0 := by
  obtain ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩ := φ.isPLEquiv
  have hfm : MapsTo f (frontier C) (frontier D) := fun x hx => by
    rw [hfφ ⟨x, hx⟩]; exact (φ.homeo ⟨x, hx⟩).2
  have hgm : MapsTo g (frontier D) (frontier C) := fun y hy => by
    rw [hgφ ⟨y, hy⟩]; exact (φ.homeo.symm ⟨y, hy⟩).2
  have hgf : ∀ y ∈ frontier C, g (f y) = y := fun y hy => by
    rw [hfφ ⟨y, hy⟩, hgφ (φ.homeo ⟨y, hy⟩), Homeomorph.symm_apply_apply]
  have hfg : ∀ y ∈ frontier D, f (g y) = y := fun y hy => by
    rw [hgφ ⟨y, hy⟩, hfφ (φ.homeo.symm ⟨y, hy⟩), Homeomorph.apply_symm_apply]
  have hF := isPLOn_radialExtend hC hf
  have hG := isPLOn_radialExtend hD hg
  have hFm (x : C) : radialExtend C f x ∈ D := by
    rw [← hD.gauge_le_one_iff, gauge_radialExtend hC hD hfm, hC.gauge_le_one_iff]; exact x.2
  have hGm (y : D) : radialExtend D g y ∈ C := by
    rw [← hC.gauge_le_one_iff, gauge_radialExtend hD hC hgm, hD.gauge_le_one_iff]; exact y.2
  let e : C ≃ₜ D :=
    { toFun := fun x => ⟨radialExtend C f x, hFm x⟩
      invFun := fun y => ⟨radialExtend D g y, hGm y⟩
      left_inv := fun x => Subtype.ext (radialExtend_radialExtend hC hD hfm hgf x)
      right_inv := fun y => Subtype.ext (radialExtend_radialExtend hD hC hgm hfg y)
      continuous_toFun :=
        ((continuousOn_univ.1 hF.continuousOn).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        ((continuousOn_univ.1 hG.continuousOn).comp continuous_subtypeVal).subtype_mk _ }
  refine ⟨⟨e, ⟨radialExtend C f, hF.mono (subset_univ _), fun _ => rfl⟩,
    ⟨radialExtend D g, hG.mono (subset_univ _), fun _ => rfl⟩⟩, fun x => ?_, fun x => ?_, ?_⟩
  · change radialExtend C f x ∈ frontier D ↔ _
    rw [← hD.gauge_eq_one_iff, gauge_radialExtend hC hD hfm, hC.gauge_eq_one_iff]
  · change radialExtend C f x = _
    rw [radialExtend_of_mem_frontier hC x.2, hfφ x]
  · exact radialExtend_zero

/-! ### Polyhedra and the cube -/

/-- A bounded polyhedron `{x | ∀ i, ℓ i x ≤ 1}` (a neighbourhood of the origin) is a PL convex
body. -/
theorem isPLConvexBody_setOf_forall_le_one [Fintype ι] {ι' : Type*} [Fintype ι']
    (ℓ : ι' → (ι → ℝ) →L[ℝ] ℝ) (hb : Bornology.IsBounded {x | ∀ i, ℓ i x ≤ 1}) :
    IsPLConvexBody {x | ∀ i, ℓ i x ≤ 1} := by
  have hcl : IsClosed {x : ι → ℝ | ∀ i, ℓ i x ≤ 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (ℓ i).continuous continuous_const
  refine ⟨?_, hb.isCompact_closure.of_isClosed_subset hcl subset_closure, ?_, ?_⟩
  · simp only [ofPred_forall]
    exact convex_iInter fun i => convex_halfSpace_le (ℓ i).isLinear 1
  · have ho : IsOpen (⋂ i, {x : ι → ℝ | ℓ i x < 1}) :=
      isOpen_iInter_of_finite fun i => isOpen_lt (ℓ i).continuous continuous_const
    refine mem_of_superset (ho.mem_nhds ?_) fun x hx => ?_
    · simp only [mem_iInter, mem_ofPred_eq, map_zero]; exact fun _ => zero_lt_one
    · exact fun i => (mem_iInter.1 hx i).le
  · exact (isPLOn_polyGauge ℓ univ).congr fun v _ => gauge_setOf_forall_le_one ℓ v

/-- The coordinate forms `± xᵢ` cutting out the cube. -/
noncomputable def cubeForm (n : ℕ) (k : Fin n × Bool) : (Fin n → ℝ) →L[ℝ] ℝ :=
  if k.2 then ContinuousLinearMap.proj k.1 else -ContinuousLinearMap.proj k.1

theorem cubeForm_apply (n : ℕ) (i : Fin n) (b : Bool) (x : Fin n → ℝ) :
    cubeForm n (i, b) x = if b then x i else -x i := by
  cases b <;> rfl

theorem closedDisk_eq_setOf (n : ℕ) : closedDisk n = {x | ∀ k, cubeForm n k x ≤ 1} := by
  ext x
  simp only [closedDisk, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs, abs_le, mem_ofPred_eq, Prod.forall, Bool.forall_bool, cubeForm_apply,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h i => ⟨by linarith [(h i).1], (h i).2⟩,
    fun h i => ⟨by linarith [(h i).1], (h i).2⟩⟩

/-- The sup-norm cube is a PL convex body. -/
theorem isPLConvexBody_closedDisk (n : ℕ) : IsPLConvexBody (closedDisk n) := by
  rw [closedDisk_eq_setOf]
  refine isPLConvexBody_setOf_forall_le_one _ ?_
  rw [← closedDisk_eq_setOf]
  exact isBounded_closedBall

theorem frontier_closedDisk (n : ℕ) : frontier (closedDisk n) = diskBoundary n := by
  ext x
  rw [← (isPLConvexBody_closedDisk n).gauge_eq_one_iff, closedDisk, gauge_closedBall zero_le_one,
    div_one, diskBoundary, mem_sphere_zero_iff_norm]

end FCT.Geometry
