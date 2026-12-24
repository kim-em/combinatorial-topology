module

public import FCT.Alexander.Filling
public import FCT.Alexander.Pasting
public import TauCeti.Topology.PL.Inverse
public import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Neighborhood
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.Polyhedron.Simplex
public import TauCeti.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pseudo-radial projection between polyhedral spheres

Let `C = {x | ∀ j, ℓ j x ≤ 1}` and `D = {x | ∀ k, m k x ≤ 1}` be bounded polyhedra in `ℝ^ι` around
the origin, with gauges the polyhedral gauges `polyGauge ℓ` and `polyGauge m`. Their frontiers are
bi-PL homeomorphic (`exists_plHomeo_frontier_setOf_forall_le_one`), by **pseudo-radial
projection**: triangulate `frontier C` so that every simplex lies in one facet
`gaugeFacet ℓ j = {ℓ j = 1} ∩ C` of `C` and in one *linearity cone* `gaugeRegion m k` of the gauge
of `D` (where `m k` is the largest form and is nonnegative), send each vertex `v` radially to
`(polyGauge m v)⁻¹ • v ∈ frontier D`, and extend affinely over each simplex. On the simplex `s` the
map is the linear automorphism `lin s` rescaling the (linearly independent) vertices; so it maps
the cone over `s` onto itself, and the radial projection back onto `frontier C` is a bijection of
the simplex. Hence the simplexwise map is a bijection `frontier C → frontier D`, PL by
construction, with PL inverse by Tau Ceti's `isPiecewiseAffineOn_inverse_of_finite_simplex_cover`.
It keeps every linearity cone of the gauge of `D`: a point of `frontier C` in `gaugeRegion m k` is
sent into `gaugeRegion m k` (the **marked face** property: a facet of `C` inside the cone over a
face of `D` goes into that face).

The triangulation is Tau Ceti's subdivision of a big simplex along the facets of `C` and the
linearity cones of `D` (`exists_isSubdivision_convexHull_subset_of_inter_nonempty`), restricted to
the simplices on `frontier C`.

With `D` the sup-norm cube this is the **simplex/cube comparison**: every bounded polyhedron
`{x | ∀ j, ℓ j x ≤ 1}` is filled by itself, unconditionally
(`isPLBallFilling_setOf_forall_le_one` in `FCT.Alexander.Filling`).

This is step 2 of the native Alexander theorem (PLAN §5.2 W3). Compare C. P. Rourke and
B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972), Chapter 2
("Pseudo-radial projection", Lemma 2.19 and Corollary 2.20: cells are balls).

Only Mathlib and `TauCeti` are imported (with the sibling `FCT.Alexander.ConeExtension`).
-/

@[expose] public section

open Set Topology Filter Metric

namespace FCT.Geometry

/-! ### Linearity cones and facets of polyhedral gauges -/

section Region

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {J : Type*} [Fintype J]
  (ℓ : J → E →L[ℝ] ℝ)

/-- The **linearity cone** of `polyGauge ℓ` where `ℓ j` is the largest form and is nonnegative;
there the gauge is `ℓ j`. -/
def gaugeRegion (j : J) : Set E := {x | 0 ≤ ℓ j x ∧ ∀ i, ℓ i x ≤ ℓ j x}

/-- The **facet** `{ℓ j = 1}` of the polyhedron `{x | ∀ i, ℓ i x ≤ 1}`. -/
def gaugeFacet (j : J) : Set E := {x | ℓ j x = 1 ∧ ∀ i, ℓ i x ≤ 1}

variable {ℓ}

theorem polyGauge_eq_of_mem_gaugeRegion {j : J} {x : E} (hx : x ∈ gaugeRegion ℓ j) :
    polyGauge ℓ x = ℓ j x :=
  le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨hx.1, hx.2⟩) (le_polyGauge ℓ x j)

theorem exists_mem_gaugeRegion {x : E} (hx : 0 < polyGauge ℓ x) : ∃ j, x ∈ gaugeRegion ℓ j := by
  obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Option J))
    fun o : Option J => (o.elim 0 ℓ : E →L[ℝ] ℝ) x
  change polyGauge ℓ x = _ at ho
  rcases o with _ | j
  · simp only [Option.elim_none] at ho
    exact absurd ho (by simpa using hx.ne')
  · simp only [Option.elim_some] at ho
    exact ⟨j, ho ▸ hx.le, fun i => ho ▸ le_polyGauge ℓ x i⟩

omit [Fintype J] in
theorem gaugeFacet_subset_gaugeRegion (j : J) : gaugeFacet ℓ j ⊆ gaugeRegion ℓ j :=
  fun _ hx => ⟨hx.1 ▸ zero_le_one, fun i => hx.1 ▸ hx.2 i⟩

theorem polyGauge_eq_one_of_mem_gaugeFacet {j : J} {x : E} (hx : x ∈ gaugeFacet ℓ j) :
    polyGauge ℓ x = 1 :=
  (polyGauge_eq_of_mem_gaugeRegion (gaugeFacet_subset_gaugeRegion j hx)).trans hx.1

theorem exists_mem_gaugeFacet {x : E} (hx : polyGauge ℓ x = 1) : ∃ j, x ∈ gaugeFacet ℓ j := by
  obtain ⟨j, hj⟩ := exists_mem_gaugeRegion (ℓ := ℓ) (hx ▸ zero_lt_one)
  have h1 := (polyGauge_eq_of_mem_gaugeRegion hj).symm.trans hx
  exact ⟨j, h1, fun i => h1 ▸ hj.2 i⟩

omit [Fintype J] in
/-- Nonnegative combinations of points of a linearity cone stay in it. -/
theorem sum_smul_mem_gaugeRegion {j : J} {s : Finset E} {w : E → ℝ} (hw : ∀ v ∈ s, 0 ≤ w v)
    (hs : ∀ v ∈ s, v ∈ gaugeRegion ℓ j) : ∑ v ∈ s, w v • v ∈ gaugeRegion ℓ j := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (hw v hv) (hs v hv).1
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ((hs v hv).2 i) (hw v hv)

/-- On a linearity cone the gauge is additive on nonnegative combinations. -/
theorem polyGauge_sum_smul {j : J} {s : Finset E} {w : E → ℝ} (hw : ∀ v ∈ s, 0 ≤ w v)
    (hs : ∀ v ∈ s, v ∈ gaugeRegion ℓ j) :
    polyGauge ℓ (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * polyGauge ℓ v := by
  rw [polyGauge_eq_of_mem_gaugeRegion (sum_smul_mem_gaugeRegion hw hs)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [polyGauge_eq_of_mem_gaugeRegion (hs v hv)]

omit [Fintype J] in
theorem convex_gaugeFacet (j : J) : Convex ℝ (gaugeFacet ℓ j) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun i => ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul, hx.1, hy.1, mul_one, hab]
  · simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [hx.2 i, hy.2 i]

omit [Fintype J] in
theorem convex_gaugeRegion (j : J) : Convex ℝ (gaugeRegion ℓ j) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun i => ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [hx.1, hy.1]
  · simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [hx.2 i, hy.2 i]

theorem isConvexPolyhedron_gaugeRegion (j : J) : TauCeti.IsConvexPolyhedron (gaugeRegion ℓ j) := by
  convert TauCeti.isConvexPolyhedron_setOf_forall (fun o : Option J =>
    (o.elim (-ℓ j) fun i => ℓ i - ℓ j : E →L[ℝ] ℝ).toContinuousAffineMap) using 1
  ext x
  simp only [gaugeRegion, mem_ofPred_eq, Option.forall, Option.elim_none, Option.elim_some]
  simp

theorem isConvexPolyhedron_gaugeFacet (j : J) : TauCeti.IsConvexPolyhedron (gaugeFacet ℓ j) := by
  convert TauCeti.isConvexPolyhedron_setOf_forall (fun o : Option J =>
    o.elim (ContinuousAffineMap.const ℝ E 1 - (ℓ j).toContinuousAffineMap)
      fun i => (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ E 1) using 1
  ext x
  simp only [gaugeFacet, mem_ofPred_eq, Option.forall, Option.elim_none, Option.elim_some]
  simp only [ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
    sub_nonpos]
  simp only [ContinuousAffineMap.coe_const, Function.const_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.ge, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨le_antisymm (h2 j) h1, h2⟩

end Region

/-! ### Rescaling a linearly independent family -/

section Scale

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affinely independent family in an affine hyperplane missing the origin is linearly
independent. -/
theorem linearIndepOn_of_affineIndependent {s : Set E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ℓ : E →ₗ[ℝ] ℝ) (h : ∀ v ∈ s, ℓ v = 1) :
    LinearIndepOn ℝ id s := by
  change LinearIndependent ℝ ((↑) : s → E)
  rw [linearIndependent_iff']
  intro t g hg i hi
  have hsum : ∑ i ∈ t, g i = 0 := by
    have := congrArg ℓ hg
    simpa [map_sum, h _ (Subtype.prop _)] using this
  exact hs t g hsum (by rw [Finset.weightedVSub_eq_linear_combination _ hsum]; exact hg) i hi

open Classical in
/-- The linear automorphism rescaling each vector `v` of a linearly independent set `s` by
`c v ≠ 0` (and fixing a complement). -/
noncomputable def scaleEquiv (s : Set E) (hs : LinearIndepOn ℝ id s) (c : E → ℝ)
    (hc : ∀ v ∈ s, c v ≠ 0) : E ≃ₗ[ℝ] E :=
  let b := Module.Basis.extend (K := ℝ) (s := s) hs
  b.equiv (b.isUnitSMul (w := fun i => if (i : E) ∈ s then c i else 1) fun i => by
    by_cases h : (i : E) ∈ s
    · simpa [h] using hc _ h
    · simp [h]) (Equiv.refl _)

theorem scaleEquiv_apply_of_mem {s : Set E} (hs : LinearIndepOn ℝ id s)
    {c : E → ℝ} (hc : ∀ v ∈ s, c v ≠ 0) {v : E} (hv : v ∈ s) :
    scaleEquiv s hs c hc v = c v • v := by
  classical
  set i : hs.extend (subset_univ s) := ⟨v, Module.Basis.subset_extend (K := ℝ) hs hv⟩
  have hb : Module.Basis.extend hs i = v := Module.Basis.extend_apply_self hs i
  have := Module.Basis.equiv_apply (Module.Basis.extend hs) i
    ((Module.Basis.extend hs).isUnitSMul (w := fun i => if (i : E) ∈ s then c i else 1)
      fun i => by
        by_cases h : (i : E) ∈ s
        · simpa [h] using hc _ h
        · simp [h]) (Equiv.refl _)
  rw [hb, Module.Basis.isUnitSMul_apply, Equiv.refl_apply, hb] at this
  rw [scaleEquiv]
  convert this using 2
  simp [i, hv]

end Scale

/-! ### Triangulations adapted to two polyhedral gauges -/

section PseudoRadial

variable {ι : Type*} {J K : Type*} [Fintype J] [Fintype K]
  {ℓ : J → (ι → ℝ) →L[ℝ] ℝ} {m : K → (ι → ℝ) →L[ℝ] ℝ}

/-- A **radial triangulation** of the polyhedral sphere `polyGauge ℓ = 1` adapted to the facets of
`ℓ` and the linearity cones of `polyGauge m`: finitely many simplices, closed under faces and
meeting in common faces, each in one facet of `ℓ` and one linearity cone of `m`, covering the
sphere, and with every point in a simplex lying in each linearity cone that contains the point. -/
structure RadialTriangulation (ℓ : J → (ι → ℝ) →L[ℝ] ℝ) (m : K → (ι → ℝ) →L[ℝ] ℝ) where
  /-- The simplices. -/
  faces : Set (Finset (ι → ℝ))
  finite : faces.Finite
  indep : ∀ s ∈ faces, AffineIndependent ℝ ((↑) : ↥(s : Set (ι → ℝ)) → ι → ℝ)
  down_closed : ∀ s ∈ faces, ∀ u ⊆ s, u.Nonempty → u ∈ faces
  inter_subset : ∀ s ∈ faces, ∀ t ∈ faces,
    convexHull ℝ (s : Set (ι → ℝ)) ∩ convexHull ℝ ↑t ⊆ convexHull ℝ (↑s ∩ ↑t)
  facet : ∀ s ∈ faces, ∃ j, ∀ v ∈ s, v ∈ gaugeFacet ℓ j
  region : ∀ s ∈ faces, ∃ k, ∀ v ∈ s, v ∈ gaugeRegion m k
  cover : ∀ x : ι → ℝ, polyGauge ℓ x = 1 → ∃ s ∈ faces, x ∈ convexHull ℝ (s : Set (ι → ℝ)) ∧
    ∀ k, x ∈ gaugeRegion m k → ∀ v ∈ s, v ∈ gaugeRegion m k

namespace RadialTriangulation

variable (P : RadialTriangulation ℓ m)

omit [Fintype K] in
theorem convexHull_subset {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) :
    convexHull ℝ (s : Set (ι → ℝ)) ⊆ {x | polyGauge ℓ x = 1} := by
  obtain ⟨j, hj⟩ := P.facet s hs
  exact fun x hx => polyGauge_eq_one_of_mem_gaugeFacet
    (convexHull_min (fun v hv => hj v hv) (convex_gaugeFacet j) hx)

theorem polyGauge_smul (ℓ : J → (ι → ℝ) →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ι → ℝ) :
    polyGauge ℓ (t • x) = t * polyGauge ℓ x := by
  rw [← gauge_setOf_forall_le_one, ← gauge_setOf_forall_le_one, gauge_smul_of_nonneg ht,
    smul_eq_mul]

theorem polyGauge_zero (ℓ : J → (ι → ℝ) →L[ℝ] ℝ) : polyGauge ℓ 0 = 0 :=
  le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨le_rfl, fun i => by simp⟩) (polyGauge_nonneg _ _)

omit [Fintype K] in
theorem ne_zero_of_mem {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) {v : ι → ℝ} (hv : v ∈ s) :
    v ≠ 0 := by
  rintro rfl
  have := P.convexHull_subset hs (subset_convexHull ℝ _ hv)
  simp [polyGauge_zero] at this

omit [Fintype K] in
theorem linearIndepOn {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) :
    LinearIndepOn ℝ id (s : Set (ι → ℝ)) :=
  linearIndepOn_of_affineIndependent (P.indep s hs) (ℓ (P.facet s hs).choose).toLinearMap
    fun v hv => ((P.facet s hs).choose_spec v hv).1

open Classical in
/-- The linear automorphism of a simplex: each vertex `v` is rescaled to `(polyGauge m v)⁻¹ • v`
(identity on non-simplices). -/
noncomputable def lin (s : Finset (ι → ℝ)) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  if h : s ∈ P.faces ∧ ∀ v ∈ s, polyGauge m v ≠ 0 then
    scaleEquiv (s : Set (ι → ℝ)) (P.linearIndepOn h.1) (fun v => (polyGauge m v)⁻¹)
      fun v hv => inv_ne_zero (h.2 v hv)
  else LinearEquiv.refl ℝ _

variable {P}

section Pos

variable (hm : ∀ x ≠ 0, 0 < polyGauge m x)
include hm

theorem pos_of_mem {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) {v : ι → ℝ} (hv : v ∈ s) :
    0 < polyGauge m v :=
  hm v (P.ne_zero_of_mem hs hv)

theorem lin_apply_of_mem {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) {v : ι → ℝ} (hv : v ∈ s) :
    P.lin s v = (polyGauge m v)⁻¹ • v := by
  have h : s ∈ P.faces ∧ ∀ v ∈ s, polyGauge m v ≠ 0 :=
    ⟨hs, fun v hv => (pos_of_mem hm hs hv).ne'⟩
  rw [lin, dite_eq_left_of_eq_true (eq_true h)]
  exact scaleEquiv_apply_of_mem _ _ hv

theorem lin_sum {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) (w : (ι → ℝ) → ℝ) :
    P.lin s (∑ v ∈ s, w v • v) = ∑ v ∈ s, (w v * (polyGauge m v)⁻¹) • v := by
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun v hv => by rw [lin_apply_of_mem hm hs hv, smul_smul]

end Pos

open Classical in
/-- The **pseudo-radial projection**: on each simplex, the rescaling `lin`. -/
noncomputable def map (P : RadialTriangulation ℓ m) (x : ι → ℝ) : ι → ℝ :=
  if h : ∃ s ∈ P.faces, x ∈ convexHull ℝ (s : Set (ι → ℝ)) then P.lin h.choose x else x

section Pos

variable (hm : ∀ x ≠ 0, 0 < polyGauge m x)
include hm

theorem map_eq {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) {x : ι → ℝ}
    (hx : x ∈ convexHull ℝ (s : Set (ι → ℝ))) : P.map x = P.lin s x := by
  classical
  have h : ∃ s ∈ P.faces, x ∈ convexHull ℝ (s : Set (ι → ℝ)) := ⟨s, hs, hx⟩
  rw [map, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨ht, hxt⟩ := h.choose_spec
  set t := h.choose
  -- the two rescalings agree on the common vertices, hence on their span
  have hxu : x ∈ convexHull ℝ ((t : Set (ι → ℝ)) ∩ s) := P.inter_subset t ht s hs ⟨hxt, hx⟩
  have hspan : x ∈ Submodule.span ℝ ((t : Set (ι → ℝ)) ∩ s) :=
    convexHull_min Submodule.subset_span (Submodule.convex _) hxu
  have heq : EqOn (P.lin t : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (P.lin s) ((t : Set (ι → ℝ)) ∩ s) :=
    fun v hv => by
      change P.lin t v = P.lin s v
      rw [lin_apply_of_mem hm ht hv.1, lin_apply_of_mem hm hs hv.2]
  exact LinearMap.eqOn_span' heq hspan

/-- The pseudo-radial projection lands on the sphere `polyGauge m = 1` and keeps every linearity
cone of `polyGauge m`. -/
theorem map_mem {x : ι → ℝ} (hx : polyGauge ℓ x = 1) :
    polyGauge m (P.map x) = 1 ∧ ∀ k, x ∈ gaugeRegion m k → P.map x ∈ gaugeRegion m k := by
  obtain ⟨s, hs, hxs, hreg⟩ := P.cover x hx
  rw [P.map_eq hm hs hxs]
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  rw [P.lin_sum hm hs]
  have hw' : ∀ v ∈ s, 0 ≤ w v * (polyGauge m v)⁻¹ := fun v hv =>
    mul_nonneg (hw0 v hv) (inv_nonneg.2 (pos_of_mem hm hs hv).le)
  obtain ⟨k, hk⟩ := P.region s hs
  refine ⟨?_, fun k' hk' => sum_smul_mem_gaugeRegion hw' (hreg k' hk')⟩
  rw [polyGauge_sum_smul hw' hk, ← hw1]
  exact Finset.sum_congr rfl fun v hv => by
    rw [mul_assoc, inv_mul_cancel₀ (pos_of_mem hm hs hv).ne', mul_one]

/-- Conversely, a point of the sphere `polyGauge ℓ = 1` whose image lies in a linearity cone of
`polyGauge m` lies in that cone: the cone meets the cone over each simplex in a face. -/
theorem mem_gaugeRegion_of_map_mem {x : ι → ℝ} (hx : polyGauge ℓ x = 1) {k : K}
    (h : P.map x ∈ gaugeRegion m k) : x ∈ gaugeRegion m k := by
  classical
  obtain ⟨s, hs, hxs, -⟩ := P.cover x hx
  obtain ⟨k', hk'⟩ := P.region s hs
  rw [P.map_eq hm hs hxs] at h
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  rw [P.lin_sum hm hs] at h
  set a : (ι → ℝ) → ℝ := fun v => w v * (polyGauge m v)⁻¹
  have ha : ∀ v ∈ s, 0 ≤ a v := fun v hv =>
    mul_nonneg (hw0 v hv) (inv_nonneg.2 (pos_of_mem hm hs hv).le)
  -- the form `m k - m k'` is nonpositive on the simplex and nonnegative at the image
  have hle : ∀ v ∈ s, a v * (m k v - m k' v) ≤ 0 := fun v hv =>
    mul_nonpos_of_nonneg_of_nonpos (ha v hv) (sub_nonpos.2 ((hk' v hv).2 k))
  have hsum : 0 ≤ ∑ v ∈ s, a v * (m k v - m k' v) := by
    have := h.2 k'
    simp only [map_sum, map_smul, smul_eq_mul] at this
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hle).1 (le_antisymm (Finset.sum_nonpos hle) hsum)
  have hsupp : ∀ v ∈ s.filter (fun v => w v ≠ 0), v ∈ gaugeRegion m k := fun v hv => by
    rw [Finset.mem_filter] at hv
    have hav : a v ≠ 0 := mul_ne_zero hv.2 (inv_ne_zero (pos_of_mem hm hs hv.1).ne')
    have heq : m k v = m k' v := by
      have := hzero v hv.1
      rw [mul_eq_zero] at this
      exact sub_eq_zero.1 (this.resolve_left hav)
    exact ⟨heq ▸ (hk' v hv.1).1, fun i => heq ▸ (hk' v hv.1).2 i⟩
  rw [← Finset.sum_filter_of_ne (p := fun v => w v ≠ 0) fun v _ hv h0 => hv (by rw [h0, zero_smul])]
  exact sum_smul_mem_gaugeRegion (fun v hv => hw0 v (Finset.mem_filter.1 hv).1) hsupp

/-- Radial projection back onto the simplex: the image of a point of a simplex, scaled by the
inverse of its `ℓ`-gauge, lies in the same simplex. -/
theorem smul_lin_mem {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) {x : ι → ℝ}
    (hx : x ∈ convexHull ℝ (s : Set (ι → ℝ))) :
    0 < polyGauge ℓ (P.lin s x) ∧
      (polyGauge ℓ (P.lin s x))⁻¹ • P.lin s x ∈ convexHull ℝ (s : Set (ι → ℝ)) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  rw [P.lin_sum hm hs]
  set a : (ι → ℝ) → ℝ := fun v => w v * (polyGauge m v)⁻¹
  have ha : ∀ v ∈ s, 0 ≤ a v := fun v hv =>
    mul_nonneg (hw0 v hv) (inv_nonneg.2 (pos_of_mem hm hs hv).le)
  obtain ⟨j, hj⟩ := P.facet s hs
  have hreg : ∀ v ∈ s, v ∈ gaugeRegion ℓ j := fun v hv => gaugeFacet_subset_gaugeRegion j (hj v hv)
  have hμ : polyGauge ℓ (∑ v ∈ s, a v • v) = ∑ v ∈ s, a v := by
    rw [polyGauge_sum_smul ha hreg]
    exact Finset.sum_congr rfl fun v hv => by rw [polyGauge_eq_one_of_mem_gaugeFacet (hj v hv),
      mul_one]
  have hpos : 0 < ∑ v ∈ s, a v := by
    refine (Finset.sum_nonneg ha).lt_of_ne fun h0 => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg ha).1 h0.symm
    have hw : ∀ v ∈ s, w v = 0 := fun v hv => by
      have h := this v hv
      simp only [a, mul_eq_zero, inv_eq_zero] at h
      exact h.resolve_right (pos_of_mem hm hs hv).ne'
    rw [Finset.sum_eq_zero hw] at hw1
    exact zero_ne_one hw1
  rw [hμ]
  refine ⟨hpos, Finset.mem_convexHull'.2 ⟨fun v => (∑ v ∈ s, a v)⁻¹ * a v,
    fun v hv => mul_nonneg (inv_nonneg.2 hpos.le) (ha v hv), ?_, ?_⟩⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [smul_smul]

/-- Every point of the sphere `polyGauge m = 1` whose radial projection lies in a simplex is the
image of a point of the simplex. -/
theorem exists_lin_eq {s : Finset (ι → ℝ)} (hs : s ∈ P.faces) {y : ι → ℝ}
    (hy : polyGauge m y = 1) (hpos : 0 < polyGauge ℓ y)
    (hz : (polyGauge ℓ y)⁻¹ • y ∈ convexHull ℝ (s : Set (ι → ℝ))) :
    ∃ x ∈ convexHull ℝ (s : Set (ι → ℝ)), P.lin s x = y := by
  set t := polyGauge ℓ y
  obtain ⟨w, hw0, hw1, hwz⟩ := Finset.mem_convexHull'.1 hz
  obtain ⟨k, hk⟩ := P.region s hs
  have hy' : y = ∑ v ∈ s, (t * w v) • v := by
    rw [← smul_inv_smul₀ hpos.ne' y, ← hwz, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [smul_smul]
  have htw : ∀ v ∈ s, 0 ≤ t * w v := fun v hv => mul_nonneg hpos.le (hw0 v hv)
  have hsum : ∑ v ∈ s, t * w v * polyGauge m v = 1 := by
    rw [← hy, hy', polyGauge_sum_smul htw hk]
  refine ⟨∑ v ∈ s, (t * w v * polyGauge m v) • v, Finset.mem_convexHull'.2
    ⟨fun v => t * w v * polyGauge m v,
      fun v hv => mul_nonneg (htw v hv) (pos_of_mem hm hs hv).le, hsum, rfl⟩, ?_⟩
  rw [P.lin_sum hm hs, hy']
  exact Finset.sum_congr rfl fun v hv => by
    rw [mul_assoc (t * w v), mul_inv_cancel₀ (pos_of_mem hm hs hv).ne', mul_one]

/-- The pseudo-radial projection is injective on the sphere `polyGauge ℓ = 1`. -/
theorem injOn_map : InjOn P.map {x | polyGauge ℓ x = 1} := by
  classical
  intro x hx x' hx' hxx'
  obtain ⟨s, hs, hxs, -⟩ := P.cover x hx
  obtain ⟨s', hs', hxs', -⟩ := P.cover x' hx'
  set y := P.map x
  have hy : polyGauge m y = 1 := (P.map_mem hm hx).1
  have hys : P.lin s x = y := (P.map_eq hm hs hxs).symm
  have hys' : P.lin s' x' = y := (P.map_eq hm hs' hxs').symm.trans hxx'.symm
  obtain ⟨hpos, hz⟩ := P.smul_lin_mem hm hs hxs
  obtain ⟨-, hz'⟩ := P.smul_lin_mem hm hs' hxs'
  rw [hys] at hpos hz
  rw [hys'] at hz'
  -- the radial projection of `y` lies in the common face
  have hzu := P.inter_subset s hs s' hs' ⟨hz, hz'⟩
  rw [← Finset.coe_inter] at hzu
  have hu : s ∩ s' ∈ P.faces := P.down_closed s hs _ Finset.inter_subset_left
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hzu⟩))
  obtain ⟨x'', hx''u, hx''⟩ := P.exists_lin_eq hm hu hy hpos hzu
  have key {t : Finset (ι → ℝ)} (ht : t ∈ P.faces) (htu : s ∩ s' ⊆ t) {z : ι → ℝ}
      (hz : z ∈ convexHull ℝ (t : Set (ι → ℝ))) (hzy : P.lin t z = y) : z = x'' := by
    have hx''t : x'' ∈ convexHull ℝ (t : Set (ι → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 htu) hx''u
    refine (P.lin t).injective ?_
    rw [hzy, ← P.map_eq hm ht hx''t, P.map_eq hm hu hx''u, hx'']
  exact (key hs Finset.inter_subset_left hxs hys).trans
    (key hs' Finset.inter_subset_right hxs' hys').symm

variable (hl : ∀ x ≠ 0, 0 < polyGauge ℓ x)
include hl

/-- The pseudo-radial projection maps the sphere `polyGauge ℓ = 1` onto the sphere
`polyGauge m = 1`. -/
theorem image_map : P.map '' {x | polyGauge ℓ x = 1} = {y | polyGauge m y = 1} := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => (P.map_mem hm hx).1) fun y hy => ?_
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [polyGauge_zero] at hy
  have hpos := hl y hy0
  have hz : polyGauge ℓ ((polyGauge ℓ y)⁻¹ • y) = 1 := by
    rw [polyGauge_smul ℓ (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  obtain ⟨s, hs, hzs, -⟩ := P.cover _ hz
  obtain ⟨x, hxs, hxy⟩ := P.exists_lin_eq hm hs hy hpos hzs
  exact ⟨x, P.convexHull_subset hs hxs, (P.map_eq hm hs hxs).trans hxy⟩

end Pos

omit [Fintype K] in
theorem iUnion_convexHull (P : RadialTriangulation ℓ m) :
    ⋃ s : P.faces, convexHull ℝ (s.1 : Set (ι → ℝ)) = {x | polyGauge ℓ x = 1} := by
  refine Subset.antisymm (iUnion_subset fun s => P.convexHull_subset s.2) fun x hx => ?_
  obtain ⟨s, hs, hxs, -⟩ := P.cover x hx
  exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩

/-- The affine pieces of the pseudo-radial projection. -/
noncomputable def piece [Fintype ι] (P : RadialTriangulation ℓ m) (s : Finset (ι → ℝ)) :
    (ι → ℝ) →ᴬ[ℝ] (ι → ℝ) :=
  (LinearMap.toContinuousLinearMap (P.lin s : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))).toContinuousAffineMap

theorem piece_apply [Fintype ι] (P : RadialTriangulation ℓ m) (s : Finset (ι → ℝ)) (x : ι → ℝ) :
    P.piece s x = P.lin s x := rfl

section Pos

variable (hm : ∀ x ≠ 0, 0 < polyGauge m x)
include hm

/-- The pseudo-radial projection is piecewise affine on the sphere `polyGauge ℓ = 1`. -/
theorem isPiecewiseAffineOn_map [Fintype ι] :
    TauCeti.IsPiecewiseAffineOn P.map {x | polyGauge ℓ x = 1} := by
  have : Finite P.faces := P.finite.to_subtype
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := P.faces)
    (C := fun s => convexHull ℝ (s.1 : Set (ι → ℝ))) (A := fun s => P.piece s.1)
    (fun s => (P.indep s.1 s.2).isConvexPolyhedron_convexHull) P.iUnion_convexHull.ge
    fun s x hx => P.map_eq hm s.2 hx.2

variable (hl : ∀ x ≠ 0, 0 < polyGauge ℓ x)
include hl

/-- Its inverse is piecewise affine on the sphere `polyGauge m = 1`. -/
theorem isPiecewiseAffineOn_invFunOn_map [Fintype ι] :
    TauCeti.IsPiecewiseAffineOn (Function.invFunOn P.map {x | polyGauge ℓ x = 1})
      {y | polyGauge m y = 1} := by
  have : Finite P.faces := P.finite.to_subtype
  have h := TauCeti.isPiecewiseAffineOn_inverse_of_finite_simplex_cover
    (fun s : P.faces => (s.1 : Set (ι → ℝ))) (fun s => P.piece s.1)
    (fun s x hx => P.map_eq hm s.2 hx)
    (fun s => (P.indep s.1 s.2).image_of_injOn (A := (P.piece s.1).toAffineMap)
      (f := P.piece s.1) (fun _ _ => rfl) (P.lin s.1).injective.injOn)
    (fun x hx => (P.injOn_map hm).leftInvOn_invFunOn (P.iUnion_convexHull ▸ hx))
  rwa [P.iUnion_convexHull, P.image_map hm hl] at h

end Pos

end RadialTriangulation

/-- **Adapted triangulations exist.** Subdivide a big simplex around the bounded polyhedron
`{x | ∀ j, ℓ j x ≤ 1}` along its facets and the linearity cones of `polyGauge m`, and keep the
simplices lying in a facet. -/
theorem exists_radialTriangulation [Fintype ι] (hb : Bornology.IsBounded {x : ι → ℝ | ∀ j, ℓ j x ≤ 1})
    (hm : ∀ x ≠ 0, 0 < polyGauge m x) : Nonempty (RadialTriangulation ℓ m) := by
  classical
  -- a finite complex whose space contains the polyhedron
  obtain ⟨K₀, hK₀f, hK₀n, -⟩ :=
    Geometry.SimplicialComplex.exists_finite_space_mem_nhds_subset (x := (0 : ι → ℝ)) univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hK₀n
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : ι → ℝ)
  set c : ℝ := (|R| + 1) / r
  have hc : 0 < c := div_pos (by positivity) hr
  let K := K₀.map (fun x => c • x) (fun x _ y _ h => smul_right_injective _ hc.ne' h)
    fun _ _ => ⟨(c • LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hspace : K.space = (fun x => c • x) '' K₀.space := Geometry.SimplicialComplex.space_map
  have hCK : {x : ι → ℝ | ∀ j, ℓ j x ≤ 1} ⊆ K.space := fun x hx => by
    rw [hspace]
    refine ⟨c⁻¹ • x, hball ?_, smul_inv_smul₀ hc.ne' x⟩
    have hxR := hR hx
    rw [mem_ball_zero_iff] at hxR ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc]
    calc ‖x‖ < |R| + 1 := hxR.trans_le ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
      _ = c * r := by rw [div_mul_cancel₀ _ hr.ne']
  -- subdivide along the facets and the linearity cones
  obtain ⟨K₁, hK₁, hK₁f, hsub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hKf
      (C := Sum.elim (gaugeFacet ℓ) (gaugeRegion m))
      (Sum.forall.2 ⟨isConvexPolyhedron_gaugeFacet, isConvexPolyhedron_gaugeRegion⟩)
  have hrel {s : Finset (ι → ℝ)} (hs : s ∈ K₁.faces) :
      ∃ x, x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (ι → ℝ))) :=
    ((Finset.coe_nonempty.2 (K₁.nonempty_of_mem_faces hs)).convexHull (𝕜 := ℝ)).intrinsicInterior
      (convex_convexHull ℝ _)
  refine ⟨{ faces := {s | s ∈ K₁.faces ∧ ∃ j, convexHull ℝ (s : Set (ι → ℝ)) ⊆ gaugeFacet ℓ j}
            finite := hK₁f.subset fun s hs => hs.1
            indep := fun s hs => K₁.indep hs.1
            down_closed := fun s hs u hu hne => ⟨K₁.down_closed hs.1 hu hne, hs.2.choose,
              (convexHull_mono (Finset.coe_subset.2 hu)).trans hs.2.choose_spec⟩
            inter_subset := fun s hs t ht => K₁.inter_subset_convexHull hs.1 ht.1
            facet := fun s hs => ⟨hs.2.choose, fun v hv => hs.2.choose_spec
              (subset_convexHull ℝ _ hv)⟩
            region := fun s hs => ?_
            cover := fun x hx => ?_ }⟩
  · obtain ⟨x, hx⟩ := hrel hs.1
    have h1 := polyGauge_eq_one_of_mem_gaugeFacet (hs.2.choose_spec (intrinsicInterior_subset hx))
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [RadialTriangulation.polyGauge_zero] at h1
    obtain ⟨k, hk⟩ := exists_mem_gaugeRegion (hm x hx0)
    exact ⟨k, fun v hv => hsub s hs.1 (Sum.inr k) ⟨x, hx, hk⟩ (subset_convexHull ℝ _ hv)⟩
  · have hxC : x ∈ {x : ι → ℝ | ∀ j, ℓ j x ≤ 1} := ((polyGauge_le_iff _ _ _).1 hx.le).2
    obtain ⟨s, ⟨hs, hxs⟩, -⟩ :=
      Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior (hK₁.space_eq ▸ hCK hxC)
    obtain ⟨j, hj⟩ := exists_mem_gaugeFacet hx
    exact ⟨s, ⟨hs, j, hsub s hs (Sum.inl j) ⟨x, hxs, hj⟩⟩, intrinsicInterior_subset hxs,
      fun k hk v hv => hsub s hs (Sum.inr k) ⟨x, hxs, hk⟩ (subset_convexHull ℝ _ hv)⟩

theorem polyGauge_pos_of_isBounded [Fintype ι] (hb : Bornology.IsBounded {x : ι → ℝ | ∀ j, ℓ j x ≤ 1})
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < polyGauge ℓ x := by
  rw [← gauge_setOf_forall_le_one]
  exact (gauge_nonneg x).lt_of_ne' ((isPLConvexBody_setOf_forall_le_one ℓ hb).gauge_eq_zero_iff.not.2
    hx)

theorem frontier_setOf_forall_le_one [Fintype ι] (hb : Bornology.IsBounded {x : ι → ℝ | ∀ j, ℓ j x ≤ 1}) :
    frontier {x : ι → ℝ | ∀ j, ℓ j x ≤ 1} = {x | polyGauge ℓ x = 1} := by
  ext x
  rw [← (isPLConvexBody_setOf_forall_le_one ℓ hb).gauge_eq_one_iff, gauge_setOf_forall_le_one]
  rfl

/-- **Pseudo-radial projection.** The frontiers of two bounded polyhedra
`{x | ∀ j, ℓ j x ≤ 1}` and `{x | ∀ k, m k x ≤ 1}` in `ℝ^ι` are bi-PL homeomorphic, by a map
carrying the part of the first frontier in each linearity cone `gaugeRegion m k` of the gauge of
the second exactly into that cone. -/
theorem exists_plHomeo_frontier_setOf_forall_le_one [Fintype ι]
    (hC : Bornology.IsBounded {x : ι → ℝ | ∀ j, ℓ j x ≤ 1})
    (hD : Bornology.IsBounded {x : ι → ℝ | ∀ k, m k x ≤ 1}) :
    ∃ φ : PLHomeo (frontier {x : ι → ℝ | ∀ j, ℓ j x ≤ 1}) (frontier {x : ι → ℝ | ∀ k, m k x ≤ 1}),
      ∀ (x : frontier {x : ι → ℝ | ∀ j, ℓ j x ≤ 1}) k,
        (φ.homeo x : ι → ℝ) ∈ gaugeRegion m k ↔ (x : ι → ℝ) ∈ gaugeRegion m k := by
  have hl := fun x (hx : x ≠ 0) => polyGauge_pos_of_isBounded hC hx
  have hm := fun x (hx : x ≠ 0) => polyGauge_pos_of_isBounded hD hx
  obtain ⟨P⟩ := exists_radialTriangulation hC hm
  rw [frontier_setOf_forall_le_one hC, frontier_setOf_forall_le_one hD]
  have himg := P.image_map hm hl
  refine ⟨PLHomeo.ofIsPLOn P.map (Function.invFunOn P.map {x | polyGauge ℓ x = 1})
    (P.isPiecewiseAffineOn_map hm).isPLOn (P.isPiecewiseAffineOn_invFunOn_map hm hl).isPLOn
    (fun x hx => (P.map_mem hm hx).1) (fun y hy => Function.invFunOn_mem (himg.ge hy))
    (fun x hx => (P.injOn_map hm).leftInvOn_invFunOn hx)
    (fun y hy => Function.invFunOn_eq (himg.ge hy)), fun x k =>
      ⟨P.mem_gaugeRegion_of_map_mem hm x.2, (P.map_mem hm x.2).2 k⟩⟩

end PseudoRadial

/-! ### The simplex/cube comparison -/

section Cube

variable {n : ℕ} {J : Type*} [Fintype J] {ℓ : J → (Fin n → ℝ) →L[ℝ] ℝ}

omit [Fintype J] in
/-- The cube is a convex polyhedron. -/
theorem isConvexPolyhedron_closedDisk (n : ℕ) : TauCeti.IsConvexPolyhedron (closedDisk n) := by
  rw [closedDisk_eq_setOf]
  convert TauCeti.isConvexPolyhedron_setOf_forall (fun k =>
    (cubeForm n k).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin n → ℝ) 1) using 1
  ext x
  simp

/-- **Polytope frontiers are PL spheres.** The frontier of a bounded polyhedron
`{x | ∀ j, ℓ j x ≤ 1}` in `ℝⁿ` is bi-PL homeomorphic to the boundary of the cube, by a map carrying
the part of the frontier in the cone over each face of the cube exactly onto that face. -/
theorem exists_plHomeo_frontier_diskBoundary
    (hb : Bornology.IsBounded {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) :
    ∃ φ : PLHomeo (frontier {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) (diskBoundary n),
      ∀ (x : frontier {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) k,
        (φ.homeo x : Fin n → ℝ) ∈ gaugeRegion (cubeForm n) k ↔
          (x : Fin n → ℝ) ∈ gaugeRegion (cubeForm n) k := by
  have hD : Bornology.IsBounded {x : Fin n → ℝ | ∀ k, cubeForm n k x ≤ 1} := by
    rw [← closedDisk_eq_setOf]
    exact isBounded_closedBall
  rw [← frontier_closedDisk, closedDisk_eq_setOf]
  exact exists_plHomeo_frontier_setOf_forall_le_one hb hD

/-- **Bounded polyhedra are filled by themselves**, unconditionally: the simplex/cube comparison
supplies the chart of the frontier that the convex case asks for. -/
theorem isPLBallFilling_setOf_forall_le_one
    (hb : Bornology.IsBounded {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) :
    IsPLBallFilling n (frontier {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) {x | ∀ j, ℓ j x ≤ 1} :=
  (isPLConvexBody_setOf_forall_le_one ℓ hb).isPLBallFilling
    (exists_plHomeo_frontier_diskBoundary hb).choose

/-- The face `k` of the cube: its part of the boundary in the cone `gaugeRegion (cubeForm n) k`
(for `k = (i, b)`, the face `xᵢ = 1` if `b`, `xᵢ = -1` otherwise). -/
noncomputable def cubeFace (n : ℕ) (k : Fin n × Bool) : Set (Fin n → ℝ) :=
  diskBoundary n ∩ gaugeRegion (cubeForm n) k

/-- **Filling charts with marked faces.** A bounded polyhedron `C = {x | ∀ j, ℓ j x ≤ 1}` has a
bi-PL chart onto the cube carrying `frontier C` exactly onto the cube boundary and, for every face
`k` of the cube, the part of `frontier C` in the cone over that face exactly onto the face. -/
theorem exists_plHomeo_closedDisk_cubeFace
    (hb : Bornology.IsBounded {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) :
    ∃ Φ : PLHomeo {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1} (closedDisk n),
      (∀ x, (Φ.homeo x : Fin n → ℝ) ∈ diskBoundary n ↔
        (x : Fin n → ℝ) ∈ frontier {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) ∧
      ∀ x k, (Φ.homeo x : Fin n → ℝ) ∈ cubeFace n k ↔
        (x : Fin n → ℝ) ∈ frontier {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1} ∩ gaugeRegion (cubeForm n) k := by
  have hC := isPLConvexBody_setOf_forall_le_one ℓ hb
  have key : ∃ ψ : PLHomeo (frontier {x : Fin n → ℝ | ∀ j, ℓ j x ≤ 1}) (frontier (closedDisk n)),
      ∀ x k, (ψ.homeo x : Fin n → ℝ) ∈ gaugeRegion (cubeForm n) k ↔
        (x : Fin n → ℝ) ∈ gaugeRegion (cubeForm n) k := by
    rw [frontier_closedDisk]
    exact exists_plHomeo_frontier_diskBoundary hb
  obtain ⟨φ, hφ⟩ := key
  obtain ⟨Φ, hΦ, hΦφ, -⟩ := hC.exists_plHomeo (isPLConvexBody_closedDisk n) φ
  refine ⟨Φ, fun x => by rw [← frontier_closedDisk]; exact hΦ x, fun x k => ?_⟩
  rw [cubeFace, mem_inter_iff, mem_inter_iff, ← frontier_closedDisk]
  constructor
  · rintro ⟨h1, h2⟩
    have hx := (hΦ x).1 h1
    refine ⟨hx, ?_⟩
    have := (hφ ⟨x, hx⟩ k).1
    rw [← hΦφ ⟨x, hx⟩] at this
    exact this h2
  · rintro ⟨hx, h2⟩
    refine ⟨(hΦ x).2 hx, ?_⟩
    have := (hφ ⟨x, hx⟩ k).2 h2
    rwa [← hΦφ ⟨x, hx⟩] at this

end Cube

end FCT.Geometry
