module

public import FCT.Alexander.Triangulation
public import FCT.Alexander.SimplePolygon
public import FCT.Alexander.PLArith
public import TauCeti.Topology.PL.Lipschitz
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# PL extension of edgewise affine functions from a simple polygon

The stack lemma of the native Alexander theorem (PLAN §5.2 W3, step 10, base case; FCT/Alexander/
Stack.lean) builds a level-preserving PL automorphism of `ℝ³` from PL functions on the plane with
prescribed values on a simple polygon. This file supplies them: every function on the vertices of a
simple polygon `l ⊆ ℝᵐ`, interpolated affinely along the edges, extends to a globally Lipschitz
PL function on `ℝᵐ` (`IsSimplePolygon.exists_isPLOn_extend`).

The proof triangulates a sup-norm ball `Q` around the polygon, subdivides the triangulation along
the edges (Tau Ceti `exists_isSubdivision_convexHull_subset_of_inter_nonempty`), so that the
carrier of every point of an edge lies in that edge, and interpolates the prescribed vertex values
simplexwise (Tau Ceti `exists_continuousOn_simplexwise_affine`). The result is piecewise affine on
the convex set `Q`, hence Lipschitz there (Tau Ceti `IsPiecewiseAffineOn.exists_lipschitzOnWith`),
and the coordinatewise clamp onto `Q` extends it to the whole space. Two edges meet only in a common
vertex, where both interpolations take the vertex value
(`IsSimplePolygon.lineMap_eq_of_lineMap_eq`), so the vertex values are well defined.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

section Edges

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {l : List E}

/-- The two ends of an edge of a simple polygon are distinct. -/
theorem IsSimplePolygon.fst_ne_snd (h : IsSimplePolygon l) {e : E × E} (he : e ∈ cycleEdges l) :
    e.1 ≠ e.2 := by
  obtain ⟨c, hc⟩ := exists_mem_cycleEdges_fst (snd_mem_of_mem_cycleEdges he)
  obtain ⟨l', hl'⟩ := exists_isRotated_of_mem_cycleEdges h.nodup h.three_le_length
    (a := e.1) (b := e.2) he hc
  have hnd := hl'.nodup_iff.1 h.nodup
  intro heq
  rw [heq] at hnd
  simp at hnd

/-- A point of an edge that is one of its ends has parameter `0` or `1`, and the interpolated
value there is the value at that end. -/
theorem lineMap_eq_of_lineMap_mem_pair {p q x : E} (hpq : p ≠ q) (c : E → ℝ) {s : ℝ}
    (hs : AffineMap.lineMap p q s = x) (hx : x = p ∨ x = q) :
    AffineMap.lineMap (c p) (c q) s = c x := by
  rcases hx with rfl | rfl
  · have : s = 0 := AffineMap.lineMap_injective ℝ hpq (hs.trans (AffineMap.lineMap_apply_zero _ _).symm)
    rw [this, AffineMap.lineMap_apply_zero]
  · have : s = 1 := AffineMap.lineMap_injective ℝ hpq (hs.trans (AffineMap.lineMap_apply_one _ _).symm)
    rw [this, AffineMap.lineMap_apply_one]

/-- **Edge interpolations agree.** A point on two edges of a simple polygon gets the same
interpolated value from both. -/
theorem IsSimplePolygon.lineMap_eq_of_lineMap_eq (h : IsSimplePolygon l) (c : E → ℝ)
    {e f : E × E} (he : e ∈ cycleEdges l) (hf : f ∈ cycleEdges l) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : AffineMap.lineMap e.1 e.2 s = AffineMap.lineMap f.1 f.2 t) :
    AffineMap.lineMap (c e.1) (c e.2) s = AffineMap.lineMap (c f.1) (c f.2) t := by
  by_cases hef : e = f
  · subst hef
    rw [AffineMap.lineMap_injective ℝ (h.fst_ne_snd he) hx]
  · have hxe : AffineMap.lineMap e.1 e.2 s ∈ segment ℝ e.1 e.2 := by
      rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
    have hxf : AffineMap.lineMap e.1 e.2 s ∈ segment ℝ f.1 f.2 := by
      rw [segment_eq_image_lineMap, hx]; exact ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := h.segment_inter_subset e he f hf hef ⟨hxe, hxf⟩
    rw [lineMap_eq_of_lineMap_mem_pair (h.fst_ne_snd he) c rfl h1,
      lineMap_eq_of_lineMap_mem_pair (h.fst_ne_snd hf) c hx.symm h2]

end Edges

variable {m : ℕ}

/-- The sup-norm ball of radius `R` is a convex polyhedron. -/
theorem isConvexPolyhedron_closedBall_zero {R : ℝ} (hR : 0 ≤ R) :
    TauCeti.IsConvexPolyhedron (Metric.closedBall (0 : Fin m → ℝ) R) := by
  convert TauCeti.isConvexPolyhedron_setOf_forall (fun k =>
    (cubeForm m k).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin m → ℝ) R) using 1
  ext x
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR, Real.norm_eq_abs, abs_le,
    mem_ofPred_eq, Prod.forall, Bool.forall_bool, ContinuousAffineMap.sub_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
    Function.const_apply, sub_nonpos,
    cubeForm_apply, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h i => ⟨by linarith [(h i).1], (h i).2⟩, fun h i => ⟨by linarith [(h i).1], (h i).2⟩⟩

/-- The coordinatewise clamp onto the sup-norm ball of radius `R`. -/
def clampBall (R : ℝ) (x : Fin m → ℝ) : Fin m → ℝ := fun i => max (-R) (min R (x i))

theorem clampBall_mem {R : ℝ} (hR : 0 ≤ R) (x : Fin m → ℝ) :
    clampBall R x ∈ Metric.closedBall (0 : Fin m → ℝ) R := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
  intro i
  simp only [clampBall, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampBall_of_mem {R : ℝ} {x : Fin m → ℝ} (hx : x ∈ Metric.closedBall (0 : Fin m → ℝ) R) :
    clampBall R x = x := by
  have hR : 0 ≤ R := le_trans (norm_nonneg _) (mem_closedBall_zero_iff.1 hx)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR] at hx
  funext i
  have := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hx i))
  simp only [clampBall]
  rw [min_eq_right this.2, max_eq_right this.1]

theorem dist_clampBall_le (R : ℝ) (x y : Fin m → ℝ) :
    dist (clampBall R x) (clampBall R y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  simp only [clampBall, Real.dist_eq]
  calc |max (-R) (min R (x i)) - max (-R) (min R (y i))|
      ≤ |min R (x i) - min R (y i)| := by
        rw [max_comm (-R), max_comm (-R)]; exact abs_max_sub_max_le_abs _ _ _
    _ ≤ |x i - y i| := by
        rw [min_comm R, min_comm R]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        simp
    _ ≤ dist x y := by rw [← Real.dist_eq]; exact dist_le_pi_dist x y i

theorem isPLOn_clampBall (R : ℝ) : TauCeti.IsPLOn (clampBall (m := m) R) univ :=
  isPLOn_pi_fin fun i => (isPLOn_const _ _).max ((isPLOn_const _ _).min (isPLOn_apply i univ))

/-- **PL extension from a simple polygon.** Every function `c` on the vertices of a simple polygon
of `ℝᵐ`, interpolated affinely along each edge, is the restriction of a Lipschitz PL function on
`ℝᵐ`. -/
theorem IsSimplePolygon.exists_isPLOn_extend {l : List (Fin m → ℝ)} (h : IsSimplePolygon l)
    (c : (Fin m → ℝ) → ℝ) :
    ∃ F : (Fin m → ℝ) → ℝ, TauCeti.IsPLOn F univ ∧ (∃ K, LipschitzWith K F) ∧
      ∀ e ∈ cycleEdges l, ∀ s ∈ Icc (0 : ℝ) 1,
        F (AffineMap.lineMap e.1 e.2 s) = AffineMap.lineMap (c e.1) (c e.2) s := by
  classical
  -- a sup-norm ball around the polygon
  have hPc : IsCompact (polygonSet l) := by
    rw [polygonSet_eq_biUnion h.ne_nil]
    exact (cycleEdges l).finite_toSet.isCompact_biUnion fun e _ => by
      rw [← convexHull_pair]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨R, hR0, hRP⟩ := hPc.isBounded.subset_closedBall_lt 0 0
  set Q := Metric.closedBall (0 : Fin m → ℝ) R with hQ
  have hQc : IsCompact Q := isCompact_closedBall 0 R
  obtain ⟨K₀, hK₀f, hK₀Q⟩ := IsPolyhedralSet.exists_simplicialComplex
    (isConvexPolyhedron_closedBall_zero hR0.le).isPolyhedralSet hQc
  -- subdivide along the edges
  let J := {e // e ∈ cycleEdges l}
  have : Finite J := (cycleEdges l).finite_toSet.to_subtype
  obtain ⟨K, hKK₀, hKf, hKC⟩ := Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty
    hK₀f (C := fun e : J => segment ℝ e.1.1 e.1.2) fun e => by
      rw [← convexHull_pair]
      exact (Set.toFinite _).isConvexPolyhedron_convexHull
  have hKQ : K.space = Q := hKK₀.space_eq.trans hK₀Q
  -- the vertex values
  let P : (Fin m → ℝ) → Prop := fun v =>
    ∃ p : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ, p.1 ∈ cycleEdges l ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      v = AffineMap.lineMap p.1.1 p.1.2 p.2
  let hv : (Fin m → ℝ) → ℝ := fun v =>
    if hP : P v then AffineMap.lineMap (c hP.choose.1.1) (c hP.choose.1.2) hP.choose.2 else 0
  have hv_eq {e : (Fin m → ℝ) × (Fin m → ℝ)} (he : e ∈ cycleEdges l) {s : ℝ}
      (hs : s ∈ Icc (0 : ℝ) 1) :
      hv (AffineMap.lineMap e.1 e.2 s) = AffineMap.lineMap (c e.1) (c e.2) s := by
    have hP : P (AffineMap.lineMap e.1 e.2 s) := ⟨(e, s), he, hs, rfl⟩
    simp only [hv, hP, ↓reduceDIte]
    obtain ⟨h1, h2, h3⟩ := hP.choose_spec
    exact h.lineMap_eq_of_lineMap_eq c h1 he h2 hs h3.symm
  -- simplexwise interpolation
  have hKlf : LocallyFinite fun s : K.faces => convexHull ℝ (s : Set (Fin m → ℝ)) := by
    have : Finite K.faces := hKf.to_subtype
    exact locallyFinite_of_finite _
  obtain ⟨F₀, -, -, hA⟩ := Geometry.SimplicialComplex.exists_continuousOn_simplexwise_affine K hKlf hv
  choose A hAv hAF using hA
  have hF₀pa : TauCeti.IsPiecewiseAffineOn F₀ Q := by
    have : Finite K.faces := hKf.to_subtype
    refine TauCeti.isPiecewiseAffineOn_of_finite (C := fun s : K.faces => convexHull ℝ (s : Set _))
      (A := fun s => A s.1 s.2) (fun s => (K.indep s.2).isConvexPolyhedron_convexHull) ?_
      (fun s => (hAF s.1 s.2).mono inter_subset_right)
    rw [← hKQ]
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨L, hL⟩ := hF₀pa.exists_lipschitzOnWith (convex_closedBall 0 R)
  refine ⟨F₀ ∘ clampBall R, ?_, ⟨L, ?_⟩, ?_⟩
  · exact hF₀pa.isPLOn.comp (isPLOn_clampBall R) fun x _ => clampBall_mem hR0.le x
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact (hL.dist_le_mul _ (clampBall_mem hR0.le x) _ (clampBall_mem hR0.le y)).trans
      (mul_le_mul_of_nonneg_left (dist_clampBall_le R x y) L.2)
  · intro e he s hs
    have hxP : AffineMap.lineMap e.1 e.2 s ∈ polygonSet l := segment_subset_polygonSet he (by
      rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩)
    have hxQ := hRP hxP
    simp only [Function.comp_apply, clampBall_of_mem hxQ]
    rw [← hKQ] at hxQ
    obtain ⟨t, ⟨ht, hxt⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hxQ
    have hts : convexHull ℝ (t : Set (Fin m → ℝ)) ⊆ segment ℝ e.1 e.2 :=
      hKC t ht ⟨e, he⟩ ⟨_, hxt, by rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩⟩
    -- the affine interpolation along the edge
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (sub_ne_zero.2 (h.fst_ne_snd he).symm)
    let φ : (Fin m → ℝ) →L[ℝ] ℝ := ((e.2 - e.1) i)⁻¹ • ContinuousLinearMap.proj i
    have hφ : φ (e.2 - e.1) = 1 := by
      change ((e.2 - e.1) i)⁻¹ * (e.2 - e.1) i = 1
      exact inv_mul_cancel₀ hi
    let Λ : (Fin m → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.lineMap (c e.1) (c e.2) : ℝ →ᵃ[ℝ] ℝ).comp
      ((φ : (Fin m → ℝ) →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ (Fin m → ℝ) (φ e.1))
    have hΛ (r : ℝ) : Λ (AffineMap.lineMap e.1 e.2 r) = AffineMap.lineMap (c e.1) (c e.2) r := by
      have : φ (AffineMap.lineMap e.1 e.2 r) - φ e.1 = r := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, hφ, smul_eq_mul,
          mul_one, add_sub_cancel_right]
      simp only [Λ, AffineMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
        LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe, AffineMap.const_apply, this]
    have hagree : EqOn (A t ht).toAffineMap Λ (t : Set (Fin m → ℝ)) := by
      intro v hv'
      obtain ⟨r, hr, hrv⟩ := (segment_eq_image_lineMap ℝ e.1 e.2).subst
        (motive := fun X => v ∈ X) (hts (subset_convexHull ℝ _ hv'))
      change A t ht v = Λ v
      rw [hAv t ht hv', ← hrv, hv_eq he hr, hΛ]
    rw [hAF t ht (intrinsicInterior_subset hxt)]
    change (A t ht).toAffineMap _ = _
    rw [AffineMap.eqOn_affineSpan hagree (convexHull_subset_affineSpan _ (intrinsicInterior_subset hxt)),
      hΛ]

end FCT.Geometry
