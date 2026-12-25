module

public import FCT.Alexander.Ambient
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Triangulated PL spheres with a generic height

The first part of step 9 of the native Alexander theorem (PLAN §5.2 W3): **compact polyhedral
sets are triangulated** (`IsPolyhedralSet.exists_simplicialComplex`: a finite geometric simplicial
complex with the set as its space), and **finite sets have generic heights**
(`exists_injOn_of_finite`: a linear functional injective on the set). Hence every PL sphere
`S ⊆ ℝⁿ` (a set bi-PL homeomorphic to the cube boundary) is the space of a finite complex `K`
with a linear height injective on the vertices of `K` (`PLHomeo.exists_triangulation_injOn`).

The triangulation follows the proof of the pseudo-radial triangulation
(`exists_radialTriangulation`): a big simplex around the set (Tau Ceti
`exists_finite_space_mem_nhds_subset`, scaled), subdivided along the convex pieces of the set
(Tau Ceti `exists_isSubdivision_convexHull_subset_of_inter_nonempty`), restricted to the
simplices inside the set (Tau Ceti `restrictConvexHull`). A point of the set lies in the relative
interior of a unique simplex of the subdivision, which then lies in the piece containing the
point. The generic height avoids the kernels of the finitely many differences of points of the
set (Mathlib `Module.exists_dual_forall_apply_ne_zero`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

variable {m : ℕ}

/-- **Compact polyhedral sets are triangulated**: a compact finite union of convex polyhedra in
`ℝᵐ` is the space of a finite geometric simplicial complex. -/
theorem IsPolyhedralSet.exists_simplicialComplex {S : Set (Fin m → ℝ)} (hS : IsPolyhedralSet S)
    (hc : IsCompact S) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin m → ℝ), K.faces.Finite ∧ K.space = S := by
  classical
  obtain ⟨N, P, hP, rfl⟩ := hS
  -- a finite complex whose space contains the set
  obtain ⟨K₀, hK₀f, hK₀n, -⟩ :=
    Geometry.SimplicialComplex.exists_finite_space_mem_nhds_subset (x := (0 : Fin m → ℝ)) Filter.univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hK₀n
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : Fin m → ℝ)
  set c : ℝ := (|R| + 1) / r
  have hc0 : 0 < c := div_pos (by positivity) hr
  let K := K₀.map (fun x => c • x) (fun x _ y _ h => smul_right_injective _ hc0.ne' h)
    fun _ _ => ⟨(c • LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hspace : K.space = (fun x => c • x) '' K₀.space := Geometry.SimplicialComplex.space_map
  have hSK : (⋃ i, P i) ⊆ K.space := fun x hx => by
    rw [hspace]
    refine ⟨c⁻¹ • x, hball ?_, smul_inv_smul₀ hc0.ne' x⟩
    have hxR := hR hx
    rw [mem_ball_zero_iff] at hxR ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le), inv_mul_lt_iff₀ hc0]
    calc ‖x‖ < |R| + 1 := hxR.trans_le ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
      _ = c * r := by rw [div_mul_cancel₀ _ hr.ne']
  -- subdivide along the pieces and keep the simplices inside the set
  obtain ⟨K₁, hK₁, hK₁f, hsub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hKf hP
  refine ⟨K₁.restrictConvexHull (⋃ i, P i), hK₁f.subset fun s hs =>
    (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hs).1,
    Subset.antisymm (Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans
      inter_subset_right) fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ :=
    Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior (hK₁.space_eq ▸ hSK hx)
  exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s,
    Geometry.SimplicialComplex.mem_restrictConvexHull_faces.2 ⟨hs, (hsub s hs i ⟨x, hxs, hi⟩).trans
      (subset_iUnion P i)⟩, intrinsicInterior_subset hxs⟩

/-- **Generic heights**: some linear functional on `ℝᵐ` is injective on a given finite set. -/
theorem exists_injOn_of_finite {V : Set (Fin m → ℝ)} (hV : V.Finite) :
    ∃ ℓ : (Fin m → ℝ) →L[ℝ] ℝ, InjOn ℓ V := by
  have : Finite {q : V × V // q.1 ≠ q.2} := by
    have := hV.to_subtype
    infer_instance
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun q : {q : V × V // q.1 ≠ q.2} => (q.1.1 : Fin m → ℝ) - q.1.2) fun q =>
      sub_ne_zero.2 fun h => q.2 (Subtype.ext h)
  refine ⟨LinearMap.toContinuousLinearMap f, fun x hx y hy hxy => ?_⟩
  by_contra hne
  refine hf ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h => hne (congrArg Subtype.val h)⟩ ?_
  simp only [map_sub]
  exact sub_eq_zero.2 hxy

/-- The vertex set of a finite complex is finite. -/
theorem finite_vertices_of_finite {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}
    (hK : K.faces.Finite) : K.vertices.Finite := by
  rw [Geometry.SimplicialComplex.vertices_eq]
  exact hK.biUnion fun s _ => s.finite_toSet

/-- **Triangulated PL spheres with a generic height.** A subset `S` of `ℝᵐ` bi-PL homeomorphic
to the cube boundary is the space of a finite geometric simplicial complex `K`, and some linear
height is injective on the vertices of `K`. -/
theorem PLHomeo.exists_triangulation_injOn {S : Set (Fin m → ℝ)} (φ : PLHomeo S (diskBoundary m)) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin m → ℝ), K.faces.Finite ∧ K.space = S ∧
      ∃ ℓ : (Fin m → ℝ) →L[ℝ] ℝ, InjOn ℓ K.vertices := by
  obtain ⟨hS, hc⟩ := φ.isPolyhedralSet_of_diskBoundary
  obtain ⟨K, hKf, hK⟩ := hS.exists_simplicialComplex hc
  exact ⟨K, hKf, hK, exists_injOn_of_finite (finite_vertices_of_finite hKf)⟩

end FCT.Geometry
