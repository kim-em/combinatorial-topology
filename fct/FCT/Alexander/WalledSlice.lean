module

public import FCT.Alexander.WalledLevel
public import FCT.Alexander.VertexSliceLocal

/-!
# Slice circles of a relaxed thin piece off the level of its vertex

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10).
The walled level data of the excised sphere at the levels `ℓ p ± ρ` of the faces of the flat box
(`isWalledLevelData_excised_level`, `FCT.Alexander.WalledLevel`) need the slice of the sphere `S`
at these levels as finitely many disjoint PL circles. This file provides them.

* **Slices off the vertices, local form** (`exists_slice_polygons_of_inter_eq_of_off`): if `S`
  is locally planar at the points of a level `ℓ = r` and agrees with the space of a finite complex
  `K` on an open set containing the level, and no vertex of `K` lies on the level, the slice
  `S ∩ {ℓ = r}` is a finite disjoint union of simple polygons. The edge condition of the slice
  theorem (`exists_slice_polygons_of_edge`, `FCT.Alexander.Slice`) is needed only at the crossing
  points of the edges, which lie in `S`; there it follows from the edge lemma at one point
  (`IsLocallyPlanarAt.edge_faces`, `FCT.Alexander.LocalEdge`) after moving the chart from `S`
  to `K.space` (`IsLocallyPlanarAt.congr`).
* **Slice polygons of a relaxed thin piece** (`IsPetalThinInput.exists_slice_polygons`): at a
  level `r` of an open interval inside `(a, b) ∩ (c, d)` avoiding `ℓ p`, the piece lies in
  `K₀.space` near the level (the caps there are at `ℓ p` or off `[c, d]`), so it agrees there with
  the space of a subcomplex of `K₀` (`starComplex_space_inter_eq`), which has no vertex on the
  level.
* **Slice circles** (`IsPetalThinInput.exists_slice_circles`): the same as a finite set of
  pairwise disjoint PL circles of the level, in the form of the hypotheses of
  `isWalledLevelData_excised_level`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Slices off the vertices, local form -/

/-- **The slice at a level without vertices, local form.** Let `S` be locally planar at the points
of the level `ℓ = r` and agree with the space of a finite complex `K` on an open set `U`
containing the level, and let no vertex of `K` lie on the level. Then `S ∩ {ℓ = r}` is a finite
disjoint union of simple polygons. -/
theorem exists_slice_polygons_of_inter_eq_of_off {m : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}
    (hm : 1 < m) (hKf : K.faces.Finite) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    {S U : Set (Fin m → ℝ)} (hS : ∀ x ∈ S, ℓ x = r → IsLocallyPlanarAt S x) (hU : IsOpen U)
    (hlev : {x | ℓ x = r} ⊆ U) (hSU : S ∩ U = K.space ∩ U) :
    ∃ L : Finset (List (Fin m → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
      (L : Set (List (Fin m → ℝ))).PairwiseDisjoint polygonSet ∧
      ⋃ l ∈ L, polygonSet l = S ∩ {x | ℓ x = r} := by
  have hslice : S ∩ {x | ℓ x = r} = K.space ∩ {x | ℓ x = r} := by
    rw [← inter_eq_right.2 hlev, ← inter_assoc, ← inter_assoc, hSU]
  have hE : IsSurfaceEdgeAt K ℓ r := by
    intro a b hab he hcross
    set x := crossPoint ℓ r a b
    have hxe : x ∈ convexHull ℝ (({a, b} : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
      rw [Finset.coe_pair, convexHull_pair]
      exact crossPoint_mem_segment hcross
    have hab' : ℓ a ≠ ℓ b := fun h => by
      rw [h] at hcross
      nlinarith
    have hxr : ℓ x = r := apply_crossPoint hab'
    have hxint := mem_intrinsicInterior_of_mem_edge hoff he (Finset.card_pair hab) hxe hxr
    have hxK : x ∈ K.space := Geometry.SimplicialComplex.convexHull_subset_space he hxe
    have hxS : x ∈ S := by
      have : x ∈ K.space ∩ U := ⟨hxK, hlev hxr⟩
      rw [← hSU] at this
      exact this.1
    exact (hS x hxS hxr).congr hU (hlev hxr) hSU |>.edge_faces hm hKf hab he hxint
  rw [hslice]
  exact exists_slice_polygons_of_edge hKf hoff hE

/-! ### Slice polygons of a relaxed thin piece -/

section Thin

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **A relaxed thin piece is a subcomplex near a level off its vertex.** On an open slab
`(lo, hi)` inside `(c, d)` and avoiding `ℓ p`, the piece agrees with the space of a finite
subcomplex of `K₀` (the star complex of its part in the slab). -/
theorem IsPetalThinInput.exists_inter_eq_space (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) {lo hi : ℝ} (hlo : c ≤ lo) (hhi : hi ≤ d)
    (hp : ℓ p ∉ Ioo lo hi) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces ⊆ K₀.faces ∧ K.faces.Finite ∧
      S ∩ {x | lo < ℓ x ∧ ℓ x < hi} = K.space ∩ {x | lo < ℓ x ∧ ℓ x < hi} := by
  obtain ⟨φ₀⟩ := hK₀
  obtain ⟨φ⟩ := hI.sphere
  have hK₀p : IsLocallyPlanar K₀.space := isLocallyPlanar_of_homeomorph_diskBoundary φ₀.homeo
  have hSp : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsClosed S := (φ.isCompact (isCompact_diskBoundary 3)).isClosed
  set U : Set (Fin 3 → ℝ) := {x | lo < ℓ x ∧ ℓ x < hi} with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const ℓ.continuous).inter (isOpen_lt ℓ.continuous continuous_const)
  have hUc : Convex ℝ U := by
    have := (convex_halfSpace_gt (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear lo).inter
      (convex_halfSpace_lt (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear hi)
    exact this
  -- inside the slab the piece lies in `K₀.space`
  have hSK : S ∩ U ⊆ K₀.space := by
    rintro x ⟨hxS, hlx, hxh⟩
    rcases hI.cover hxS with hx | hx
    · exact hx
    · exfalso
      obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 hx
      obtain ⟨h, hH, hEh⟩ := hI.caps.level E hE
      have hxh' : ℓ x = h := hEh hxE
      have hhp : h ≠ ℓ p := fun e => hp (e ▸ hxh' ▸ ⟨hlx, hxh⟩)
      exact hI.off h hH hhp (hxh' ▸ ⟨by linarith, by linarith⟩)
  have hopen : ∀ x ∈ S ∩ U, ∃ O : Set (Fin 3 → ℝ), IsOpen O ∧ x ∈ O ∧ K₀.space ∩ O ⊆ S :=
    fun x hx => (hSp.isLocallyPlanarAt hx.1).exists_open_inter_subset
      (hK₀p.isLocallyPlanarAt (hSK hx)) hx.1 hU hx.2 fun y hy => hSK hy
  exact ⟨starComplex K₀ (S ∩ U), starComplex_faces_subset, finite_starComplex_faces hKf,
    (starComplex_space_inter_eq hSc hU hUc hSK hopen).symm⟩

/-- **The slice polygons of a relaxed thin piece off the level of its vertex.** At a level `r`
of an open interval `(lo, hi)` inside `(a, b)` and `(c, d)` and avoiding `ℓ p`, the slice of the
piece is a finite disjoint union of simple polygons; it is the slice of a finite subcomplex of
`K₀` agreeing with the piece on the slab, with no vertex on the level. -/
theorem IsPetalThinInput.exists_slice_polygons (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) {lo hi r : ℝ} (hlo : max a c ≤ lo)
    (hhi : hi ≤ min b d) (hp : ℓ p ∉ Ioo lo hi) (hr : r ∈ Ioo lo hi) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces ⊆ K₀.faces ∧ K.faces.Finite ∧
      S ∩ {x | lo < ℓ x ∧ ℓ x < hi} = K.space ∩ {x | lo < ℓ x ∧ ℓ x < hi} ∧
      (∀ v ∈ K.vertices, ℓ v ≠ r) ∧
      ∃ L : Finset (List (Fin 3 → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
        (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
        ⋃ l ∈ L, polygonSet l = S ∩ {x | ℓ x = r} := by
  obtain ⟨φ⟩ := hI.sphere
  have hSp : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  rw [max_le_iff] at hlo
  rw [le_min_iff] at hhi
  obtain ⟨K, hKK₀, hKf', hKU⟩ := hI.exists_inter_eq_space hKf hK₀ hlo.2 hhi.2 hp
  have hU : IsOpen {x : Fin 3 → ℝ | lo < ℓ x ∧ ℓ x < hi} :=
    (isOpen_lt continuous_const ℓ.continuous).inter (isOpen_lt ℓ.continuous continuous_const)
  have hoff : ∀ v ∈ K.vertices, ℓ v ≠ r := fun v hv hvr => by
    have hvK : v ∈ K₀.vertices := hKK₀ hv
    have hvp : v = p :=
      hI.unique v hvK (hvr ▸ ⟨by linarith [hlo.1, hr.1], by linarith [hhi.1, hr.2]⟩)
    exact hp (hvp ▸ hvr ▸ hr)
  refine ⟨K, hKK₀, hKf', hKU, hoff, ?_⟩
  exact exists_slice_polygons_of_inter_eq_of_off (by norm_num) hKf' hoff
    (fun x hx _ => hSp.isLocallyPlanarAt hx) hU
    (fun x (hx : ℓ x = r) => show lo < ℓ x ∧ ℓ x < hi by rw [hx]; exact hr) hKU

/-- **The slice circles of a relaxed thin piece off the level of its vertex**, as a finite set of
pairwise disjoint PL circles of the level with union the slice (the curve hypotheses of
`isWalledLevelData_excised_level`). -/
theorem IsPetalThinInput.exists_slice_circles (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) {lo hi r : ℝ} (hlo : max a c ≤ lo)
    (hhi : hi ≤ min b d) (hp : ℓ p ∉ Ioo lo hi) (hr : r ∈ Ioo lo hi) :
    ∃ N : Finset (Set (Fin 3 → ℝ)), (∀ C ∈ N, Nonempty (PLHomeo C (diskBoundary 2))) ∧
      (∀ C ∈ N, C ⊆ {x | ℓ x = r}) ∧ (N : Set (Set (Fin 3 → ℝ))).Pairwise Disjoint ∧
      ⋃₀ (N : Set (Set (Fin 3 → ℝ))) = S ∩ {x | ℓ x = r} := by
  classical
  obtain ⟨-, -, -, -, -, L, hL, hLd, hLU⟩ := hI.exists_slice_polygons hKf hK₀ hlo hhi hp hr
  have hsub : ∀ l ∈ L, polygonSet l ⊆ {x | ℓ x = r} := fun l hl x hx =>
    (hLU ▸ mem_biUnion hl hx : x ∈ S ∩ {x | ℓ x = r}).2
  refine ⟨L.image polygonSet, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
    exact (hL l hl).nonempty_plHomeo
  · intro C hC
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
    exact hsub l hl
  · intro C hC C' hC' hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hC'
    exact hLd hl hl' fun h => hne (h ▸ rfl)
  · rw [← hLU, Finset.coe_image, sUnion_image]
    rfl

end Thin

end FCT.Geometry
