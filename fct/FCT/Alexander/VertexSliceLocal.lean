module

public import FCT.Alexander.VertexSlice
public import FCT.Alexander.LocalEdge
public import FCT.Alexander.Gluing

/-!
# The slice through one vertex when the sphere agrees with the complex only near the level

Step S1 of the saddle vertex model of the native Alexander theorem (PLAN §5.2 W3, step 10), in
the local form that the base case of the height induction needs. There the sphere `S` is not the
space of the complex `K₀`: it only lies in `K₀.space` inside a slab `c < ℓ < d` around the level
`ℓ = ℓ p` of the one vertex `p` (`FCT.Alexander.HeightInduction`, `AlexanderBaseCase`), and outside
the slab it is made of other pieces and of horizontal caps.

* **Local form of the vertex slice** (`exists_vertex_slice_polygons_of_inter_eq`): if `S` is
  locally planar and agrees with `K.space` on an open set containing the level, the slice
  `S ∩ {ℓ = r}` is `p`, disjoint simple polygons missing `p`, and petals through `p` meeting
  exactly in `p`. This is `exists_vertex_slice_polygons_of_isLocallyPlanarAt`
  (`FCT.Alexander.VertexSlice`), which needs a planar chart of the space only at the points of the
  level, and these are moved from `S` by `IsLocallyPlanarAt.congr`.
* **The complex carried by the slab** (`starComplex K X`: the faces of the closed simplices whose
  open simplex meets `X`). If `S` is closed, `S ∩ U ⊆ K.space` for a convex open `U`, and `S` contains
  a neighbourhood in `K.space` of each of its points in `U`, then `S ∩ U = (starComplex K (S ∩ U)).space ∩ U`
  (`starComplex_space_inter_eq`): an open simplex meeting `S` inside `U` has convex, hence
  connected, part in `U`, in which `S` is clopen.
* The neighbourhood condition comes from **invariance of domain** between a planar chart of `S`
  and one of `K.space` (`IsLocallyPlanarAt.exists_open_inter_subset`, `FCT.Alexander.LocalEdge`).
* **Base-case form** (`exists_vertex_slice_polygons_of_subset_space`, and
  `exists_vertex_slice_polygons_of_baseCase` with the hypotheses of `AlexanderBaseCase`): a
  locally planar closed `S` lying in the locally planar `K₀.space` inside the slab, through the
  vertex `p`, has a subcomplex `K ≤ K₀` with `S ∩ slab = K.space ∩ slab`, `p` a vertex of `K`, and
  the vertex slice of `S` at `ℓ p` in terms of `K`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

variable {m : ℕ}

/-! ### The local form of the vertex slice -/

/-- **The slice through one vertex, local form.** Let `S` be locally planar at the points of the
level `ℓ = r` and agree with the space of a finite complex `K` on an open set `U` containing the
level, and let `p` be the only vertex of `K` on the level. Then `S ∩ {ℓ = r}` is `p` together
with disjoint simple polygons missing `p` and petals, simple polygons through `p` any two of which
meet exactly in `p`. -/
theorem exists_vertex_slice_polygons_of_inter_eq {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}
    {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ} {p : Fin m → ℝ} (hpK : p ∈ K.vertices) (hp : ℓ p = r)
    (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ r) (hm : 1 < m) (hKf : K.faces.Finite)
    {S U : Set (Fin m → ℝ)} (hS : ∀ x ∈ S, ℓ x = r → IsLocallyPlanarAt S x) (hU : IsOpen U)
    (hlev : {x | ℓ x = r} ⊆ U) (hSU : S ∩ U = K.space ∩ U) :
    ∃ L P : Finset (List (Fin m → ℝ)),
      (∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l) ∧
      (∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) ∧
      (L : Set (List (Fin m → ℝ))).PairwiseDisjoint polygonSet ∧
      (∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l')) ∧
      (∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}) ∧
      insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = r} ∧
      2 * P.card = {y | y ∈ slicePoints K ℓ r ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧ p ∈ t ∧
        y ∈ convexHull ℝ (t : Set (Fin m → ℝ))}.ncard := by
  have hslice : S ∩ {x | ℓ x = r} = K.space ∩ {x | ℓ x = r} := by
    rw [← inter_eq_right.2 hlev, ← inter_assoc, ← inter_assoc, hSU]
  have hK : ∀ x ∈ K.space, ℓ x = r → x ≠ p → IsLocallyPlanarAt K.space x := by
    intro x hx hxr _
    have hxS : x ∈ S := by
      have : x ∈ K.space ∩ U := ⟨hx, hlev hxr⟩
      rw [← hSU] at this
      exact this.1
    exact (hS x hxS hxr).congr hU (hlev hxr) hSU
  rw [hslice]
  exact exists_vertex_slice_polygons_of_isLocallyPlanarAt hpK hp hoff hm hKf hK

/-! ### The subcomplex carried by a set -/

section StarComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The faces of the closed simplices of `K` whose open simplex meets `X`. -/
def starComplex (K : Geometry.SimplicialComplex ℝ E) [TopologicalSpace E] (X : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∃ t ∈ K.faces, s ⊆ t ∧
    (intrinsicInterior ℝ (convexHull ℝ (t : Set E)) ∩ X).Nonempty}
  isRelLowerSet_faces := by
    rintro s ⟨hs, t, ht, hst, hX⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun u hus hu =>
      ⟨K.down_closed hs hus hu, t, ht, hus.trans hst, hX⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

variable [TopologicalSpace E] {K : Geometry.SimplicialComplex ℝ E} {X : Set E}

theorem mem_starComplex_faces {s : Finset E} : s ∈ (starComplex K X).faces ↔ s ∈ K.faces ∧
    ∃ t ∈ K.faces, s ⊆ t ∧ (intrinsicInterior ℝ (convexHull ℝ (t : Set E)) ∩ X).Nonempty :=
  Iff.rfl

theorem starComplex_faces_subset : (starComplex K X).faces ⊆ K.faces := fun _ hs => hs.1

theorem starComplex_vertices_subset : (starComplex K X).vertices ⊆ K.vertices := fun _ hv => hv.1

theorem finite_starComplex_faces (hKf : K.faces.Finite) : (starComplex K X).faces.Finite :=
  hKf.subset starComplex_faces_subset

theorem starComplex_space_subset : (starComplex K X).space ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  exact Geometry.SimplicialComplex.convexHull_subset_space hs.1 hxs

end StarComplex

section StarComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

/-- The points of `K.space ∩ X` lie in the space of the star complex of `X`. -/
theorem subset_starComplex_space {X : Set E} (hX : X ⊆ K.space) : X ⊆ (starComplex K X).space := by
  intro x hxX
  obtain ⟨t, ht, hxt⟩ := (Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior
    (hX hxX)).exists
  exact Geometry.SimplicialComplex.mem_space_iff.2
    ⟨t, ⟨ht, t, ht, subset_rfl, x, hxt, hxX⟩, intrinsicInterior_subset hxt⟩

/-- A vertex of `K` lying in `X` is a vertex of the star complex of `X`. -/
theorem mem_starComplex_vertices {X : Set E} {p : E} (hpK : p ∈ K.vertices) (hpX : p ∈ X) :
    p ∈ (starComplex K X).vertices :=
  ⟨hpK, {p}, hpK, subset_rfl, p, by simp [intrinsicInterior_singleton], hpX⟩

/-- **The star complex of the part of a closed set in a convex open set.** Let `S` be closed,
`U` convex and open, `S ∩ U ⊆ K.space`, and suppose `S` contains a neighbourhood in `K.space` of
each of its points in `U`. Then `S` and the space of `starComplex K (S ∩ U)` agree on `U`. -/
theorem starComplex_space_inter_eq {S U : Set E} (hSc : IsClosed S) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hSU : S ∩ U ⊆ K.space)
    (hopen : ∀ x ∈ S ∩ U, ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ K.space ∩ O ⊆ S) :
    (starComplex K (S ∩ U)).space ∩ U = S ∩ U := by
  apply Subset.antisymm
  · rintro y ⟨hy, hyU⟩
    obtain ⟨s, ⟨hs, t, ht, hst, z, hzt, hzS, hzU⟩, hys⟩ :=
      Geometry.SimplicialComplex.mem_space_iff.1 hy
    refine ⟨?_, hyU⟩
    -- the part of the open simplex of `t` in `U` is connected, so it lies in `S`
    set A := intrinsicInterior ℝ (convexHull ℝ (t : Set E)) ∩ U
    have hA : IsPreconnected A :=
      ((convex_convexHull ℝ _).intrinsicInterior.inter hUc).isPreconnected
    have hAK : A ⊆ K.space := fun a ha =>
      Geometry.SimplicialComplex.convexHull_subset_space ht (intrinsicInterior_subset ha.1)
    have hAS : A ⊆ S := by
      choose! O hO hxO hOS using hopen
      set u := ⋃ x ∈ S ∩ U, O x
      have hu : IsOpen u := isOpen_biUnion fun x hx => hO x hx
      rcases isPreconnected_iff_subset_of_disjoint.1 hA u Sᶜ hu hSc.isOpen_compl
          (fun a ha => by
            by_cases haS : a ∈ S
            · exact Or.inl (mem_biUnion ⟨haS, ha.2⟩ (hxO a ⟨haS, ha.2⟩))
            · exact Or.inr haS)
          (by
            ext a
            simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
            intro ha hau
            obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 hau
            exact not_not.2 (hOS x hx ⟨hAK ha, hax⟩)) with h | h
      · intro a ha
        obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (h ha)
        exact hOS x hx ⟨hAK ha, hax⟩
      · exact absurd hzS (h ⟨hzt, hzU⟩)
    -- `y` is a limit of points of `A`
    have hyt : y ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.2 hst) hys
    have hlim : Tendsto (fun ε : ℝ => AffineMap.lineMap y z ε) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun ε : ℝ => AffineMap.lineMap y z ε := AffineMap.lineMap_continuous
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AffineMap.lineMap y z ε ∈ A := by
      filter_upwards [hlim.eventually (hU.mem_nhds hyU),
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with ε hεU hε1 hε0
      refine ⟨?_, hεU⟩
      refine (convex_convexHull ℝ _).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hzt (subset_intrinsicClosure hyt) ?_
      rw [openSegment_symm, openSegment_eq_image_lineMap]
      exact ⟨ε, ⟨hε0, hε1⟩, rfl⟩
    exact hSc.mem_of_tendsto hlim (hev.mono fun ε hε => hAS hε)
  · rintro y ⟨hyS, hyU⟩
    exact ⟨subset_starComplex_space hSU ⟨hyS, hyU⟩, hyU⟩

end StarComplexSpace

/-! ### The base-case form -/

/-- **The slice through one vertex of a sphere agreeing with a complex only in a slab.** Let
`K₀.space` and `S` be locally planar, `S` closed, and `S ∩ {c < ℓ < d} ⊆ K₀.space`, where `p ∈ S` is
a vertex of `K₀` with `c < ℓ p < d` and no other vertex of `K₀` lies on the level `ℓ p`. Then
there is a subcomplex `K` of `K₀` agreeing with `S` on the slab, with `p` as a vertex, and the
slice `S ∩ {ℓ = ℓ p}` is `p` together with disjoint simple polygons missing `p` and petals through
`p` meeting exactly in `p`. -/
theorem exists_vertex_slice_polygons_of_subset_space
    {K₀ : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} (hm : 1 < m) (hKf : K₀.faces.Finite)
    (hK₀ : IsLocallyPlanar K₀.space) {S : Set (Fin m → ℝ)} (hS : IsLocallyPlanar S)
    (hSc : IsClosed S) (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) {c d : ℝ} {p : Fin m → ℝ}
    (hpK : p ∈ K₀.vertices) (hpS : p ∈ S) (hcp : c < ℓ p) (hpd : ℓ p < d)
    (hoff : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ≠ ℓ p)
    (hSK : S ∩ {x | c < ℓ x ∧ ℓ x < d} ⊆ K₀.space) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin m → ℝ), K.faces ⊆ K₀.faces ∧ K.faces.Finite ∧
      p ∈ K.vertices ∧
      S ∩ {x | c < ℓ x ∧ ℓ x < d} = K.space ∩ {x | c < ℓ x ∧ ℓ x < d} ∧
      ∃ L P : Finset (List (Fin m → ℝ)),
        (∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l) ∧
        (∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) ∧
        (L : Set (List (Fin m → ℝ))).PairwiseDisjoint polygonSet ∧
        (∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l')) ∧
        (∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}) ∧
        insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = ℓ p} ∧
        2 * P.card = {y | y ∈ slicePoints K ℓ (ℓ p) ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧
          p ∈ t ∧ y ∈ convexHull ℝ (t : Set (Fin m → ℝ))}.ncard := by
  set U : Set (Fin m → ℝ) := {x | c < ℓ x ∧ ℓ x < d}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const ℓ.continuous).inter (isOpen_lt ℓ.continuous continuous_const)
  have hUc : Convex ℝ U := by
    have := (convex_halfSpace_gt (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ).isLinear c).inter
      (convex_halfSpace_lt (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ).isLinear d)
    exact this
  -- `S` contains a neighbourhood in `K₀.space` of each of its points in the slab
  have hopen : ∀ x ∈ S ∩ U, ∃ O : Set (Fin m → ℝ), IsOpen O ∧ x ∈ O ∧ K₀.space ∩ O ⊆ S :=
    fun x hx => (hS.isLocallyPlanarAt hx.1).exists_open_inter_subset
      (hK₀.isLocallyPlanarAt (hSK hx)) hx.1 hU hx.2 fun y hy => hSK hy
  set K := starComplex K₀ (S ∩ U)
  have hKU : S ∩ U = K.space ∩ U := (starComplex_space_inter_eq hSc hU hUc hSK hopen).symm
  have hpK' : p ∈ K.vertices := mem_starComplex_vertices hpK ⟨hpS, hcp, hpd⟩
  refine ⟨K, starComplex_faces_subset, finite_starComplex_faces hKf, hpK', hKU, ?_⟩
  exact exists_vertex_slice_polygons_of_inter_eq hpK' rfl
    (fun v hv hvp => hoff v (starComplex_vertices_subset hv) hvp) hm
    (finite_starComplex_faces hKf) (fun x hx _ => hS.isLocallyPlanarAt hx) hU
    (fun x (hx : ℓ x = ℓ p) => show c < ℓ x ∧ ℓ x < d by rw [hx]; exact ⟨hcp, hpd⟩) hKU

/-- **The vertex slice with the hypotheses of the base case** (`AlexanderBaseCase`,
`FCT.Alexander.HeightInduction`): `K₀.space` and `S` are PL spheres, `S` lies in `K₀.space` away
from the cap heights `H`, and no cap height lies in `[c, d] ∋ ℓ p`. -/
theorem exists_vertex_slice_polygons_of_baseCase
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (H : Finset ℝ) {c d : ℝ} (hH : ∀ h ∈ H, h ∉ Icc c d) {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) (hSK : S ⊆ K₀.space ∪ {x | ℓ x ∈ H})
    {p : Fin 3 → ℝ} (hpK : p ∈ K₀.vertices) (hpS : p ∈ S) (hcp : c < ℓ p) (hpd : ℓ p < d)
    (hoff : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ≠ ℓ p) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces ⊆ K₀.faces ∧ K.faces.Finite ∧
      p ∈ K.vertices ∧
      S ∩ {x | c < ℓ x ∧ ℓ x < d} = K.space ∩ {x | c < ℓ x ∧ ℓ x < d} ∧
      ∃ L P : Finset (List (Fin 3 → ℝ)),
        (∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l) ∧
        (∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) ∧
        (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
        (∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l')) ∧
        (∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}) ∧
        insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = ℓ p} ∧
        2 * P.card = {y | y ∈ slicePoints K ℓ (ℓ p) ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧
          p ∈ t ∧ y ∈ convexHull ℝ (t : Set (Fin 3 → ℝ))}.ncard := by
  obtain ⟨φ₀⟩ := hK₀
  obtain ⟨φ⟩ := hS
  refine exists_vertex_slice_polygons_of_subset_space (by norm_num) hKf
    (isLocallyPlanar_of_homeomorph_diskBoundary φ₀.homeo)
    (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo)
    (φ.isCompact (isCompact_diskBoundary 3)).isClosed ℓ hpK hpS hcp hpd hoff ?_
  rintro x ⟨hxS, hcx, hxd⟩
  rcases hSK hxS with h | h
  · exact h
  · exact absurd ⟨hcx.le, hxd.le⟩ (hH _ h)

end FCT.Geometry
