module

public import FCT.Alexander.Stack
public import FCT.Alexander.Slice
public import FCT.Alexander.SlabStack
public import FCT.Alexander.VertexCone
public import FCT.Alexander.VertexSlice
public import FCT.Alexander.VertexSliceLocal
public import FCT.Alexander.PetalCompression

/-!
# Tests for the stack lemma

An oblique frustum over an arbitrary simple polygon `q₀, …, qₙ₋₁` of `ℝ²`: at height `t ∈ [0, 1]`
the vertices are `qᵢ + t • (qᵢ + v)`, the image of the polygon under the affine map
`x ↦ (1 + t) • x + t • v`, so every level polygon is simple and consecutive vertices span planar
trapezoids. The stack lemma (`exists_stack_filling`) fills the capped frustum.

Through the bridge of `FCT.Alexander.SlabStack`, the same holds for the slabs of triangulated PL
spheres: every vertex-free slab of a triangulation of the cube boundary is a finite disjoint union
of regions swept by simple crossing polygons (for any height), and every component of it (for the
first coordinate as height), capped by planar fillings of its end slices, bounds a PL ball.

Through `FCT.Alexander.VertexCone`, the top cap of every triangulated PL sphere is a cone: if only
one vertex lies above a level, the part above the level, capped by a planar disk, bounds the cone
over the disk.

Through `FCT.Alexander.VertexSlice`, the level through a local maximum of a triangulated PL sphere
has no petals: it is the vertex together with disjoint simple polygons missing it.

Through `FCT.Alexander.VertexSliceLocal` and `FCT.Alexander.PetalCompression` (session 18a): the
vertex slice in its base-case form applies to every triangulated PL sphere and any slab around a
vertex level (with a subcomplex agreeing with the sphere on the slab), and a triangulated PL sphere
with a mixed triangle at a vertex compresses along an innermost disk at the vertex level, and
bounds a ball as soon as both pieces do.
-/

@[expose] public section

open Set

namespace FCT.Geometry.AlexanderStackTests

open FCT.Geometry

/-- The affine map `x ↦ (1 + t) • x + t • v` of the plane. -/
noncomputable def frustumMap (t : ℝ) (v : Fin 2 → ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  (AffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (t • v)).toAffineMap.comp
    (AffineMap.homothety (0 : Fin 2 → ℝ) (1 + t))

theorem frustumMap_apply (t : ℝ) (v x : Fin 2 → ℝ) : frustumMap t v x = (1 + t) • x + t • v := by
  simp only [frustumMap, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap,
    AffineEquiv.constVAdd_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_zero,
    add_zero]
  module

theorem stackPolygon_frustum (n : ℕ) (q : ℕ → Fin 2 → ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    stackPolygon n q (fun i => q i + v) t = ((List.range n).map q).map (frustumMap t v) := by
  rw [stackPolygon, List.map_map]
  congr 1
  funext i
  simp only [stackVertex, Function.comp_apply, frustumMap_apply]
  module

/-- **A capped oblique frustum over any simple polygon bounds a PL ball.** -/
example {n : ℕ} {q : ℕ → Fin 2 → ℝ} (hq : IsSimplePolygon ((List.range n).map q))
    (v : Fin 2 → ℝ) : ∃ Da Db B, IsPLBallFilling 3 (stackSphere n q (fun i => q i + v) 0 1 Da Db) B := by
  have hsimple : ∀ t ∈ Icc (0 : ℝ) 1, IsSimplePolygon (stackPolygon n q (fun i => q i + v) t) := by
    intro t ht
    rw [stackPolygon_frustum]
    refine hq.map_of_injOn _ fun x _ y _ h => ?_
    rw [frustumMap_apply, frustumMap_apply, add_left_inj] at h
    exact smul_right_injective _ (by linarith [ht.1]) h
  have hplanar : IsStackPlanar n q fun i => q i + v := fun i _ =>
    ⟨q (cycSucc n i) - q i, 1, 1, by rw [one_smul], by rw [one_smul, add_sub_add_right_eq_sub]⟩
  obtain ⟨Da, hDa⟩ := (hsimple 0 ⟨le_rfl, zero_le_one⟩).exists_isPLBallFilling
  obtain ⟨Db, hDb⟩ := (hsimple 1 ⟨zero_le_one, le_rfl⟩).exists_isPLBallFilling
  exact ⟨Da, Db, exists_stack_filling zero_lt_one hsimple hplanar hDa hDb⟩

/-- **Vertex-free slabs of triangulated PL spheres decompose into cross cycles.** For any height
`ℓ`, the slab part is the disjoint union of finitely many regions swept by crossing polygons that
are simple at every level of the slab. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (h : K.space ≃ₜ diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {a b : ℝ} (hab : a ≤ b)
    (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℕ) (E : ι → ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)),
      (∀ c, ∀ t ∈ Icc a b, IsSimplePolygon (crossPolygon ℓ (n c) (E c) t)) ∧
      K.space ∩ {x | ℓ x ∈ Icc a b} = ⋃ c, crossSide ℓ (n c) (E c) a b ∧
      Pairwise fun c c' => Disjoint (crossSide ℓ (n c) (E c) a b) (crossSide ℓ (n c') (E c') a b) := by
  have hS := isLocallyPlanar_of_homeomorph_diskBoundary h
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have : Finite (slicePoints K ℓ a) :=
    (finite_slicePoints hKf (not_mem_Icc_of_mem_vertices hv ha)).to_subtype
  obtain ⟨n, E, hE, hdisj, hall⟩ := exists_crossCycles (b := b) (by norm_num) hKf hS hv hab
  exact ⟨_, Finite.of_surjective _ fun c => c.exists_rep, n, E,
    fun c t ht => (hE c).isSimplePolygon hv ht,
    slab_eq_iUnion_crossSide (by norm_num) hKf hS hv hab hE hall,
    fun c c' hcc => disjoint_crossSide hv hE hdisj hcc⟩

/-- **Capped components of vertex-free slabs of triangulated PL spheres bound PL balls.** Every
component of the slab part of a triangulation of the cube boundary between two levels without
vertex heights, capped by planar fillings `Da`, `Db` of its two end slices, bounds a PL ball. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (h : K.space ≃ₜ diskBoundary 3) {a b : ℝ} (hab : a < b) (hv : ∀ v ∈ K.vertices, v 0 ∉ Icc a b)
    {x : Fin 3 → ℝ} (hx : x ∈ K.space) (hxab : x 0 ∈ Icc a b) :
    ∃ Da Db B : Set _,
      connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x ∩ {y | y 0 = a} =
        FCT.Geometry.prism {a} (frontier Da) ∧
      connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x ∩ {y | y 0 = b} =
        FCT.Geometry.prism {b} (frontier Db) ∧
      IsPLBallFilling 3 (FCT.Geometry.prism {a} Da ∪
        connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x ∪ FCT.Geometry.prism {b} Db) B := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨n, p, w, hc, hsimple, hfill⟩ :=
    exists_isPLBallFilling_slab hKf (isLocallyPlanar_of_homeomorph_diskBoundary h) hv hab hx hxab
  obtain ⟨Da, hDa⟩ := (hsimple a ha).exists_isPLBallFilling
  obtain ⟨Db, hDb⟩ := (hsimple b hb).exists_isPLBallFilling
  obtain ⟨B, hB⟩ := hfill Da Db hDa hDb
  refine ⟨Da, Db, B, ?_, ?_, hB⟩
  · rw [hc, stackSide_inter_level ha, hDa.frontier_eq]
  · rw [hc, stackSide_inter_level hb, hDb.frontier_eq]

/-- **The top cap of a triangulated PL sphere is a cone.** If exactly one vertex `p` of a
triangulation of the cube boundary lies above the level `c`, the part of the sphere above `c` is
the slab component of `p`, and capped by a planar disk of the level it bounds the cone from `p`
over the disk. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (h : K.space ≃ₜ diskBoundary 3) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {p : Fin 3 → ℝ}
    (hp : p ∈ K.vertices) {c : ℝ} (hc : c < ℓ p) (hall : ∀ v ∈ K.vertices, v ≠ p → ℓ v < c) :
    ∃ D, D ⊆ {x | ℓ x = c} ∧
      IsPLBallFilling 3 (D ∪ K.space ∩ {y | c ≤ ℓ y}) (convexJoin ℝ {p} D) := by
  have hS := isLocallyPlanar_of_homeomorph_diskBoundary h
  have hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < c := fun σ hσ _ v hv hvp =>
    hall v (mem_vertices_of_mem_face hσ hv) hvp
  have hoff : ∀ v ∈ K.vertices, ℓ v ≠ c := fun v hv => by
    by_cases hvp : v = p
    · rw [hvp]; exact hc.ne'
    · exact (hall v hv hvp).ne
  have hcap : K.space ∩ {y | c ≤ ℓ y} =
      connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c (ℓ p)}) p := by
    rw [connectedComponentIn_slab_eq_starAbove hlow hc hKf hp le_rfl]
    ext x
    constructor
    · rintro ⟨hxK, hcx⟩
      obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hxK
      by_cases hpσ : p ∈ σ
      · exact mem_starAbove_iff.2 ⟨σ, hσ, hpσ, hxσ, hcx⟩
      · obtain ⟨v, hv, hxv⟩ := exists_le_apply_of_mem_convexHull (ℓ := ℓ) hxσ
        have hvp : v ≠ p := fun e => hpσ (e ▸ hv)
        exact absurd ((hcx : c ≤ ℓ x).trans hxv)
          (not_le.2 (hall v (mem_vertices_of_mem_face hσ hv) hvp))
    · intro hx
      obtain ⟨-, -, -, -, hcx⟩ := mem_starAbove_iff.1 hx
      exact ⟨starAbove_subset_space hx, hcx⟩
  obtain ⟨D, hD, -, hB⟩ := exists_isPLBallFilling_cone_of_max' hKf hS hℓ hp hlow hc le_rfl hoff
  refine ⟨D, hD, ?_⟩
  rw [hcap]
  exact hB

/-! ### The slice through a local maximum has no petals -/

section VertexSliceTests

/-- At a level through exactly one vertex `p`, all of whose neighbours lie below it, the slice of a
triangulated PL sphere is `p` together with disjoint simple polygons missing `p`: the triangles
at `p` meet the level only in `p`, so there are no petals. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (h : K.space ≃ₜ diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {p : Fin 3 → ℝ}
    (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p)
    (hmax : ∀ t ∈ K.faces, p ∈ t → ∀ v ∈ t, v ≠ p → ℓ v < ℓ p) :
    ∃ L : Finset (List (Fin 3 → ℝ)), (∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l) ∧
      (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
      insert p (⋃ l ∈ L, polygonSet l) = K.space ∩ {x | ℓ x = ℓ p} := by
  classical
  obtain ⟨L, P, hL, -, hLd, -, -, hU, hcount⟩ :=
    exists_vertex_slice_polygons_of_homeomorph hKf h ℓ hpK hoff
  -- no slice point other than `p` lies on a triangle at `p`
  have hempty : {y | y ∈ slicePoints K ℓ (ℓ p) ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧ p ∈ t ∧
      y ∈ convexHull ℝ (t : Set (Fin 3 → ℝ))} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro hy hyp ⟨t, ht, ht3, hpt, hyt⟩
    obtain ⟨u, w, hpu, hpw, htuw⟩ : ∃ u w, p ≠ u ∧ p ≠ w ∧ t = {p, u, w} := by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
      rcases hpt with rfl | rfl | rfl
      · exact ⟨b, c, hab, hac, rfl⟩
      · exact ⟨a, c, hab.symm, hbc, by ext; simp; tauto⟩
      · exact ⟨a, b, hac.symm, hbc.symm, by ext; simp; tauto⟩
    subst htuw
    have hu := hmax _ ht hpt u (by simp) (Ne.symm hpu)
    have hw := hmax _ ht hpt w (by simp) (Ne.symm hpw)
    have hsub := slice_triangle_vertex_same_side (ℓ := ℓ) (r := ℓ p) (u := u) (w := w) rfl
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    have hyt' : y ∈ convexHull ℝ ({p, u, w} : Set (Fin 3 → ℝ)) := by simpa using hyt
    exact hyp (mem_singleton_iff.1 (hsub ⟨hyt', hy.1⟩))
  rw [hempty, Set.ncard_empty, mul_eq_zero, Finset.card_eq_zero] at hcount
  rcases hcount with h0 | rfl
  · exact absurd h0 (by norm_num)
  refine ⟨L, hL, hLd, ?_⟩
  rw [← hU]
  simp

end VertexSliceTests

section VertexSliceLocalTests

/-- The base-case form of the vertex slice, for a triangulated PL sphere and any slab around the
level of a vertex. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (R : PLHomeo K.space (diskBoundary 3)) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {p : Fin 3 → ℝ}
    (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p) {c d : ℝ}
    (hcp : c < ℓ p) (hpd : ℓ p < d) :
    ∃ K' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K'.faces ⊆ K.faces ∧
      K.space ∩ {x | c < ℓ x ∧ ℓ x < d} = K'.space ∩ {x | c < ℓ x ∧ ℓ x < d} ∧
      ∃ L P : Finset (List (Fin 3 → ℝ)), (∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) ∧
        insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) =
          K.space ∩ {x | ℓ x = ℓ p} := by
  obtain ⟨K', hK', -, -, hslab, L, P, -, hP, -, -, -, hU, -⟩ :=
    exists_vertex_slice_polygons_of_baseCase hKf ⟨R⟩ ℓ ∅ (by simp) ⟨R⟩ subset_union_left hpK
      (K.subset_space hpK (Finset.mem_coe.2 (Finset.mem_singleton_self p))) hcp hpd hoff
  exact ⟨K', hK', hslab, L, P, hP, hU⟩

/-- **A mixed triangle at a vertex gives a petal compression.** If a triangle of a triangulated PL
sphere at the vertex `p` has its other vertices on opposite sides of the level of `p`, the sphere
compresses along an innermost disk of that level, and bounds a ball as soon as both compressed
spheres do. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (R : PLHomeo K.space (diskBoundary 3)) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p u w : Fin 3 → ℝ} (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p)
    (ht : ({p, u, w} : Finset (Fin 3 → ℝ)) ∈ K.faces) (hu : ℓ u < ℓ p) (hw : ℓ p < ℓ w) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ))
      (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
      IsCompression ℓ (ℓ p) K.space E D₁ D₂ Ψ d₁ d₂ ∧
        ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
          ∃ B, IsPLBallFilling 3 K.space B) := by
  classical
  obtain ⟨L, P, hL, hP, hLd, hLP, hPP, hU, hcount⟩ :=
    exists_vertex_slice_polygons_of_homeomorph hKf R.homeo ℓ hpK hoff
  -- the crossing point of the opposite edge is a slice point on a triangle at `p`
  have hpu : p ≠ u := fun h => by rw [h] at hu; exact lt_irrefl _ hu
  have hpw : p ≠ w := fun h => by rw [h] at hw; exact lt_irrefl _ hw
  have huw : u ≠ w := fun h => by rw [h] at hu; linarith
  have he : ({u, w} : Finset (Fin 3 → ℝ)) ∈ K.faces := by
    refine K.down_closed ht ?_ (by simp)
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hmix : (ℓ u - ℓ p) * (ℓ w - ℓ p) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  set y := crossPoint ℓ (ℓ p) u w
  have hyseg : y ∈ segment ℝ u w := crossPoint_mem_segment hmix
  have hyr : ℓ y = ℓ p := apply_crossPoint (by linarith)
  have hye : y ∈ convexHull ℝ ((({u, w} : Finset (Fin 3 → ℝ))) : Set (Fin 3 → ℝ)) := by
    rw [Finset.coe_pair, convexHull_pair]; exact hyseg
  have hyp : y ≠ p := fun h => notMem_convexHull_of_notMem hpK he (by simp [hpu, hpw]) (h ▸ hye)
  have hyP : y ∈ slicePoints K ℓ (ℓ p) := ⟨hyr, _, he, Finset.card_pair huw, hye⟩
  have hsub : ({u, w} : Finset (Fin 3 → ℝ)) ⊆ {p, u, w} := by
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hyt : y ∈ convexHull ℝ ((({p, u, w} : Finset (Fin 3 → ℝ))) : Set (Fin 3 → ℝ)) :=
    convexHull_mono (Finset.coe_subset.2 hsub) hye
  have hne : P.Nonempty := by
    have hfin : {y | y ∈ slicePoints K ℓ (ℓ p) ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧ p ∈ t ∧
        y ∈ convexHull ℝ (t : Set (Fin 3 → ℝ))}.Finite :=
      (finite_slicePoints_of_vertex hpK rfl hoff hKf).subset fun z hz => hz.1
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    rw [Finset.card_empty, mul_zero, eq_comm, Set.ncard_eq_zero hfin] at hcount
    have : y ∈ (∅ : Set (Fin 3 → ℝ)) := hcount ▸ ⟨hyP, hyp, _, ht,
      Finset.card_eq_three.2 ⟨p, u, w, hpu, hpw, huw, rfl⟩, by simp, hyt⟩
    exact this
  obtain ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, -, -, -, hB⟩ := exists_petal_compression R hℓ rfl hL hP hLd
    hLP hPP hU hne (K.subset_space ht (by simp : u ∈ (({p, u, w} : Finset (Fin 3 → ℝ)) : Set _)))
    (ne_of_lt hu)
  exact ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, hB⟩

end VertexSliceLocalTests

end FCT.Geometry.AlexanderStackTests
