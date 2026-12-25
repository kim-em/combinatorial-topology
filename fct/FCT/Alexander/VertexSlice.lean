module

public import FCT.Alexander.Slice
public import FCT.Alexander.LocalEdge
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Slices of triangulated surfaces through one vertex: polygons and petals

Step S1 of the saddle vertex model of the native Alexander theorem (PLAN §5.2 W3, step 10; the
level through a critical point in Hatcher, *Notes on basic 3-manifold topology*, proof of
Theorem 1.1). Let `K` be a finite geometric simplicial complex in `ℝᵐ` (`1 < m`) with locally
planar space, `ℓ` a linear height and `r` a level containing **exactly one vertex** `p` of `K`.
Then **the slice `|K| ∩ {ℓ = r}` is the union of `{p}`, a finite disjoint family of simple
polygons missing `p`, and a finite family of "petals"**: simple polygons through `p`, missing the
other polygons, any two of which meet exactly in `{p}`
(`IsLocallyPlanar.exists_vertex_slice_polygons`).

The proof reuses the slice graph `sliceGraph K ℓ r` of `FCT.Alexander.Slice`, whose vertices are
now the crossing points of the edges missing `p` together with `p` itself:

* **triangles** (`slice_face_triangle_of_vertex`): a triangle of `K` meets the level inside `{p}`
  (it misses the level, or has `p` as a vertex and its other two vertices on one side), or in the
  segment between its only two slice points (it misses `p`, or it is a *mixed* triangle at `p`,
  whose slice is the segment from `p` to the crossing point of the opposite edge). Faces missing
  `p` are handled through the subcomplex `K.restrict {p}ᶜ`, which has no vertex on the level;
* **degrees**: every slice point other than `p` has exactly two neighbours
  (`sliceGraph_neighborSet_of_vertex`), as in the vertex-free case; `p` may have any number;
* **petals by graph theory, no link order**: delete `p` from the graph (`deleteGraph`). Every
  component of the remaining graph is connected with degrees `1` or `2`, the vertices of degree
  one being the neighbours of `p` in it; by the handshake lemma and `|E| + 1 ≥ |V|` for connected
  graphs, **a component meeting the neighbours of `p` meets them in exactly two vertices**
  (`ncard_adj_inter_supp_eq_two`). Adding back the edges from the component to `p` gives a
  graph all of whose vertices have degree `0` or `2` (`attachGraph`, `isCycles_attachGraph`), so
  its nontrivial component is a cycle (Mathlib
  `IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`), hence a simple polygon
  (`exists_isSimplePolygon_of_isCycles`, a general version of `exists_isSimplePolygon_component`).
  Components meeting no neighbour of `p` give the polygons missing `p`, the others the petals.

The number of petals is half the number of neighbours of `p` in the slice graph, i.e. of the
slice points other than `p` on triangles at `p`, one on the opposite edge of each mixed triangle
(`IsLocallyPlanar.exists_vertex_slice_polygons` records `2 * #petals` as this count).

Local planarity is used only at the slice points other than `p`, through the edge lemma at a point
of the open edge (`IsLocallyPlanarAt.edge_faces`, `FCT.Alexander.LocalEdge`), so the theorem holds
under that weaker hypothesis (`exists_vertex_slice_polygons_of_isLocallyPlanarAt`); this is what
the local form `FCT.Alexander.VertexSliceLocal` uses.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

variable {m : ℕ}

/-! ### Triangles at a level through one vertex -/

section TriangleSlice

variable {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}

/-- A triangle with one vertex `p` on the level and the other two strictly on one side meets the
level only in `p`. -/
theorem slice_triangle_vertex_same_side {p u w : Fin m → ℝ} (hp : ℓ p = r)
    (huw : 0 < (ℓ u - r) * (ℓ w - r)) :
    convexHull ℝ ({p, u, w} : Set (Fin m → ℝ)) ∩ {y | ℓ y = r} ⊆ {p} := by
  rintro y ⟨hy, hyr⟩
  obtain ⟨β, γ, hβ, hγ, -, rfl⟩ := exists_of_mem_convexHull_triangle hy
  simp only [mem_ofPred_eq, map_add, map_smul, map_sub, smul_eq_mul, hp] at hyr
  have hA : ℓ u - r ≠ 0 := fun h0 => by simp [h0] at huw
  have hB : ℓ w - r ≠ 0 := fun h0 => by simp [h0] at huw
  have hlin : β * (ℓ u - r) + γ * (ℓ w - r) = 0 := by linarith
  have hβ0 : β = 0 := by
    have h1 : β * (ℓ u - r) ^ 2 + γ * ((ℓ u - r) * (ℓ w - r)) = 0 := by
      have := congrArg (· * (ℓ u - r)) hlin; nlinarith
    have h2 : 0 ≤ β * (ℓ u - r) ^ 2 := by positivity
    have h3 : 0 ≤ γ * ((ℓ u - r) * (ℓ w - r)) := mul_nonneg hγ huw.le
    have h4 : β * (ℓ u - r) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hA
  have hγ0 : γ = 0 := by
    rw [hβ0, zero_mul, zero_add] at hlin
    rcases mul_eq_zero.1 hlin with h | h
    · exact h
    · exact absurd h hB
  rw [hβ0, hγ0]
  simp

/-- **The slice of a mixed triangle at a vertex on the level**: if `p` is on the level and `u`,
`w` strictly on opposite sides, the triangle meets the level in the segment from `p` to the
crossing point of the edge `u w`. -/
theorem slice_triangle_vertex_mixed {p u w : Fin m → ℝ} (hp : ℓ p = r)
    (huw : (ℓ u - r) * (ℓ w - r) < 0) :
    convexHull ℝ ({p, u, w} : Set (Fin m → ℝ)) ∩ {y | ℓ y = r} =
      segment ℝ p (crossPoint ℓ r u w) := by
  have hne : ℓ w - ℓ u ≠ 0 := by
    intro h0
    have : ℓ w = ℓ u := by linarith
    rw [this] at huw
    nlinarith
  have hq := crossPoint_mem_segment huw
  have hqr : ℓ (crossPoint ℓ r u w) = r := apply_crossPoint fun h => hne (by rw [h]; ring)
  apply Subset.antisymm
  · rintro y ⟨hy, hyr⟩
    obtain ⟨β, γ, hβ, hγ, hβγ, rfl⟩ := exists_of_mem_convexHull_triangle hy
    simp only [mem_ofPred_eq, map_add, map_smul, map_sub, smul_eq_mul, hp] at hyr
    have hlin : β * (ℓ u - r) + γ * (ℓ w - r) = 0 := by linarith
    set s := (r - ℓ u) / (ℓ w - ℓ u) with hs
    have hqe : crossPoint ℓ r u w = u + s • (w - u) := crossPoint_eq u w
    -- `β = (β + γ) (1 - s)` and `γ = (β + γ) s`
    have hγs : γ = (β + γ) * s := by
      rw [hs]; field_simp; linarith
    rw [segment_eq_image_lineMap]
    refine ⟨β + γ, ⟨by positivity, hβγ⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', hqe]
    have hβs : β = (β + γ) * (1 - s) := by linarith
    calc (β + γ) • (u + s • (w - u) - p) + p
        = p + ((β + γ) * (1 - s)) • (u - p) + ((β + γ) * s) • (w - p) := by module
      _ = p + β • (u - p) + γ • (w - p) := by rw [← hβs, ← hγs]
  · refine (convex_convexHull ℝ _).inter (convex_hyperplane ℓ.isLinear r) |>.segment_subset
      ⟨subset_convexHull ℝ _ (by simp), hp⟩ ⟨?_, hqr⟩
    exact segment_subset_convexHull (by simp) (by simp) hq

end TriangleSlice

/-! ### Complexes with one vertex on the level -/

section ComplexSlice

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}
  {p : Fin m → ℝ}

/-- The subcomplex of the faces missing `p` has no vertex on the level. -/
theorem off_restrict_compl (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ r) :
    ∀ v ∈ (K.restrict {p}ᶜ).vertices, ℓ v ≠ r := fun v hv => by
  obtain ⟨hv1, hv2⟩ := Geometry.SimplicialComplex.mem_restrict_faces.1 hv
  exact hoff v hv1 (fun h => by subst h; simp at hv2)

/-- A vertex lies in the closed simplex of a face only if it is a vertex of the face. -/
theorem notMem_convexHull_of_notMem (hpK : p ∈ K.vertices) {t : Finset (Fin m → ℝ)}
    (ht : t ∈ K.faces) (hpt : p ∉ t) : p ∉ convexHull ℝ (t : Set (Fin m → ℝ)) := by
  classical
  intro h
  have := K.convexHull_inter_convexHull hpK ht
  have hmem : p ∈ convexHull ℝ (({p} : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) ∩
      convexHull ℝ (t : Set (Fin m → ℝ)) := ⟨by simp, h⟩
  rw [this] at hmem
  have he : ((({p} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) ∩ (t : Set (Fin m → ℝ)) = ∅ := by
    ext x
    simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, Finset.mem_coe,
      mem_empty_iff_false, iff_false, not_and]
    rintro rfl; exact hpt
  rw [he, convexHull_empty] at hmem
  exact hmem

variable (hpK : p ∈ K.vertices) (hp : ℓ p = r) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ r)
include hpK hp hoff

/-- A slice point other than `p` is a crossing point of an edge missing `p`. -/
theorem mem_slicePoints_restrict {y : Fin m → ℝ} (hy : y ∈ slicePoints K ℓ r) (hyp : y ≠ p) :
    y ∈ slicePoints (K.restrict {p}ᶜ) ℓ r := by
  classical
  obtain ⟨hyr, e, he, he2, hye⟩ := hy
  refine ⟨hyr, e, Geometry.SimplicialComplex.mem_restrict_faces.2 ⟨he, fun x hx hxp => ?_⟩, he2,
    hye⟩
  rw [mem_singleton_iff] at hxp
  subst hxp
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
  -- the other end of the edge is off the level, so the edge meets the level only in `p`
  have key : ∀ w, ({x, w} : Finset (Fin m → ℝ)) ∈ K.faces → x ≠ w →
      y ∈ segment ℝ x w → False := fun w hw hxw hyw => by
    have hwv : w ∈ K.vertices :=
      K.down_closed hw (Finset.singleton_subset_iff.2 (by simp)) (by simp)
    have hwr := hoff w hwv (Ne.symm hxw)
    exact hyp (subsingleton_segment_inter_level (r := r) (ℓ := ℓ) hwr
      ⟨segment_symm ℝ x w ▸ hyw, hyr⟩ ⟨right_mem_segment ℝ w x, hp⟩)
  rw [Finset.coe_pair, convexHull_pair] at hye
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact key v he huv hye
  · exact key u (by rw [Finset.pair_comm]; exact he) huv.symm (segment_symm ℝ u x ▸ hye)

/-- The slice points of a face missing `p` are those of the subcomplex missing `p`. -/
theorem slicePoints_inter_convexHull_restrict {t : Finset (Fin m → ℝ)} (ht : t ∈ K.faces)
    (hpt : p ∉ t) :
    slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) =
      slicePoints (K.restrict {p}ᶜ) ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) := by
  ext y
  constructor
  · rintro ⟨hy, hyt⟩
    refine ⟨mem_slicePoints_restrict hpK hp hoff hy fun h => ?_, hyt⟩
    exact notMem_convexHull_of_notMem hpK ht hpt (h ▸ hyt)
  · rintro ⟨⟨hyr, e, he, he2, hye⟩, hyt⟩
    exact ⟨⟨hyr, e, (Geometry.SimplicialComplex.mem_restrict_faces.1 he).1, he2, hye⟩, hyt⟩

/-- The slice points: `p` (if it lies on an edge) and the crossing points of the edges missing
`p`. -/
theorem slicePoints_subset_insert :
    slicePoints K ℓ r ⊆ insert p (slicePoints (K.restrict {p}ᶜ) ℓ r) := fun y hy => by
  by_cases hyp : y = p
  · exact Or.inl hyp
  · exact Or.inr (mem_slicePoints_restrict hpK hp hoff hy hyp)

theorem finite_slicePoints_of_vertex (hKf : K.faces.Finite) : (slicePoints K ℓ r).Finite :=
  ((finite_slicePoints
    (hKf.subset fun _ hs => (Geometry.SimplicialComplex.mem_restrict_faces.1 hs).1)
    (off_restrict_compl hoff)).insert p).subset
    (slicePoints_subset_insert hpK hp hoff)

/-- **The slice of a triangle of `K` at a level through exactly one vertex `p`**: inside `{p}`,
or a segment between two distinct slice points, which are all the slice points of the
triangle. -/
theorem slice_face_triangle_of_vertex {t : Finset (Fin m → ℝ)} (ht : t ∈ K.faces)
    (ht3 : t.card = 3) :
    convexHull ℝ (t : Set (Fin m → ℝ)) ∩ {y | ℓ y = r} ⊆ {p} ∨
      ∃ y z, y ≠ z ∧ slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) = {y, z} ∧
        convexHull ℝ (t : Set (Fin m → ℝ)) ∩ {x | ℓ x = r} = segment ℝ y z := by
  classical
  by_cases hpt : p ∉ t
  · -- a face missing `p`: the vertex-free case in the subcomplex
    have ht' : t ∈ (K.restrict {p}ᶜ).faces :=
      Geometry.SimplicialComplex.mem_restrict_faces.2 ⟨ht, fun x hx hxp => hpt (by
      rw [mem_singleton_iff] at hxp; exact hxp ▸ hx)⟩
    rcases slice_face_triangle (off_restrict_compl hoff) ht' ht3 with h | ⟨y, z, hyz, hP, hseg⟩
    · exact Or.inl (h ▸ empty_subset _)
    · exact Or.inr ⟨y, z, hyz, (slicePoints_inter_convexHull_restrict hpK hp hoff ht hpt).trans hP,
        hseg⟩
  push Not at hpt
  -- a face at `p`: `t = {p, u, w}`
  obtain ⟨u, w, huw, hpu, hpw, htuw⟩ : ∃ u w, u ≠ w ∧ p ≠ u ∧ p ≠ w ∧ t = {p, u, w} := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
    rcases hpt with rfl | rfl | rfl
    · exact ⟨b, c, hbc, hab, hac, rfl⟩
    · exact ⟨a, c, hac, hab.symm, hbc, by ext; simp; tauto⟩
    · exact ⟨a, b, hab, hac.symm, hbc.symm, by ext; simp; tauto⟩
  subst htuw
  have hcoe : ((({p, u, w} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) = {p, u, w} := by simp
  have hu := hoff u (K.down_closed ht (Finset.singleton_subset_iff.2 (by simp)) (by simp))
    (Ne.symm hpu)
  have hw := hoff w (K.down_closed ht (Finset.singleton_subset_iff.2 (by simp)) (by simp))
    (Ne.symm hpw)
  have hA : ℓ u - r ≠ 0 := sub_ne_zero.2 hu
  have hB : ℓ w - r ≠ 0 := sub_ne_zero.2 hw
  rcases lt_or_gt_of_ne (mul_ne_zero hA hB) with hmix | hsame
  · -- mixed: the segment from `p` to the crossing point of `u w`
    right
    set q := crossPoint ℓ r u w
    have hseg := slice_triangle_vertex_mixed hp hmix
    have hqs := crossPoint_mem_segment hmix
    have hqr : ℓ q = r := apply_crossPoint fun h => by rw [h] at hmix; nlinarith
    have heuw : ({u, w} : Finset (Fin m → ℝ)) ∈ K.faces :=
      K.down_closed ht (by intro x; simp; tauto) (by simp)
    have hqp : q ≠ p := by
      intro h
      have hpe : p ∈ convexHull ℝ ((({u, w} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) := by
        rw [Finset.coe_pair, convexHull_pair, ← h]; exact hqs
      exact notMem_convexHull_of_notMem hpK heuw (by simp [hpu, hpw]) hpe
    refine ⟨p, q, hqp.symm, ?_, by rw [hcoe]; exact hseg⟩
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      have hyseg : y ∈ segment ℝ p q := hseg ▸ ⟨hcoe ▸ hyt, hy.1⟩
      by_cases hyp : y = p
      · exact Or.inl hyp
      right
      -- `y` is the crossing point of an edge missing `p`, which must be `u w`
      obtain ⟨-, e, he', he2, hye⟩ := mem_slicePoints_restrict hpK hp hoff hy hyp
      obtain ⟨he, heP⟩ := Geometry.SimplicialComplex.mem_restrict_faces.1 he'
      have hyint := mem_intrinsicInterior_of_mem_edge (off_restrict_compl hoff) he' he2 hye
        hy.1
      have het := Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull he
        ht hyint hyt
      have hpe : p ∉ e := fun h => by simpa using heP (Finset.mem_coe.2 h)
      have heq : e = {u, w} := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
        have ha := het (Finset.mem_insert_self a {b})
        have hb := het (by simp : b ∈ ({a, b} : Finset (Fin m → ℝ)))
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have hpa : a ≠ p := fun h => hpe (by simp [h])
        have hpb : b ≠ p := fun h => hpe (by simp [h])
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
        all_goals first
          | exact absurd ha hpa | exact absurd hb hpb | exact absurd (ha.trans hb.symm) hab
          | (rw [ha, hb]; done) | (rw [ha, hb, Finset.pair_comm])
      rw [heq, Finset.coe_pair, convexHull_pair] at hye
      exact eq_crossPoint_of_mem_segment hye hy.1 fun h => by rw [h] at hmix; nlinarith
    · rintro (rfl | rfl)
      · refine ⟨⟨hp, {y, u}, K.down_closed ht (by intro x; simp; tauto) (by simp),
          Finset.card_pair hpu, by
          rw [Finset.coe_pair, convexHull_pair]; exact left_mem_segment ℝ y u⟩,
          subset_convexHull ℝ _ (by simp)⟩
      · refine ⟨⟨hqr, _, heuw, Finset.card_pair huw, by
          rw [Finset.coe_pair, convexHull_pair]; exact hqs⟩, ?_⟩
        rw [hcoe]; exact segment_subset_convexHull (by simp) (by simp) hqs
  · left
    rw [hcoe]
    exact slice_triangle_vertex_same_side hp hsame

end ComplexSlice

/-! ### The slice graph at a level through one vertex -/

section SliceGraph

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}
  {p : Fin m → ℝ}

/-- A point of the level which is a vertex of a triangle is a slice point. -/
theorem mem_slicePoints_of_mem_triangle (hp : ℓ p = r) {t : Finset (Fin m → ℝ)}
    (ht : t ∈ K.faces) (ht3 : t.card = 3) (hpt : p ∈ t) : p ∈ slicePoints K ℓ r := by
  classical
  obtain ⟨u, hut, hup⟩ : ∃ u ∈ t, u ≠ p := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun u hu => Finset.mem_singleton.2 (h u hu) : t ⊆ {p})
    rw [Finset.card_singleton] at this
    omega
  refine ⟨hp, {p, u}, K.down_closed ht ?_ (by simp), Finset.card_pair hup.symm, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · exact subset_convexHull ℝ _ (by simp)

/-- If all vertices of a face lie weakly above the level and `p` is the only one on it, the
face meets the level at most in `p`. -/
theorem eq_of_mem_convexHull_of_forall_le {s : Finset (Fin m → ℝ)} {x q : Fin m → ℝ}
    (hle : ∀ v ∈ s, r ≤ ℓ v) (hq : ∀ v ∈ s, ℓ v = r → v = q)
    (hxs : x ∈ convexHull ℝ (s : Set (Fin m → ℝ))) (hxr : ℓ x = r) : x = q := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxs
  have hℓx : ℓ x = ∑ v ∈ s, w v * ℓ v := by
    rw [← hwx, map_sum]
    simp [map_smul]
  have hsum : ∑ v ∈ s, w v * (ℓ v - r) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hℓx, hxr,
      sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v hv => mul_nonneg (hw0 v hv) (sub_nonneg.2 (hle v hv)))).1 hsum
  have hw : ∀ v ∈ s, v ≠ q → w v = 0 := fun v hv hvq => by
    rcases mul_eq_zero.1 (hzero v hv) with h | h
    · exact h
    · exact absurd (hq v hv (by linarith)) hvq
  by_cases hqs : q ∈ s
  · have h1 : ∑ v ∈ s, w v • v = w q • q :=
      Finset.sum_eq_single q (fun v hv hvq => by rw [hw v hv hvq, zero_smul])
        (fun h => absurd hqs h)
    have h2 : ∑ v ∈ s, w v = w q :=
      Finset.sum_eq_single q (fun v hv hvq => hw v hv hvq) (fun h => absurd hqs h)
    rw [← hwx, h1, ← h2, hw1, one_smul]
  · exfalso
    have : ∑ v ∈ s, w v = 0 :=
      Finset.sum_eq_zero fun v hv => hw v hv fun h => hqs (h ▸ hv)
    rw [hw1] at this
    exact one_ne_zero this

variable (hpK : p ∈ K.vertices) (hp : ℓ p = r) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ r)
include hoff in
/-- A face through a slice point other than `p` has a vertex strictly below and a vertex strictly
above the level. -/
theorem exists_lt_lt_of_mem_level {s : Finset (Fin m → ℝ)} (hs : s ∈ K.faces) {x : Fin m → ℝ}
    (hxs : x ∈ convexHull ℝ (s : Set (Fin m → ℝ))) (hxr : ℓ x = r) (hxp : x ≠ p) :
    ∃ a ∈ s, ∃ b ∈ s, ℓ a < r ∧ r < ℓ b := by
  have hq : ∀ v ∈ s, ℓ v = r → v = p := fun v hv hvr => by
    by_contra hvp
    exact hoff v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (by simp)) hvp hvr
  by_contra h
  push Not at h
  by_cases hlow : ∃ a ∈ s, ℓ a < r
  · obtain ⟨a, ha, har⟩ := hlow
    have hle : ∀ v ∈ s, -r ≤ (-ℓ) v := fun v hv => by
      have := h a ha v hv har
      show -r ≤ -(ℓ v)
      linarith
    exact hxp (eq_of_mem_convexHull_of_forall_le (ℓ := -ℓ) hle
      (fun v hv hvr => hq v hv (by have : -(ℓ v) = -r := hvr; linarith)) hxs
      (by show -(ℓ x) = -r; rw [hxr]))
  · push Not at hlow
    exact hxp (eq_of_mem_convexHull_of_forall_le hlow hq hxs hxr)

include hpK hp hoff

/-- An edge of the slice graph comes from a triangle whose slice points are exactly its two ends
and whose slice is the segment between them. -/
theorem sliceGraph_adj_spec_of_vertex {y z : slicePoints K ℓ r}
    (h : (sliceGraph K ℓ r).Adj y z) :
    ∃ t ∈ K.faces, t.card = 3 ∧
      slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) = {(y : Fin m → ℝ), (z : Fin m → ℝ)} ∧
      convexHull ℝ (t : Set (Fin m → ℝ)) ∩ {x | ℓ x = r} = segment ℝ (y : Fin m → ℝ) z := by
  obtain ⟨hne, t, ht, h3, hyt, hzt⟩ := h
  refine ⟨t, ht, h3, ?_⟩
  rcases slice_face_triangle_of_vertex hpK hp hoff ht h3 with hsub | ⟨p', q, hpq, hP, hseg⟩
  · exact absurd ((mem_singleton_iff.1 (hsub ⟨hyt, y.2.1⟩)).trans
      (mem_singleton_iff.1 (hsub ⟨hzt, z.2.1⟩)).symm) hne
  · have hy : (y : Fin m → ℝ) ∈ ({p', q} : Set (Fin m → ℝ)) := hP ▸ ⟨y.2, hyt⟩
    have hz : (z : Fin m → ℝ) ∈ ({p', q} : Set (Fin m → ℝ)) := hP ▸ ⟨z.2, hzt⟩
    have hyz : ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) = {p', q} := by
      rcases hy with hy | hy <;> rcases hz with hz | hz
      · exact absurd (hy.trans hz.symm) hne
      · rw [hy, hz]
      · rw [hy, hz, Set.pair_comm]
      · exact absurd (hy.trans hz.symm) hne
    refine ⟨hP.trans hyz.symm, hseg.trans ?_⟩
    rcases Set.pair_eq_pair_iff.1 hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]

/-- **Segments of different edges of the slice graph meet at most in common ends**, also at a
level through one vertex. -/
theorem segment_inter_segment_subset_of_vertex {y z y' z' : slicePoints K ℓ r}
    (h : (sliceGraph K ℓ r).Adj y z) (h' : (sliceGraph K ℓ r).Adj y' z')
    (hne : ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) ≠
      {(y' : Fin m → ℝ), (z' : Fin m → ℝ)}) :
    segment ℝ (y : Fin m → ℝ) z ∩ segment ℝ (y' : Fin m → ℝ) z' ⊆
      ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) ∩
        {(y' : Fin m → ℝ), (z' : Fin m → ℝ)} := by
  classical
  obtain ⟨t, ht, ht3, hP, hseg⟩ := sliceGraph_adj_spec_of_vertex hpK hp hoff h
  obtain ⟨t', ht', ht3', hP', hseg'⟩ := sliceGraph_adj_spec_of_vertex hpK hp hoff h'
  rintro x ⟨hx, hx'⟩
  rw [← hseg] at hx
  rw [← hseg'] at hx'
  have htt' : t ≠ t' := by
    rintro rfl
    exact hne (hP.symm.trans hP')
  have hint := K.convexHull_inter_convexHull ht ht'
  have hxu : x ∈ convexHull ℝ ((t ∩ t' : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
    rw [Finset.coe_inter, ← hint]; exact ⟨hx.1, hx'.1⟩
  have hne' : (t ∩ t').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.coe_empty, convexHull_empty] at hxu
    exact hxu
  have hu : t ∩ t' ∈ K.faces := K.down_closed ht Finset.inter_subset_left hne'
  have hcard : (t ∩ t').card < 3 := by
    by_contra hge
    have : t ∩ t' = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have htt : t ⊆ t' := this ▸ Finset.inter_subset_right
    exact htt' (Finset.eq_of_subset_of_card_le htt (by omega))
  have hpos := hne'.card_pos
  have hxP : x ∈ slicePoints K ℓ r := by
    interval_cases hc : (t ∩ t').card
    · -- the common vertex is on the level, so it is `p`, a vertex of the triangle `t`
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc
      rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxu
      subst hxu
      have hvK : x ∈ K.vertices := by rw [hv] at hu; exact hu
      have hxp : x = p := by
        by_contra hxp
        exact hoff x hvK hxp hx.2
      have hxt : x ∈ t := (Finset.mem_inter.1 (hv ▸ Finset.mem_singleton_self x)).1
      exact mem_slicePoints_of_mem_triangle hx.2 ht ht3 hxt
    · exact ⟨hx.2, _, hu, hc, hxu⟩
  exact ⟨hP ▸ ⟨hxP, hx.1⟩, hP' ▸ ⟨hxP, hx'.1⟩⟩

/-- `p` lies on a segment of an edge of the slice graph only as one of its ends. -/
theorem eq_or_eq_of_mem_segment_of_vertex {y z : slicePoints K ℓ r}
    (h : (sliceGraph K ℓ r).Adj y z) (hpyz : p ∈ segment ℝ (y : Fin m → ℝ) z) :
    (y : Fin m → ℝ) = p ∨ (z : Fin m → ℝ) = p := by
  obtain ⟨t, ht, ht3, hP, hseg⟩ := sliceGraph_adj_spec_of_vertex hpK hp hoff h
  have hpt : p ∈ convexHull ℝ (t : Set (Fin m → ℝ)) := by
    rw [← hseg] at hpyz; exact hpyz.1
  have hpt' : p ∈ t := by
    by_contra hpt'
    exact notMem_convexHull_of_notMem hpK ht hpt' hpt
  have : p ∈ ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) :=
    hP ▸ ⟨mem_slicePoints_of_mem_triangle hp ht ht3 hpt', hpt⟩
  rcases this with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

variable (hm : 1 < m) (hKf : K.faces.Finite)
  (hS : ∀ x ∈ K.space, ℓ x = r → x ≠ p → IsLocallyPlanarAt K.space x)
include hm hKf hS

omit hp in
/-- **Faces through a slice point other than `p` have at most three vertices**: such a face has
vertices on both sides of the level, and the crossing point of the edge between them is a point of
local planarity in the open edge (`IsLocallyPlanarAt.card_le_three_of_edge`). -/
theorem card_le_three_of_mem_level {s : Finset (Fin m → ℝ)} (hs : s ∈ K.faces) {x : Fin m → ℝ}
    (hxs : x ∈ convexHull ℝ (s : Set (Fin m → ℝ))) (hxr : ℓ x = r) (hxp : x ≠ p) :
    s.card ≤ 3 := by
  classical
  obtain ⟨a, ha, b, hb, har, hrb⟩ := exists_lt_lt_of_mem_level hoff hs hxs hxr hxp
  have hab : a ≠ b := fun h => by rw [h] at har; linarith
  have hes : ({a, b} : Finset (Fin m → ℝ)) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  have he := K.down_closed hs hes (by simp)
  have hmix : (ℓ a - r) * (ℓ b - r) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hyseg := crossPoint_mem_segment hmix
  have hyr : ℓ (crossPoint ℓ r a b) = r := apply_crossPoint (by linarith)
  have hyint : crossPoint ℓ r a b ∈ intrinsicInterior ℝ
      (convexHull ℝ ((({a, b} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ))) := by
    rw [Finset.coe_pair, convexHull_pair, TauCeti.intrinsicInterior_segment hab]
    exact mem_openSegment_of_ne_left_right (fun h => by rw [← h] at hyr; linarith)
      (fun h => by rw [← h] at hyr; linarith) hyseg
  have hyK : crossPoint ℓ r a b ∈ K.space :=
    Geometry.SimplicialComplex.convexHull_subset_space he (intrinsicInterior_subset hyint)
  have hyp : crossPoint ℓ r a b ≠ p := by
    intro h
    have hpint := h ▸ hyint
    have := Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull he hpK
      hpint (by simp)
    have ha' : a ∈ ({p} : Finset (Fin m → ℝ)) := this (by simp)
    have hb' : b ∈ ({p} : Finset (Fin m → ℝ)) := this (by simp)
    rw [Finset.mem_singleton] at ha' hb'
    exact hab (ha'.trans hb'.symm)
  exact (hS _ hyK hyr hyp).card_le_three_of_edge hm hKf hab he hyint hs hes

/-- **Every slice point other than `p` has exactly two neighbours** in the slice graph, one in each
of the two triangles on its edge. -/
theorem sliceGraph_neighborSet_of_vertex (y : slicePoints K ℓ r) (hyp : (y : Fin m → ℝ) ≠ p) :
    ∃ y₁ y₂ : slicePoints K ℓ r, y₁ ≠ y₂ ∧ (sliceGraph K ℓ r).neighborSet y = {y₁, y₂} := by
  classical
  obtain ⟨hyr, e, he', he2, hye⟩ := mem_slicePoints_restrict hpK hp hoff y.2 hyp
  obtain ⟨he, heP⟩ := Geometry.SimplicialComplex.mem_restrict_faces.1 he'
  have hyint := mem_intrinsicInterior_of_mem_edge (off_restrict_compl hoff) he' he2 hye hyr
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
  have hap : a ≠ p := fun h => heP (by simp) (mem_singleton_iff.2 h)
  have ha : ℓ a ≠ r := hoff a (K.down_closed he (by simp) (by simp)) hap
  obtain ⟨c, d, hca, hcb, hda, hdb, hcd, hc, hd, hall⟩ :=
    (hS y (Geometry.SimplicialComplex.convexHull_subset_space he (intrinsicInterior_subset hyint))
      hyr hyp).edge_faces hm hKf hab he hyint
  -- the partner of `y` in each triangle
  have hpartner : ∀ w : Fin m → ℝ, w ≠ a → w ≠ b → ({a, b, w} : Finset (Fin m → ℝ)) ∈ K.faces →
      ∃ y' : Fin m → ℝ, y' ≠ y ∧ slicePoints K ℓ r ∩
        convexHull ℝ ((({a, b, w} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) =
          {(y : Fin m → ℝ), y'} := by
    intro w hwa hwb hw
    have h3 : ({a, b, w} : Finset (Fin m → ℝ)).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, w, hab, hwa.symm, hwb.symm, rfl⟩
    have hyt : (y : Fin m → ℝ) ∈
        convexHull ℝ ((({a, b, w} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 (by intro u; simp; tauto)) hye
    rcases slice_face_triangle_of_vertex hpK hp hoff hw h3 with hsub | ⟨p', q, hpq, hP, -⟩
    · exact absurd (mem_singleton_iff.1 (hsub ⟨hyt, hyr⟩)) hyp
    · exact exists_pair_eq_of_mem hpq hP ⟨y.2, hyt⟩
  obtain ⟨y₁, hy₁, hP₁⟩ := hpartner c hca hcb hc
  obtain ⟨y₂, hy₂, hP₂⟩ := hpartner d hda hdb hd
  have hm₁ : y₁ ∈ slicePoints K ℓ r ∩
      convexHull ℝ ((({a, b, c} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) := by
    rw [hP₁]; exact Or.inr rfl
  have hm₂ : y₂ ∈ slicePoints K ℓ r ∩
      convexHull ℝ ((({a, b, d} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) := by
    rw [hP₂]; exact Or.inr rfl
  obtain ⟨hy₁P, hy₁t⟩ := hm₁
  obtain ⟨hy₂P, hy₂t⟩ := hm₂
  refine ⟨⟨y₁, hy₁P⟩, ⟨y₂, hy₂P⟩, fun h => ?_, ?_⟩
  · -- the two triangles meet only in the edge, which has only one slice point
    have h12 : y₁ = y₂ := congrArg Subtype.val h
    have hint := K.convexHull_inter_convexHull hc hd
    have hy₁e : y₁ ∈ convexHull ℝ ((({a, b} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) := by
      have : y₁ ∈ convexHull ℝ (((({a, b, c} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) ∩
          (({a, b, d} : Finset (Fin m → ℝ)))) := hint ▸ ⟨hy₁t, h12 ▸ hy₂t⟩
      refine convexHull_mono ?_ this
      rintro u ⟨hu₁, hu₂⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
        at hu₁ hu₂ ⊢
      rcases hu₁ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rcases hu₂ with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd (h.symm.trans h') hcd
    rw [Finset.coe_pair, convexHull_pair] at hye hy₁e
    exact hy₁ (subsingleton_segment_inter_level ha ⟨hy₁e, hy₁P.1⟩ ⟨hye, hyr⟩)
  · ext z
    simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hne, t, ht, ht3, hyt, hzt⟩
      have het := Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull he ht
        hyint hyt
      rcases hall t ht het with rfl | rfl | rfl
      · exact absurd ht3 (by rw [Finset.card_pair hab]; norm_num)
      · left
        have : (z : Fin m → ℝ) ∈ ({(y : Fin m → ℝ), y₁} : Set (Fin m → ℝ)) := hP₁ ▸ ⟨z.2, hzt⟩
        rcases this with h | h
        · exact absurd h.symm hne
        · exact Subtype.ext h
      · right
        have : (z : Fin m → ℝ) ∈ ({(y : Fin m → ℝ), y₂} : Set (Fin m → ℝ)) := hP₂ ▸ ⟨z.2, hzt⟩
        rcases this with h | h
        · exact absurd h.symm hne
        · exact Subtype.ext h
    · rintro (rfl | rfl)
      · exact ⟨hy₁.symm, _, hc, Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩,
          convexHull_mono (Finset.coe_subset.2 (by intro u; simp; tauto)) hye, hy₁t⟩
      · exact ⟨hy₂.symm, _, hd, Finset.card_eq_three.2 ⟨a, b, d, hab, hda.symm, hdb.symm, rfl⟩,
          convexHull_mono (Finset.coe_subset.2 (by intro u; simp; tauto)) hye, hy₂t⟩

/-- The slice is `p` together with the segments of the edges of the slice graph. -/
theorem slice_eq_insert_iUnion_segment :
    K.space ∩ {x | ℓ x = r} = insert p (⋃ (y : slicePoints K ℓ r) (z : slicePoints K ℓ r)
      (_ : (sliceGraph K ℓ r).Adj y z), segment ℝ (y : Fin m → ℝ) z) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hxr⟩
    by_cases hxp : x = p
    · exact Or.inl hxp
    right
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    -- a triangle through `x`
    obtain ⟨t, ht, ht3, hxt⟩ : ∃ t ∈ K.faces, t.card = 3 ∧
        x ∈ convexHull ℝ (t : Set (Fin m → ℝ)) := by
      have hle := card_le_three_of_mem_level hpK hoff hm hKf hS hs hxs hxr hxp
      have hpos := (K.nonempty_of_mem_faces hs).card_pos
      interval_cases h : s.card
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
        rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxs
        subst hxs
        exact absurd hxr (hoff x hs hxp)
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
        have hxint : x ∈ intrinsicInterior ℝ
            (convexHull ℝ ((({a, b} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ))) := by
          have hav : a ∈ K.vertices := K.down_closed hs (by simp) (by simp)
          have hbv : b ∈ K.vertices := K.down_closed hs (by simp) (by simp)
          have hxs' := hxs
          rw [Finset.coe_pair, convexHull_pair] at hxs' ⊢
          rw [TauCeti.intrinsicInterior_segment hab]
          refine mem_openSegment_of_ne_left_right (fun h => ?_) (fun h => ?_) hxs'
          · exact hoff a hav (by rw [h]; exact hxp) (by rw [h]; exact hxr)
          · exact hoff b hbv (by rw [h]; exact hxp) (by rw [h]; exact hxr)
        obtain ⟨c, -, hca, hcb, -, -, -, hc, -, -⟩ :=
          (hS x hx hxr hxp).edge_faces hm hKf hab hs hxint
        exact ⟨_, hc, Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩,
          convexHull_mono (Finset.coe_subset.2 (by intro u; simp; tauto)) hxs⟩
      · exact ⟨s, hs, h, hxs⟩
    rcases slice_face_triangle_of_vertex hpK hp hoff ht ht3 with hsub | ⟨y, z, hyz, hP, hseg⟩
    · exact absurd (mem_singleton_iff.1 (hsub ⟨hxt, hxr⟩)) hxp
    · have hy : y ∈ slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) := hP ▸ Or.inl rfl
      have hz : z ∈ slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) := hP ▸ Or.inr rfl
      refine mem_iUnion₂.2 ⟨⟨y, hy.1⟩, ⟨z, hz.1⟩, mem_iUnion.2 ⟨⟨hyz, t, ht, ht3, hy.2, hz.2⟩, ?_⟩⟩
      exact hseg ▸ ⟨hxt, hxr⟩
  · refine insert_subset ⟨Geometry.SimplicialComplex.mem_space_iff.2 ⟨{p}, hpK, by simp⟩, hp⟩
      (iUnion₂_subset fun y z => iUnion_subset fun h => ?_)
    obtain ⟨t, ht, -, -, hseg⟩ := sliceGraph_adj_spec_of_vertex hpK hp hoff h
    rw [← hseg]
    exact fun x hx => ⟨Geometry.SimplicialComplex.convexHull_subset_space ht hx.1, hx.2⟩

end SliceGraph

/-! ### Graph theory: deleting one vertex from a graph of degree two elsewhere -/

section PetalGraph

variable {V : Type*} (G : SimpleGraph V) (P : V → Prop)

/-- The graph `G` with the edges at the vertices satisfying `P` removed. -/
def deleteGraph : SimpleGraph V where
  Adj y z := G.Adj y z ∧ ¬P y ∧ ¬P z
  symm := ⟨fun _ _ ⟨h, hy, hz⟩ => ⟨h.symm, hz, hy⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

variable {G P}

theorem deleteGraph_adj {y z : V} : (deleteGraph G P).Adj y z ↔ G.Adj y z ∧ ¬P y ∧ ¬P z :=
  Iff.rfl

/-- A deleted vertex is alone in its component. -/
theorem eq_of_reachable_deleteGraph {w y : V} (hw : P w) (h : (deleteGraph G P).Reachable w y) :
    y = w := by
  obtain ⟨q⟩ := h
  cases q with
  | nil => rfl
  | cons hadj _ => exact absurd hw hadj.2.1

variable (c : (deleteGraph G P).ConnectedComponent)

/-- The edges of `G` with an end in the component `c` of `deleteGraph G P`: the component with the
edges to the deleted vertices added back. -/
def attachGraph : SimpleGraph V where
  Adj y z := G.Adj y z ∧ (y ∈ c.supp ∨ z ∈ c.supp)
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

theorem attachGraph_adj {y z : V} :
    (attachGraph c).Adj y z ↔ G.Adj y z ∧ (y ∈ c.supp ∨ z ∈ c.supp) :=
  Iff.rfl

variable {c}

theorem mem_supp_of_adj (hc : ∀ y ∈ c.supp, ¬P y) {y z : V} (hy : y ∈ c.supp) (h : G.Adj y z)
    (hz : ¬P z) : z ∈ c.supp :=
  c.mem_supp_of_adj_mem_supp hy ⟨h, hc y hy, hz⟩

/-- Paths of `deleteGraph G P` starting in `c` are paths of `attachGraph c`. -/
theorem reachable_attachGraph {y z : V} (hy : y ∈ c.supp) (h : (deleteGraph G P).Reachable y z) :
    (attachGraph c).Reachable y z := by
  obtain ⟨q⟩ := h
  revert hy
  induction q with
  | nil => exact fun _ => SimpleGraph.Reachable.refl _
  | cons hadj q ih =>
    intro hy
    exact (show (attachGraph c).Adj _ _ from ⟨hadj.1, Or.inl hy⟩).reachable.trans
      (ih (c.mem_supp_of_adj_mem_supp hy hadj))

variable [Finite V] (hP : ∀ x y, P x → P y → x = y)
  (hdeg : ∀ y, ¬P y → (G.neighborSet y).ncard = 2) (hc : ∀ y ∈ c.supp, ¬P y)
include hP hdeg hc

/-- **A component of `G` minus a vertex `w` meets the neighbours of `w` in zero or two
vertices**, when all other vertices have degree two: the component is connected with degrees one
(the neighbours of `w`) and two, so by the handshake lemma and `|V| ≤ |E| + 1` it has at most two
vertices of degree one, and an even number of them. -/
theorem ncard_adj_inter_supp_eq_two {w : V} (hw : P w) (hne : ∃ y ∈ c.supp, G.Adj w y) :
    {y | y ∈ c.supp ∧ G.Adj w y}.ncard = 2 := by
  classical
  have := Fintype.ofFinite V
  set C := c.toSimpleGraph
  -- degree in the component plus adjacency to `w` is two
  have hdegC : ∀ u : c, C.degree u + (if G.Adj w u then 1 else 0) = 2 := by
    intro u
    have hu : (u : V) ∈ c.supp := u.2
    have himg : Subtype.val '' C.neighborSet u = (deleteGraph G P).neighborSet u := by
      ext z
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact hz'
      · intro hz
        exact ⟨⟨z, c.mem_supp_of_adj_mem_supp hu hz⟩, hz, rfl⟩
    have hC : C.degree u = ((deleteGraph G P).neighborSet u).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
        ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    rw [hC]
    have h2 := hdeg u (hc u hu)
    by_cases hwu : G.Adj w u
    · have hins : G.neighborSet u = insert w ((deleteGraph G P).neighborSet u) := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff]
        constructor
        · intro h
          by_cases hz : P z
          · exact Or.inl (hP z w hz hw)
          · exact Or.inr ⟨h, hc u hu, hz⟩
        · rintro (rfl | h)
          · exact hwu.symm
          · exact h.1
      rw [hins, Set.ncard_insert_of_notMem
        (fun h => (show (deleteGraph G P).Adj u w from h).2.2 hw) (Set.toFinite _)] at h2
      simp only [hwu, ↓reduceIte]
      exact h2
    · have heq : G.neighborSet u = (deleteGraph G P).neighborSet u := by
        ext z
        simp only [SimpleGraph.mem_neighborSet]
        constructor
        · intro h
          refine ⟨h, hc u hu, fun hz => hwu ?_⟩
          rw [← hP z w hz hw]
          exact h.symm
        · exact fun h => h.1
      rw [heq] at h2
      simp only [hwu, ↓reduceIte, add_zero]
      exact h2
  -- the handshake lemma and the edge bound of connected graphs
  have hsum := C.sum_degrees_eq_twice_card_edges
  have hconn := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hconn
  have htot : ∑ u : c, (C.degree u + (if G.Adj w u then 1 else 0)) = 2 * Fintype.card c := by
    rw [Finset.sum_congr rfl fun u _ => hdegC u, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  rw [Finset.sum_add_distrib, hsum, ← Finset.card_filter] at htot
  -- the neighbours of `w` in the component
  have hset : {y | y ∈ c.supp ∧ G.Adj w y} =
      Subtype.val '' ((Finset.univ.filter fun u : c => G.Adj w u : Finset c) : Set c) := by
    ext y
    simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, mem_image,
      Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, h⟩
    · rintro ⟨hy, h⟩
      exact ⟨hy, h⟩
  have hpos : 0 < (Finset.univ.filter fun u : c => G.Adj w u).card := by
    obtain ⟨y, hy, hwy⟩ := hne
    exact Finset.card_pos.2 ⟨⟨y, hy⟩, by simpa using hwy⟩
  rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have e₁ : c.toSimpleGraph.edgeFinset.card = C.edgeFinset.card := by convert rfl
  omega

/-- **Attaching back the edges at the deleted vertices gives a union of cycles.** -/
theorem isCycles_attachGraph : (attachGraph c).IsCycles := by
  intro v hv
  obtain ⟨z, hz⟩ := hv
  by_cases hvc : v ∈ c.supp
  · have : (attachGraph c).neighborSet v = G.neighborSet v :=
      Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, Or.inl hvc⟩⟩
    rw [this]
    exact hdeg v (hc v hvc)
  · have hzc : z ∈ c.supp := hz.2.resolve_left hvc
    by_cases hPv : P v
    · have : (attachGraph c).neighborSet v = {y | y ∈ c.supp ∧ G.Adj v y} := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, attachGraph_adj, mem_ofPred_eq]
        constructor
        · rintro ⟨h, h' | h'⟩
          · exact absurd h' hvc
          · exact ⟨h', h⟩
        · rintro ⟨h', h⟩
          exact ⟨h, Or.inr h'⟩
      rw [this]
      exact ncard_adj_inter_supp_eq_two hP hdeg hc hPv ⟨z, hzc, hz.1⟩
    · exact absurd (mem_supp_of_adj hc hzc hz.1.symm hPv) hvc

end PetalGraph

/-! ### Cycles of a graph of points as simple polygons -/

/-- **A cycle of a graph of points whose edge segments meet only in common ends is a simple
polygon.** The general form of `exists_isSimplePolygon_component`: `f` places the vertices, and
the polygon is the union of the segments of the edges at the component. -/
theorem exists_isSimplePolygon_of_isCycles {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Type*} [Finite V] {H : SimpleGraph V} (f : V → E) (hf : Function.Injective f)
    (hH : H.IsCycles)
    (hseg : ∀ {y z y' z' : V}, H.Adj y z → H.Adj y' z' → s(y, z) ≠ s(y', z') →
      segment ℝ (f y) (f z) ∩ segment ℝ (f y') (f z') ⊆ {f y, f z} ∩ {f y', f z'})
    (c : H.ConnectedComponent) {v : V} (hv : v ∈ c.supp) (hn : (H.neighborSet v).Nonempty) :
    ∃ l : List E, IsSimplePolygon l ∧
      polygonSet l = ⋃ (y : V) (z : V) (_ : y ∈ c.supp) (_ : H.Adj y z), segment ℝ (f y) (f z) := by
  classical
  have : Fintype V := Fintype.ofFinite _
  obtain ⟨w, hw, hverts⟩ := hH.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) SimpleGraph.ConnectedComponent.connectedComponentMk_mem hn
  have hv' : H.connectedComponentMk v = c := hv
  rw [hv'] at hverts
  have hnil : ¬w.Nil := hw.not_nil
  set l := w.support.dropLast.map f
  have hedges : cycleEdges l = w.darts.map fun d => (f d.fst, f d.snd) := by
    rw [cycleEdges_map, cycleEdges_support_dropLast w hnil, List.map_map]
    rfl
  have hl : l ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_map, length_support_dropLast] at this
    have := hw.three_le_length
    simp_all
  refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_map, length_support_dropLast]; exact hw.three_le_length
  · exact (nodup_support_dropLast hw).map hf
  · -- distinct darts of a cycle have distinct edges
    intro e he e' he' hee'
    rw [hedges, List.mem_map] at he he'
    obtain ⟨d₁, hd₁, rfl⟩ := he
    obtain ⟨d₂, hd₂, rfl⟩ := he'
    have hd : d₁ ≠ d₂ := fun h => hee' (by rw [h])
    have hedge : d₁.edge ≠ d₂.edge := fun h =>
      hd (List.inj_on_of_nodup_map hw.edges_nodup hd₁ hd₂ h)
    exact hseg d₁.adj d₂.adj hedge
  · rw [polygonSet_eq_biUnion hl, hedges]
    ext x
    simp only [List.mem_map, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      refine ⟨d.fst, d.snd, ?_, d.adj, hx⟩
      rw [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph]
      exact w.dart_fst_mem_support_of_mem_darts hd
    · rintro ⟨y, z, hy, hyz, hx⟩
      have : H.LocallyFinite := fun _ => Fintype.ofFinite _
      rw [← hverts] at hy
      have hadj := (hw.adj_toSubgraph_iff_of_isCycles hH hy z).2 hyz
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, SimpleGraph.Walk.edges,
        List.mem_map] at hadj
      obtain ⟨d, hd, hde⟩ := hadj
      refine ⟨_, ⟨d, hd, rfl⟩, ?_⟩
      rw [SimpleGraph.Dart.edge, Sym2.eq_iff] at hde
      rcases hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2]
      · rwa [h1, h2, segment_symm]

/-! ### The slice through one vertex: polygons and petals -/

section VertexSlicePolygons

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}
  {p : Fin m → ℝ} (hpK : p ∈ K.vertices) (hp : ℓ p = r)
  (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ r)
  (hm : 1 < m) (hKf : K.faces.Finite)
  (hS : ∀ x ∈ K.space, ℓ x = r → x ≠ p → IsLocallyPlanarAt K.space x)
include hpK hp hoff hm hKf hS

/-- The slice graph with `p` deleted. -/
local notation "Dp" =>
  deleteGraph (sliceGraph K ℓ r) (fun y : slicePoints K ℓ r => (y : Fin m → ℝ) = p)

/-- The part of the slice over a component `c` of the slice graph with `p` deleted: the segments
of the edges at `c` (their other ends lie in `c` or are `p`). -/
theorem exists_isSimplePolygon_deleteGraph (c : (Dp).ConnectedComponent)
    (hc : ∀ y ∈ c.supp, (y : Fin m → ℝ) ≠ p) :
    ∃ l : List (Fin m → ℝ), IsSimplePolygon l ∧
      polygonSet l = ⋃ (y : slicePoints K ℓ r) (z : slicePoints K ℓ r) (_ : y ∈ c.supp)
        (_ : (sliceGraph K ℓ r).Adj y z), segment ℝ (y : Fin m → ℝ) z := by
  classical
  have : Finite (slicePoints K ℓ r) := (finite_slicePoints_of_vertex hpK hp hoff hKf).to_subtype
  have hP : ∀ x y : slicePoints K ℓ r, (x : Fin m → ℝ) = p → (y : Fin m → ℝ) = p → x = y :=
    fun x y hx hy => Subtype.ext (hx.trans hy.symm)
  have hdeg : ∀ y : slicePoints K ℓ r, ¬(y : Fin m → ℝ) = p →
      ((sliceGraph K ℓ r).neighborSet y).ncard = 2 := by
    intro y hy
    obtain ⟨y₁, y₂, hne, h⟩ := sliceGraph_neighborSet_of_vertex hpK hp hoff hm hKf hS y hy
    rw [h, Set.ncard_pair hne]
  set H := attachGraph c
  have hH : H.IsCycles := isCycles_attachGraph hP hdeg hc
  have hseg : ∀ {y z y' z' : slicePoints K ℓ r}, H.Adj y z → H.Adj y' z' → s(y, z) ≠ s(y', z') →
      segment ℝ (y : Fin m → ℝ) z ∩ segment ℝ (y' : Fin m → ℝ) z' ⊆
        {(y : Fin m → ℝ), (z : Fin m → ℝ)} ∩ {(y' : Fin m → ℝ), (z' : Fin m → ℝ)} := by
    intro y z y' z' h h' hne
    refine segment_inter_segment_subset_of_vertex hpK hp hoff h.1 h'.1 fun hpair => hne ?_
    rw [Sym2.eq_iff]
    rcases Set.pair_eq_pair_iff.1 hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  obtain ⟨v, hv⟩ := c.exists_rep
  have hvc : v ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).2 hv
  have hn : (H.neighborSet v).Nonempty := by
    obtain ⟨y₁, y₂, -, h⟩ := sliceGraph_neighborSet_of_vertex hpK hp hoff hm hKf hS v (hc v hvc)
    have : y₁ ∈ (sliceGraph K ℓ r).neighborSet v := by rw [h]; exact Or.inl rfl
    exact ⟨y₁, this, Or.inl hvc⟩
  obtain ⟨l, hl, hlU⟩ := exists_isSimplePolygon_of_isCycles (H := H) Subtype.val
    Subtype.val_injective hH hseg (H.connectedComponentMk v) rfl hn
  refine ⟨l, hl, hlU.trans ?_⟩
  -- the vertices of `c` are in the component of `v` in `H`
  have hcH : ∀ u ∈ c.supp, u ∈ (H.connectedComponentMk v).supp := by
    intro u hu
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact (reachable_attachGraph hvc (c.reachable_of_mem_supp hvc hu)).symm
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, z, -, ⟨hyz, hyc | hzc⟩, hx⟩
    · exact ⟨y, z, hyc, hyz, hx⟩
    · exact ⟨z, y, hzc, hyz.symm, segment_symm ℝ (y : Fin m → ℝ) z ▸ hx⟩
  · rintro ⟨y, z, hyc, hyz, hx⟩
    exact ⟨y, z, hcH y hyc, ⟨hyz, Or.inl hyc⟩, hx⟩

/-- **The slice of a finite complex at a level through exactly one vertex `p`**, when the space is
locally planar at the points of the level other than `p`: `p` together with a finite disjoint
family `L` of simple polygons missing `p` and a finite family `P` of *petals*, simple polygons
through `p` missing the polygons of `L`, any two of which meet exactly in `p`. -/
theorem exists_vertex_slice_polygons_of_isLocallyPlanarAt :
    ∃ L P : Finset (List (Fin m → ℝ)),
      (∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l) ∧
      (∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) ∧
      (L : Set (List (Fin m → ℝ))).PairwiseDisjoint polygonSet ∧
      (∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l')) ∧
      (∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}) ∧
      insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = K.space ∩ {x | ℓ x = r} ∧
      2 * P.card = {y | y ∈ slicePoints K ℓ r ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧ p ∈ t ∧
        y ∈ convexHull ℝ (t : Set (Fin m → ℝ))}.ncard := by
  classical
  have : Finite (slicePoints K ℓ r) := (finite_slicePoints_of_vertex hpK hp hoff hKf).to_subtype
  have : Finite (Dp).ConnectedComponent :=
    Finite.of_surjective (Dp).connectedComponentMk fun c => c.exists_rep
  -- the components missing `p`
  set Cs := {c : (Dp).ConnectedComponent | ∀ y ∈ c.supp, (y : Fin m → ℝ) ≠ p}
  have : Fintype Cs := Fintype.ofFinite _
  obtain ⟨U, hU⟩ : ∃ U : (Dp).ConnectedComponent → Set (Fin m → ℝ), U = fun c =>
      ⋃ (y : slicePoints K ℓ r) (z : slicePoints K ℓ r) (_ : y ∈ c.supp)
        (_ : (sliceGraph K ℓ r).Adj y z), segment ℝ (y : Fin m → ℝ) z := ⟨_, rfl⟩
  have hmemU : ∀ c x, x ∈ U c ↔ ∃ y z, y ∈ c.supp ∧ (sliceGraph K ℓ r).Adj y z ∧
      x ∈ segment ℝ (y : Fin m → ℝ) z := fun c x => by
    simp only [hU, mem_iUnion, exists_prop]
  choose lc hlc hlcU' using fun c : Cs => exists_isSimplePolygon_deleteGraph hpK hp hoff hm hKf hS
    c.1 c.2
  have hlcU : ∀ c : Cs, polygonSet (lc c) = U c.1 := fun c => by rw [hlcU' c, hU]
  set IsPetal : Cs → Prop := fun c => ∃ y ∈ c.1.supp, ∃ z : slicePoints K ℓ r,
    (z : Fin m → ℝ) = p ∧ (sliceGraph K ℓ r).Adj y z
  -- the other end of an edge at a component lies in it or is `p`
  have hend : ∀ c : Cs, ∀ {y z u : slicePoints K ℓ r}, y ∈ c.1.supp → (sliceGraph K ℓ r).Adj y z →
      (u = y ∨ u = z) →
      u ∈ c.1.supp ∨ (u : Fin m → ℝ) = p := by
    intro c y z u hy hyz hu
    rcases hu with rfl | rfl
    · exact Or.inl hy
    · by_cases hz : (u : Fin m → ℝ) = p
      · exact Or.inr hz
      · exact Or.inl (mem_supp_of_adj c.2 hy hyz hz)
  have hsupp : ∀ (c c' : (Dp).ConnectedComponent) (u : slicePoints K ℓ r), u ∈ c.supp →
      u ∈ c'.supp → c = c' := fun c c' u hu hu' => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hu'
    exact hu.symm.trans hu'
  -- `p` lies over a component only if it is a petal
  have hpU : ∀ c : Cs, p ∈ U c.1 → IsPetal c := by
    intro c hpc
    obtain ⟨y, z, hy, hyz, hpyz⟩ := (hmemU _ _).1 hpc
    rcases eq_or_eq_of_mem_segment_of_vertex hpK hp hoff hyz hpyz with h | h
    · exact absurd h (c.2 y hy)
    · exact ⟨y, hy, z, h, hyz⟩
  -- two different components meet at most in `p`
  have hUU : ∀ c c' : Cs, c ≠ c' → U c.1 ∩ U c'.1 ⊆ {p} := by
    intro c c' hcc' x ⟨hx, hx'⟩
    obtain ⟨y, z, hy, hyz, hxs⟩ := (hmemU _ _).1 hx
    obtain ⟨y', z', hy', hyz', hxs'⟩ := (hmemU _ _).1 hx'
    have hne : c.1 ≠ c'.1 := fun h => hcc' (Subtype.ext h)
    -- a common end is `p`
    have hcommon : ∀ u u' : slicePoints K ℓ r, (u = y ∨ u = z) → (u' = y' ∨ u' = z') →
        (u : Fin m → ℝ) = u' → (u : Fin m → ℝ) = p := by
      intro u u' hu hu' huu'
      have huu : u = u' := Subtype.ext huu'
      subst huu
      rcases hend c hy hyz hu with h | h
      · rcases hend c' hy' hyz' hu' with h' | h'
        · exact absurd (hsupp _ _ u h h') hne
        · exact h'
      · exact h
    by_cases hpair : ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) =
        {(y' : Fin m → ℝ), (z' : Fin m → ℝ)}
    · exfalso
      have : (y : Fin m → ℝ) ∈ ({(y' : Fin m → ℝ), (z' : Fin m → ℝ)} : Set (Fin m → ℝ)) :=
        hpair ▸ Or.inl rfl
      rcases this with h | h
      · exact c.2 y hy (hcommon y y' (Or.inl rfl) (Or.inl rfl) h)
      · exact c.2 y hy (hcommon y z' (Or.inl rfl) (Or.inr rfl) h)
    · obtain ⟨h1, h2⟩ := segment_inter_segment_subset_of_vertex hpK hp hoff hyz hyz' hpair
        ⟨hxs, hxs'⟩
      rw [mem_singleton_iff]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact h1 ▸ hcommon y y' (Or.inl rfl) (Or.inl rfl) (h1.symm.trans h2)
      · exact h1 ▸ hcommon y z' (Or.inl rfl) (Or.inr rfl) (h1.symm.trans h2)
      · exact h1 ▸ hcommon z y' (Or.inr rfl) (Or.inl rfl) (h1.symm.trans h2)
      · exact h1 ▸ hcommon z z' (Or.inr rfl) (Or.inr rfl) (h1.symm.trans h2)
  -- the lists of different components are different
  have hlc_inj : ∀ c c' : Cs, lc c = lc c' → c = c' := by
    intro c c' h
    by_contra hcc'
    obtain ⟨v, hv⟩ := c.1.exists_rep
    have hvc : v ∈ c.1.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ v).2 hv
    have hvU : (v : Fin m → ℝ) ∈ U c.1 := by
      obtain ⟨y₁, y₂, -, hN⟩ := sliceGraph_neighborSet_of_vertex hpK hp hoff hm hKf hS v (c.2 v hvc)
      have : y₁ ∈ (sliceGraph K ℓ r).neighborSet v := by rw [hN]; exact Or.inl rfl
      exact (hmemU _ _).2 ⟨v, y₁, hvc, this, left_mem_segment ℝ _ _⟩
    have hvU' : (v : Fin m → ℝ) ∈ U c'.1 := by rw [← hlcU c', ← h, hlcU c]; exact hvU
    exact c.2 v hvc (hUU c c' hcc' ⟨hvU, hvU'⟩)
  -- the component of a slice point other than `p` misses `p`
  have hmk : ∀ u : slicePoints K ℓ r, (u : Fin m → ℝ) ≠ p →
      ∀ w ∈ ((Dp).connectedComponentMk u).supp, (w : Fin m → ℝ) ≠ p := by
    intro u hu w hw hwp
    have hreach : (Dp).Reachable w u :=
      SimpleGraph.ConnectedComponent.exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ w).1 hw)
    exact hu ((congrArg Subtype.val
      (eq_of_reachable_deleteGraph (G := sliceGraph K ℓ r) hwp hreach)).trans hwp)
  refine ⟨(Finset.univ.filter fun c => ¬IsPetal c).image lc,
    (Finset.univ.filter IsPetal).image lc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hl
    refine ⟨hlc c, fun hpl => (Finset.mem_filter.1 hc).2 (hpU c ?_)⟩
    rw [← hlcU c]; exact hpl
  · intro l hl
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hl
    refine ⟨hlc c, ?_⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := (Finset.mem_filter.1 hc).2
    rw [hlcU c]
    exact (hmemU _ _).2 ⟨y, z, hy, hyz, hz ▸ right_mem_segment ℝ _ _⟩
  · intro l hl l' hl' hll'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hl)
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hl')
    have hcc' : c ≠ c' := fun h => hll' (h ▸ rfl)
    rw [Function.onFun, hlcU c, hlcU c', Set.disjoint_left]
    intro x hx hx'
    have hxp := hUU c c' hcc' ⟨hx, hx'⟩
    rw [mem_singleton_iff] at hxp
    subst hxp
    exact (Finset.mem_filter.1 hc).2 (hpU c hx)
  · intro l hl l' hl'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hl'
    have hcc' : c ≠ c' := fun h => (Finset.mem_filter.1 hc).2 (h ▸ (Finset.mem_filter.1 hc').2)
    rw [hlcU c, hlcU c', Set.disjoint_left]
    intro x hx hx'
    have hxp := hUU c c' hcc' ⟨hx, hx'⟩
    rw [mem_singleton_iff] at hxp
    subst hxp
    exact (Finset.mem_filter.1 hc).2 (hpU c hx)
  · intro l hl l' hl' hll'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hl'
    have hcc' : c ≠ c' := fun h => hll' (h ▸ rfl)
    refine Subset.antisymm ?_ ?_
    · rw [hlcU c, hlcU c']; exact hUU c c' hcc'
    · rintro x rfl
      have hmem : ∀ c : Cs, IsPetal c → x ∈ polygonSet (lc c) := fun c ⟨y, hy, z, hz, hyz⟩ => by
        rw [hlcU c]
        exact (hmemU _ _).2 ⟨y, z, hy, hyz, hz ▸ right_mem_segment ℝ _ _⟩
      exact ⟨hmem c (Finset.mem_filter.1 hc).2, hmem c' (Finset.mem_filter.1 hc').2⟩
  · rw [slice_eq_insert_iUnion_segment hpK hp hoff hm hKf hS]
    -- every edge of the slice graph lies over a component missing `p`
    have hcover : ∀ (y z : slicePoints K ℓ r), (sliceGraph K ℓ r).Adj y z →
        ∀ x ∈ segment ℝ (y : Fin m → ℝ) z, ∃ c : Cs, x ∈ U c.1 := by
      intro y z hyz x hx
      by_cases hy : (y : Fin m → ℝ) = p
      · have hz : (z : Fin m → ℝ) ≠ p := fun hz =>
          (sliceGraph K ℓ r).ne_of_adj hyz (Subtype.ext (hy.trans hz.symm))
        exact ⟨⟨(Dp).connectedComponentMk z, hmk z hz⟩, (hmemU _ _).2 ⟨z, y, rfl, hyz.symm,
          segment_symm ℝ (y : Fin m → ℝ) z ▸ hx⟩⟩
      · exact ⟨⟨(Dp).connectedComponentMk y, hmk y hy⟩, (hmemU _ _).2 ⟨y, z, rfl, hyz, hx⟩⟩
    congr 1
    ext x
    simp only [mem_union, mem_iUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    constructor
    · rintro (⟨_, ⟨c, -, rfl⟩, hx⟩ | ⟨_, ⟨c, -, rfl⟩, hx⟩) <;>
      · rw [hlcU c] at hx
        obtain ⟨y, z, -, hyz, hx⟩ := (hmemU _ _).1 hx
        exact ⟨y, z, hyz, hx⟩
    · rintro ⟨y, z, hyz, hx⟩
      obtain ⟨c, hc⟩ := hcover y z hyz x hx
      by_cases hpet : IsPetal c
      · exact Or.inr ⟨_, ⟨c, hpet, rfl⟩, by rw [hlcU c]; exact hc⟩
      · exact Or.inl ⟨_, ⟨c, hpet, rfl⟩, by rw [hlcU c]; exact hc⟩
  · -- the count: each petal component carries exactly two neighbours of `p`
    have hP : ∀ x y : slicePoints K ℓ r, (x : Fin m → ℝ) = p → (y : Fin m → ℝ) = p → x = y :=
      fun x y hx hy => Subtype.ext (hx.trans hy.symm)
    have hdeg : ∀ y : slicePoints K ℓ r, ¬(y : Fin m → ℝ) = p →
        ((sliceGraph K ℓ r).neighborSet y).ncard = 2 := by
      intro y hy
      obtain ⟨y₁, y₂, hne, h⟩ := sliceGraph_neighborSet_of_vertex hpK hp hoff hm hKf hS y hy
      rw [h, Set.ncard_pair hne]
    have : Fintype (slicePoints K ℓ r) := Fintype.ofFinite _
    obtain ⟨N, hN⟩ : ∃ N : Finset (slicePoints K ℓ r), N = Finset.univ.filter fun y =>
        ∃ z : slicePoints K ℓ r, (z : Fin m → ℝ) = p ∧ (sliceGraph K ℓ r).Adj y z := ⟨_, rfl⟩
    have hmemN : ∀ y, y ∈ N ↔ ∃ z : slicePoints K ℓ r, (z : Fin m → ℝ) = p ∧
        (sliceGraph K ℓ r).Adj y z := fun y => by simp [hN]
    -- the geometric set is the image of `N`
    have hset : {y | y ∈ slicePoints K ℓ r ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧ p ∈ t ∧
        y ∈ convexHull ℝ (t : Set (Fin m → ℝ))} =
          Subtype.val '' (N : Set (slicePoints K ℓ r)) := by
      ext y
      simp only [mem_ofPred_eq, Finset.mem_coe, mem_image, hmemN]
      constructor
      · rintro ⟨hy, hyp, t, ht, ht3, hpt, hyt⟩
        refine ⟨⟨y, hy⟩, ⟨⟨p, mem_slicePoints_of_mem_triangle hp ht ht3 hpt⟩, rfl, hyp, t, ht,
          ht3, hyt, subset_convexHull ℝ _ (Finset.mem_coe.2 hpt)⟩, rfl⟩
      · rintro ⟨y', ⟨z, hz, hne, t, ht, ht3, hyt, hzt⟩, rfl⟩
        refine ⟨y'.2, fun h => hne (h.trans hz.symm), t, ht, ht3, ?_, hyt⟩
        by_contra hpt
        exact notMem_convexHull_of_notMem hpK ht hpt (hz ▸ hzt)
    rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      Finset.card_image_of_injOn fun c _ c' _ h => hlc_inj c c' h]
    -- `N` is the disjoint union of its parts over the petal components
    have hNU : N = (Finset.univ.filter IsPetal).biUnion fun c =>
        N.filter fun y => y ∈ c.1.supp := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        obtain ⟨z, hz, hyz⟩ := (hmemN y).1 hy
        have hyp : (y : Fin m → ℝ) ≠ p := fun h =>
          (sliceGraph K ℓ r).ne_of_adj hyz (Subtype.ext (h.trans hz.symm))
        exact ⟨⟨_, hmk y hyp⟩, ⟨y, rfl, z, hz, hyz⟩, hy, rfl⟩
      · rintro ⟨c, -, hy, -⟩
        exact hy
    have hcard : ∀ c ∈ Finset.univ.filter IsPetal, (N.filter fun y => y ∈ c.1.supp).card = 2 := by
      intro c hc
      obtain ⟨y, hy, z, hz, hyz⟩ := (Finset.mem_filter.1 hc).2
      have h2 := ncard_adj_inter_supp_eq_two hP hdeg c.2 (w := z) hz ⟨y, hy, hyz.symm⟩
      rw [← h2, ← Set.ncard_coe_finset]
      congr 1
      ext u
      simp only [Finset.coe_filter, hmemN, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨z', hz', hyz'⟩, hu⟩
        exact ⟨hu, hP z' z hz' hz ▸ hyz'.symm⟩
      · rintro ⟨hu, hzu⟩
        exact ⟨⟨z, hz, hzu.symm⟩, hu⟩
    rw [hNU, Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      mul_comm]
    · congr
    intro c _ c' _ hcc'
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    exact hcc' (Subtype.ext (hsupp _ _ u (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hu').2))

end VertexSlicePolygons

/-- **The slice of a locally planar finite complex at a level through exactly one vertex `p`**:
`p` together with a finite disjoint family `L` of simple polygons missing `p` and a finite family
`P` of *petals*, simple polygons through `p` missing the polygons of `L`, any two of which meet
exactly in `p`. -/
theorem IsLocallyPlanar.exists_vertex_slice_polygons {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}
    {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ} {p : Fin m → ℝ} (hpK : p ∈ K.vertices) (hp : ℓ p = r)
    (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ r) (hm : 1 < m) (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) :
    ∃ L P : Finset (List (Fin m → ℝ)),
      (∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l) ∧
      (∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) ∧
      (L : Set (List (Fin m → ℝ))).PairwiseDisjoint polygonSet ∧
      (∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l')) ∧
      (∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}) ∧
      insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = K.space ∩ {x | ℓ x = r} ∧
      2 * P.card = {y | y ∈ slicePoints K ℓ r ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧ p ∈ t ∧
        y ∈ convexHull ℝ (t : Set (Fin m → ℝ))}.ncard :=
  exists_vertex_slice_polygons_of_isLocallyPlanarAt hpK hp hoff hm hKf
    fun _ hx _ _ => hS.isLocallyPlanarAt hx

/-- **Slices of triangulated PL spheres through one vertex.** If a finite complex in `ℝ³` has
space homeomorphic to the cube boundary, its slice at a level containing exactly one vertex `p`
is `p` together with disjoint simple polygons missing `p` and petals through `p`. -/
theorem exists_vertex_slice_polygons_of_homeomorph {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (h : K.space ≃ₜ diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ)
    {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p) :
    ∃ L P : Finset (List (Fin 3 → ℝ)),
      (∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l) ∧
      (∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) ∧
      (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
      (∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l')) ∧
      (∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}) ∧
      insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) =
        K.space ∩ {x | ℓ x = ℓ p} ∧
      2 * P.card = {y | y ∈ slicePoints K ℓ (ℓ p) ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧ p ∈ t ∧
        y ∈ convexHull ℝ (t : Set (Fin 3 → ℝ))}.ncard :=
  IsLocallyPlanar.exists_vertex_slice_polygons hpK rfl hoff (by norm_num) hKf
    (isLocallyPlanar_of_homeomorph_diskBoundary h)

end FCT.Geometry
