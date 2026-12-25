module

public import FCT.Alexander.SurfaceEdge
public import FCT.Alexander.SimplePolygon
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import FCT.Alexander.PlanarDisk
public import FCT.Alexander.Meisters
public import FCT.Alexander.StandardDisk
public import FCT.Alexander.PLCircle

/-!
# Slices of triangulated PL spheres at non-vertex levels

The rest of step 9 of the native Alexander theorem (PLAN §5.2 W3). Let `K` be a finite geometric
simplicial complex in `ℝᵐ` whose space is locally planar (for instance a PL sphere,
`FCT.Alexander.SurfaceEdge`), `ℓ` a linear height and `r` a level containing no vertex of `K`.
Then **the slice `|K| ∩ {ℓ = r}` is a finite disjoint union of simple polygons**
(`IsLocallyPlanar.exists_slice_polygons`, and `exists_slice_polygons_of_homeomorph` for spaces
homeomorphic to the cube boundary of `ℝ³`).

The proof is the classical one:

* **a triangle meets the level in a segment or not at all** (`slice_triangle_lonely`): when one
  vertex `v` is alone on its side of the level, the slice of the triangle `v w₁ w₂` is the segment
  between the crossing points `crossPoint ℓ r v wᵢ` of the two edges at `v`;
* the crossing points on the edges of `K` are the vertices of a finite graph (`sliceGraph`), two
  of them adjacent when they lie on a common triangle. Each triangle crossing the level contributes
  exactly one edge (`exists_slice_triangle`), and since every edge of `K` lies in exactly two
  triangles (`IsLocallyPlanar.edge_faces`), **every vertex of the graph has degree two**
  (`sliceGraph_isCycles`);
* the segments of two different graph edges lie in different triangles, so they meet at most in a
  common endpoint (`segment_inter_segment_subset`);
* a finite graph of degree two is a disjoint union of cycles (Mathlib
  `SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`), and the vertex
  list of each cycle is a simple polygon whose union of edges is the part of the slice over the
  component.

Finally, **a simple polygon in a plane `{ℓ = r}` of `ℝ³` is a PL circle bounding a planar PL disk**
(`IsSimplePolygon.exists_isPLDisk_of_level`): an affine automorphism carries the plane onto the
level `{x₀ = 0}` (`exists_affineEquiv_level`), where the planar PL Schoenflies theorem applies.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology Module

namespace FCT.Geometry

variable {m : ℕ}

/-! ### Crossing points -/

section Crossing

variable (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ)

/-- The point of the line through `u`, `v` at level `ℓ = r`. -/
noncomputable def crossPoint (u v : Fin m → ℝ) : Fin m → ℝ :=
  AffineMap.lineMap u v ((r - ℓ u) / (ℓ v - ℓ u))

variable {ℓ r}

theorem crossPoint_eq (u v : Fin m → ℝ) :
    crossPoint ℓ r u v = u + ((r - ℓ u) / (ℓ v - ℓ u)) • (v - u) := by
  rw [crossPoint, AffineMap.lineMap_apply_module']
  abel

theorem apply_crossPoint {u v : Fin m → ℝ} (h : ℓ u ≠ ℓ v) : ℓ (crossPoint ℓ r u v) = r := by
  rw [crossPoint_eq, map_add, map_smul, map_sub, smul_eq_mul,
    div_mul_cancel₀ _ (sub_ne_zero.2 h.symm)]
  ring

/-- On opposite sides of the level, the crossing point lies on the segment. -/
theorem crossPoint_mem_segment {u v : Fin m → ℝ} (h : (ℓ u - r) * (ℓ v - r) < 0) :
    crossPoint ℓ r u v ∈ segment ℝ u v := by
  have hne : ℓ v - ℓ u ≠ 0 := by
    intro h0
    have : ℓ v = ℓ u := by linarith
    rw [this] at h
    nlinarith
  rw [segment_eq_image_lineMap]
  refine ⟨(r - ℓ u) / (ℓ v - ℓ u), ⟨?_, ?_⟩, rfl⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact div_nonneg_of_nonpos (by nlinarith) hlt.le
    · exact div_nonneg (by nlinarith) hlt.le
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [div_le_one_of_neg hlt]; nlinarith
    · rw [div_le_one hlt]; nlinarith

/-- A point of a segment at the level is the crossing point. -/
theorem eq_crossPoint_of_mem_segment {u v y : Fin m → ℝ} (hy : y ∈ segment ℝ u v)
    (hyr : ℓ y = r) (huv : ℓ u ≠ ℓ v) : y = crossPoint ℓ r u v := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨t, -, rfl⟩ := hy
  have hne : ℓ v - ℓ u ≠ 0 := sub_ne_zero.2 huv.symm
  have ht : t = (r - ℓ u) / (ℓ v - ℓ u) := by
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul] at hyr
    field_simp
    linarith
  rw [crossPoint, ht]

/-- A segment whose first end is off the level meets the level in at most one point. -/
theorem subsingleton_segment_inter_level {u v : Fin m → ℝ} (hu : ℓ u ≠ r) :
    (segment ℝ u v ∩ {y | ℓ y = r}).Subsingleton := by
  rintro y ⟨hy, hyr⟩ z ⟨hz, hzr⟩
  by_cases huv : ℓ u = ℓ v
  · -- the height is constant on the segment
    exfalso
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨t, -, rfl⟩ := hy
    have hyr' : ℓ (AffineMap.lineMap u v t) = r := hyr
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul, huv] at hyr'
    exact hu (by rw [huv]; linarith)
  · rw [eq_crossPoint_of_mem_segment hy hyr huv, eq_crossPoint_of_mem_segment hz hzr huv]

/-- A segment with both ends strictly on one side of the level misses it. -/
theorem segment_inter_level_eq_empty {u v : Fin m → ℝ} (h : 0 < (ℓ u - r) * (ℓ v - r)) :
    segment ℝ u v ∩ {y | ℓ y = r} = ∅ := by
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hy hyr
  rcases lt_or_gt_of_ne (show ℓ u - r ≠ 0 from fun h0 => by simp [h0] at h) with hu | hu
  · have hv : ℓ v - r < 0 := by nlinarith
    have := (convex_halfSpace_lt ℓ.isLinear r).segment_subset (show ℓ u < r by linarith)
      (show ℓ v < r by linarith) hy
    exact (ne_of_lt this) hyr
  · have hv : 0 < ℓ v - r := by nlinarith
    have := (convex_halfSpace_gt ℓ.isLinear r).segment_subset (show r < ℓ u by linarith)
      (show r < ℓ v by linarith) hy
    exact (ne_of_gt this) hyr

end Crossing

/-! ### Triangles at a level -/

section TriangleSlice

variable {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}

/-- Points of a triangle, as an affine combination with nonnegative coefficients. -/
theorem exists_of_mem_convexHull_triangle {a b c y : Fin m → ℝ}
    (hy : y ∈ convexHull ℝ ({a, b, c} : Set (Fin m → ℝ))) :
    ∃ β γ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 ∧ y = a + β • (b - a) + γ • (c - a) := by
  refine (convexHull_min (t := {y | ∃ β γ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 ∧
    y = a + β • (b - a) + γ • (c - a)}) ?_ ?_) hy
  · rintro y (rfl | rfl | rfl)
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  · rintro y ⟨β, γ, hβ, hγ, hβγ, rfl⟩ z ⟨β', γ', hβ', hγ', hβγ', rfl⟩ s t hs ht hst
    refine ⟨s * β + t * β', s * γ + t * γ', by positivity, by positivity, by nlinarith, ?_⟩
    rw [show t = 1 - s by linarith]
    module

/-- **The slice of a triangle with a lonely vertex.** If `v` is strictly on one side of the
level and `w₁`, `w₂` strictly on the other, the triangle meets the level in the segment between the
crossing points of the edges at `v`. -/
theorem slice_triangle_lonely {v w₁ w₂ : Fin m → ℝ} (h₁ : (ℓ v - r) * (ℓ w₁ - r) < 0)
    (h₂ : (ℓ v - r) * (ℓ w₂ - r) < 0) :
    convexHull ℝ ({v, w₁, w₂} : Set (Fin m → ℝ)) ∩ {y | ℓ y = r} =
      segment ℝ (crossPoint ℓ r v w₁) (crossPoint ℓ r v w₂) := by
  have hv : ℓ v - r ≠ 0 := fun h0 => by simp [h0] at h₁
  have hd₁ : ℓ w₁ - ℓ v ≠ 0 := fun h0 => by
    have : ℓ w₁ = ℓ v := by linarith
    rw [this] at h₁; nlinarith
  have hd₂ : ℓ w₂ - ℓ v ≠ 0 := fun h0 => by
    have : ℓ w₂ = ℓ v := by linarith
    rw [this] at h₂; nlinarith
  set s₁ := (r - ℓ v) / (ℓ w₁ - ℓ v)
  set s₂ := (r - ℓ v) / (ℓ w₂ - ℓ v)
  have hs₁ : s₁ ≠ 0 := div_ne_zero (fun h0 => hv (by linarith)) hd₁
  have hs₂ : s₂ ≠ 0 := div_ne_zero (fun h0 => hv (by linarith)) hd₂
  have hs₁pos : 0 < s₁ := by
    rcases lt_or_gt_of_ne hv with h | h
    · exact div_pos (by linarith) (by nlinarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hs₂pos : 0 < s₂ := by
    rcases lt_or_gt_of_ne hv with h | h
    · exact div_pos (by linarith) (by nlinarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hp₁ : crossPoint ℓ r v w₁ = v + s₁ • (w₁ - v) := crossPoint_eq v w₁
  have hp₂ : crossPoint ℓ r v w₂ = v + s₂ • (w₂ - v) := crossPoint_eq v w₂
  apply Subset.antisymm
  · rintro y ⟨hy, hyr⟩
    obtain ⟨β, γ, hβ, hγ, -, rfl⟩ := exists_of_mem_convexHull_triangle hy
    simp only [mem_ofPred_eq, map_add, map_smul, map_sub, smul_eq_mul] at hyr
    -- the level condition in terms of the crossing parameters
    have hsum : β / s₁ + γ / s₂ = 1 := by
      have hrv : r - ℓ v ≠ 0 := fun h0 => hv (by linarith)
      have e₁ : ℓ w₁ - ℓ v = (r - ℓ v) / s₁ := (div_div_cancel₀ hrv).symm
      have e₂ : ℓ w₂ - ℓ v = (r - ℓ v) / s₂ := (div_div_cancel₀ hrv).symm
      have : β * ((r - ℓ v) / s₁) + γ * ((r - ℓ v) / s₂) = r - ℓ v := by
        rw [← e₁, ← e₂]; linarith
      field_simp at this ⊢
      linarith
    refine ⟨β / s₁, γ / s₂, div_nonneg hβ hs₁pos.le, div_nonneg hγ hs₂pos.le, hsum, ?_⟩
    rw [hp₁, hp₂, smul_add, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hs₁,
      div_mul_cancel₀ _ hs₂, add_add_add_comm, ← add_smul, hsum, one_smul, add_assoc]
  · refine (convex_convexHull ℝ _).inter (convex_hyperplane ℓ.isLinear r) |>.segment_subset ?_ ?_
    · refine ⟨segment_subset_convexHull (by simp) (by simp) (crossPoint_mem_segment h₁), ?_⟩
      exact apply_crossPoint fun h => by rw [h] at h₁; nlinarith
    · refine ⟨segment_subset_convexHull (by simp) (by simp) (crossPoint_mem_segment h₂), ?_⟩
      exact apply_crossPoint fun h => by rw [h] at h₂; nlinarith

/-- A triangle with all vertices strictly on one side misses the level. -/
theorem slice_triangle_eq_empty {a b c : Fin m → ℝ} (hab : 0 < (ℓ a - r) * (ℓ b - r))
    (hac : 0 < (ℓ a - r) * (ℓ c - r)) :
    convexHull ℝ ({a, b, c} : Set (Fin m → ℝ)) ∩ {y | ℓ y = r} = ∅ := by
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hy hyr
  rcases lt_or_gt_of_ne (show ℓ a - r ≠ 0 from fun h0 => by simp [h0] at hab) with ha | ha
  · have hb : ℓ b - r < 0 := by nlinarith
    have hc : ℓ c - r < 0 := by nlinarith
    have := convexHull_min (t := {y | ℓ y < r}) (by
      rintro z (rfl | rfl | rfl) <;> simp only [mem_ofPred_eq] <;> linarith)
      (convex_halfSpace_lt ℓ.isLinear r) hy
    exact (ne_of_lt this) hyr
  · have hb : 0 < ℓ b - r := by nlinarith
    have hc : 0 < ℓ c - r := by nlinarith
    have := convexHull_min (t := {y | r < ℓ y}) (by
      rintro z (rfl | rfl | rfl) <;> simp only [mem_ofPred_eq] <;> linarith)
      (convex_halfSpace_gt ℓ.isLinear r) hy
    exact (ne_of_gt this) hyr

end TriangleSlice

/-! ### The slice of a complex -/

section ComplexSlice

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}

variable (K ℓ r) in
/-- The crossing points of the level with the edges of `K`. -/
def slicePoints : Set (Fin m → ℝ) :=
  {y | ℓ y = r ∧ ∃ e ∈ K.faces, e.card = 2 ∧ y ∈ convexHull ℝ (e : Set (Fin m → ℝ))}

theorem apply_of_mem_vertices (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) {s : Finset (Fin m → ℝ)}
    (hs : s ∈ K.faces) {v : Fin m → ℝ} (hv : v ∈ s) : ℓ v ≠ r :=
  hoff v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (by simp))

/-- A crossing point lies in the open edge. -/
theorem mem_intrinsicInterior_of_mem_edge (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    {e : Finset (Fin m → ℝ)} (he : e ∈ K.faces) (he2 : e.card = 2) {y : Fin m → ℝ}
    (hy : y ∈ convexHull ℝ (e : Set (Fin m → ℝ))) (hyr : ℓ y = r) :
    y ∈ intrinsicInterior ℝ (convexHull ℝ (e : Set (Fin m → ℝ))) := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
  have hu := apply_of_mem_vertices hoff he (Finset.mem_insert_self u {v})
  have hv := apply_of_mem_vertices hoff he (by simp : v ∈ ({u, v} : Finset (Fin m → ℝ)))
  rw [Finset.coe_pair, convexHull_pair] at hy ⊢
  rw [TauCeti.intrinsicInterior_segment huv]
  exact mem_openSegment_of_ne_left_right (fun h => hu (h ▸ hyr)) (fun h => hv (h ▸ hyr)) hy

/-- A crossing point in a face lies on an edge of that face. -/
theorem exists_edge_subset_of_mem_slicePoints (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    {y : Fin m → ℝ} (hy : y ∈ slicePoints K ℓ r) {t : Finset (Fin m → ℝ)} (ht : t ∈ K.faces)
    (hyt : y ∈ convexHull ℝ (t : Set (Fin m → ℝ))) :
    ∃ e ∈ K.faces, e.card = 2 ∧ e ⊆ t ∧ y ∈ convexHull ℝ (e : Set (Fin m → ℝ)) := by
  obtain ⟨hyr, e, he, he2, hye⟩ := hy
  exact ⟨e, he, he2, Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull he
    ht (mem_intrinsicInterior_of_mem_edge hoff he he2 hye hyr) hyt, hye⟩

/-- The slice of a triangle of `K` with a lonely vertex `v`, in terms of crossing points. -/
theorem slice_face_lonely (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) {t : Finset (Fin m → ℝ)}
    (ht : t ∈ K.faces) {v w₁ w₂ : Fin m → ℝ} (htv : (t : Set (Fin m → ℝ)) = {v, w₁, w₂})
    (hvw₁ : v ≠ w₁) (hvw₂ : v ≠ w₂) (hw₁₂ : w₁ ≠ w₂) (h₁ : (ℓ v - r) * (ℓ w₁ - r) < 0)
    (h₂ : (ℓ v - r) * (ℓ w₂ - r) < 0) :
    crossPoint ℓ r v w₁ ≠ crossPoint ℓ r v w₂ ∧
      slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) =
        {crossPoint ℓ r v w₁, crossPoint ℓ r v w₂} ∧
      convexHull ℝ (t : Set (Fin m → ℝ)) ∩ {y | ℓ y = r} =
        segment ℝ (crossPoint ℓ r v w₁) (crossPoint ℓ r v w₂) := by
  classical
  have hmem : ∀ u, u ∈ t ↔ u = v ∨ u = w₁ ∨ u = w₂ := fun u => by
    rw [← Finset.mem_coe, htv]; simp
  have hvt : v ∈ t := (hmem v).2 (Or.inl rfl)
  have hw₁t : w₁ ∈ t := (hmem w₁).2 (Or.inr (Or.inl rfl))
  have hw₂t : w₂ ∈ t := (hmem w₂).2 (Or.inr (Or.inr rfl))
  have hv := apply_of_mem_vertices hoff ht hvt
  -- the two edges at `v`
  have he₁ : ({v, w₁} : Finset (Fin m → ℝ)) ∈ K.faces :=
    K.down_closed ht (Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hw₁t)) (by simp)
  have he₂ : ({v, w₂} : Finset (Fin m → ℝ)) ∈ K.faces :=
    K.down_closed ht (Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hw₂t)) (by simp)
  have hℓ₁ : ℓ v ≠ ℓ w₁ := fun h => by rw [h] at h₁; nlinarith
  have hℓ₂ : ℓ v ≠ ℓ w₂ := fun h => by rw [h] at h₂; nlinarith
  have hp₁ := crossPoint_mem_segment h₁
  have hp₂ := crossPoint_mem_segment h₂
  have hp₁r := apply_crossPoint (r := r) hℓ₁
  have hp₂r := apply_crossPoint (r := r) hℓ₂
  have hw₁w₂ : 0 < (ℓ w₁ - r) * (ℓ w₂ - r) := by
    have hv0 : ℓ v - r ≠ 0 := sub_ne_zero.2 hv
    have := mul_pos_of_neg_of_neg h₁ h₂
    have hsq : 0 < (ℓ v - r) ^ 2 := by positivity
    nlinarith
  refine ⟨fun h => ?_, ?_, ?_⟩
  · -- the two edges meet only in `v`
    have hinter := K.convexHull_inter_convexHull he₁ he₂
    have hp : crossPoint ℓ r v w₁ ∈ convexHull ℝ
        (((({v, w₁} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) ∩ (({v, w₂} : Finset (Fin m → ℝ)))) := by
      rw [← hinter]
      refine ⟨by rw [Finset.coe_pair, convexHull_pair]; exact hp₁, ?_⟩
      rw [Finset.coe_pair, convexHull_pair, h]; exact hp₂
    have hvv : ((({v, w₁} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) ∩
        (({v, w₂} : Finset (Fin m → ℝ))) ⊆ {v} := by
      rintro u ⟨hu₁, hu₂⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
        at hu₁ hu₂ ⊢
      rcases hu₁ with h1 | h1
      · exact h1
      · rcases hu₂ with h2 | h2
        · exact h2
        · exact absurd (h1.symm.trans h2) hw₁₂
    have := convexHull_mono (𝕜 := ℝ) hvv hp
    rw [convexHull_singleton, mem_singleton_iff] at this
    exact hv (this ▸ hp₁r)
  · ext y
    constructor
    · rintro ⟨hyP, hyt⟩
      obtain ⟨e, he, he2, het, hye⟩ := exists_edge_subset_of_mem_slicePoints hoff hyP ht hyt
      obtain ⟨u, u', huu', rfl⟩ := Finset.card_eq_two.1 he2
      have hu := (hmem u).1 (het (by simp))
      have hu' := (hmem u').1 (het (by simp))
      rw [Finset.coe_pair, convexHull_pair] at hye
      have hyr := hyP.1
      simp only [mem_insert_iff, mem_singleton_iff]
      have hw₂₁ : 0 < (ℓ w₂ - r) * (ℓ w₁ - r) := by rw [mul_comm]; exact hw₁w₂
      rcases hu with h | h | h <;> rcases hu' with h' | h' | h' <;> rw [h, h'] at hye
      · exact absurd (h.trans h'.symm) huu'
      · exact Or.inl (eq_crossPoint_of_mem_segment hye hyr hℓ₁)
      · exact Or.inr (eq_crossPoint_of_mem_segment hye hyr hℓ₂)
      · exact Or.inl (eq_crossPoint_of_mem_segment (segment_symm ℝ w₁ v ▸ hye) hyr hℓ₁)
      · exact absurd (h.trans h'.symm) huu'
      · exact absurd (show y ∈ (∅ : Set (Fin m → ℝ)) from
          segment_inter_level_eq_empty hw₁w₂ ▸ ⟨hye, hyr⟩) (Set.notMem_empty y)
      · exact Or.inr (eq_crossPoint_of_mem_segment (segment_symm ℝ w₂ v ▸ hye) hyr hℓ₂)
      · exact absurd (show y ∈ (∅ : Set (Fin m → ℝ)) from
          segment_inter_level_eq_empty hw₂₁ ▸ ⟨hye, hyr⟩) (Set.notMem_empty y)
      · exact absurd (h.trans h'.symm) huu'
    · rintro (rfl | rfl)
      · refine ⟨⟨hp₁r, _, he₁, Finset.card_pair hvw₁, ?_⟩, ?_⟩
        · rw [Finset.coe_pair, convexHull_pair]; exact hp₁
        · rw [htv]; exact segment_subset_convexHull (by simp) (by simp) hp₁
      · refine ⟨⟨hp₂r, _, he₂, Finset.card_pair hvw₂, ?_⟩, ?_⟩
        · rw [Finset.coe_pair, convexHull_pair]; exact hp₂
        · rw [htv]; exact segment_subset_convexHull (by simp) (by simp) hp₂
  · rw [htv]; exact slice_triangle_lonely h₁ h₂

/-- **The slice of a triangle of `K`**: empty, or a segment between two distinct crossing points,
which are all the crossing points of the triangle. -/
theorem slice_face_triangle (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) {t : Finset (Fin m → ℝ)}
    (ht : t ∈ K.faces) (ht3 : t.card = 3) :
    convexHull ℝ (t : Set (Fin m → ℝ)) ∩ {y | ℓ y = r} = ∅ ∨
      ∃ p q, p ≠ q ∧ slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) = {p, q} ∧
        convexHull ℝ (t : Set (Fin m → ℝ)) ∩ {y | ℓ y = r} = segment ℝ p q := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht3
  have ha := apply_of_mem_vertices hoff ht (by simp : a ∈ ({a, b, c} : Finset (Fin m → ℝ)))
  have hb := apply_of_mem_vertices hoff ht (by simp : b ∈ ({a, b, c} : Finset (Fin m → ℝ)))
  have hc := apply_of_mem_vertices hoff ht (by simp : c ∈ ({a, b, c} : Finset (Fin m → ℝ)))
  have hA : ℓ a - r ≠ 0 := sub_ne_zero.2 ha
  have hB : ℓ b - r ≠ 0 := sub_ne_zero.2 hb
  have hC : ℓ c - r ≠ 0 := sub_ne_zero.2 hc
  have hcoe : ((({a, b, c} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) = {a, b, c} := by simp
  rcases lt_or_gt_of_ne (mul_ne_zero hA hB) with hAB | hAB <;>
    rcases lt_or_gt_of_ne (mul_ne_zero hA hC) with hAC | hAC
  · -- `a` is lonely
    obtain ⟨hpq, h1, h2⟩ := slice_face_lonely hoff ht hcoe hab hac hbc hAB hAC
    exact Or.inr ⟨_, _, hpq, h1, h2⟩
  · -- `b` is lonely
    have hBC : (ℓ b - r) * (ℓ c - r) < 0 := by
      have := mul_neg_of_neg_of_pos hAB hAC
      have hsq : 0 < (ℓ a - r) ^ 2 := by positivity
      nlinarith
    obtain ⟨hpq, h1, h2⟩ := slice_face_lonely hoff ht (v := b) (w₁ := a) (w₂ := c)
      (by rw [hcoe]; ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto) hab.symm hbc hac
      (by linarith [mul_comm (ℓ a - r) (ℓ b - r)]) hBC
    exact Or.inr ⟨_, _, hpq, h1, h2⟩
  · -- `c` is lonely
    have hCB : (ℓ c - r) * (ℓ b - r) < 0 := by
      have := mul_neg_of_pos_of_neg hAB hAC
      have hsq : 0 < (ℓ a - r) ^ 2 := by positivity
      nlinarith
    obtain ⟨hpq, h1, h2⟩ := slice_face_lonely hoff ht (v := c) (w₁ := a) (w₂ := b)
      (by rw [hcoe]; ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto) hac.symm hbc.symm
      hab (by linarith [mul_comm (ℓ a - r) (ℓ c - r)]) hCB
    exact Or.inr ⟨_, _, hpq, h1, h2⟩
  · left
    rw [hcoe]
    exact slice_triangle_eq_empty hAB hAC

end ComplexSlice

/-! ### The slice graph -/

section SliceGraph

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}

variable (K ℓ r) in
/-- The graph of the slice: crossing points of the level with the edges of `K`, adjacent when they
are distinct and lie on a common triangle. -/
def sliceGraph : SimpleGraph (slicePoints K ℓ r) where
  Adj y z := (y : Fin m → ℝ) ≠ z ∧ ∃ t ∈ K.faces, t.card = 3 ∧
    (y : Fin m → ℝ) ∈ convexHull ℝ (t : Set (Fin m → ℝ)) ∧
      (z : Fin m → ℝ) ∈ convexHull ℝ (t : Set (Fin m → ℝ))
  symm := ⟨fun _ _ ⟨h, t, ht, h3, hy, hz⟩ => ⟨h.symm, t, ht, h3, hz, hy⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In a set with two elements, every element has a partner. -/
theorem exists_pair_eq_of_mem {α : Type*} {S : Set α} {p q y : α} (hpq : p ≠ q) (hS : S = {p, q})
    (hy : y ∈ S) : ∃ y', y' ≠ y ∧ S = {y, y'} := by
  rw [hS] at hy ⊢
  rcases hy with rfl | rfl
  · exact ⟨q, hpq.symm, rfl⟩
  · exact ⟨p, hpq, Set.pair_comm _ _⟩

/-- An edge of the slice graph comes from a triangle whose crossing points are exactly its two
ends and whose slice is the segment between them. -/
theorem sliceGraph_adj_spec (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) {y z : slicePoints K ℓ r}
    (h : (sliceGraph K ℓ r).Adj y z) :
    ∃ t ∈ K.faces, t.card = 3 ∧
      slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) = {(y : Fin m → ℝ), (z : Fin m → ℝ)} ∧
      convexHull ℝ (t : Set (Fin m → ℝ)) ∩ {x | ℓ x = r} = segment ℝ (y : Fin m → ℝ) z := by
  obtain ⟨hne, t, ht, h3, hyt, hzt⟩ := h
  refine ⟨t, ht, h3, ?_⟩
  rcases slice_face_triangle hoff ht h3 with hempty | ⟨p, q, hpq, hP, hseg⟩
  · exact absurd (show (y : Fin m → ℝ) ∈ (∅ : Set (Fin m → ℝ)) from
      hempty ▸ ⟨hyt, y.2.1⟩) (Set.notMem_empty _)
  · have hy : (y : Fin m → ℝ) ∈ ({p, q} : Set (Fin m → ℝ)) := hP ▸ ⟨y.2, hyt⟩
    have hz : (z : Fin m → ℝ) ∈ ({p, q} : Set (Fin m → ℝ)) := hP ▸ ⟨z.2, hzt⟩
    have hyz : ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) = {p, q} := by
      rcases hy with hy | hy <;> rcases hz with hz | hz
      · exact absurd (hy.trans hz.symm) hne
      · rw [hy, hz]
      · rw [hy, hz, Set.pair_comm]
      · exact absurd (hy.trans hz.symm) hne
    refine ⟨hP.trans hyz.symm, hseg.trans ?_⟩
    rcases Set.pair_eq_pair_iff.1 hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]

/-- The crossing points are finitely many. -/
theorem finite_slicePoints (hKf : K.faces.Finite) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    (slicePoints K ℓ r).Finite := by
  classical
  set I : Set (Finset (Fin m → ℝ)) := {e | e ∈ K.faces ∧ e.card = 2}
  have hI : ∀ e, e ∈ I ↔ e ∈ K.faces ∧ e.card = 2 := fun _ => Iff.rfl
  refine Set.Finite.subset (s := ⋃ e ∈ I, convexHull ℝ (e : Set (Fin m → ℝ)) ∩ {x | ℓ x = r})
    ((hKf.subset fun e he => ((hI e).1 he).1).biUnion fun e he => ?_) ?_
  · obtain ⟨he, he2⟩ := (hI e).1 he
    obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.1 he2
    rw [Finset.coe_pair, convexHull_pair]
    exact (subsingleton_segment_inter_level
      (apply_of_mem_vertices hoff he (Finset.mem_insert_self u {v}))).finite
  · rintro y ⟨hyr, e, he, he2, hye⟩
    exact mem_biUnion ((hI e).2 ⟨he, he2⟩) ⟨hye, hyr⟩

variable (K ℓ r) in
/-- **The edge condition at a level**: every edge of `K` crossing the level `{ℓ = r}` lies in
exactly two triangles of `K`, and in no other face but itself. This is the conclusion of the edge
lemma `IsLocallyPlanar.edge_faces`, asked only for the edges that cross the level, so it also holds
for a subcomplex that agrees with a locally planar complex near the level. -/
def IsSurfaceEdgeAt : Prop :=
  ∀ a b : Fin m → ℝ, a ≠ b → ({a, b} : Finset (Fin m → ℝ)) ∈ K.faces →
    (ℓ a - r) * (ℓ b - r) < 0 →
    ∃ c d : Fin m → ℝ, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      ({a, b, c} : Finset (Fin m → ℝ)) ∈ K.faces ∧ ({a, b, d} : Finset (Fin m → ℝ)) ∈ K.faces ∧
      ∀ s ∈ K.faces, ({a, b} : Finset (Fin m → ℝ)) ⊆ s →
        s = {a, b} ∨ s = {a, b, c} ∨ s = {a, b, d}

/-- A locally planar finite complex satisfies the edge condition at every level. -/
theorem IsLocallyPlanar.isSurfaceEdgeAt (hm : 1 < m) (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) : IsSurfaceEdgeAt K ℓ r :=
  fun _ _ hab he _ => hS.edge_faces hm hKf hab he

/-- A segment meeting a level that contains neither of its ends crosses the level. -/
theorem mul_neg_of_mem_segment_level {u v y : Fin m → ℝ} (hy : y ∈ segment ℝ u v)
    (hyr : ℓ y = r) (hu : ℓ u ≠ r) (hv : ℓ v ≠ r) : (ℓ u - r) * (ℓ v - r) < 0 := by
  rcases lt_trichotomy ((ℓ u - r) * (ℓ v - r)) 0 with h | h | h
  · exact h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hu
    · exact absurd (sub_eq_zero.1 h) hv
  · have : y ∈ segment ℝ u v ∩ {y | ℓ y = r} := ⟨hy, hyr⟩
    rw [segment_inter_level_eq_empty h] at this
    exact this.elim

/-- An edge of `K` through a point of a level without vertices crosses the level. -/
theorem mul_neg_of_mem_edge (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) {a b y : Fin m → ℝ}
    (he : ({a, b} : Finset (Fin m → ℝ)) ∈ K.faces)
    (hy : y ∈ convexHull ℝ ((({a, b} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ))) (hyr : ℓ y = r) :
    (ℓ a - r) * (ℓ b - r) < 0 := by
  rw [Finset.coe_pair, convexHull_pair] at hy
  exact mul_neg_of_mem_segment_level hy hyr (apply_of_mem_vertices hoff he (by simp))
    (apply_of_mem_vertices hoff he (by simp))

/-- **Faces meeting a level have at most three vertices** under the edge condition at the level
(when no vertex lies on it): such a face has an edge crossing the level. -/
theorem IsSurfaceEdgeAt.card_le_three (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    (hE : IsSurfaceEdgeAt K ℓ r) {s : Finset (Fin m → ℝ)} (hs : s ∈ K.faces) {x : Fin m → ℝ}
    (hxs : x ∈ convexHull ℝ (s : Set (Fin m → ℝ))) (hxr : ℓ x = r) : s.card ≤ 3 := by
  classical
  obtain ⟨u, hu, hul⟩ : ∃ u ∈ s, ℓ u < r := by
    by_contra! h
    have : convexHull ℝ (s : Set (Fin m → ℝ)) ⊆ {y | r < ℓ y} :=
      convexHull_min (fun v hv => lt_of_le_of_ne (h v hv) (apply_of_mem_vertices hoff hs hv).symm)
        (convex_halfSpace_gt ℓ.isLinear r)
    exact (this hxs).ne' hxr
  obtain ⟨v, hv, hvl⟩ : ∃ v ∈ s, r < ℓ v := by
    by_contra! h
    have : convexHull ℝ (s : Set (Fin m → ℝ)) ⊆ {y | ℓ y < r} :=
      convexHull_min (fun v hv => lt_of_le_of_ne (h v hv) (apply_of_mem_vertices hoff hs hv))
        (convex_halfSpace_lt ℓ.isLinear r)
    exact (this hxs).ne hxr
  have huv : u ≠ v := fun h => by rw [h] at hul; linarith
  have hes : ({u, v} : Finset (Fin m → ℝ)) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hu
    · exact hv
  obtain ⟨c, d, -, -, -, -, -, -, -, hall⟩ := hE u v huv (K.down_closed hs hes (by simp))
    (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  rcases hall s hs hes with rfl | rfl | rfl
  · exact Finset.card_le_two.trans (by norm_num)
  · exact Finset.card_le_three
  · exact Finset.card_le_three

section EdgeCondition

variable (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) (hE : IsSurfaceEdgeAt K ℓ r)
include hoff hE

/-- **Every crossing point has exactly two neighbours** in the slice graph, one in each of the two
triangles on its edge, under the edge condition at the level. -/
theorem sliceGraph_neighborSet_of_edge (y : slicePoints K ℓ r) :
    ∃ y₁ y₂ : slicePoints K ℓ r, y₁ ≠ y₂ ∧ (sliceGraph K ℓ r).neighborSet y = {y₁, y₂} := by
  classical
  obtain ⟨hyr, e, he, he2, hye⟩ := y.2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
  have hyint := mem_intrinsicInterior_of_mem_edge hoff he he2 hye hyr
  obtain ⟨c, d, hca, hcb, hda, hdb, hcd, hc, hd, hall⟩ :=
    hE a b hab he (mul_neg_of_mem_edge hoff he hye hyr)
  -- the partner of `y` in each triangle
  have hpartner : ∀ w : Fin m → ℝ, w ≠ a → w ≠ b → ({a, b, w} : Finset (Fin m → ℝ)) ∈ K.faces →
      ∃ y' : Fin m → ℝ, y' ≠ y ∧ slicePoints K ℓ r ∩
        convexHull ℝ ((({a, b, w} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) = {(y : Fin m → ℝ), y'} := by
    intro w hwa hwb hw
    have h3 : ({a, b, w} : Finset (Fin m → ℝ)).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, w, hab, hwa.symm, hwb.symm, rfl⟩
    have hyt : (y : Fin m → ℝ) ∈ convexHull ℝ ((({a, b, w} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 (by intro u; simp; tauto)) hye
    rcases slice_face_triangle hoff hw h3 with hempty | ⟨p, q, hpq, hP, -⟩
    · exact absurd (show (y : Fin m → ℝ) ∈ (∅ : Set (Fin m → ℝ)) from
        hempty ▸ ⟨hyt, hyr⟩) (Set.notMem_empty _)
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
  · -- the two triangles meet only in the edge, which has only one crossing point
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
    exact hy₁ (subsingleton_segment_inter_level
      (apply_of_mem_vertices hoff he (Finset.mem_insert_self a {b})) ⟨hy₁e, hy₁P.1⟩ ⟨hye, hyr⟩)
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

/-- **The slice graph is a union of cycles** under the edge condition at the level. -/
theorem sliceGraph_isCycles_of_edge : (sliceGraph K ℓ r).IsCycles := by
  intro y _
  obtain ⟨y₁, y₂, hne, h⟩ := sliceGraph_neighborSet_of_edge hoff hE y
  rw [h, Set.ncard_pair hne]

/-- The slice is the union of the segments of the edges of the slice graph, under the edge
condition at the level. -/
theorem slice_eq_iUnion_segment_of_edge :
    K.space ∩ {x | ℓ x = r} = ⋃ (y : slicePoints K ℓ r) (z : slicePoints K ℓ r)
      (_ : (sliceGraph K ℓ r).Adj y z), segment ℝ (y : Fin m → ℝ) z := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hxr⟩
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    -- a triangle through `x`
    obtain ⟨t, ht, ht3, hxt⟩ : ∃ t ∈ K.faces, t.card = 3 ∧
        x ∈ convexHull ℝ (t : Set (Fin m → ℝ)) := by
      have hle := hE.card_le_three hoff hs hxs hxr
      have hpos := (K.nonempty_of_mem_faces hs).card_pos
      interval_cases h : s.card
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
        rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxs
        exact absurd (hxs ▸ hxr) (apply_of_mem_vertices hoff hs (Finset.mem_singleton_self v))
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
        obtain ⟨c, -, hca, hcb, -, -, -, hc, -, -⟩ := hE a b hab hs (mul_neg_of_mem_edge hoff hs hxs hxr)
        exact ⟨_, hc, Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩,
          convexHull_mono (Finset.coe_subset.2 (by intro u; simp; tauto)) hxs⟩
      · exact ⟨s, hs, h, hxs⟩
    rcases slice_face_triangle hoff ht ht3 with hempty | ⟨p, q, hpq, hP, hseg⟩
    · exact absurd (show x ∈ (∅ : Set (Fin m → ℝ)) from hempty ▸ ⟨hxt, hxr⟩)
        (Set.notMem_empty _)
    · have hp : p ∈ slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) := hP ▸ Or.inl rfl
      have hq : q ∈ slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin m → ℝ)) := hP ▸ Or.inr rfl
      refine mem_iUnion₂.2 ⟨⟨p, hp.1⟩, ⟨q, hq.1⟩, mem_iUnion.2 ⟨⟨hpq, t, ht, ht3, hp.2, hq.2⟩, ?_⟩⟩
      exact hseg ▸ ⟨hxt, hxr⟩
  · refine iUnion₂_subset fun y z => iUnion_subset fun h => ?_
    obtain ⟨t, ht, -, -, hseg⟩ := sliceGraph_adj_spec hoff h
    rw [← hseg]
    exact fun x hx => ⟨Geometry.SimplicialComplex.convexHull_subset_space ht hx.1, hx.2⟩

end EdgeCondition

section LocallyPlanar

variable (hm : 1 < m) (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
  (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
include hm hKf hS hoff

/-- **Every crossing point has exactly two neighbours** in the slice graph, one in each of the two
triangles on its edge. -/
theorem sliceGraph_neighborSet (y : slicePoints K ℓ r) :
    ∃ y₁ y₂ : slicePoints K ℓ r, y₁ ≠ y₂ ∧ (sliceGraph K ℓ r).neighborSet y = {y₁, y₂} :=
  sliceGraph_neighborSet_of_edge hoff (hS.isSurfaceEdgeAt hm hKf) y

/-- **The slice graph is a union of cycles**: every vertex has degree two. -/
theorem sliceGraph_isCycles : (sliceGraph K ℓ r).IsCycles :=
  sliceGraph_isCycles_of_edge hoff (hS.isSurfaceEdgeAt hm hKf)

/-- The slice is the union of the segments of the edges of the slice graph. -/
theorem slice_eq_iUnion_segment :
    K.space ∩ {x | ℓ x = r} = ⋃ (y : slicePoints K ℓ r) (z : slicePoints K ℓ r)
      (_ : (sliceGraph K ℓ r).Adj y z), segment ℝ (y : Fin m → ℝ) z :=
  slice_eq_iUnion_segment_of_edge hoff (hS.isSurfaceEdgeAt hm hKf)

end LocallyPlanar

/-- **Segments of different edges of the slice graph meet at most in common ends.** -/
theorem segment_inter_segment_subset (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    {y z y' z' : slicePoints K ℓ r} (h : (sliceGraph K ℓ r).Adj y z) (h' : (sliceGraph K ℓ r).Adj y' z')
    (hne : ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) ≠ {(y' : Fin m → ℝ), (z' : Fin m → ℝ)}) :
    segment ℝ (y : Fin m → ℝ) z ∩ segment ℝ (y' : Fin m → ℝ) z' ⊆
      ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) ∩ {(y' : Fin m → ℝ), (z' : Fin m → ℝ)} := by
  classical
  obtain ⟨t, ht, ht3, hP, hseg⟩ := sliceGraph_adj_spec hoff h
  obtain ⟨t', ht', ht3', hP', hseg'⟩ := sliceGraph_adj_spec hoff h'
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
  interval_cases hc : (t ∩ t').card
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc
    rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxu
    exact absurd (hxu ▸ hx.2) (apply_of_mem_vertices hoff hu (hv ▸ Finset.mem_singleton_self v))
  · have hxP : x ∈ slicePoints K ℓ r := ⟨hx.2, _, hu, hc, hxu⟩
    exact ⟨hP ▸ ⟨hxP, hx.1⟩, hP' ▸ ⟨hxP, hx'.1⟩⟩

end SliceGraph

/-! ### Cycles of a graph as vertex lists -/

section Walks

variable {V : Type*} {G : SimpleGraph V}

/-- The ordered edges of the support of a walk are its darts. -/
theorem pathEdges_support : ∀ {u v : V} (w : G.Walk u v),
    pathEdges w.support = w.darts.map fun d => (d.fst, d.snd)
  | _, _, .nil => rfl
  | _, _, .cons _ p => by
    rw [SimpleGraph.Walk.support_cons, ← p.cons_tail_support, pathEdges_cons_cons,
      p.cons_tail_support, pathEdges_support p, SimpleGraph.Walk.darts_cons, List.map_cons]

/-- The cycle edges of the support of a closed walk, without its repeated last vertex, are its
darts. -/
theorem tail_support_ne_nil {u : V} {w : G.Walk u u} (hw : ¬w.Nil) : w.support.tail ≠ [] := by
  intro h
  have := w.length_support
  rw [← w.cons_tail_support, h, List.length_singleton] at this
  exact hw (SimpleGraph.Walk.length_eq_zero_iff.1 (by omega))

theorem getLast_tail_support {u : V} (w : G.Walk u u) (htail : w.support.tail ≠ []) :
    w.support.tail.getLast htail = u := by
  have h1 : (u :: w.support.tail).getLast (List.cons_ne_nil _ _) = u := by
    simp only [w.cons_tail_support]; exact w.getLast_support
  rwa [List.getLast_cons htail] at h1

/-- The cycle edges of the support of a closed walk, without its repeated last vertex, are its
darts. -/
theorem cycleEdges_support_dropLast {u : V} (w : G.Walk u u) (hw : ¬w.Nil) :
    cycleEdges w.support.dropLast = w.darts.map fun d => (d.fst, d.snd) := by
  have htail := tail_support_ne_nil hw
  have hlast := getLast_tail_support w htail
  rw [← pathEdges_support, ← w.cons_tail_support, List.dropLast_cons_of_ne_nil htail,
    cycleEdges_cons]
  congr 2
  conv_rhs => rw [← List.dropLast_append_getLast htail]
  rw [hlast]

theorem nodup_support_dropLast {u : V} {w : G.Walk u u} (hc : w.IsCycle) :
    w.support.dropLast.Nodup := by
  have htail := tail_support_ne_nil hc.not_nil
  have hlast := getLast_tail_support w htail
  have hnd := hc.support_nodup
  rw [← List.dropLast_append_getLast htail, hlast, List.nodup_append] at hnd
  rw [← w.cons_tail_support, List.dropLast_cons_of_ne_nil htail, List.nodup_cons]
  refine ⟨fun h => ?_, hnd.1⟩
  exact hnd.2.2 _ h _ (List.mem_singleton_self u) rfl

theorem length_support_dropLast {u v : V} (w : G.Walk u v) :
    w.support.dropLast.length = w.length := by
  rw [List.length_dropLast, w.length_support]; rfl

/-- The cycle edges of a mapped list. -/
theorem cycleEdges_map {E F : Type*} (f : E → F) : ∀ l : List E,
    cycleEdges (l.map f) = (cycleEdges l).map (Prod.map f f)
  | [] => rfl
  | p :: l => by
    rw [List.map_cons, cycleEdges_cons, cycleEdges_cons, ← pathEdges_map]
    simp

end Walks

/-! ### The slice as a disjoint union of simple polygons -/

section SlicePolygons

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}
  (hKf : K.faces.Finite) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) (hE : IsSurfaceEdgeAt K ℓ r)
include hKf hoff hE

/-- **Each component of the slice graph is a simple polygon**, whose edges are the segments of the
graph edges in the component. -/
theorem exists_isSimplePolygon_component_of_edge (c : (sliceGraph K ℓ r).ConnectedComponent) :
    ∃ l : List (Fin m → ℝ), IsSimplePolygon l ∧
      polygonSet l = ⋃ (y : slicePoints K ℓ r) (z : slicePoints K ℓ r) (_ : y ∈ c.supp)
        (_ : (sliceGraph K ℓ r).Adj y z), segment ℝ (y : Fin m → ℝ) z := by
  classical
  have : Finite (slicePoints K ℓ r) := (finite_slicePoints hKf hoff).to_subtype
  have : Fintype (slicePoints K ℓ r) := Fintype.ofFinite _
  have hcyc := sliceGraph_isCycles_of_edge hoff hE
  obtain ⟨v, hv⟩ := c.exists_rep
  obtain ⟨y₁, y₂, hne, hN⟩ := sliceGraph_neighborSet_of_edge hoff hE v
  obtain ⟨w, hw, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := (sliceGraph K ℓ r).connectedComponentMk v) (SimpleGraph.ConnectedComponent.connectedComponentMk_mem)
    (by rw [hN]; exact ⟨y₁, Or.inl rfl⟩)
  have hv' : (sliceGraph K ℓ r).connectedComponentMk v = c := hv
  rw [hv'] at hverts
  have hnil : ¬w.Nil := hw.not_nil
  set l := w.support.dropLast.map Subtype.val
  have hedges : cycleEdges l = w.darts.map fun d => ((d.fst : Fin m → ℝ), (d.snd : Fin m → ℝ)) := by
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
  · exact (nodup_support_dropLast hw).map Subtype.val_injective
  · -- distinct darts of a cycle have distinct edges
    intro e he f hf hef
    rw [hedges, List.mem_map] at he hf
    obtain ⟨d₁, hd₁, rfl⟩ := he
    obtain ⟨d₂, hd₂, rfl⟩ := hf
    have hd : d₁ ≠ d₂ := fun h => hef (by rw [h])
    have hedge : d₁.edge ≠ d₂.edge := fun h =>
      hd (List.inj_on_of_nodup_map hw.edges_nodup hd₁ hd₂ h)
    refine segment_inter_segment_subset hoff d₁.adj d₂.adj fun h => hedge ?_
    rw [SimpleGraph.Dart.edge, SimpleGraph.Dart.edge, Sym2.eq_iff]
    rcases Set.pair_eq_pair_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  · rw [polygonSet_eq_biUnion hl, hedges]
    ext x
    simp only [List.mem_map, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      refine ⟨d.fst, d.snd, ?_, d.adj, hx⟩
      rw [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph]
      exact w.dart_fst_mem_support_of_mem_darts hd
    · rintro ⟨y, z, hy, hyz, hx⟩
      have : (sliceGraph K ℓ r).LocallyFinite := fun _ => Fintype.ofFinite _
      rw [← hverts] at hy
      have hadj := (hw.adj_toSubgraph_iff_of_isCycles hcyc hy z).2 hyz
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, SimpleGraph.Walk.edges,
        List.mem_map] at hadj
      obtain ⟨d, hd, hde⟩ := hadj
      refine ⟨_, ⟨d, hd, rfl⟩, ?_⟩
      rw [SimpleGraph.Dart.edge, Sym2.eq_iff] at hde
      rcases hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2]
      · rwa [h1, h2, segment_symm]

/-- **Slices at a non-vertex level are finite disjoint unions of simple polygons** under the edge
condition at the level. -/
theorem exists_slice_polygons_of_edge :
    ∃ L : Finset (List (Fin m → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
      (L : Set (List (Fin m → ℝ))).PairwiseDisjoint polygonSet ∧
      ⋃ l ∈ L, polygonSet l = K.space ∩ {x | ℓ x = r} := by
  classical
  set G := sliceGraph K ℓ r
  have : Finite (slicePoints K ℓ r) := (finite_slicePoints hKf hoff).to_subtype
  choose lc hlc hlcU using exists_isSimplePolygon_component_of_edge hKf hoff hE
  -- graph edges stay in one component
  have hcomp : ∀ {y z : slicePoints K ℓ r}, G.Adj y z →
      G.connectedComponentMk z = G.connectedComponentMk y := fun h =>
    SimpleGraph.ConnectedComponent.eq.2 h.reachable.symm
  have hdisj : ∀ c c' : G.ConnectedComponent, c ≠ c' →
      Disjoint (polygonSet (lc c)) (polygonSet (lc c')) := by
    intro c c' hcc'
    rw [hlcU c, hlcU c', Set.disjoint_left]
    intro x hx hx'
    simp only [mem_iUnion, exists_prop] at hx hx'
    obtain ⟨y, z, hy, hyz, hx⟩ := hx
    obtain ⟨y', z', hy', hyz', hx'⟩ := hx'
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy hy'
    apply hcc'
    rw [← hy, ← hy']
    -- the two edges share an end
    have hshare : ∃ u ∈ ({y, z} : Set (slicePoints K ℓ r)), u ∈ ({y', z'} : Set (slicePoints K ℓ r)) := by
      by_cases hpair : ({(y : Fin m → ℝ), (z : Fin m → ℝ)} : Set (Fin m → ℝ)) =
          {(y' : Fin m → ℝ), (z' : Fin m → ℝ)}
      · have : (y : Fin m → ℝ) ∈ ({(y' : Fin m → ℝ), (z' : Fin m → ℝ)} : Set (Fin m → ℝ)) :=
          hpair ▸ Or.inl rfl
        rcases this with h | h
        · exact ⟨y, Or.inl rfl, Or.inl (Subtype.ext h)⟩
        · exact ⟨y, Or.inl rfl, Or.inr (Subtype.ext h)⟩
      · obtain ⟨h1, h2⟩ := segment_inter_segment_subset hoff hyz hyz' hpair ⟨hx, hx'⟩
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact ⟨y, Or.inl rfl, Or.inl (Subtype.ext (h1.symm.trans h2))⟩
        · exact ⟨y, Or.inl rfl, Or.inr (Subtype.ext (h1.symm.trans h2))⟩
        · exact ⟨z, Or.inr rfl, Or.inl (Subtype.ext (h1.symm.trans h2))⟩
        · exact ⟨z, Or.inr rfl, Or.inr (Subtype.ext (h1.symm.trans h2))⟩
    obtain ⟨u, hu, hu'⟩ := hshare
    have e₁ : G.connectedComponentMk u = G.connectedComponentMk y := by
      rcases hu with rfl | rfl
      · rfl
      · exact hcomp hyz
    have e₂ : G.connectedComponentMk u = G.connectedComponentMk y' := by
      rcases hu' with rfl | rfl
      · rfl
      · exact hcomp hyz'
    exact e₁.symm.trans e₂
  refine ⟨(Set.finite_range lc).toFinset, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨c, rfl⟩ := (Set.Finite.mem_toFinset _).1 hl
    exact hlc c
  · intro l hl l' hl' hll'
    obtain ⟨c, rfl⟩ := (Set.Finite.mem_toFinset _).1 hl
    obtain ⟨c', rfl⟩ := (Set.Finite.mem_toFinset _).1 hl'
    exact hdisj c c' fun h => hll' (h ▸ rfl)
  · rw [slice_eq_iUnion_segment_of_edge hoff hE]
    ext x
    simp only [mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, hx⟩
      rw [hlcU c] at hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨y, z, -, hyz, hx⟩ := hx
      exact ⟨y, z, hyz, hx⟩
    · rintro ⟨y, z, hyz, hx⟩
      refine ⟨_, ⟨G.connectedComponentMk y, rfl⟩, ?_⟩
      rw [hlcU]
      simp only [mem_iUnion, exists_prop]
      exact ⟨y, z, rfl, hyz, hx⟩

end SlicePolygons

section SlicePolygonsPlanar

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}
  (hm : 1 < m) (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
  (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
include hm hKf hS hoff

/-- **Each component of the slice graph is a simple polygon**, whose edges are the segments of the
graph edges in the component. -/
theorem exists_isSimplePolygon_component (c : (sliceGraph K ℓ r).ConnectedComponent) :
    ∃ l : List (Fin m → ℝ), IsSimplePolygon l ∧
      polygonSet l = ⋃ (y : slicePoints K ℓ r) (z : slicePoints K ℓ r) (_ : y ∈ c.supp)
        (_ : (sliceGraph K ℓ r).Adj y z), segment ℝ (y : Fin m → ℝ) z :=
  exists_isSimplePolygon_component_of_edge hKf hoff (hS.isSurfaceEdgeAt hm hKf) c

/-- **Slices of a locally planar finite complex at a non-vertex level are finite disjoint unions of
simple polygons.** -/
theorem IsLocallyPlanar.exists_slice_polygons :
    ∃ L : Finset (List (Fin m → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
      (L : Set (List (Fin m → ℝ))).PairwiseDisjoint polygonSet ∧
      ⋃ l ∈ L, polygonSet l = K.space ∩ {x | ℓ x = r} :=
  exists_slice_polygons_of_edge hKf hoff (hS.isSurfaceEdgeAt hm hKf)

end SlicePolygonsPlanar

/-- **Slices of triangulated PL spheres.** If a finite complex in `ℝ³` has space homeomorphic to
the cube boundary, its slice at a level containing no vertex is a finite disjoint union of simple
polygons. -/
theorem exists_slice_polygons_of_homeomorph {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (h : K.space ≃ₜ diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {r : ℝ}
    (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    ∃ L : Finset (List (Fin 3 → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
      (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
      ⋃ l ∈ L, polygonSet l = K.space ∩ {x | ℓ x = r} :=
  IsLocallyPlanar.exists_slice_polygons (by norm_num) hKf
    (isLocallyPlanar_of_homeomorph_diskBoundary h) hoff

/-! ### Slice polygons bound planar disks -/

section PlanarPolygon

/-- Images of simple polygons under affine maps injective on them are simple polygons. -/
theorem IsSimplePolygon.map_of_injOn {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {l : List E} (hl : IsSimplePolygon l) (f : E →ᵃ[ℝ] F)
    (hf : InjOn f (polygonSet l)) : IsSimplePolygon (l.map f) where
  three_le_length := by rw [List.length_map]; exact hl.three_le_length
  nodup := hl.nodup.map_on fun x hx y hy h =>
    hf (mem_polygonSet_of_mem hx) (mem_polygonSet_of_mem hy) h
  segment_inter_subset := by
    intro e he e' he' hee'
    rw [cycleEdges_map, List.mem_map] at he he'
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := he'
    have hne : (a, b) ≠ (c, d) := fun h => hee' (by rw [h])
    simp only [Prod.map_fst, Prod.map_snd]
    rw [← image_segment, ← image_segment, ← hf.image_inter (segment_subset_polygonSet hab)
      (segment_subset_polygonSet hcd)]
    refine (image_mono (hl.segment_inter_subset _ hab _ hcd hne)).trans ?_
    refine (image_inter_subset _ _ _).trans ?_
    rw [image_pair, image_pair]

theorem polygonSet_map {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) : ∀ l : List E, polygonSet (l.map f) = f '' polygonSet l
  | [] => by simp [polygonSet]
  | p :: l => by
    rw [List.map_cons, polygonSet, polygonSet, ← pathSet_map]
    simp

variable {n : ℕ}

/-- **Hyperplanes are levels of a coordinate**: for a nonzero linear form `ℓ` on `ℝⁿ⁺¹` and any `r`,
an affine automorphism `e` with `{ℓ = r} = e '' {x₀ = 0}`. -/
theorem exists_affineEquiv_level (ℓ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (r : ℝ) :
    ∃ e : (Fin (n + 1) → ℝ) ≃ᴬ[ℝ] (Fin (n + 1) → ℝ), ∀ x, e.symm x 0 = 0 ↔ ℓ x = r := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  set f : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ℓ.toLinearMap
  have hsurj : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun t =>
    ⟨(t / ℓ v) • v, by simp [f, div_mul_cancel₀ _ hv]⟩
  have hker : finrank ℝ (LinearMap.ker f) = n := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
    omega
  set b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker f) hker
  set B := Basis.mkFinCons v b (fun c x hx hcx => by
      have := congrArg ℓ hcx
      rw [map_add, map_smul, show ℓ x = 0 from hx, add_zero, map_zero, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hv)
    (fun z => ⟨-(ℓ z / ℓ v), by
      show ℓ (z + -(ℓ z / ℓ v) • v) = 0
      rw [map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hv, add_neg_cancel]⟩)
  -- the first coordinate in the basis `B` is `ℓ / ℓ v`
  have hB : ∀ y, ℓ y = B.repr y 0 * ℓ v := fun y => by
    conv_lhs => rw [← B.sum_repr y]
    rw [map_sum, Fin.sum_univ_succ]
    simp only [B, Basis.coe_mkFinCons, Fin.cons_zero, Fin.cons_succ, map_smul, smul_eq_mul]
    have : ∀ i, ℓ (b i : Fin (n + 1) → ℝ) = 0 := fun i => (b i).2
    simp [this]
  set F := B.equivFun.toContinuousLinearEquiv
  set p₀ : Fin (n + 1) → ℝ := (r / ℓ v) • v
  refine ⟨((ContinuousAffineEquiv.constVAdd ℝ (Fin (n + 1) → ℝ) (-p₀)).trans
    F.toContinuousAffineEquiv).symm, fun x => ?_⟩
  rw [ContinuousAffineEquiv.symm_symm]
  change B.equivFun (-p₀ +ᵥ x) 0 = 0 ↔ ℓ x = r
  rw [Basis.equivFun_apply, vadd_eq_add]
  have := hB (-p₀ + x)
  rw [map_add, map_neg, show ℓ p₀ = r by simp [p₀, div_mul_cancel₀ _ hv]] at this
  constructor
  · intro h; rw [h, zero_mul] at this; linarith
  · intro h
    rw [h, neg_add_cancel] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hv

/-- **Planar simple polygons in `ℝ³` are PL circles and bound planar PL disks.** A simple polygon
lying in a plane `{ℓ = r}` is bi-PL homeomorphic to the square boundary, and bounds a disk in the
plane with a bi-PL chart onto the closed square carrying exactly the polygon onto the boundary. -/
theorem IsSimplePolygon.exists_isPLDisk_of_level {l : List (Fin 3 → ℝ)} (hl : IsSimplePolygon l)
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {r : ℝ} (hlev : polygonSet l ⊆ {x | ℓ x = r}) :
    Nonempty (PLHomeo (polygonSet l) (diskBoundary 2)) ∧
      ∃ D, polygonSet l ⊆ D ∧ D ⊆ {x | ℓ x = r} ∧ ∃ Ψ : PLHomeo D (closedDisk 2),
        ∀ x : D, (Ψ.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (x : Fin 3 → ℝ) ∈ polygonSet l := by
  obtain ⟨e, he⟩ := exists_affineEquiv_level ℓ hℓ r
  set γ := polygonSet l
  have hγ : ∀ x ∈ γ, e.symm x 0 = 0 := fun x hx => (he x).2 (hlev hx)
  have hγ' : ∀ y ∈ e.symm '' γ, y 0 = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hγ x hx
  -- the projected polygon in the plane
  set A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin 2 → Fin 3)).toAffineMap.comp
      (e.symm : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)).toAffineMap
  have hA : ∀ x, A x = Fin.tail (e.symm x) := fun x => rfl
  have hAinj : InjOn A γ := fun x hx y hy hxy => by
    rw [hA, hA] at hxy
    exact e.symm.injective (eq_of_tail_eq (hγ x hx) (hγ y hy) hxy)
  have hP : polygonSet (l.map A) = Fin.tail '' (e.symm '' γ) := by
    rw [polygonSet_map, image_image]
    rfl
  obtain ⟨B, hB⟩ := (hl.map_of_injOn A hAinj).exists_isPLBallFilling
  obtain ⟨ψ⟩ := hB.nonempty_plHomeo_diskBoundary
  have φ : PLHomeo γ (diskBoundary 2) :=
    (PLHomeo.ofContinuousAffineEquiv e.symm γ).trans ((PLHomeo.ofEq
      (eq_prism_singleton_image_tail hγ')).trans ((PLHomeo.levelPrism 0 _).trans
        ((PLHomeo.ofEq hP.symm).trans ψ)))
  refine ⟨⟨φ⟩, ?_⟩
  obtain ⟨D, hγD, hD, Ψ, hΨ⟩ := φ.exists_isPLDisk_image_level ballFilling_two e hγ
  exact ⟨D, hγD, fun x hx => (he x).1 (hD x hx), Ψ, hΨ⟩

end PlanarPolygon

end FCT.Geometry
