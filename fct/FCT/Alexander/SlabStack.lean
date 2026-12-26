module

public import FCT.Alexander.Stack
public import FCT.Alexander.SliceStability

/-!
# Vertex-free slabs of triangulated surfaces are stacks

The bridge between the stack lemma (`exists_stack_filling`, Stack.lean) and triangulated PL spheres,
for the base case of the height induction of the native Alexander theorem (PLAN §5.2 W3, step 10;
Hatcher, *Notes on basic 3-manifold topology*, Lemma 1.2). Let `K` be a finite geometric
simplicial complex and `a ≤ b` such that no vertex of `K` has its height in `[a, b]`.

* **Crossing edges** (`IsCrossEdge`): an edge of `K` meeting the slab goes from below `a` to above
  `b`. Its crossing point at the level `t` is affine in `t`
  (`crossPoint_eq_crossBase_add`: `crossBase q + t • crossDir q`), every crossing point of a level
  `t ∈ [a, b]` lies on exactly one crossing edge (`exists_isCrossEdge_of_mem_slicePoints`,
  `IsCrossEdge.eq_of_mem_convexHull`), and two crossing points of a level are adjacent in the
  slice graph exactly when their edges lie in a common triangle (`sliceGraph_adj_iff`), which does
  not depend on the level.
* **Cross cycles** (`IsCrossCycle`): a cyclically adjacent family of distinct crossing edges. At
  every level of the slab its crossing points form a simple polygon in the level
  (`IsCrossCycle.isSimplePolygon`), and consecutive crossing points move in a common plane: two
  adjacent crossing edges share their lower or their upper vertex `c`, and the difference of the
  crossing points is `(t - ℓ c) • V` (`CrossAdj.exists_crossBase_sub`).
* **The slab decomposition** (`exists_crossCycles`, `connectedComponentIn_slab_eq_crossSide`): if
  `|K|` is locally planar, the cycles of the slice graph at the level `a` give finitely many cross
  cycles, using every crossing edge exactly once, and the slab part `|K| ∩ {a ≤ ℓ ≤ b}` is the
  disjoint union of the regions swept by their polygons (`crossSide`); these are its connected
  components.
* **Stacks** (`exists_stack_of_slab`, `exists_isPLBallFilling_slab`): for `ℓ = x₀` in `ℝ³`, the
  region swept by a cross cycle is the side of a planar stack, simple at every level, in the sense
  of Stack.lean. Hence every component of a vertex-free slab of a triangulated PL sphere, capped by
  planar fillings of its two end polygons, bounds a PL ball.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

variable {m : ℕ}

/-! ### Cyclic predecessors -/

section CycPred

/-- The cyclic predecessor of `i` in `0, …, n - 1`. -/
def cycPred (n i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

theorem cycPred_lt {n i : ℕ} (hi : i < n) : cycPred n i < n := by
  unfold cycPred; split_ifs <;> omega

theorem cycSucc_cycPred {n i : ℕ} (hi : i < n) : cycSucc n (cycPred n i) = i := by
  unfold cycPred cycSucc; split_ifs <;> omega

theorem cycSucc_ne_cycPred {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) : cycSucc n i ≠ cycPred n i := by
  unfold cycPred cycSucc; split_ifs <;> omega

theorem not_cycSucc_cycSucc_eq {n i j : ℕ} (hn : 3 ≤ n) (hi : i < n) (hj : j < n)
    (h₁ : cycSucc n i = j) (h₂ : cycSucc n j = i) : False := by
  unfold cycSucc at h₁ h₂; split_ifs at h₁ h₂ <;> omega

end CycPred

/-! ### Crossing edges of a slab -/

section CrossEdge

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {a b t : ℝ}
  {q q' : (Fin m → ℝ) × (Fin m → ℝ)}

variable (K ℓ a b) in
/-- An edge `{q.1, q.2}` of `K` crossing the slab `a ≤ ℓ ≤ b` upwards. -/
def IsCrossEdge (q : (Fin m → ℝ) × (Fin m → ℝ)) : Prop :=
  ({q.1, q.2} : Finset (Fin m → ℝ)) ∈ K.faces ∧ ℓ q.1 < a ∧ b < ℓ q.2

variable (ℓ) in
/-- The velocity of the crossing point of the line through `q.1`, `q.2` per unit of height. -/
noncomputable def crossDir (q : (Fin m → ℝ) × (Fin m → ℝ)) : Fin m → ℝ :=
  (ℓ q.2 - ℓ q.1)⁻¹ • (q.2 - q.1)

variable (ℓ) in
/-- The crossing point of the line through `q.1`, `q.2` at height `0`. -/
noncomputable def crossBase (q : (Fin m → ℝ) × (Fin m → ℝ)) : Fin m → ℝ :=
  q.1 - ℓ q.1 • crossDir ℓ q

/-- **Crossing points move affinely with the level.** -/
theorem crossPoint_eq_crossBase_add (t : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    crossPoint ℓ t q.1 q.2 = crossBase ℓ q + t • crossDir ℓ q := by
  rw [crossPoint_eq, crossBase, crossDir, div_eq_mul_inv, mul_smul, sub_smul]
  abel

/-- The base point seen from the upper vertex. -/
theorem crossBase_eq_snd (h : ℓ q.1 ≠ ℓ q.2) : crossBase ℓ q = q.2 - ℓ q.2 • crossDir ℓ q := by
  have hne : ℓ q.2 - ℓ q.1 ≠ 0 := sub_ne_zero.2 h.symm
  have : (ℓ q.2 - ℓ q.1) • crossDir ℓ q = q.2 - q.1 := smul_inv_smul₀ hne _
  have h2 : ℓ q.2 • crossDir ℓ q = ℓ q.1 • crossDir ℓ q + (q.2 - q.1) := by
    rw [← this, ← add_smul]; congr 1; ring
  rw [crossBase, sub_eq_sub_iff_add_eq_add, h2]
  abel

theorem not_mem_Icc_of_mem_vertices (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) (ht : t ∈ Icc a b) :
    ∀ v ∈ K.vertices, ℓ v ≠ t :=
  fun v hvK h => hv v hvK (h ▸ ht)

namespace IsCrossEdge

variable (hq : IsCrossEdge K ℓ a b q) (ht : t ∈ Icc a b)
include hq ht

theorem apply_lt : ℓ q.1 < ℓ q.2 := by linarith [hq.2.1, hq.2.2, ht.1, ht.2]

theorem fst_ne_snd : q.1 ≠ q.2 := fun h => (hq.apply_lt ht).ne (by rw [h])

theorem mul_neg : (ℓ q.1 - t) * (ℓ q.2 - t) < 0 :=
  mul_neg_of_neg_of_pos (by linarith [hq.2.1, ht.1]) (by linarith [hq.2.2, ht.2])

theorem card_eq : ({q.1, q.2} : Finset (Fin m → ℝ)).card = 2 :=
  Finset.card_pair (hq.fst_ne_snd ht)

theorem apply_crossPoint : ℓ (crossPoint ℓ t q.1 q.2) = t :=
  FCT.Geometry.apply_crossPoint (hq.apply_lt ht).ne

theorem crossPoint_mem_convexHull :
    crossPoint ℓ t q.1 q.2 ∈ convexHull ℝ (({q.1, q.2} : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
  rw [Finset.coe_pair, convexHull_pair]
  exact crossPoint_mem_segment (hq.mul_neg ht)

/-- The crossing point is a vertex of the slice graph of the level. -/
theorem mem_slicePoints : crossPoint ℓ t q.1 q.2 ∈ slicePoints K ℓ t :=
  ⟨hq.apply_crossPoint ht, _, hq.1, hq.card_eq ht, hq.crossPoint_mem_convexHull ht⟩

variable (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b)
include hv

/-- A face containing the crossing point contains the edge. -/
theorem subset_of_mem_convexHull {T : Finset (Fin m → ℝ)} (hT : T ∈ K.faces)
    (h : crossPoint ℓ t q.1 q.2 ∈ convexHull ℝ (T : Set (Fin m → ℝ))) : q.1 ∈ T ∧ q.2 ∈ T := by
  have hint := mem_intrinsicInterior_of_mem_edge (not_mem_Icc_of_mem_vertices hv ht) hq.1
    (hq.card_eq ht) (hq.crossPoint_mem_convexHull ht) (hq.apply_crossPoint ht)
  have hsub := Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull hq.1 hT
    hint h
  exact ⟨hsub (Finset.mem_insert_self _ _), hsub (by simp)⟩

/-- **A crossing point lies on only one crossing edge.** -/
theorem eq_of_mem_convexHull (hq' : IsCrossEdge K ℓ a b q')
    (h : crossPoint ℓ t q.1 q.2 ∈
      convexHull ℝ (({q'.1, q'.2} : Finset (Fin m → ℝ)) : Set (Fin m → ℝ))) : q = q' := by
  obtain ⟨h1, h2⟩ := hq.subset_of_mem_convexHull ht hv hq'.1 h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have e1 : q.1 = q'.1 := h1.resolve_right fun h => by
    have := hq'.2.2; rw [← h] at this; linarith [hq.2.1, ht.1, ht.2]
  have e2 : q.2 = q'.2 := h2.resolve_left fun h => by
    have := hq'.2.1; rw [← h] at this; linarith [hq.2.2, ht.1, ht.2]
  exact Prod.ext e1 e2

theorem eq_of_crossPoint_eq (hq' : IsCrossEdge K ℓ a b q')
    (h : crossPoint ℓ t q.1 q.2 = crossPoint ℓ t q'.1 q'.2) : q = q' :=
  hq.eq_of_mem_convexHull ht hv hq' (h ▸ hq'.crossPoint_mem_convexHull ht)

end IsCrossEdge

/-- **Every crossing point of a level of the slab lies on a crossing edge.** -/
theorem exists_isCrossEdge_of_mem_slicePoints (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b)
    (ht : t ∈ Icc a b) {y : Fin m → ℝ} (hy : y ∈ slicePoints K ℓ t) :
    ∃ q, IsCrossEdge K ℓ a b q ∧ crossPoint ℓ t q.1 q.2 = y := by
  obtain ⟨hyr, e, he, he2, hye⟩ := hy
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
  have hu := hv u (K.down_closed he (Finset.singleton_subset_iff.2 (by simp)) (by simp))
  have hv' := hv v (K.down_closed he (Finset.singleton_subset_iff.2 (by simp)) (by simp))
  rw [Finset.coe_pair, convexHull_pair] at hye
  simp only [mem_Icc, not_and_or, not_le] at hu hv'
  -- the segment meets the level, so its ends are on opposite sides of the slab
  have hlow : ¬(ℓ u < a ∧ ℓ v < a) := fun ⟨h1, h2⟩ => by
    have := (convex_halfSpace_lt ℓ.isLinear a).segment_subset h1 h2 hye
    exact absurd ht.1 (not_le.2 (hyr ▸ this))
  have hhigh : ¬(b < ℓ u ∧ b < ℓ v) := fun ⟨h1, h2⟩ => by
    have := (convex_halfSpace_gt ℓ.isLinear b).segment_subset h1 h2 hye
    exact absurd ht.2 (not_le.2 (hyr ▸ this))
  rcases hu with hu | hu <;> rcases hv' with hv' | hv'
  · exact absurd ⟨hu, hv'⟩ hlow
  · refine ⟨(u, v), ⟨he, hu, hv'⟩, ?_⟩
    exact (eq_crossPoint_of_mem_segment hye hyr (by intro h; linarith [ht.1, ht.2])).symm
  · refine ⟨(v, u), ⟨by rw [Finset.pair_comm]; exact he, hv', hu⟩, ?_⟩
    exact (eq_crossPoint_of_mem_segment (segment_symm ℝ u v ▸ hye) hyr
      (by intro h; linarith [ht.1, ht.2])).symm
  · exact absurd ⟨hu, hv'⟩ hhigh

variable (K) in
/-- Two crossing edges are **adjacent** when they are different and lie in a common triangle. -/
def CrossAdj (q q' : (Fin m → ℝ) × (Fin m → ℝ)) : Prop :=
  q ≠ q' ∧ ∃ T ∈ K.faces, T.card = 3 ∧ q.1 ∈ T ∧ q.2 ∈ T ∧ q'.1 ∈ T ∧ q'.2 ∈ T

theorem CrossAdj.symm (h : CrossAdj K q q') : CrossAdj K q' q := by
  obtain ⟨hne, T, hT, h3, h1, h2, h3', h4⟩ := h
  exact ⟨hne.symm, T, hT, h3, h3', h4, h1, h2⟩

/-- **Adjacency in the slice graph does not depend on the level**: two crossing points of a level
of the slab are adjacent exactly when their crossing edges are. -/
theorem sliceGraph_adj_iff (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) (ht : t ∈ Icc a b)
    (hq : IsCrossEdge K ℓ a b q) (hq' : IsCrossEdge K ℓ a b q') :
    (sliceGraph K ℓ t).Adj ⟨_, hq.mem_slicePoints ht⟩ ⟨_, hq'.mem_slicePoints ht⟩ ↔
      CrossAdj K q q' := by
  constructor
  · rintro ⟨hne, T, hT, h3, hy, hz⟩
    obtain ⟨h1, h2⟩ := hq.subset_of_mem_convexHull ht hv hT hy
    obtain ⟨h3', h4⟩ := hq'.subset_of_mem_convexHull ht hv hT hz
    exact ⟨fun h => hne (congrArg (fun q => crossPoint ℓ t q.1 q.2) h), T, hT, h3, h1, h2, h3', h4⟩
  · rintro ⟨hne, T, hT, h3, h1, h2, h3', h4⟩
    have hsub : ∀ {u v : Fin m → ℝ}, u ∈ T → v ∈ T →
        convexHull ℝ (({u, v} : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) ⊆
          convexHull ℝ (T : Set (Fin m → ℝ)) := fun hu hv =>
      convexHull_mono (Finset.coe_subset.2 (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)))
    exact ⟨fun h => hne (hq.eq_of_crossPoint_eq ht hv hq' h), T, hT, h3,
      hsub h1 h2 (hq.crossPoint_mem_convexHull ht), hsub h3' h4 (hq'.crossPoint_mem_convexHull ht)⟩

/-- Adjacent crossing edges share their lower or their upper vertex. -/
theorem CrossAdj.fst_eq_or_snd_eq (hab : a ≤ b) (hq : IsCrossEdge K ℓ a b q)
    (hq' : IsCrossEdge K ℓ a b q') (h : CrossAdj K q q') : q.1 = q'.1 ∨ q.2 = q'.2 := by
  classical
  obtain ⟨-, T, -, h3, h1, h2, h3', h4⟩ := h
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2⟩ := hcon
  have l1 := hq.2.1; have l2 := hq.2.2; have l3 := hq'.2.1; have l4 := hq'.2.2
  have hsub : ({q.1, q'.1, q.2, q'.2} : Finset (Fin m → ℝ)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({q.1, q'.1, q.2, q'.2} : Finset (Fin m → ℝ)).card = 4 := by
    have a1 : q.1 ∉ ({q'.1, q.2, q'.2} : Finset (Fin m → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n1, fun h => by rw [h] at l1; linarith, fun h => by rw [h] at l1; linarith⟩
    have a2 : q'.1 ∉ ({q.2, q'.2} : Finset (Fin m → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by rw [h] at l3; linarith, fun h => by rw [h] at l3; linarith⟩
    rw [Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2, Finset.card_pair n2]
  have := Finset.card_le_card hsub
  omega

/-- **Adjacent crossing points move in a common plane**: the difference of the base points is a
multiple of the difference of the velocities. -/
theorem CrossAdj.exists_crossBase_sub (hab : a ≤ b) (hq : IsCrossEdge K ℓ a b q)
    (hq' : IsCrossEdge K ℓ a b q') (h : CrossAdj K q q') :
    ∃ c : ℝ, crossBase ℓ q' - crossBase ℓ q = c • (crossDir ℓ q' - crossDir ℓ q) := by
  have hab' : a ∈ Icc a b := ⟨le_rfl, hab⟩
  rcases h.fst_eq_or_snd_eq hab hq hq' with e | e
  · refine ⟨-ℓ q.1, ?_⟩
    rw [crossBase, crossBase, ← e]
    module
  · refine ⟨-ℓ q.2, ?_⟩
    rw [crossBase_eq_snd (hq.apply_lt hab').ne, crossBase_eq_snd (hq'.apply_lt hab').ne, ← e]
    module

end CrossEdge

/-! ### Cross cycles -/

section CrossCycle

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {a b t : ℝ}

variable (K ℓ a b) in
/-- A **cross cycle**: `n ≥ 3` distinct crossing edges `E 0, …, E (n - 1)` of the slab, each
adjacent to the next one cyclically. -/
structure IsCrossCycle (n : ℕ) (E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)) : Prop where
  three_le : 3 ≤ n
  isCrossEdge : ∀ i < n, IsCrossEdge K ℓ a b (E i)
  injOn : ∀ i < n, ∀ j < n, E i = E j → i = j
  adj : ∀ i < n, CrossAdj K (E i) (E (cycSucc n i))

variable (ℓ) in
/-- The polygon of the crossing points of the edges `E 0, …, E (n - 1)` at the level `t`. -/
noncomputable def crossPolygon (n : ℕ) (E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)) (t : ℝ) :
    List (Fin m → ℝ) :=
  (List.range n).map fun i => crossPoint ℓ t (E i).1 (E i).2

variable (ℓ) in
/-- The region swept by the polygons of crossing points over the levels `[a, b]`. -/
def crossSide (n : ℕ) (E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)) (a b : ℝ) : Set (Fin m → ℝ) :=
  {x | ℓ x ∈ Icc a b ∧ x ∈ polygonSet (crossPolygon ℓ n E (ℓ x))}

namespace IsCrossCycle

variable {n : ℕ} {E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)} (hE : IsCrossCycle K ℓ a b n E)
include hE

theorem ne_zero : n ≠ 0 := by have := hE.three_le; omega

theorem polygonSet_eq (t : ℝ) : polygonSet (crossPolygon ℓ n E t) =
    ⋃ i ∈ Finset.range n, segment ℝ (crossPoint ℓ t (E i).1 (E i).2)
      (crossPoint ℓ t (E (cycSucc n i)).1 (E (cycSucc n i)).2) :=
  polygonSet_map_range _ hE.ne_zero

/-- **Consecutive crossing points move in a common plane.** -/
theorem exists_crossBase_sub (hab : a ≤ b) {i : ℕ} (hi : i < n) :
    ∃ c : ℝ, crossBase ℓ (E (cycSucc n i)) - crossBase ℓ (E i) =
      c • (crossDir ℓ (E (cycSucc n i)) - crossDir ℓ (E i)) :=
  (hE.adj i hi).exists_crossBase_sub hab (hE.isCrossEdge i hi)
    (hE.isCrossEdge (cycSucc n i) (cycSucc_lt hE.ne_zero))

variable (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b)
include hv

theorem adj_sliceGraph (ht : t ∈ Icc a b) {i : ℕ} (hi : i < n) :
    (sliceGraph K ℓ t).Adj ⟨_, (hE.isCrossEdge i hi).mem_slicePoints ht⟩
      ⟨_, (hE.isCrossEdge (cycSucc n i) (cycSucc_lt hE.ne_zero)).mem_slicePoints ht⟩ :=
  (sliceGraph_adj_iff hv ht (hE.isCrossEdge i hi) (hE.isCrossEdge (cycSucc n i) (cycSucc_lt hE.ne_zero))).2
    (hE.adj i hi)

theorem crossPoint_injOn (ht : t ∈ Icc a b) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : crossPoint ℓ t (E i).1 (E i).2 = crossPoint ℓ t (E j).1 (E j).2) : i = j :=
  hE.injOn i hi j hj ((hE.isCrossEdge i hi).eq_of_crossPoint_eq ht hv (hE.isCrossEdge j hj) h)

/-- **The crossing polygon is simple at every level of the slab.** -/
theorem isSimplePolygon (ht : t ∈ Icc a b) : IsSimplePolygon (crossPolygon ℓ n E t) := by
  have hn3 := hE.three_le
  have hn := hE.ne_zero
  refine ⟨by simp [crossPolygon, hn3], ?_, ?_⟩
  · exact List.Nodup.map_on (fun i hi j hj h =>
      hE.crossPoint_injOn hv ht (List.mem_range.1 hi) (List.mem_range.1 hj) h) List.nodup_range
  · intro e he f hf hef
    rw [crossPolygon, mem_cycleEdges_map_range hn] at he hf
    obtain ⟨i, hi, rfl⟩ := he
    obtain ⟨j, hj, rfl⟩ := hf
    refine segment_inter_segment_subset (not_mem_Icc_of_mem_vertices hv ht)
      (hE.adj_sliceGraph hv ht hi) (hE.adj_sliceGraph hv ht hj) fun hpair => ?_
    rcases Set.pair_eq_pair_iff.1 hpair with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have := hE.crossPoint_injOn hv ht hi hj h1
      subst this
      exact hef rfl
    · have e1 := hE.crossPoint_injOn hv ht hi (cycSucc_lt hn) h1
      have e2 := hE.crossPoint_injOn hv ht (cycSucc_lt hn) hj h2
      exact not_cycSucc_cycSucc_eq hn3 hi hj e2 e1.symm

/-- **The crossing polygon lies in the slice of `|K|`.** -/
theorem polygonSet_subset (ht : t ∈ Icc a b) :
    polygonSet (crossPolygon ℓ n E t) ⊆ K.space ∩ {x | ℓ x = t} := by
  rw [hE.polygonSet_eq]
  refine iUnion₂_subset fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨T, hT, -, hy, hz⟩ := (hE.adj_sliceGraph hv ht hi).2
  intro x hx
  refine ⟨Geometry.SimplicialComplex.convexHull_subset_space hT
    ((convex_convexHull ℝ _).segment_subset hy hz hx), ?_⟩
  exact (convex_hyperplane ℓ.isLinear t).segment_subset
    ((hE.isCrossEdge i hi).apply_crossPoint ht)
    ((hE.isCrossEdge (cycSucc n i) (cycSucc_lt hE.ne_zero)).apply_crossPoint ht) hx

/-- **A cross cycle is closed under adjacency** under the edge condition at the bottom level: the
only crossing edges adjacent to `E i` are its two neighbours in the cycle. -/
theorem adj_closed_of_edge (hedge : IsSurfaceEdgeAt K ℓ a)
    (hab : a ≤ b) {i : ℕ} (hi : i < n) {q : (Fin m → ℝ) × (Fin m → ℝ)}
    (hq : IsCrossEdge K ℓ a b q) (h : CrossAdj K (E i) q) :
    q = E (cycSucc n i) ∨ q = E (cycPred n i) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hoff := not_mem_Icc_of_mem_vertices hv ha
  have hn := hE.ne_zero
  have hEs := hE.isCrossEdge _ (cycSucc_lt hn (i := i))
  have hEp := hE.isCrossEdge _ (cycPred_lt hi)
  obtain ⟨y₁, y₂, -, hN⟩ := sliceGraph_neighborSet_of_edge hoff hedge
    ⟨_, (hE.isCrossEdge i hi).mem_slicePoints ha⟩
  have hpred : CrossAdj K (E i) (E (cycPred n i)) := by
    have := (hE.adj _ (cycPred_lt hi)).symm
    rwa [cycSucc_cycPred hi] at this
  have m1 : (⟨_, hEs.mem_slicePoints ha⟩ : slicePoints K ℓ a) ∈ (sliceGraph K ℓ a).neighborSet
      ⟨_, (hE.isCrossEdge i hi).mem_slicePoints ha⟩ :=
    (sliceGraph_adj_iff hv ha (hE.isCrossEdge i hi) hEs).2 (hE.adj i hi)
  have m2 : (⟨_, hEp.mem_slicePoints ha⟩ : slicePoints K ℓ a) ∈ (sliceGraph K ℓ a).neighborSet
      ⟨_, (hE.isCrossEdge i hi).mem_slicePoints ha⟩ :=
    (sliceGraph_adj_iff hv ha (hE.isCrossEdge i hi) hEp).2 hpred
  have m3 : (⟨_, hq.mem_slicePoints ha⟩ : slicePoints K ℓ a) ∈ (sliceGraph K ℓ a).neighborSet
      ⟨_, (hE.isCrossEdge i hi).mem_slicePoints ha⟩ :=
    (sliceGraph_adj_iff hv ha (hE.isCrossEdge i hi) hq).2 h
  rw [hN] at m1 m2 m3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2 m3
  have hsp : crossPoint ℓ a (E (cycSucc n i)).1 (E (cycSucc n i)).2 ≠
      crossPoint ℓ a (E (cycPred n i)).1 (E (cycPred n i)).2 := fun e =>
    cycSucc_ne_cycPred hE.three_le hi (hE.crossPoint_injOn hv ha (cycSucc_lt hn) (cycPred_lt hi) e)
  rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> rcases m3 with h3 | h3 <;>
  first
  | exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hsp
  | exact Or.inl (hq.eq_of_crossPoint_eq ha hv hEs (congrArg Subtype.val (h3.trans h1.symm)))
  | exact Or.inr (hq.eq_of_crossPoint_eq ha hv hEp (congrArg Subtype.val (h3.trans h2.symm)))

/-- **A cross cycle is closed under adjacency** when `|K|` is locally planar: the only crossing
edges adjacent to `E i` are its two neighbours in the cycle. -/
theorem adj_closed (hm : 1 < m) (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
    (hab : a ≤ b) {i : ℕ} (hi : i < n) {q : (Fin m → ℝ) × (Fin m → ℝ)}
    (hq : IsCrossEdge K ℓ a b q) (h : CrossAdj K (E i) q) :
    q = E (cycSucc n i) ∨ q = E (cycPred n i) :=
  hE.adj_closed_of_edge hv (hS.isSurfaceEdgeAt hm hKf) hab hi hq h

end IsCrossCycle

end CrossCycle

/-! ### The slab decomposition -/

section Decomposition

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {a b : ℝ}
  (hKf : K.faces.Finite) (hedge : ∀ t ∈ Icc a b, IsSurfaceEdgeAt K ℓ t)
  (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) (hab : a ≤ b)

include hKf hedge hv hab in
/-- **The cross cycle of a component of the slice graph at the bottom level**: the crossing
edges of the vertices of a cycle of the component, in the order of the cycle. -/
theorem exists_isCrossCycle_component_of_edge (c : (sliceGraph K ℓ a).ConnectedComponent) :
    ∃ n E, IsCrossCycle K ℓ a b n E ∧
      (∀ i < n, ∀ h : crossPoint ℓ a (E i).1 (E i).2 ∈ slicePoints K ℓ a,
        (⟨_, h⟩ : slicePoints K ℓ a) ∈ c.supp) ∧
      ∀ q, IsCrossEdge K ℓ a b q → ∀ h : crossPoint ℓ a q.1 q.2 ∈ slicePoints K ℓ a,
        (⟨_, h⟩ : slicePoints K ℓ a) ∈ c.supp → ∃ i < n, E i = q := by
  classical
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hoff := not_mem_Icc_of_mem_vertices hv ha
  have : Finite (slicePoints K ℓ a) := (finite_slicePoints hKf hoff).to_subtype
  have hcyc := sliceGraph_isCycles_of_edge hoff (hedge a ha)
  obtain ⟨v, hcv⟩ := c.exists_rep
  obtain ⟨y₁, y₂, -, hN⟩ := sliceGraph_neighborSet_of_edge hoff (hedge a ha) v
  obtain ⟨w, hw, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := (sliceGraph K ℓ a).connectedComponentMk v)
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem (by rw [hN]; exact ⟨y₁, Or.inl rfl⟩)
  have hcv' : (sliceGraph K ℓ a).connectedComponentMk v = c := hcv
  rw [hcv'] at hverts
  obtain ⟨L, hL⟩ : ∃ L, L = w.support.dropLast := ⟨_, rfl⟩
  have hnw : L.length = w.length := hL ▸ length_support_dropLast w
  have hn3 : 3 ≤ L.length := hnw ▸ hw.three_le_length
  have hnd : L.Nodup := hL ▸ nodup_support_dropLast hw
  have hedges : cycleEdges L = w.darts.map fun d => (d.fst, d.snd) :=
    hL ▸ cycleEdges_support_dropLast w hw.not_nil
  obtain ⟨f, hf⟩ : ∃ f : ℕ → slicePoints K ℓ a, f = fun i => L.getD i v := ⟨_, rfl⟩
  have hfi : ∀ i (hi : i < L.length), f i = L[i] := fun i hi => by
    rw [hf]; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hLmap : L = (List.range L.length).map f := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, hfi i h1]
  -- every vertex of the cycle is in `L`
  have hsL : ∀ y ∈ w.support, y ∈ L := by
    have htail := tail_support_ne_nil hw.not_nil
    have hLeq : L = v :: w.support.tail.dropLast := by
      rw [hL]
      conv_lhs => rw [← w.cons_tail_support]
      exact List.dropLast_cons_of_ne_nil htail
    intro y hy
    rw [← w.cons_tail_support] at hy
    rw [hLeq]
    rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_cons_self
    · rw [← List.dropLast_append_getLast htail, getLast_tail_support w htail] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_cons_of_mem _ hy
      · rw [List.mem_singleton.1 hy]; exact List.mem_cons_self
  choose! Q hQ hQP using fun y (hy : y ∈ slicePoints K ℓ a) =>
    exists_isCrossEdge_of_mem_slicePoints (b := b) hv ha hy
  have hE : ∀ i, IsCrossEdge K ℓ a b (Q (f i)) := fun i => hQ _ (f i).2
  have hEP : ∀ i, crossPoint ℓ a (Q (f i)).1 (Q (f i)).2 = f i := fun i => hQP _ (f i).2
  have hfE : ∀ i, f i = ⟨_, (hE i).mem_slicePoints ha⟩ := fun i => Subtype.ext (hEP i).symm
  refine ⟨L.length, fun i => Q (f i), ⟨hn3, fun i _ => hE i, fun i hi j hj h => ?_,
    fun i hi => ?_⟩, fun i hi h => ?_, fun q hq h hc => ?_⟩
  · -- distinct vertices of the cycle have distinct edges
    have hnd' : ((List.range L.length).map f).Nodup := hLmap ▸ hnd
    refine List.inj_on_of_nodup_map hnd' (List.mem_range.2 hi) (List.mem_range.2 hj) ?_
    rw [hfE i, hfE j]
    exact Subtype.ext (congrArg (fun q => crossPoint ℓ a q.1 q.2) h)
  · -- consecutive vertices of the cycle are adjacent
    have hmem : (f i, f (cycSucc L.length i)) ∈ cycleEdges L := by
      conv_lhs => rw [hLmap]
      exact (mem_cycleEdges_map_range (by omega)).2 ⟨i, hi, rfl⟩
    rw [hedges, List.mem_map] at hmem
    obtain ⟨d, -, hd⟩ := hmem
    have hadj : (sliceGraph K ℓ a).Adj (f i) (f (cycSucc L.length i)) := by
      have := d.adj
      rw [Prod.ext_iff] at hd
      rwa [hd.1, hd.2] at this
    rw [hfE i, hfE (cycSucc L.length i)] at hadj
    exact (sliceGraph_adj_iff hv ha (hE i) (hE _)).1 hadj
  · -- the vertices of the cycle lie in the component
    have e : (⟨_, h⟩ : slicePoints K ℓ a) = f i := Subtype.ext (hEP i)
    rw [e, ← hverts, SimpleGraph.Walk.mem_verts_toSubgraph, hfi i hi]
    exact List.dropLast_subset _ (hL ▸ List.getElem_mem hi)
  · -- every crossing edge of the component is in the cycle
    rw [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph] at hc
    obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.1 (hsL _ hc)
    refine ⟨i, hi, (hq.eq_of_crossPoint_eq ha hv (hE i) ?_).symm⟩
    rw [hEP i, hfi i hi, hiy]

include hKf hedge hv hab in
/-- **The cross cycles of a slab**: one for each component of the slice graph at the bottom level;
together they use every crossing edge exactly once. -/
theorem exists_crossCycles_of_edge :
    ∃ (n : (sliceGraph K ℓ a).ConnectedComponent → ℕ)
      (E : (sliceGraph K ℓ a).ConnectedComponent → ℕ → (Fin m → ℝ) × (Fin m → ℝ)),
      (∀ c, IsCrossCycle K ℓ a b (n c) (E c)) ∧
      (∀ c c', ∀ i < n c, ∀ j < n c', E c i = E c' j → c = c') ∧
      ∀ q, IsCrossEdge K ℓ a b q → ∃ c, ∃ i < n c, E c i = q := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  choose n E hE hsupp hall using exists_isCrossCycle_component_of_edge hKf hedge hv hab
  refine ⟨n, E, hE, fun c c' i hi j hj h => ?_, fun q hq => ?_⟩
  · have h₁ := hsupp c i hi (((hE c).isCrossEdge i hi).mem_slicePoints ha)
    have h₂ := hsupp c' j hj (((hE c').isCrossEdge j hj).mem_slicePoints ha)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h₁ h₂
    rw [← h₁, ← h₂]
    congr 1
    exact Subtype.ext (congrArg (fun q => crossPoint ℓ a q.1 q.2) h)
  · obtain ⟨i, hi, e⟩ := hall _ q hq (hq.mem_slicePoints ha)
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl)
    exact ⟨_, i, hi, e⟩

variable {ι : Type*} {n : ι → ℕ} {E : ι → ℕ → (Fin m → ℝ) × (Fin m → ℝ)}
  (hE : ∀ c, IsCrossCycle K ℓ a b (n c) (E c))

omit hKf in
include hedge hv hab hE in
/-- **The slab part of `|K|` is the union of the regions swept by cross cycles** using every
crossing edge. -/
theorem slab_eq_iUnion_crossSide_of_edge (hall : ∀ q, IsCrossEdge K ℓ a b q → ∃ c, ∃ i < n c, E c i = q) :
    K.space ∩ {x | ℓ x ∈ Icc a b} = ⋃ c, crossSide ℓ (n c) (E c) a b := by
  ext x
  constructor
  · rintro ⟨hxK, hxab⟩
    have hoff := not_mem_Icc_of_mem_vertices hv hxab
    have hx : x ∈ K.space ∩ {y | ℓ y = ℓ x} := ⟨hxK, rfl⟩
    rw [slice_eq_iUnion_segment_of_edge hoff (hedge _ hxab)] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨y, z, hyz, hxyz⟩ := hx
    obtain ⟨q, hq, hqy⟩ := exists_isCrossEdge_of_mem_slicePoints hv hxab y.2
    obtain ⟨q', hq', hqz⟩ := exists_isCrossEdge_of_mem_slicePoints hv hxab z.2
    have hadj : CrossAdj K q q' := by
      refine (sliceGraph_adj_iff hv hxab hq hq').1 ?_
      have e1 : y = ⟨_, hq.mem_slicePoints hxab⟩ := Subtype.ext hqy.symm
      have e2 : z = ⟨_, hq'.mem_slicePoints hxab⟩ := Subtype.ext hqz.symm
      rwa [e1, e2] at hyz
    obtain ⟨c, i, hi, rfl⟩ := hall q hq
    refine mem_iUnion.2 ⟨c, hxab, ?_⟩
    rw [(hE c).polygonSet_eq]
    rcases (hE c).adj_closed_of_edge hv (hedge a ⟨le_rfl, hab⟩) hab hi hq' hadj with rfl | rfl
    · refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, ?_⟩
      rw [hqy, hqz]; exact hxyz
    · refine mem_iUnion₂.2 ⟨cycPred (n c) i, Finset.mem_range.2 (cycPred_lt hi), ?_⟩
      rw [cycSucc_cycPred hi, segment_symm, hqy, hqz]; exact hxyz
  · intro hx
    obtain ⟨c, hxab, hxP⟩ := mem_iUnion.1 hx
    exact ⟨((hE c).polygonSet_subset hv hxab hxP).1, hxab⟩

omit hKf hedge hab in
include hv hE in
/-- **Cross cycles without common edges sweep disjoint regions.** -/
theorem disjoint_crossSide (hdisj : ∀ c c', ∀ i < n c, ∀ j < n c', E c i = E c' j → c = c')
    {c c' : ι} (hcc : c ≠ c') :
    Disjoint (crossSide ℓ (n c) (E c) a b) (crossSide ℓ (n c') (E c') a b) := by
  rw [Set.disjoint_left]
  rintro x ⟨hxab, hx⟩ ⟨-, hx'⟩
  have hoff := not_mem_Icc_of_mem_vertices hv hxab
  rw [(hE c).polygonSet_eq] at hx
  rw [(hE c').polygonSet_eq] at hx'
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
  have hi := Finset.mem_range.1 hi
  have hj := Finset.mem_range.1 hj
  have hsi := cycSucc_lt (hE c).ne_zero (i := i)
  have hsj := cycSucc_lt (hE c').ne_zero (i := j)
  suffices ∃ k < n c, ∃ k' < n c', crossPoint ℓ (ℓ x) (E c k).1 (E c k).2 =
      crossPoint ℓ (ℓ x) (E c' k').1 (E c' k').2 by
    obtain ⟨k, hk, k', hk', h⟩ := this
    exact hcc (hdisj c c' k hk k' hk' (((hE c).isCrossEdge k hk).eq_of_crossPoint_eq hxab hv
      ((hE c').isCrossEdge k' hk') h))
  by_cases hpair : ({crossPoint ℓ (ℓ x) (E c i).1 (E c i).2,
      crossPoint ℓ (ℓ x) (E c (cycSucc (n c) i)).1 (E c (cycSucc (n c) i)).2} : Set (Fin m → ℝ)) =
      {crossPoint ℓ (ℓ x) (E c' j).1 (E c' j).2,
        crossPoint ℓ (ℓ x) (E c' (cycSucc (n c') j)).1 (E c' (cycSucc (n c') j)).2}
  · have : crossPoint ℓ (ℓ x) (E c i).1 (E c i).2 ∈ ({crossPoint ℓ (ℓ x) (E c' j).1 (E c' j).2,
        crossPoint ℓ (ℓ x) (E c' (cycSucc (n c') j)).1 (E c' (cycSucc (n c') j)).2} :
          Set (Fin m → ℝ)) := hpair ▸ Or.inl rfl
    rcases this with h | h
    · exact ⟨i, hi, j, hj, h⟩
    · exact ⟨i, hi, _, hsj, h⟩
  · obtain ⟨h1, h2⟩ := segment_inter_segment_subset hoff ((hE c).adj_sliceGraph hv hxab hi)
      ((hE c').adj_sliceGraph hv hxab hj) hpair ⟨hxi, hxj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨i, hi, j, hj, h1.symm.trans h2⟩
    · exact ⟨i, hi, _, hsj, h1.symm.trans h2⟩
    · exact ⟨_, hsi, j, hj, h1.symm.trans h2⟩
    · exact ⟨_, hsi, _, hsj, h1.symm.trans h2⟩

end Decomposition

section DecompositionPlanar

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {a b : ℝ}
  (hm : 1 < m) (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
  (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) (hab : a ≤ b)

include hm hKf hS hv hab in
/-- **The cross cycle of a component of the slice graph at the bottom level**: the crossing
edges of the vertices of a cycle of the component, in the order of the cycle. -/
theorem exists_isCrossCycle_component (c : (sliceGraph K ℓ a).ConnectedComponent) :
    ∃ n E, IsCrossCycle K ℓ a b n E ∧
      (∀ i < n, ∀ h : crossPoint ℓ a (E i).1 (E i).2 ∈ slicePoints K ℓ a,
        (⟨_, h⟩ : slicePoints K ℓ a) ∈ c.supp) ∧
      ∀ q, IsCrossEdge K ℓ a b q → ∀ h : crossPoint ℓ a q.1 q.2 ∈ slicePoints K ℓ a,
        (⟨_, h⟩ : slicePoints K ℓ a) ∈ c.supp → ∃ i < n, E i = q :=
  exists_isCrossCycle_component_of_edge hKf (fun _ _ => hS.isSurfaceEdgeAt hm hKf) hv hab c

include hm hKf hS hv hab in
/-- **The cross cycles of a slab**: one for each component of the slice graph at the bottom level;
together they use every crossing edge exactly once. -/
theorem exists_crossCycles :
    ∃ (n : (sliceGraph K ℓ a).ConnectedComponent → ℕ)
      (E : (sliceGraph K ℓ a).ConnectedComponent → ℕ → (Fin m → ℝ) × (Fin m → ℝ)),
      (∀ c, IsCrossCycle K ℓ a b (n c) (E c)) ∧
      (∀ c c', ∀ i < n c, ∀ j < n c', E c i = E c' j → c = c') ∧
      ∀ q, IsCrossEdge K ℓ a b q → ∃ c, ∃ i < n c, E c i = q :=
  exists_crossCycles_of_edge hKf (fun _ _ => hS.isSurfaceEdgeAt hm hKf) hv hab

variable {ι : Type*} {n : ι → ℕ} {E : ι → ℕ → (Fin m → ℝ) × (Fin m → ℝ)}
  (hE : ∀ c, IsCrossCycle K ℓ a b (n c) (E c))

include hm hKf hS hv hab hE in
/-- **The slab part of `|K|` is the union of the regions swept by cross cycles** using every
crossing edge. -/
theorem slab_eq_iUnion_crossSide (hall : ∀ q, IsCrossEdge K ℓ a b q → ∃ c, ∃ i < n c, E c i = q) :
    K.space ∩ {x | ℓ x ∈ Icc a b} = ⋃ c, crossSide ℓ (n c) (E c) a b :=
  slab_eq_iUnion_crossSide_of_edge (fun _ _ => hS.isSurfaceEdgeAt hm hKf) hv hab hE hall

end DecompositionPlanar

/-! ### Components of the slab -/

section Components

/-- In a finite disjoint union of closed preconnected sets, the pieces are the connected
components. -/
theorem connectedComponentIn_iUnion_eq {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {A : ι → Set X} (hc : ∀ i, IsClosed (A i)) (hp : ∀ i, IsPreconnected (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) {i : ι} {x : X} (hx : x ∈ A i) :
    connectedComponentIn (⋃ j, A j) x = A i := by
  refine Subset.antisymm ?_ ((hp i).subset_connectedComponentIn hx (subset_iUnion A i))
  have hB : IsClosed (⋃ j ∈ {j | j ≠ i}, A j) :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ => hc j
  refine subset_left_of_isPreconnected (hc i) hB isPreconnected_connectedComponentIn ?_ ?_
    (mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩)) hx
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨-, hyi, hyB⟩ := hy
    obtain ⟨j, hji, hyj⟩ := mem_iUnion₂.1 hyB
    exact Set.disjoint_left.1 (hd (Ne.symm hji)) hyi hyj

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {a b : ℝ}
  {n : ℕ} {E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)}

/-- The trapezoid swept by the `i`-th edge of the crossing polygons. -/
noncomputable def crossTrapezoid (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (n : ℕ)
    (E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)) (i : ℕ) (p : ℝ × ℝ) : Fin m → ℝ :=
  (1 - p.2) • crossPoint ℓ p.1 (E i).1 (E i).2 +
    p.2 • crossPoint ℓ p.1 (E (cycSucc n i)).1 (E (cycSucc n i)).2

theorem continuous_crossTrapezoid (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (n : ℕ)
    (E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)) (i : ℕ) : Continuous (crossTrapezoid ℓ n E i) := by
  have h : crossTrapezoid ℓ n E i = fun p : ℝ × ℝ =>
      (1 - p.2) • (crossBase ℓ (E i) + p.1 • crossDir ℓ (E i)) +
        p.2 • (crossBase ℓ (E (cycSucc n i)) + p.1 • crossDir ℓ (E (cycSucc n i))) := by
    funext p
    simp only [crossTrapezoid, crossPoint_eq_crossBase_add]
  rw [h]
  fun_prop

namespace IsCrossCycle

variable (hE : IsCrossCycle K ℓ a b n E)
include hE

/-- The region swept by a cross cycle is the union of its trapezoids. -/
theorem crossSide_eq_iUnion :
    crossSide ℓ n E a b = ⋃ i ∈ Finset.range n, crossTrapezoid ℓ n E i '' (Icc a b ×ˢ Icc 0 1) := by
  ext x
  simp only [crossSide, mem_ofPred_eq, hE.polygonSet_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hx, i, hi, hxs⟩
    rw [segment_eq_image] at hxs
    obtain ⟨s, hs, hsx⟩ := hxs
    exact ⟨i, hi, (ℓ x, s), ⟨hx, hs⟩, hsx⟩
  · rintro ⟨i, hi, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hi' := Finset.mem_range.1 hi
    have hℓ : ℓ (crossTrapezoid ℓ n E i (t, s)) = t := by
      simp only [crossTrapezoid, map_add, map_smul, smul_eq_mul,
        (hE.isCrossEdge i hi').apply_crossPoint ht,
        (hE.isCrossEdge (cycSucc n i) (cycSucc_lt hE.ne_zero)).apply_crossPoint ht]
      ring
    refine ⟨by rw [hℓ]; exact ht, i, hi, ?_⟩
    rw [hℓ, segment_eq_image]
    exact ⟨s, hs, rfl⟩

theorem isCompact_crossSide : IsCompact (crossSide ℓ n E a b) := by
  rw [hE.crossSide_eq_iUnion]
  exact (Finset.range n).isCompact_biUnion fun i _ =>
    (isCompact_Icc.prod isCompact_Icc).image (continuous_crossTrapezoid ℓ n E i)

/-- **The region swept by a cross cycle is preconnected.** -/
theorem isPreconnected_crossSide (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) (hab : a ≤ b) :
    IsPreconnected (crossSide ℓ n E a b) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  set P := polygonSet (crossPolygon ℓ n E a)
  have hP : P ⊆ crossSide ℓ n E a b := fun x hx => by
    have hxa : ℓ x = a := (hE.polygonSet_subset hv ha hx).2
    exact ⟨hxa ▸ ha, hxa ▸ hx⟩
  have h0 : crossPoint ℓ a (E 0).1 (E 0).2 ∈ P :=
    mem_polygonSet_of_mem (List.mem_map.2 ⟨0, List.mem_range.2 (by have := hE.three_le; omega), rfl⟩)
  refine isPreconnected_of_forall (crossPoint ℓ a (E 0).1 (E 0).2) fun y hy => ?_
  rw [hE.crossSide_eq_iUnion] at hy
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
  have hi' := Finset.mem_range.1 hi
  set T := crossTrapezoid ℓ n E i '' (Icc a b ×ˢ Icc 0 1)
  have hTP : crossPoint ℓ a (E i).1 (E i).2 ∈ T ∩ P := by
    refine ⟨⟨(a, 0), ⟨ha, le_rfl, zero_le_one⟩, by simp [crossTrapezoid]⟩, ?_⟩
    exact mem_polygonSet_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi', rfl⟩)
  refine ⟨T ∪ P, union_subset ?_ hP, Or.inr h0, Or.inl hyi, ?_⟩
  · rw [hE.crossSide_eq_iUnion]
    exact subset_biUnion_finset (P := fun j => crossTrapezoid ℓ n E j '' (Icc a b ×ˢ Icc 0 1)) hi
  · exact ((isPreconnected_Icc.prod isPreconnected_Icc).image _
      (continuous_crossTrapezoid ℓ n E i).continuousOn).union _ hTP.1 hTP.2
      (isPreconnected_polygonSet _)

end IsCrossCycle

section EdgeCondition

variable (hKf : K.faces.Finite) (hedge : ∀ t ∈ Icc a b, IsSurfaceEdgeAt K ℓ t)
  (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) (hab : a ≤ b)
include hKf hedge hv hab

/-- **The components of a vertex-free slab are the regions swept by cross cycles**, under the
edge condition at the levels of the slab. -/
theorem connectedComponentIn_slab_eq_crossSide_of_edge {x : Fin m → ℝ} (hx : x ∈ K.space)
    (hxab : ℓ x ∈ Icc a b) :
    ∃ n E, IsCrossCycle K ℓ a b n E ∧
      connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc a b}) x = crossSide ℓ n E a b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have : Finite (slicePoints K ℓ a) :=
    (finite_slicePoints hKf (not_mem_Icc_of_mem_vertices hv ha)).to_subtype
  have : Finite (sliceGraph K ℓ a).ConnectedComponent :=
    Finite.of_surjective _ fun c => c.exists_rep
  obtain ⟨n, E, hE, hdisj, hall⟩ := exists_crossCycles_of_edge (b := b) hKf hedge hv hab
  have hU := slab_eq_iUnion_crossSide_of_edge hedge hv hab hE hall
  have hx' : x ∈ ⋃ c, crossSide ℓ (n c) (E c) a b := hU ▸ ⟨hx, hxab⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 hx'
  refine ⟨n c, E c, hE c, ?_⟩
  rw [hU]
  exact connectedComponentIn_iUnion_eq (fun c => (hE c).isCompact_crossSide.isClosed)
    (fun c => (hE c).isPreconnected_crossSide hv hab)
    (fun c c' hcc => disjoint_crossSide hv hE hdisj hcc) hc

end EdgeCondition

variable (hm : 1 < m) (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
  (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) (hab : a ≤ b)
include hm hKf hS hv hab

/-- **The components of a vertex-free slab of a locally planar finite complex are the regions
swept by cross cycles.** -/
theorem connectedComponentIn_slab_eq_crossSide {x : Fin m → ℝ} (hx : x ∈ K.space)
    (hxab : ℓ x ∈ Icc a b) :
    ∃ n E, IsCrossCycle K ℓ a b n E ∧
      connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc a b}) x = crossSide ℓ n E a b :=
  connectedComponentIn_slab_eq_crossSide_of_edge hKf (fun _ _ => hS.isSurfaceEdgeAt hm hKf) hv hab
    hx hxab

end Components

/-! ### Slabs of complexes in `ℝ³` as stacks -/

section Coordinates

/-- The first coordinate of `ℝ³`, as a height. -/
noncomputable def heightZero : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0

@[simp]
theorem heightZero_apply (x : Fin 3 → ℝ) : heightZero x = x 0 := rfl

/-- The projection `ℝ³ → ℝ²` forgetting the first coordinate, as an affine map. -/
noncomputable def tailAffine₃ : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin 2 → Fin 3)).toAffineMap

theorem tailAffine₃_apply (x : Fin 3 → ℝ) : tailAffine₃ x = Fin.tail x := rfl

/-- The base points of the stack of a family of crossing edges. -/
noncomputable def crossStackBase (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : ℕ) : Fin 2 → ℝ :=
  Fin.tail (crossBase heightZero (E i))

/-- The velocities of the stack of a family of crossing edges. -/
noncomputable def crossStackDir (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : ℕ) : Fin 2 → ℝ :=
  Fin.tail (crossDir heightZero (E i))

theorem stackVertex_crossStack (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (t : ℝ) (i : ℕ) :
    stackVertex (crossStackBase E) (crossStackDir E) t i =
      Fin.tail (crossPoint heightZero t (E i).1 (E i).2) := by
  rw [crossPoint_eq_crossBase_add]
  rfl

/-- The stack polygon is the projection of the crossing polygon. -/
theorem stackPolygon_crossStack (n : ℕ) (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (t : ℝ) :
    stackPolygon n (crossStackBase E) (crossStackDir E) t =
      (crossPolygon heightZero n E t).map tailAffine₃ := by
  rw [stackPolygon, crossPolygon, List.map_map]
  congr 1
  funext i
  exact stackVertex_crossStack E t i

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {a b t : ℝ} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)}

namespace IsCrossCycle

variable (hE : IsCrossCycle K heightZero a b n E)
include hE

/-- **The stack of a cross cycle is planar.** -/
theorem isStackPlanar (hab : a ≤ b) : IsStackPlanar n (crossStackBase E) (crossStackDir E) := by
  intro i hi
  obtain ⟨c, hc⟩ := hE.exists_crossBase_sub hab hi
  refine ⟨Fin.tail (crossDir heightZero (E (cycSucc n i)) - crossDir heightZero (E i)), c, 1,
    ?_, by rw [one_smul]; rfl⟩
  change Fin.tail (crossBase heightZero (E (cycSucc n i)) - crossBase heightZero (E i)) = _
  rw [hc]
  rfl

variable (hv : ∀ v ∈ K.vertices, v 0 ∉ Icc a b)
include hv

/-- **The stack of a cross cycle is simple at every level of the slab.** -/
theorem isSimplePolygon_stack (ht : t ∈ Icc a b) :
    IsSimplePolygon (stackPolygon n (crossStackBase E) (crossStackDir E) t) := by
  rw [stackPolygon_crossStack]
  refine (hE.isSimplePolygon hv ht).map_of_injOn _ fun x hx y hy h => ?_
  exact eq_of_tail_eq (hE.polygonSet_subset hv ht hx).2 (hE.polygonSet_subset hv ht hy).2 h

/-- **The region swept by a cross cycle is the side of its stack.** -/
theorem crossSide_eq_stackSide :
    crossSide heightZero n E a b = stackSide n (crossStackBase E) (crossStackDir E) a b := by
  ext x
  simp only [crossSide, stackSide, mem_ofPred_eq, heightZero_apply]
  refine and_congr_right fun hx => ?_
  rw [stackPolygon_crossStack, polygonSet_map]
  constructor
  · intro h
    exact ⟨x, h, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have hy0 : y 0 = x 0 := (hE.polygonSet_subset hv hx hy).2
    rwa [eq_of_tail_eq hy0 rfl hxy] at hy

end IsCrossCycle

/-- The level-`t` part of the side of a stack is the level-`t` polygon. -/
theorem stackSide_inter_level {p w : ℕ → Fin 2 → ℝ} (ht : t ∈ Icc a b) :
    stackSide n p w a b ∩ {x | x 0 = t} =
      FCT.Geometry.prism {t} (polygonSet (stackPolygon n p w t)) := by
  ext x
  simp only [stackSide, mem_inter_iff, mem_ofPred_eq, mem_prism, mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, hx⟩, h0⟩
    exact ⟨h0, h0 ▸ hx⟩
  · rintro ⟨h0, hx⟩
    exact ⟨⟨h0 ▸ ht, h0 ▸ hx⟩, h0⟩

/-- **The bridge to the stack lemma under the edge condition**: if no vertex of `K` has its first
coordinate in `[a, b]` and every edge of `K` crossing the slab lies in exactly two triangles and no
other face (`IsSurfaceEdgeAt`), every component of `|K| ∩ {a ≤ x₀ ≤ b}` is the side of a planar
stack whose polygon is simple at every level of the slab. The complex need not be a surface away
from the slab. -/
theorem exists_stack_of_slab_of_edge (hKf : K.faces.Finite)
    (hedge : ∀ t ∈ Icc a b, IsSurfaceEdgeAt K heightZero t)
    (hv : ∀ v ∈ K.vertices, v 0 ∉ Icc a b) (hab : a ≤ b) {x : Fin 3 → ℝ} (hx : x ∈ K.space)
    (hxab : x 0 ∈ Icc a b) :
    ∃ n p w, IsStackPlanar n p w ∧ (∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n p w t)) ∧
      connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x = stackSide n p w a b := by
  obtain ⟨n, E, hE, hc⟩ :=
    connectedComponentIn_slab_eq_crossSide_of_edge (ℓ := heightZero) hKf hedge hv hab hx hxab
  exact ⟨n, crossStackBase E, crossStackDir E, hE.isStackPlanar hab,
    fun t ht => hE.isSimplePolygon_stack hv ht, hc.trans (hE.crossSide_eq_stackSide hv)⟩

variable (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
  (hv : ∀ v ∈ K.vertices, v 0 ∉ Icc a b)
include hKf hS hv

/-- **The bridge to the stack lemma: a vertex-free slab of a triangulated surface is a union of
stacks.** Let `K` be a finite complex in `ℝ³` with locally planar space (for instance a
triangulated PL sphere), and let no vertex of `K` have its first coordinate in `[a, b]`. Then every
connected component of the slab part `|K| ∩ {a ≤ x₀ ≤ b}` is the side of a planar stack whose
polygon is simple at every level of the slab. -/
theorem exists_stack_of_slab (hab : a ≤ b) {x : Fin 3 → ℝ} (hx : x ∈ K.space)
    (hxab : x 0 ∈ Icc a b) :
    ∃ n p w, IsStackPlanar n p w ∧ (∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n p w t)) ∧
      connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x = stackSide n p w a b := by
  obtain ⟨n, E, hE, hc⟩ :=
    connectedComponentIn_slab_eq_crossSide (ℓ := heightZero) (by norm_num) hKf hS hv hab hx hxab
  exact ⟨n, crossStackBase E, crossStackDir E, hE.isStackPlanar hab,
    fun t ht => hE.isSimplePolygon_stack hv ht, hc.trans (hE.crossSide_eq_stackSide hv)⟩

/-- **A component of a vertex-free slab of a triangulated surface, capped by planar fillings of
its two end polygons, bounds a PL ball** (the stack lemma `exists_stack_filling` through the
bridge `exists_stack_of_slab`). The end polygons are the two end levels of the component
(`stackSide_inter_level`). -/
theorem exists_isPLBallFilling_slab (hab : a < b) {x : Fin 3 → ℝ} (hx : x ∈ K.space)
    (hxab : x 0 ∈ Icc a b) :
    ∃ n p w, connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x = stackSide n p w a b ∧
      (∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n p w t)) ∧
      ∀ Da Db : Set (Fin 2 → ℝ), IsPLBallFilling 2 (polygonSet (stackPolygon n p w a)) Da →
        IsPLBallFilling 2 (polygonSet (stackPolygon n p w b)) Db →
        ∃ B, IsPLBallFilling 3 (FCT.Geometry.prism {a} Da ∪
          connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x ∪ FCT.Geometry.prism {b} Db) B := by
  obtain ⟨n, p, w, hpl, hsimple, hc⟩ := exists_stack_of_slab hKf hS hv hab.le hx hxab
  refine ⟨n, p, w, hc, hsimple, fun Da Db hDa hDb => ?_⟩
  rw [hc]
  exact exists_stack_filling hab hsimple hpl hDa hDb

end Coordinates

end FCT.Geometry
