module

public import FCT.Alexander.WalledFace

/-!
# Tools for the necklaces of the excised sphere at the level of the vertex

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10).
At the level of `p`, the excised sphere `X = (S \ e⁻¹' ball (e p) ρ) ∪ D₁` meets the level in the
caps, the slice circles of `S` away from the box, and the **necklaces**: closed curves made of the
petal arcs outside the box and the arcs of the middle square `γ` of the box boundary lying in the
wall `D₁` (W3 brief §37b, §39b). This file proves two tools for them.

* **Opposite sides at a crossing** (`subset_or_subset_of_sdiff`,
  `subset_and_subset_or_of_mem_rim`): the box boundary is cut along the link `T` into the disks
  `D₁`, `D₂`. A preconnected set of the boundary missing `T` lies in one of them; and if near a
  point of `T` the boundary off `T` is covered by two preconnected pieces, they lie on opposite
  sides, because the point is on the rims of both disks. This is how the arcs of `γ` next to a
  transverse crossing of a petal alternate between `D₁` and `D₂`.
* **Necklaces of arcs are simple polygons** (`pathEdges_flatMap_range`,
  **`isSimplePolygon_flatMap_range`**): a cyclic chain of `k` paths, each along the edges of a
  simple polygon and through distinct points, two of them meeting only in common ends, closes up
  to a simple polygon, whose set is the union of the paths (`polygonSet_flatMap_range`). This
  extends `isSimplePolygon_append` (two paths) to any number of arcs.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Opposite sides at a crossing of the link -/

section Sides

variable {D₁ D₂ T : Set (Fin 3 → ℝ)}

/-- **A preconnected set off the cut lies on one side.** A preconnected subset of `D₁ ∪ D₂` missing
`D₁ ∩ D₂` lies in `D₁` or in `D₂`, for planar PL disks `D₁`, `D₂`. -/
theorem subset_or_subset_of_sdiff (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) {A : Set (Fin 3 → ℝ)} (hA : IsPreconnected A)
    (hAs : A ⊆ D₁ ∪ D₂) (hAI : A ∩ (D₁ ∩ D₂) = ∅) : A ⊆ D₁ ∨ A ⊆ D₂ :=
  isPreconnected_iff_subset_of_disjoint_closed.1 hA D₁ D₂
    (d₁.isCompact (isCompact_closedDisk 2)).isClosed
    (d₂.isCompact (isCompact_closedDisk 2)).isClosed hAs hAI

/-- **Opposite sides at a point of the cut.** Let `D₁ ∪ D₂` be cut along `T = D₁ ∩ D₂`, the rim of
both disks. If near a point `q ∈ T` (in an open set `O`) the points of `D₁ ∪ D₂` off `T` are
covered by two preconnected sets `A`, `B` off `T`, then `A` and `B` lie on opposite sides. -/
theorem subset_and_subset_or_of_mem_rim (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) (h₁ : chartRim d₁ = T) (h₂ : chartRim d₂ = T)
    (hII : D₁ ∩ D₂ = T) {q : Fin 3 → ℝ} (hq : q ∈ T) {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hqO : q ∈ O) {A B : Set (Fin 3 → ℝ)} (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAs : A ⊆ (D₁ ∪ D₂) \ T) (hBs : B ⊆ (D₁ ∪ D₂) \ T)
    (hcov : O ∩ ((D₁ ∪ D₂) \ T) ⊆ A ∪ B) :
    (A ⊆ D₁ ∧ B ⊆ D₂) ∨ (A ⊆ D₂ ∧ B ⊆ D₁) := by
  have hoff : ∀ {C : Set (Fin 3 → ℝ)}, C ⊆ (D₁ ∪ D₂) \ T → C ∩ (D₁ ∩ D₂) = ∅ := fun hC =>
    eq_empty_of_forall_notMem fun x ⟨hx, hxI⟩ => (hC hx).2 (hII ▸ hxI)
  -- a disk whose part near `q` off `T` is covered by the other disk would avoid `q`'s
  -- neighbourhood off its rim
  have key : ∀ {D D' : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)), chartRim d = T →
      D ∩ D' ⊆ T → D ⊆ D₁ ∪ D₂ → A ⊆ D' → B ⊆ D' → False := by
    intro D D' d hd hDD' hD hAD hBD
    have hqcl : q ∈ closure (D \ chartRim d) := chartRim_subset_closure d (hd ▸ hq)
    obtain ⟨w, hwO, hwD, hwT⟩ := mem_closure_iff_nhds.1 hqcl O (hO.mem_nhds hqO)
    rw [hd] at hwT
    have hw : w ∈ A ∪ B := hcov ⟨hwO, hD hwD, hwT⟩
    have hwD' : w ∈ D' := hw.elim (fun h => hAD h) fun h => hBD h
    exact hwT (hDD' ⟨hwD, hwD'⟩)
  have hI₂₁ : D₂ ∩ D₁ ⊆ T := by rw [inter_comm, hII]
  rcases subset_or_subset_of_sdiff d₁ d₂ hA (fun x hx => (hAs hx).1) (hoff hAs) with hA₁ | hA₂ <;>
    rcases subset_or_subset_of_sdiff d₁ d₂ hB (fun x hx => (hBs hx).1) (hoff hBs) with hB₁ | hB₂
  · exact (key d₂ h₂ hI₂₁ subset_union_right hA₁ hB₁).elim
  · exact Or.inl ⟨hA₁, hB₂⟩
  · exact Or.inr ⟨hA₂, hB₁⟩
  · exact (key d₁ h₁ hII.subset subset_union_left hA₂ hB₂).elim

end Sides

/-! ### Cyclic chains of arcs -/

section Chain

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
/-- The edges of the open chain of the paths `x j, m j, x (j + 1)` for `j < k`. -/
theorem pathEdges_flatMap_range (x : ℕ → E) (m : ℕ → List E) :
    ∀ k : ℕ, pathEdges (((List.range k).flatMap fun j => x j :: m j) ++ [x k]) =
      (List.range k).flatMap fun j => pathEdges (x j :: (m j ++ [x (j + 1)]))
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton, List.append_assoc, List.cons_append, pathEdges_append_cons,
      pathEdges_flatMap_range x m k]

/-- The points of a path through at least two points are the points of its edges. -/
theorem pathSet_cons_append_eq (a b : E) (l : List E) :
    pathSet (a :: (l ++ [b])) = ⋃ e ∈ pathEdges (a :: (l ++ [b])), segment ℝ e.1 e.2 := by
  rcases l with _ | ⟨c, l⟩
  · exact pathSet_cons_cons_eq a b []
  · exact pathSet_cons_cons_eq a c (l ++ [b])

/-- **A cyclic chain of arcs is a simple polygon.** For `1 ≤ k` and `x k = x 0`, let the paths
`x j, m j, x (j + 1)` (`j < k`) run along the edges of simple polygons `L j` through distinct
points, with ends `x j` (`j < k`) distinct, any two of the paths meeting only in common ends. Then
the vertex list `x 0, m 0, x 1, m 1, …, x (k - 1), m (k - 1)` is a simple polygon (given at least
three vertices), and its set is the union of the paths. -/
theorem isSimplePolygon_flatMap_range {k : ℕ} (hk : 1 ≤ k) {x : ℕ → E} {m L : ℕ → List E}
    (hx0 : x k = x 0) (hL : ∀ j < k, IsSimplePolygon (L j))
    (hw : ∀ j < k, ∀ e ∈ pathEdges (x j :: (m j ++ [x (j + 1)])), e ∈ cycleEdges (L j))
    (hn : ∀ j < k, (x j :: (m j ++ [x (j + 1)])).Nodup)
    (hxL : ∀ j < k, x j ∈ L j ∧ x (j + 1) ∈ L j)
    (hxinj : ∀ i < k, ∀ i' < k, x i = x i' → i = i')
    (hI : ∀ j < k, ∀ j' < k, j ≠ j' →
      pathSet (x j :: (m j ++ [x (j + 1)])) ∩ pathSet (x j' :: (m j' ++ [x (j' + 1)])) ⊆
        ({x j, x (j + 1)} : Set E) ∩ {x j', x (j' + 1)})
    (h3 : 3 ≤ ((List.range k).flatMap fun j => x j :: m j).length) :
    IsSimplePolygon ((List.range k).flatMap fun j => x j :: m j) ∧
      polygonSet ((List.range k).flatMap fun j => x j :: m j) =
        ⋃ j ∈ Finset.range k, pathSet (x j :: (m j ++ [x (j + 1)])) := by
  set W : ℕ → List E := fun j => x j :: (m j ++ [x (j + 1)]) with hW
  set poly := (List.range k).flatMap fun j => x j :: m j with hpoly
  obtain ⟨rest, hrest⟩ : ∃ rest, poly = x 0 :: rest := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hpoly, List.range_succ_eq_map, List.flatMap_cons, List.cons_append]
    exact ⟨_, rfl⟩
  have hcyc : cycleEdges poly = (List.range k).flatMap fun j => pathEdges (W j) := by
    have h : cycleEdges poly = pathEdges (poly ++ [x k]) := by
      rw [hrest, cycleEdges_cons, hx0, List.cons_append]
    rw [h, hpoly, pathEdges_flatMap_range]
  have hmem : ∀ e, e ∈ cycleEdges poly ↔ ∃ j < k, e ∈ pathEdges (W j) := fun e => by
    rw [hcyc, List.mem_flatMap]
    simp only [List.mem_range]
  have hpre : ∀ j < k, ((x j :: m j) ++ [x (j + 1)]).Nodup := fun j hj => hn j hj
  refine ⟨⟨h3, ?_, ?_⟩, ?_⟩
  · rw [hpoly, List.nodup_flatMap]
    refine ⟨fun j hj => (hpre j (List.mem_range.1 hj)).sublist (List.sublist_append_left _ _),
      List.nodup_range.pairwise_of_forall_ne fun j hj j' hj' hne v hv hv' => ?_⟩
    rw [List.mem_range] at hj hj'
    have hvI := hI j hj j' hj' hne ⟨mem_pathSet_of_mem (List.mem_append_left [x (j + 1)] hv),
      mem_pathSet_of_mem (List.mem_append_left [x (j' + 1)] hv')⟩
    have hv₁ : v ≠ x (j + 1) :=
      (List.nodup_append.1 (hpre j hj)).2.2 v hv _ (List.mem_singleton_self _)
    have hv₂ : v ≠ x (j' + 1) :=
      (List.nodup_append.1 (hpre j' hj')).2.2 v hv' _ (List.mem_singleton_self _)
    have h₁ : v = x j := hvI.1.resolve_right hv₁
    have h₂ : v = x j' := hvI.2.resolve_right hv₂
    exact hne (hxinj j hj j' hj' (h₁.symm.trans h₂))
  · intro e he f hf hef
    obtain ⟨j, hj, hej⟩ := (hmem e).1 he
    obtain ⟨j', hj', hfj⟩ := (hmem f).1 hf
    by_cases hjj : j = j'
    · subst hjj
      exact (hL j hj).segment_inter_subset e (hw j hj e hej) f (hw j hj f hfj) hef
    · intro q ⟨hqe, hqf⟩
      have hq := hI j hj j' hj' hjj ⟨segment_subset_pathSet hej hqe, segment_subset_pathSet hfj hqf⟩
      have hqL : q ∈ L j := by
        rcases hq.1 with rfl | rfl
        · exact (hxL j hj).1
        · exact (hxL j hj).2
      have hqL' : q ∈ L j' := by
        rcases hq.2 with rfl | rfl
        · exact (hxL j' hj').1
        · exact (hxL j' hj').2
      exact ⟨(hL j hj).eq_or_eq_of_mem_segment hqL (hw j hj e hej) hqe,
        (hL j' hj').eq_or_eq_of_mem_segment hqL' (hw j' hj' f hfj) hqf⟩
  · have hne : poly ≠ [] := by rw [hrest]; exact List.cons_ne_nil _ _
    rw [polygonSet_eq_biUnion hne]
    ext z
    simp only [mem_iUnion, hmem, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨e, ⟨j, hj, he⟩, hz⟩
      refine ⟨j, hj, ?_⟩
      rw [pathSet_cons_append_eq]
      exact mem_iUnion₂.2 ⟨e, he, hz⟩
    · rintro ⟨j, hj, hz⟩
      rw [pathSet_cons_append_eq] at hz
      obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
      exact ⟨e, ⟨j, hj, he⟩, hze⟩

end Chain

/-! ### Petal arcs outside a small box -/

section PetalArc

/-- **A simple polygon through the centre of a small box** (`IsSimplePolygon.eventually_rim` in
the coordinates of an affine chart `e`). For every small `ρ > 0`, a simple polygon through `p`
meets the box `e⁻¹' closedBall (e p) ρ` in two segments from `p` to the points `c`, `a` where it
crosses the box boundary, and outside the open box it is the path `c, M, a`, along the edges of the
simple polygon `p, c, M, a`. -/
theorem IsSimplePolygon.eventually_box_arc {l : List (Fin 3 → ℝ)} (h : IsSimplePolygon l)
    {p : Fin 3 → ℝ} (hp : p ∈ polygonSet l) (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (c a : Fin 3 → ℝ) (M : List (Fin 3 → ℝ)),
      polygonSet l ∩ e ⁻¹' closedBall (e p) ρ = segment ℝ p c ∪ segment ℝ p a ∧
      polygonSet l \ e ⁻¹' ball (e p) ρ = pathSet (c :: (M ++ [a])) ∧
      polygonSet l ∩ e ⁻¹' sphere (e p) ρ = {c, a} ∧
      IsSimplePolygon (p :: c :: (M ++ [a])) := by
  obtain ⟨l', hl', hset, hpl', -⟩ := h.exists_insert hp
  obtain ⟨r, hr⟩ := exists_isRotated_cons hpl'
  have hl₀ : IsSimplePolygon (p :: r) := hl'.of_isRotated hr
  have hset₀ : polygonSet (p :: r) = polygonSet l := (polygonSet_eq_of_isRotated hr).symm.trans hset
  obtain ⟨c, t, rfl⟩ : ∃ c t, r = c :: t := by
    rcases r with _ | ⟨c, t⟩
    · have := hl₀.three_le_length; simp at this
    · exact ⟨c, t, rfl⟩
  obtain ⟨m, a, rfl⟩ : ∃ m a, t = m ++ [a] := by
    rcases List.eq_nil_or_concat t with ht | ⟨m, a, ht⟩
    · subst ht; have := hl₀.three_le_length; simp at this
    · exact ⟨m, a, by rw [ht, List.concat_eq_append]⟩
  set f : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) := e.toAffineEquiv.toAffineMap with hf
  set g : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) := e.symm.toAffineEquiv.toAffineMap with hg
  have hfe : (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = e := rfl
  have hge : (g : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = e.symm := rfl
  have hl₂ : IsSimplePolygon (e p :: e c :: (m.map e ++ [e a])) := by
    have := hl₀.map_of_injOn f (e.injective.injOn)
    simpa only [hfe, List.map_cons, List.map_append, List.map_nil] using this
  have hset₂ : polygonSet (e p :: e c :: (m.map e ++ [e a])) = e '' polygonSet l := by
    rw [← hset₀]
    have := polygonSet_map f (p :: c :: (m ++ [a]))
    simpa only [hfe, List.map_cons, List.map_append, List.map_nil] using this
  have hpre : ∀ A : Set (Fin 3 → ℝ), e ⁻¹' A = e.symm '' A := fun A =>
    (e.symm.image_eq_preimage_symm A).symm
  have hlA : ∀ A : Set (Fin 3 → ℝ), polygonSet l ∩ e ⁻¹' A =
      e ⁻¹' (polygonSet (e p :: e c :: (m.map e ++ [e a])) ∩ A) := fun A => by
    rw [hset₂, preimage_inter, e.injective.preimage_image]
  have hlD : ∀ A : Set (Fin 3 → ℝ), polygonSet l \ e ⁻¹' A =
      e ⁻¹' (polygonSet (e p :: e c :: (m.map e ++ [e a])) \ A) := fun A => by
    rw [hset₂, preimage_sdiff, e.injective.preimage_image]
  have hseg : ∀ u v : Fin 3 → ℝ, e ⁻¹' segment ℝ (e u) v = segment ℝ u (e.symm v) := by
    intro u v
    rw [hpre, ← hge, image_segment, hge, ContinuousAffineEquiv.symm_apply_apply]
  have hm : List.map (⇑e.symm) (List.map (⇑e) m) = m := by simp [List.map_map, Function.comp_def]
  filter_upwards [hl₂.eventually_rim] with ρ ⟨h1, h2, h3, h4⟩
  set c₂ := AffineMap.lineMap (e p) (e c) (ρ / dist (e p) (e c))
  set a₂ := AffineMap.lineMap (e p) (e a) (ρ / dist (e p) (e a))
  refine ⟨e.symm c₂, e.symm a₂, c :: (m ++ [a]), ?_, ?_, ?_, ?_⟩
  · rw [hlA, h1, preimage_union, hseg, hseg]
  · rw [hlD, h2, hpre, ← hge, ← pathSet_map g, hge]
    simp only [List.map_cons, List.map_append, List.map_nil,
      ContinuousAffineEquiv.symm_apply_apply, List.cons_append, List.append_assoc, hm,
      List.nil_append]
  · rw [hlA, h3, hpre, image_pair]
  · have := h4.map_of_injOn g (e.symm.injective.injOn)
    simpa only [hge, List.map_cons, List.map_append, List.map_nil,
      ContinuousAffineEquiv.symm_apply_apply, List.cons_append, List.append_assoc, hm,
      List.nil_append] using this

end PetalArc

end FCT.Geometry
