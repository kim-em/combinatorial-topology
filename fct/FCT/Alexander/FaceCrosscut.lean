module

public import FCT.Alexander.WalledSlice

/-!
# Crosscuts of a square from a polygon crossing its boundary

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10).
At the faces of the flat box, the excised sphere's slice polygons cross the boundary square of the
face, and the parts inside the face are the crosscuts along which the face is cut into the mixed
caps (`PLHomeo.exists_level_regions_of_crosscuts`, `FCT.Alexander.Crosscut`). This file extracts
these crosscuts from a simple polygon, in the plane.

Let `l` be a simple polygon in `ℝᵐ` (sup norm) and `B = closedBall z ρ`, with boundary
`sphere z ρ` and open part `ball z ρ`.

* **Cyclic vertices** (`cyclicVertex_congr`, `IsSimplePolygon.modEq_of_cyclicVertex_eq`,
  `cyclicVertex_edge_mem`): the vertex function `k ↦ cyclicVertex l k` is periodic, injective
  mod the length, and consecutive vertices are edges.
* **Edges inside or outside** (`IsSimplePolygon.openSegment_subset_or_subset`): if every point of
  the polygon on the sphere is a vertex, the open part of every edge lies in the open ball or
  outside the closed ball.
* **Entries and exits** (`IsSimplePolygon.rim_vertex_cases`): if moreover every point of the
  polygon on the sphere is a limit of points of the polygon inside and of points outside, then at a
  vertex on the sphere exactly one of the two edges is inside.
* **Runs** (`IsSimplePolygon.exists_run`): from a vertex on the sphere whose outgoing edge is
  inside, the polygon runs through vertices of the open ball to the next vertex on the sphere,
  before coming back.
* **Crosscuts** (`IsSimplePolygon.exists_crosscuts_closedBall`): if the polygon meets the sphere
  in finitely many points, each a limit of points inside and of points outside, and does not lie
  in the open ball, then `l ∩ B` is the union of finitely many pairwise disjoint crosscuts of `B`
  rel. the sphere, each along a simple polygon with the same set as `l`. The points on the sphere
  are first made vertices (`IsSimplePolygon.exists_insert`, `FCT.Alexander.DiskExcision`); the
  crosscuts are then the runs from the vertices on the sphere whose outgoing edge is inside. They
  are disjoint because two runs through a common vertex would make one start inside the other,
  and they cover because walking back along an inside edge reaches such a vertex.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

variable {m : ℕ}

/-! ### Cyclic vertices -/

section Cyclic

variable {l : List (Fin m → ℝ)}

theorem cyclicVertex_congr {a b : ℕ} (h : a ≡ b [MOD l.length]) :
    cyclicVertex l a = cyclicVertex l b := by
  unfold cyclicVertex
  rw [h]

theorem cyclicVertex_add_length (k : ℕ) : cyclicVertex l (k + l.length) = cyclicVertex l k :=
  cyclicVertex_congr (Nat.add_mod_right k l.length)

theorem cyclicVertex_mem (hl : l ≠ []) (k : ℕ) : cyclicVertex l k ∈ l := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  rw [← cyclicVertex_congr (Nat.mod_modEq k l.length), cyclicVertex_of_lt (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _

theorem IsSimplePolygon.modEq_of_cyclicVertex_eq (hl : IsSimplePolygon l) {a b : ℕ}
    (h : cyclicVertex l a = cyclicVertex l b) : a ≡ b [MOD l.length] := by
  have hpos : 0 < l.length := by have := hl.three_le_length; omega
  rw [← cyclicVertex_congr (Nat.mod_modEq a l.length),
    ← cyclicVertex_congr (Nat.mod_modEq b l.length)] at h
  exact hl.cyclicVertex_injOn (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h

theorem cyclicVertex_edge_mem (hl : l ≠ []) (k : ℕ) :
    (cyclicVertex l k, cyclicVertex l (k + 1)) ∈ cycleEdges l := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  refine (mem_cycleEdges_iff hl).2 ⟨k % l.length, Nat.mod_lt _ hpos, ?_⟩
  rw [cyclicVertex_congr (Nat.mod_modEq k l.length)]
  congr 1
  exact cyclicVertex_congr ((Nat.mod_modEq k l.length).add_right 1).symm

theorem IsSimplePolygon.cyclicVertex_ne_succ' (hl : IsSimplePolygon l) (k : ℕ) :
    cyclicVertex l k ≠ cyclicVertex l (k + 1) := by
  intro h
  have := hl.modEq_of_cyclicVertex_eq h
  have h3 := hl.three_le_length
  have h1 : k + 0 ≡ k + 1 [MOD l.length] := this
  have h2 := Nat.ModEq.add_left_cancel' k h1
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h2
  omega

end Cyclic

/-! ### Edges inside or outside a closed ball -/

section Ball

variable {l : List (Fin m → ℝ)} {z : Fin m → ℝ} {ρ : ℝ}

/-- **Each edge is inside or outside**: if every point of a simple polygon on the sphere is a
vertex, the open part of every edge lies in the open ball or outside the closed ball. -/
theorem IsSimplePolygon.openSegment_subset_or_subset (hl : IsSimplePolygon l)
    (hR : polygonSet l ∩ sphere z ρ ⊆ {x | x ∈ l}) (k : ℕ) :
    openSegment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ⊆ ball z ρ ∨
      openSegment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ⊆ (closedBall z ρ)ᶜ := by
  have hne := hl.cyclicVertex_ne_succ' k
  have he := cyclicVertex_edge_mem hl.ne_nil k
  refine (convex_openSegment _ _).isPreconnected.subset_or_subset isOpen_ball
    isClosed_closedBall.isOpen_compl
    (Set.disjoint_left.2 fun x hx hx' => hx' (ball_subset_closedBall hx)) fun q hq => ?_
  rcases lt_trichotomy (dist q z) ρ with h | h | h
  · exact Or.inl h
  · exfalso
    have hqv : q ∈ l := hR ⟨segment_subset_polygonSet he (openSegment_subset_segment _ _ _ hq), h⟩
    rcases hl.eq_or_eq_of_mem_segment hqv he (openSegment_subset_segment _ _ _ hq) with e | e
    · rw [e] at hq
      exact hne (left_mem_openSegment_iff.1 hq)
    · rw [e] at hq
      exact hne (right_mem_openSegment_iff.1 hq)
  · exact Or.inr fun h' => (not_le.2 h) h'

/-- An edge whose open part is inside lies in the closed ball. -/
theorem segment_subset_closedBall_of_openSegment {a b : Fin m → ℝ}
    (h : openSegment ℝ a b ⊆ ball z ρ) : segment ℝ a b ⊆ closedBall z ρ := by
  rw [← closure_openSegment]
  exact (closure_mono h).trans (closure_ball_subset_closedBall)

/-- An edge whose open part is outside misses the open ball. -/
theorem segment_inter_ball_of_openSegment {a b : Fin m → ℝ}
    (h : openSegment ℝ a b ⊆ (closedBall z ρ)ᶜ) : segment ℝ a b ∩ ball z ρ = ∅ := by
  rw [← closure_openSegment]
  have : closure (openSegment ℝ a b) ⊆ (ball z ρ)ᶜ :=
    closure_minimal (h.trans (compl_subset_compl.2 ball_subset_closedBall)) isOpen_ball.isClosed_compl
  exact Set.eq_empty_of_forall_notMem fun x hx => this hx.1 hx.2

/-- The open part of an edge is not both inside and outside. -/
theorem not_openSegment_subset_and {a b : Fin m → ℝ}
    (h₁ : openSegment ℝ a b ⊆ ball z ρ) (h₂ : openSegment ℝ a b ⊆ (closedBall z ρ)ᶜ) : False :=
  h₂ (midpoint_mem_openSegment a b) (ball_subset_closedBall (h₁ (midpoint_mem_openSegment a b)))


/-- A vertex `v k` in the closure of the points of the polygon in `X` lies on an edge at `v k`
(the edge `k` or the edge `k + n - 1` before it) meeting `X`. -/
theorem IsSimplePolygon.exists_edge_of_mem_closure (hl : IsSimplePolygon l) {X : Set (Fin m → ℝ)}
    {k : ℕ} (hk : cyclicVertex l k ∈ closure (polygonSet l ∩ X)) :
    (segment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ∩ X).Nonempty ∨
      (segment ℝ (cyclicVertex l (k + l.length - 1))
        (cyclicVertex l (k + l.length - 1 + 1)) ∩ X).Nonempty := by
  have h3 := hl.three_le_length
  rw [polygonSet_eq_iUnion hl.ne_nil, iUnion₂_inter] at hk
  have hcl := (Finset.finite_toSet (Finset.range l.length)).closure_biUnion
    (fun j => segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ∩ X)
  simp only [Finset.mem_coe] at hcl
  rw [hcl] at hk
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hk
  have hseg : IsClosed (segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1))) := by
    rw [← closure_openSegment]; exact isClosed_closure
  have hkj : cyclicVertex l k ∈ segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) :=
    closure_minimal inter_subset_left hseg hj
  have hne : (segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ∩ X).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hj
    exact hj
  rcases hl.eq_or_eq_of_mem_segment (cyclicVertex_mem hl.ne_nil k)
    (cyclicVertex_edge_mem hl.ne_nil j) hkj with e | e
  · have hm := hl.modEq_of_cyclicVertex_eq e
    left
    rwa [cyclicVertex_congr hm, cyclicVertex_congr (hm.add_right 1)]
  · have hm := hl.modEq_of_cyclicVertex_eq e
    right
    have h1 : k + l.length - 1 + 1 ≡ j + 1 [MOD l.length] := by
      rw [show k + l.length - 1 + 1 = k + l.length by omega]
      exact (Nat.add_modEq_right).trans hm
    rwa [cyclicVertex_congr (Nat.ModEq.add_right_cancel' 1 h1), cyclicVertex_congr h1]

/-- **Entries and exits.** If every point of a simple polygon on the sphere is a vertex and a
limit of points of the polygon inside the open ball and of points outside the closed ball, then
at a vertex `v k` on the sphere exactly one of the two edges at `v k` is inside: either the edge
`k` out of `v k` (an entry) or the edge `k + n - 1` into `v k` (an exit). -/
theorem IsSimplePolygon.rim_vertex_cases (hl : IsSimplePolygon l)
    (hR : polygonSet l ∩ sphere z ρ ⊆ {x | x ∈ l})
    (hin : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l ∩ ball z ρ))
    (hout : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l \ closedBall z ρ))
    {k : ℕ} (hk : cyclicVertex l k ∈ sphere z ρ) :
    (openSegment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ⊆ ball z ρ ∧
      openSegment ℝ (cyclicVertex l (k + l.length - 1))
        (cyclicVertex l (k + l.length - 1 + 1)) ⊆ (closedBall z ρ)ᶜ) ∨
    (openSegment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ⊆ (closedBall z ρ)ᶜ ∧
      openSegment ℝ (cyclicVertex l (k + l.length - 1))
        (cyclicVertex l (k + l.length - 1 + 1)) ⊆ ball z ρ) := by
  have hkP : cyclicVertex l k ∈ polygonSet l ∩ sphere z ρ :=
    ⟨mem_polygonSet_of_mem (cyclicVertex_mem hl.ne_nil k), hk⟩
  -- an edge meeting the open ball is inside, one meeting the outside is outside
  have hI : ∀ j, (segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ∩ ball z ρ).Nonempty →
      openSegment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ⊆ ball z ρ := fun j hj =>
    (hl.openSegment_subset_or_subset hR j).resolve_right fun h => by
      rw [segment_inter_ball_of_openSegment h] at hj
      exact hj.ne_empty rfl
  have hO : ∀ j, (segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ∩
      (polygonSet l \ closedBall z ρ)).Nonempty →
      openSegment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ⊆ (closedBall z ρ)ᶜ := fun j hj =>
    (hl.openSegment_subset_or_subset hR j).resolve_left fun h => by
      obtain ⟨x, hx, -, hx'⟩ := hj
      exact hx' (segment_subset_closedBall_of_openSegment h hx)
  have hin' := hin _ hkP
  have hout' := hout _ hkP
  rw [show polygonSet l ∩ ball z ρ = polygonSet l ∩ (polygonSet l ∩ ball z ρ) by
    rw [← inter_assoc, inter_self]] at hin'
  rw [show polygonSet l \ closedBall z ρ = polygonSet l ∩ (polygonSet l \ closedBall z ρ) by
    rw [inter_eq_right.2 sdiff_subset]] at hout'
  have hin'' := hl.exists_edge_of_mem_closure hin'
  have hout'' := hl.exists_edge_of_mem_closure hout'
  have hI' : ∀ j, (segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ∩
      (polygonSet l ∩ ball z ρ)).Nonempty →
      openSegment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ⊆ ball z ρ := fun j ⟨x, hx⟩ =>
    hI j ⟨x, hx.1, hx.2.2⟩
  rcases hin'' with h₁ | h₁ <;> rcases hout'' with h₂ | h₂
  · exact absurd (not_openSegment_subset_and (hI' _ h₁) (hO _ h₂)) id
  · exact Or.inl ⟨hI' _ h₁, hO _ h₂⟩
  · exact Or.inr ⟨hO _ h₂, hI' _ h₁⟩
  · exact absurd (not_openSegment_subset_and (hI' _ h₁) (hO _ h₂)) id

/-- An edge at a vertex inside the open ball is inside. -/
theorem IsSimplePolygon.openSegment_subset_ball_of_mem (hl : IsSimplePolygon l)
    (hR : polygonSet l ∩ sphere z ρ ⊆ {x | x ∈ l}) {k : ℕ}
    (hk : cyclicVertex l k ∈ ball z ρ ∨ cyclicVertex l (k + 1) ∈ ball z ρ) :
    openSegment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ⊆ ball z ρ :=
  (hl.openSegment_subset_or_subset hR k).resolve_right fun h => by
    have h' := segment_inter_ball_of_openSegment h
    rcases hk with hk | hk
    · exact (Set.eq_empty_iff_forall_notMem.1 h') _ ⟨left_mem_segment ℝ _ _, hk⟩
    · exact (Set.eq_empty_iff_forall_notMem.1 h') _ ⟨right_mem_segment ℝ _ _, hk⟩

/-- **The run from an entry.** From a vertex `v k` on the sphere whose outgoing edge is inside,
the polygon runs through vertices `v (k + i)`, `0 < i < s`, of the open ball to the vertex
`v (k + s)` on the sphere, with `1 ≤ s < n`; the edges of the run are inside, and the edge out of
`v (k + s)` is outside. -/
theorem IsSimplePolygon.exists_run (hl : IsSimplePolygon l)
    (hR : polygonSet l ∩ sphere z ρ ⊆ {x | x ∈ l})
    (hin : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l ∩ ball z ρ))
    (hout : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l \ closedBall z ρ))
    {k : ℕ} (hk : cyclicVertex l k ∈ sphere z ρ)
    (hkin : openSegment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ⊆ ball z ρ) :
    ∃ s, 1 ≤ s ∧ s < l.length ∧ (∀ i, 1 ≤ i → i < s → cyclicVertex l (k + i) ∈ ball z ρ) ∧
      cyclicVertex l (k + s) ∈ sphere z ρ ∧
      (∀ i < s, openSegment ℝ (cyclicVertex l (k + i)) (cyclicVertex l (k + i + 1)) ⊆ ball z ρ) ∧
      openSegment ℝ (cyclicVertex l (k + s)) (cyclicVertex l (k + s + 1)) ⊆ (closedBall z ρ)ᶜ := by
  classical
  have h3 := hl.three_le_length
  have hnb : ∀ j, cyclicVertex l j ∈ sphere z ρ → cyclicVertex l j ∉ ball z ρ := fun j hj hb =>
    (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hj)
  have hP : ∃ s, 1 ≤ s ∧ cyclicVertex l (k + s) ∉ ball z ρ :=
    ⟨l.length, by omega, by rw [cyclicVertex_add_length]; exact hnb k hk⟩
  set s := Nat.find hP with hsdef
  obtain ⟨hs1, hsb⟩ := Nat.find_spec hP
  have hinner : ∀ i, 1 ≤ i → i < s → cyclicVertex l (k + i) ∈ ball z ρ := fun i hi1 his => by
    by_contra h
    exact Nat.find_min hP his ⟨hi1, h⟩
  have hIn : ∀ i < s, openSegment ℝ (cyclicVertex l (k + i)) (cyclicVertex l (k + i + 1)) ⊆
      ball z ρ := fun i his => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using hkin
    · exact hl.openSegment_subset_ball_of_mem hR (Or.inl (hinner i hi his))
  have hlast := hIn (s - 1) (by omega)
  rw [show k + (s - 1) + 1 = k + s by omega] at hlast
  have hsS : cyclicVertex l (k + s) ∈ sphere z ρ := by
    have := segment_subset_closedBall_of_openSegment hlast (right_mem_segment ℝ _ _)
    exact mem_sphere.2 (le_antisymm (mem_closedBall.1 this) (not_lt.1 fun h => hsb (mem_ball.2 h)))
  have hsn : s ≤ l.length := Nat.find_min' hP ⟨by omega, by
    rw [cyclicVertex_add_length]; exact hnb k hk⟩
  have hsn' : s < l.length := by
    refine lt_of_le_of_ne hsn fun e => ?_
    have h' := hIn (l.length - 1) (by omega)
    rw [show k + (l.length - 1) = k + l.length - 1 by omega] at h'
    rcases hl.rim_vertex_cases hR hin hout hk with ⟨-, h₂⟩ | ⟨h₁, -⟩
    · exact not_openSegment_subset_and h' h₂
    · exact not_openSegment_subset_and hkin h₁
  refine ⟨s, hs1, hsn', hinner, hsS, hIn, ?_⟩
  rcases hl.rim_vertex_cases hR hin hout hsS with ⟨-, h₂⟩ | ⟨h₁, -⟩
  · exfalso
    have e₁ : cyclicVertex l (k + s + l.length - 1) = cyclicVertex l (k + (s - 1)) := by
      rw [show k + s + l.length - 1 = k + (s - 1) + l.length by omega, cyclicVertex_add_length]
    have e₂ : cyclicVertex l (k + s + l.length - 1 + 1) = cyclicVertex l (k + s) := by
      rw [show k + s + l.length - 1 + 1 = k + s + l.length by omega, cyclicVertex_add_length]
    rw [e₁, e₂] at h₂
    exact not_openSegment_subset_and hlast h₂
  · exact h₁

/-- The path of a run, as a mapped range. -/
theorem run_path_eq (k s : ℕ) (hs : 1 ≤ s) :
    cyclicVertex l k :: ((List.range (s - 1)).map (fun i => cyclicVertex l (k + (i + 1))) ++
      [cyclicVertex l (k + s)]) = (List.range (s + 1)).map (fun i => cyclicVertex l (k + i)) := by
  rw [show s + 1 = s - 1 + 2 by omega, map_range_eq_cons_append, show s - 1 + 1 = s by omega]
  rfl

/-- The vertices of a run are distinct. -/
theorem IsSimplePolygon.nodup_run (hl : IsSimplePolygon l) (k : ℕ) {s : ℕ} (hs : s < l.length) :
    ((List.range (s + 1)).map (fun i => cyclicVertex l (k + i))).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  have := Nat.ModEq.add_left_cancel' k (hl.modEq_of_cyclicVertex_eq e)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- A point on a run lies on one of its edges. -/
theorem mem_edge_of_mem_run {k s : ℕ} (hs : 1 ≤ s) {q : Fin m → ℝ}
    (hq : q ∈ pathSet ((List.range (s + 1)).map (fun i => cyclicVertex l (k + i)))) :
    ∃ i < s, q ∈ segment ℝ (cyclicVertex l (k + i)) (cyclicVertex l (k + i + 1)) := by
  rw [show s + 1 = s - 1 + 2 by omega] at hq
  obtain ⟨i, hi, hq⟩ := mem_pathSet_map_range hq
  exact ⟨i, by omega, hq⟩

/-- **A run is a crosscut** of the closed ball rel. the sphere, along the polygon. -/
theorem IsSimplePolygon.isCrosscut_run (hl : IsSimplePolygon l) {k s : ℕ} (hs1 : 1 ≤ s)
    (hsn : s < l.length) (hk : cyclicVertex l k ∈ sphere z ρ)
    (hinner : ∀ i, 1 ≤ i → i < s → cyclicVertex l (k + i) ∈ ball z ρ)
    (hsS : cyclicVertex l (k + s) ∈ sphere z ρ)
    (hIn : ∀ i < s, openSegment ℝ (cyclicVertex l (k + i)) (cyclicVertex l (k + i + 1)) ⊆
      ball z ρ) :
    IsCrosscut l (sphere z ρ) (closedBall z ρ) (cyclicVertex l k) (cyclicVertex l (k + s))
      ((List.range (s - 1)).map (fun i => cyclicVertex l (k + (i + 1)))) := by
  have hp := run_path_eq (l := l) k s hs1
  have hball_sphere : ∀ q, q ∈ ball z ρ → q ∉ sphere z ρ := fun q hb hs =>
    (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hs)
  refine ⟨hl, fun e he => ?_, hp ▸ hl.nodup_run k hsn, cyclicVertex_mem hl.ne_nil k,
    cyclicVertex_mem hl.ne_nil _, fun q hq => ?_, ?_⟩
  · rw [hp, pathEdges_map_range] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact cyclicVertex_edge_mem hl.ne_nil (k + i)
  · rw [hp] at hq
    obtain ⟨i, hi, hq⟩ := mem_edge_of_mem_run hs1 hq
    exact segment_subset_closedBall_of_openSegment (hIn i hi) hq
  · rw [hp]
    refine Subset.antisymm (fun q ⟨hq, hqS⟩ => ?_) ?_
    · obtain ⟨i, hi, hq⟩ := mem_edge_of_mem_run hs1 hq
      rw [← insert_endpoints_openSegment] at hq
      rcases hq with rfl | rfl | hq
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact Or.inl rfl
        · exact absurd hqS (hball_sphere _ (hinner i hi0 hi))
      · rcases lt_or_eq_of_le (show i + 1 ≤ s by omega) with h | h
        · exact absurd hqS (hball_sphere _ (hinner (i + 1) (by omega) h))
        · exact Or.inr (by rw [← h]; rfl)
      · exact absurd hqS (hball_sphere _ (hIn i hi hq))
    · rintro q (rfl | rfl)
      · exact ⟨mem_pathSet_of_mem (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), by simp⟩), hk⟩
      · exact ⟨mem_pathSet_of_mem (List.mem_map.2 ⟨s, List.mem_range.2 (by omega), rfl⟩), hsS⟩

/-- **A run does not pass through another entry**: if the vertex `v (k₀ + c)` of the run of
length `s₀` from `v k₀` is a vertex `v k₁` on the sphere whose outgoing edge is inside, then
`c = 0`. -/
theorem IsSimplePolygon.eq_zero_of_run (hl : IsSimplePolygon l) {k₀ s₀ k₁ c : ℕ}
    (hk₁ : cyclicVertex l k₁ ∈ sphere z ρ)
    (hk₁in : openSegment ℝ (cyclicVertex l k₁) (cyclicVertex l (k₁ + 1)) ⊆ ball z ρ)
    (hinner : ∀ i, 1 ≤ i → i < s₀ → cyclicVertex l (k₀ + i) ∈ ball z ρ)
    (hout : openSegment ℝ (cyclicVertex l (k₀ + s₀)) (cyclicVertex l (k₀ + s₀ + 1)) ⊆
      (closedBall z ρ)ᶜ) (hc : c ≤ s₀) (e : cyclicVertex l (k₀ + c) = cyclicVertex l k₁) :
    c = 0 := by
  rcases Nat.eq_zero_or_pos c with h | h
  · exact h
  · exfalso
    rcases lt_or_eq_of_le hc with hc' | rfl
    · have := hinner c h hc'
      rw [e] at this
      exact (ne_of_lt (mem_ball.1 this)) (mem_sphere.1 hk₁)
    · have hm := hl.modEq_of_cyclicVertex_eq e
      rw [e, cyclicVertex_congr (hm.add_right 1)] at hout
      exact not_openSegment_subset_and hk₁in hout

/-- **Runs from different entries are disjoint.** -/
theorem IsSimplePolygon.disjoint_run (hl : IsSimplePolygon l) {k₀ s₀ k₁ s₁ : ℕ}
    (hk₀n : k₀ < l.length) (hk₁n : k₁ < l.length) (hne : k₀ ≠ k₁) (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁)
    (hk₀ : cyclicVertex l k₀ ∈ sphere z ρ)
    (hk₀in : openSegment ℝ (cyclicVertex l k₀) (cyclicVertex l (k₀ + 1)) ⊆ ball z ρ)
    (hinner₀ : ∀ i, 1 ≤ i → i < s₀ → cyclicVertex l (k₀ + i) ∈ ball z ρ)
    (hout₀ : openSegment ℝ (cyclicVertex l (k₀ + s₀)) (cyclicVertex l (k₀ + s₀ + 1)) ⊆
      (closedBall z ρ)ᶜ)
    (hk₁ : cyclicVertex l k₁ ∈ sphere z ρ)
    (hk₁in : openSegment ℝ (cyclicVertex l k₁) (cyclicVertex l (k₁ + 1)) ⊆ ball z ρ)
    (hinner₁ : ∀ i, 1 ≤ i → i < s₁ → cyclicVertex l (k₁ + i) ∈ ball z ρ)
    (hout₁ : openSegment ℝ (cyclicVertex l (k₁ + s₁)) (cyclicVertex l (k₁ + s₁ + 1)) ⊆
      (closedBall z ρ)ᶜ) :
    Disjoint (pathSet ((List.range (s₀ + 1)).map (fun i => cyclicVertex l (k₀ + i))))
      (pathSet ((List.range (s₁ + 1)).map (fun i => cyclicVertex l (k₁ + i)))) := by
  refine Set.disjoint_left.2 fun q hq₀ hq₁ => ?_
  obtain ⟨i, hi, hq₀⟩ := mem_edge_of_mem_run hs₀ hq₀
  obtain ⟨i', hi', hq₁⟩ := mem_edge_of_mem_run hs₁ hq₁
  -- a common vertex of the two runs
  obtain ⟨a, ha, b, hb, e⟩ : ∃ a ≤ s₀, ∃ b ≤ s₁,
      cyclicVertex l (k₀ + a) = cyclicVertex l (k₁ + b) := by
    by_cases hE : cyclicVertex l (k₀ + i) = cyclicVertex l (k₁ + i')
    · exact ⟨i, by omega, i', by omega, hE⟩
    · have hsub := hl.segment_inter_subset _ (cyclicVertex_edge_mem hl.ne_nil (k₀ + i)) _
        (cyclicVertex_edge_mem hl.ne_nil (k₁ + i')) (fun h => hE (Prod.mk.inj h).1) ⟨hq₀, hq₁⟩
      obtain ⟨h₁, h₂⟩ := hsub
      rcases h₁ with rfl | h₁ <;> rcases h₂ with h₂ | h₂
      · exact ⟨i, by omega, i', by omega, h₂⟩
      · exact ⟨i, by omega, i' + 1, by omega, h₂⟩
      · exact ⟨i + 1, by omega, i', by omega, (mem_singleton_iff.1 h₁).symm.trans h₂⟩
      · exact ⟨i + 1, by omega, i' + 1, by omega, (mem_singleton_iff.1 h₁).symm.trans h₂⟩
  have hm := hl.modEq_of_cyclicVertex_eq e
  have hkk : k₀ ≡ k₁ [MOD l.length] → False := fun h => by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk₀n, Nat.mod_eq_of_lt hk₁n] at h
    exact hne h
  rcases le_total b a with hba | hab
  · have h' : k₀ + (a - b) + b ≡ k₁ + b [MOD l.length] := by
      rwa [show k₀ + (a - b) + b = k₀ + a by omega]
    have e' := cyclicVertex_congr (Nat.ModEq.add_right_cancel' b h')
    have := hl.eq_zero_of_run hk₁ hk₁in hinner₀ hout₀ (by omega) e'
    rw [this, add_zero] at e'
    exact hkk (hl.modEq_of_cyclicVertex_eq e')
  · have h' : k₁ + (b - a) + a ≡ k₀ + a [MOD l.length] := by
      rw [show k₁ + (b - a) + a = k₁ + b by omega]
      exact hm.symm
    have e' := cyclicVertex_congr (Nat.ModEq.add_right_cancel' a h')
    have := hl.eq_zero_of_run hk₀ hk₀in hinner₁ hout₁ (by omega) e'
    rw [this, add_zero] at e'
    exact hkk (hl.modEq_of_cyclicVertex_eq e').symm

/-- **Walking back to an entry.** If every point of a simple polygon on the sphere is a vertex and
a limit of points of the polygon inside and outside, and the polygon does not lie in the open
ball, then every point of the polygon in the closed ball lies on an inside edge `k₀ + t` reached
from an entry `v k₀` (`k₀ < n`) through vertices of the open ball. -/
theorem IsSimplePolygon.exists_entry (hl : IsSimplePolygon l)
    (hR : polygonSet l ∩ sphere z ρ ⊆ {x | x ∈ l})
    (hin : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l ∩ ball z ρ))
    (hout : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l \ closedBall z ρ))
    (hnot : ¬ polygonSet l ⊆ ball z ρ) {q : Fin m → ℝ} (hq : q ∈ polygonSet l)
    (hqB : q ∈ closedBall z ρ) :
    ∃ k₀ < l.length, cyclicVertex l k₀ ∈ sphere z ρ ∧
      openSegment ℝ (cyclicVertex l k₀) (cyclicVertex l (k₀ + 1)) ⊆ ball z ρ ∧
      ∃ t, (∀ i, 1 ≤ i → i ≤ t → cyclicVertex l (k₀ + i) ∈ ball z ρ) ∧
        q ∈ segment ℝ (cyclicVertex l (k₀ + t)) (cyclicVertex l (k₀ + t + 1)) := by
  classical
  have h3 := hl.three_le_length
  have hpos : 0 < l.length := by omega
  set n := l.length with hn
  -- an inside edge through `q`
  obtain ⟨j, hjn, hjI, hqj⟩ : ∃ j < n,
      openSegment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) ⊆ ball z ρ ∧
      q ∈ segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) := by
    have hq' := hq
    rw [polygonSet_eq_iUnion hl.ne_nil] at hq'
    obtain ⟨j₀, hj₀, hqj₀⟩ := mem_iUnion₂.1 hq'
    rcases hl.openSegment_subset_or_subset hR j₀ with h | h
    · exact ⟨j₀, Finset.mem_range.1 hj₀, h, hqj₀⟩
    · have hqb : q ∉ ball z ρ := fun hb =>
        (Set.eq_empty_iff_forall_notMem.1 (segment_inter_ball_of_openSegment h)) q ⟨hqj₀, hb⟩
      have hqS : q ∈ sphere z ρ :=
        mem_sphere.2 (le_antisymm (mem_closedBall.1 hqB) (not_lt.1 fun h' => hqb (mem_ball.2 h')))
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hR ⟨hq, hqS⟩)
      rw [← cyclicVertex_of_lt hk] at hqS ⊢
      rcases hl.rim_vertex_cases hR hin hout hqS with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact ⟨k, hk, h₁, left_mem_segment ℝ _ _⟩
      · refine ⟨(k + n - 1) % n, Nat.mod_lt _ hpos, ?_, ?_⟩
        · rwa [cyclicVertex_congr (Nat.mod_modEq _ _),
            cyclicVertex_congr ((Nat.mod_modEq (k + n - 1) n).add_right 1)]
        · rw [cyclicVertex_congr (Nat.mod_modEq _ _),
            cyclicVertex_congr ((Nat.mod_modEq (k + n - 1) n).add_right 1),
            show k + n - 1 + 1 = k + n by omega, cyclicVertex_add_length]
          exact right_mem_segment ℝ _ _
  -- walking back from the edge `j` to a vertex off the open ball
  have hex : ∃ t, t ≤ n ∧ cyclicVertex l (j + n - t) ∉ ball z ρ := by
    by_contra hall
    push Not at hall
    have hv : ∀ u, cyclicVertex l u ∈ ball z ρ := fun u => by
      rw [← cyclicVertex_congr (Nat.mod_modEq u n)]
      have hu := Nat.mod_lt u hpos
      rcases le_total j (u % n) with h | h
      · have := hall (j + n - u % n) (by omega)
        rwa [show j + n - (j + n - u % n) = u % n by omega] at this
      · have := hall (j - u % n) (by omega)
        rwa [show j + n - (j - u % n) = u % n + n by omega, cyclicVertex_add_length] at this
    refine hnot fun x hx => ?_
    rw [polygonSet_eq_iUnion hl.ne_nil] at hx
    obtain ⟨k, -, hxk⟩ := mem_iUnion₂.1 hx
    rw [← insert_endpoints_openSegment] at hxk
    rcases hxk with rfl | rfl | hxk
    · exact hv k
    · exact hv (k + 1)
    · exact hl.openSegment_subset_ball_of_mem hR (Or.inl (hv k)) hxk
  set t := Nat.find hex with htdef
  obtain ⟨htn, ht⟩ := Nat.find_spec hex
  have htmin : ∀ t' < t, cyclicVertex l (j + n - t') ∈ ball z ρ := fun t' h => by
    by_contra h'
    exact Nat.find_min hex h ⟨by omega, h'⟩
  set k₀ := j + n - t with hk₀
  have hball : ∀ i, 1 ≤ i → i ≤ t → cyclicVertex l (k₀ + i) ∈ ball z ρ := fun i hi1 hit => by
    have := htmin (t - i) (by omega)
    rwa [show j + n - (t - i) = k₀ + i by omega] at this
  have hkt : k₀ + t = j + n := by omega
  have hIt : openSegment ℝ (cyclicVertex l (k₀ + t)) (cyclicVertex l (k₀ + t + 1)) ⊆ ball z ρ := by
    rw [hkt, cyclicVertex_add_length, show j + n + 1 = j + 1 + n by omega,
      cyclicVertex_add_length]
    exact hjI
  have hI0 : openSegment ℝ (cyclicVertex l k₀) (cyclicVertex l (k₀ + 1)) ⊆ ball z ρ := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · simpa [h0] using hIt
    · exact hl.openSegment_subset_ball_of_mem hR (Or.inr (hball 1 le_rfl h0))
  have hk₀S : cyclicVertex l k₀ ∈ sphere z ρ := by
    have := segment_subset_closedBall_of_openSegment hI0 (left_mem_segment ℝ _ _)
    exact mem_sphere.2 (le_antisymm (mem_closedBall.1 this) (not_lt.1 fun h => ht (mem_ball.2 h)))
  have hmod : ∀ i, cyclicVertex l (k₀ % n + i) = cyclicVertex l (k₀ + i) := fun i =>
    cyclicVertex_congr ((Nat.mod_modEq k₀ n).add_right i)
  refine ⟨k₀ % n, Nat.mod_lt _ hpos, ?_, ?_, t, fun i hi1 hit => ?_, ?_⟩
  · rw [← add_zero (k₀ % n), hmod, add_zero]; exact hk₀S
  · rw [← add_zero (k₀ % n), hmod, add_zero, add_assoc, hmod]; exact hI0
  · rw [hmod]; exact hball i hi1 hit
  · rw [hmod, add_assoc, hmod, ← add_assoc, hkt, cyclicVertex_add_length,
      show j + n + 1 = j + 1 + n by omega, cyclicVertex_add_length]
    exact hqj

/-- **The crosscuts of a closed ball from a polygon whose points on the sphere are vertices**: the
runs from the entries. -/
theorem IsSimplePolygon.exists_crosscuts_of_rim_subset (hl : IsSimplePolygon l)
    (hR : polygonSet l ∩ sphere z ρ ⊆ {x | x ∈ l})
    (hin : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l ∩ ball z ρ))
    (hout : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l \ closedBall z ρ))
    (hnot : ¬ polygonSet l ⊆ ball z ρ) :
    ∃ (s : Finset ℕ) (x y : ℕ → Fin m → ℝ) (M : ℕ → List (Fin m → ℝ)),
      (∀ i ∈ s, IsCrosscut l (sphere z ρ) (closedBall z ρ) (x i) (y i) (M i)) ∧
      (s : Set ℕ).PairwiseDisjoint (fun i => pathSet (x i :: (M i ++ [y i]))) ∧
      ⋃ i ∈ s, pathSet (x i :: (M i ++ [y i])) = polygonSet l ∩ closedBall z ρ := by
  classical
  set s := (Finset.range l.length).filter fun k => cyclicVertex l k ∈ sphere z ρ ∧
    openSegment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ⊆ ball z ρ with hsdef
  have hmem : ∀ k ∈ s, k < l.length ∧ cyclicVertex l k ∈ sphere z ρ ∧
      openSegment ℝ (cyclicVertex l k) (cyclicVertex l (k + 1)) ⊆ ball z ρ := fun k hk => by
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨hk.1, hk.2⟩
  have hrun := fun k (hk : k ∈ s) => hl.exists_run hR hin hout (hmem k hk).2.1 (hmem k hk).2.2
  choose! S hS1 hSn hSin hSS hSI hSO using hrun
  have hpath : ∀ k ∈ s, cyclicVertex l k :: ((List.range (S k - 1)).map
      (fun i => cyclicVertex l (k + (i + 1))) ++ [cyclicVertex l (k + S k)]) =
      (List.range (S k + 1)).map (fun i => cyclicVertex l (k + i)) := fun k hk =>
    run_path_eq k (S k) (hS1 k hk)
  refine ⟨s, fun k => cyclicVertex l k, fun k => cyclicVertex l (k + S k),
    fun k => (List.range (S k - 1)).map (fun i => cyclicVertex l (k + (i + 1))), fun k hk =>
    hl.isCrosscut_run (hS1 k hk) (hSn k hk) (hmem k hk).2.1 (hSin k hk) (hSS k hk) (hSI k hk),
    fun k hk k' hk' hne => ?_, ?_⟩
  · simp only [Function.onFun]
    rw [hpath k hk, hpath k' hk']
    exact hl.disjoint_run (hmem k hk).1 (hmem k' hk').1 hne (hS1 k hk) (hS1 k' hk')
      (hmem k hk).2.1 (hmem k hk).2.2 (hSin k hk) (hSO k hk)
      (hmem k' hk').2.1 (hmem k' hk').2.2 (hSin k' hk') (hSO k' hk')
  · refine Subset.antisymm (iUnion₂_subset fun k hk q hq => ?_) fun q ⟨hq, hqB⟩ => ?_
    · refine ⟨?_, (hl.isCrosscut_run (hS1 k hk) (hSn k hk) (hmem k hk).2.1 (hSin k hk)
        (hSS k hk) (hSI k hk)).subset hq⟩
      rw [hpath k hk] at hq
      obtain ⟨i, -, hq⟩ := mem_edge_of_mem_run (hS1 k hk) hq
      exact segment_subset_polygonSet (cyclicVertex_edge_mem hl.ne_nil (k + i)) hq
    · obtain ⟨k₀, hk₀n, hk₀S, hk₀I, t, hball, hqt⟩ := hl.exists_entry hR hin hout hnot hq hqB
      have hk₀ : k₀ ∈ s := by
        rw [hsdef, Finset.mem_filter, Finset.mem_range]
        exact ⟨hk₀n, hk₀S, hk₀I⟩
      have hts : t < S k₀ := by
        by_contra h
        have := hball (S k₀) (hS1 k₀ hk₀) (by omega)
        exact (ne_of_lt (mem_ball.1 this)) (mem_sphere.1 (hSS k₀ hk₀))
      refine mem_iUnion₂.2 ⟨k₀, hk₀, ?_⟩
      simp only
      rw [hpath k₀ hk₀]
      refine segment_subset_pathSet
        (e := (cyclicVertex l (k₀ + t), cyclicVertex l (k₀ + t + 1))) ?_ hqt
      rw [pathEdges_map_range]
      exact List.mem_map.2 ⟨t, List.mem_range.2 hts, rfl⟩

/-- **Making finitely many points of a simple polygon vertices.** -/
theorem IsSimplePolygon.exists_insert_finset (hl : IsSimplePolygon l) (F : Finset (Fin m → ℝ))
    (hF : (F : Set (Fin m → ℝ)) ⊆ polygonSet l) :
    ∃ l', IsSimplePolygon l' ∧ polygonSet l' = polygonSet l ∧ ∀ y ∈ F, y ∈ l' := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨l, hl, rfl, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  | @insert a F haF ih =>
    obtain ⟨l', hl', hP, hF'⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert a F)).trans hF)
    obtain ⟨l'', hl'', hP', ha, hold⟩ := hl'.exists_insert (z := a)
      (hP ▸ hF (Finset.mem_coe.2 (Finset.mem_insert_self a F)))
    refine ⟨l'', hl'', hP'.trans hP, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ha
    · exact hold y (hF' y hy)

/-- **The crosscuts of a closed ball from a polygon.** Let a simple polygon meet the sphere in
finitely many points, each a limit of points of the polygon inside the open ball and of points
outside the closed ball, and let it not lie in the open ball. Then, along a simple polygon with
the same set, the part of the polygon in the closed ball is the union of finitely many pairwise
disjoint crosscuts of the closed ball rel. the sphere. -/
theorem IsSimplePolygon.exists_crosscuts_closedBall (hl : IsSimplePolygon l)
    (hfin : (polygonSet l ∩ sphere z ρ).Finite)
    (hin : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l ∩ ball z ρ))
    (hout : ∀ c ∈ polygonSet l ∩ sphere z ρ, c ∈ closure (polygonSet l \ closedBall z ρ))
    (hnot : ¬ polygonSet l ⊆ ball z ρ) :
    ∃ l', IsSimplePolygon l' ∧ polygonSet l' = polygonSet l ∧
      ∃ (s : Finset ℕ) (x y : ℕ → Fin m → ℝ) (M : ℕ → List (Fin m → ℝ)),
        (∀ i ∈ s, IsCrosscut l' (sphere z ρ) (closedBall z ρ) (x i) (y i) (M i)) ∧
        (s : Set ℕ).PairwiseDisjoint (fun i => pathSet (x i :: (M i ++ [y i]))) ∧
        ⋃ i ∈ s, pathSet (x i :: (M i ++ [y i])) = polygonSet l ∩ closedBall z ρ := by
  obtain ⟨l', hl', hP, hF⟩ := hl.exists_insert_finset hfin.toFinset (by
    intro y hy
    exact ((Set.Finite.mem_toFinset hfin).1 (Finset.mem_coe.1 hy)).1)
  refine ⟨l', hl', hP, ?_⟩
  rw [← hP] at hin hout hnot hfin ⊢
  exact hl'.exists_crosscuts_of_rim_subset (fun y hy => hF y ((Set.Finite.mem_toFinset _).2
    (by rw [← hP]; exact hy))) hin hout hnot

end Ball

/-! ### Crosscuts of the faces of the flat box -/

section Face

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ : ℝ}

/-- The linear map `w ↦ (0, w)` of the plane into `ℝ³`. -/
noncomputable def consZeroLinear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun w := Fin.cons 0 w
  map_add' u w := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c w := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **The lift of the plane to a level**: `w ↦ e⁻¹ (r, w)`, an injective affine map inverse to
the plane coordinates `chartTail e` on the level `{ℓ = r}`. -/
noncomputable def chartLift (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) (r : ℝ) :
    (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
  (e.symm.toAffineEquiv.toAffineMap).comp
    ((AffineMap.const ℝ (Fin 2 → ℝ) (Fin.cons r 0 : Fin 3 → ℝ)) + consZeroLinear.toAffineMap)

theorem chartLift_apply (r : ℝ) (w : Fin 2 → ℝ) :
    chartLift e r w = e.symm (Fin.cons r w) := by
  have : (Fin.cons r 0 : Fin 3 → ℝ) + Fin.cons 0 w = Fin.cons r w := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  change e.symm ((Fin.cons r 0 : Fin 3 → ℝ) + Fin.cons 0 w) = _
  rw [this]

theorem chartLift_injective (r : ℝ) : Function.Injective (chartLift e r) := fun u w h => by
  rw [chartLift_apply, chartLift_apply] at h
  have := congrArg Fin.tail (e.symm.injective h)
  simpa using this

theorem apply_chartLift (he : ∀ x, e x 0 = ℓ x) (r : ℝ) (w : Fin 2 → ℝ) :
    ℓ (chartLift e r w) = r := by
  rw [← he, chartLift_apply, ContinuousAffineEquiv.apply_symm_apply, Fin.cons_zero]

theorem chartTail_chartLift (r : ℝ) (w : Fin 2 → ℝ) : chartTail e (chartLift e r w) = w := by
  rw [chartTail_apply, chartLift_apply, ContinuousAffineEquiv.apply_symm_apply, Fin.tail_cons]

theorem chartLift_chartTail (he : ∀ x, e x 0 = ℓ x) {r : ℝ} {x : Fin 3 → ℝ} (hx : ℓ x = r) :
    chartLift e r (chartTail e x) = x := by
  rw [chartLift_apply, chartTail_apply, ← hx, ← he, Fin.cons_self_tail,
    ContinuousAffineEquiv.symm_apply_apply]

theorem continuous_chartTail : Continuous (chartTail e) := by
  change Continuous fun x => Fin.tail (e x)
  exact continuous_pi fun i => (continuous_apply _).comp e.continuous

/-- The lift of a set of the plane is the part of the level over it. -/
theorem image_chartLift (he : ∀ x, e x 0 = ℓ x) (r : ℝ) (A : Set (Fin 2 → ℝ)) :
    chartLift e r '' A = {x | ℓ x = r ∧ chartTail e x ∈ A} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨apply_chartLift he r w, by rwa [chartTail_chartLift]⟩
  · rintro ⟨hx, hxA⟩
    exact ⟨_, hxA, chartLift_chartTail he hx⟩

/-- **The crosscuts of a face of the flat box from a polygon of its level.** Let a simple polygon
of the level `{ℓ = r}` meet the boundary square of the face in finitely many points, each a limit
of points of the polygon over the open square and of points outside the closed square, and let
it not lie over the open square. Then, along a simple polygon with the same set, its part in the
face is the union of finitely many pairwise disjoint crosscuts of the face rel. its rim. -/
theorem exists_face_crosscuts (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (r : ℝ)
    {l : List (Fin 3 → ℝ)} (hl : IsSimplePolygon l) (hlev : polygonSet l ⊆ {x | ℓ x = r})
    (hfin : (polygonSet l ∩ {x | chartTail e x ∈ sphere (chartTail e p) ρ}).Finite)
    (hin : ∀ q ∈ polygonSet l, chartTail e q ∈ sphere (chartTail e p) ρ →
      q ∈ closure (polygonSet l ∩ {x | chartTail e x ∈ ball (chartTail e p) ρ}))
    (hout : ∀ q ∈ polygonSet l, chartTail e q ∈ sphere (chartTail e p) ρ →
      q ∈ closure (polygonSet l ∩ {x | chartTail e x ∉ closedBall (chartTail e p) ρ}))
    (hnot : ∃ q ∈ polygonSet l, chartTail e q ∉ ball (chartTail e p) ρ) :
    ∃ L : List (Fin 3 → ℝ), IsSimplePolygon L ∧ polygonSet L = polygonSet l ∧
      ∃ (s : Finset ℕ) (x y : ℕ → Fin 3 → ℝ) (M : ℕ → List (Fin 3 → ℝ)),
        (∀ i ∈ s, IsCrosscut L (chartRim (PLHomeo.boxFace (p := p) he hρ r))
          {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} (x i) (y i) (M i)) ∧
        (s : Set ℕ).PairwiseDisjoint (fun i => pathSet (x i :: (M i ++ [y i]))) ∧
        ⋃ i ∈ s, pathSet (x i :: (M i ++ [y i])) =
          polygonSet l ∩ {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} := by
  classical
  set T := chartTail e with hTdef
  set g := chartLift e r with hgdef
  set c := T p
  have hTc : Continuous T := continuous_chartTail
  have hinj : InjOn T (polygonSet l) := (injOn_chartTail he r).mono hlev
  have hl₂ := hl.map_of_injOn T hinj
  have hP₂ : polygonSet (l.map T) = T '' polygonSet l := polygonSet_map T l
  have hgT : ∀ X ⊆ polygonSet l, g '' (T '' X) = X := fun X hX => by
    rw [image_image]
    exact (image_congr fun x hx => chartLift_chartTail he (hlev (hX hx))).trans (image_id X)
  -- the hypotheses in the plane
  have hfin₂ : (polygonSet (l.map T) ∩ sphere c ρ).Finite := by
    rw [hP₂]
    refine (hfin.image T).subset ?_
    rintro _ ⟨⟨q, hq, rfl⟩, hqS⟩
    exact ⟨q, ⟨hq, hqS⟩, rfl⟩
  have hclos : ∀ {A : Set (Fin 3 → ℝ)} {q}, q ∈ closure A → T q ∈ closure (T '' A) :=
    fun hq => image_closure_subset_closure_image hTc ⟨_, hq, rfl⟩
  have hin₂ : ∀ w ∈ polygonSet (l.map T) ∩ sphere c ρ,
      w ∈ closure (polygonSet (l.map T) ∩ ball c ρ) := by
    rintro _ ⟨hw, hwS⟩
    rw [hP₂] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    refine closure_mono ?_ (hclos (hin q hq hwS))
    rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    exact ⟨hP₂ ▸ ⟨x, hx, rfl⟩, hxb⟩
  have hout₂ : ∀ w ∈ polygonSet (l.map T) ∩ sphere c ρ,
      w ∈ closure (polygonSet (l.map T) \ closedBall c ρ) := by
    rintro _ ⟨hw, hwS⟩
    rw [hP₂] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    refine closure_mono ?_ (hclos (hout q hq hwS))
    rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    exact ⟨hP₂ ▸ ⟨x, hx, rfl⟩, hxb⟩
  have hnot₂ : ¬ polygonSet (l.map T) ⊆ ball c ρ := fun h => by
    obtain ⟨q, hq, hqb⟩ := hnot
    exact hqb (h (hP₂ ▸ ⟨q, hq, rfl⟩))
  obtain ⟨l₂, hl₂', hP₂', s, x, y, M, hc, hd, hU⟩ :=
    hl₂.exists_crosscuts_closedBall hfin₂ hin₂ hout₂ hnot₂
  have hgi : InjOn g univ := (chartLift_injective r).injOn
  have hface : g '' closedBall c ρ = {x | ℓ x = r ∧ T x ∈ closedBall c ρ} :=
    image_chartLift he r _
  have hrim : g '' sphere c ρ = chartRim (PLHomeo.boxFace (p := p) he hρ r) := by
    rw [chartRim_boxFace]; exact image_chartLift he r _
  have hpath : ∀ i, pathSet (g (x i) :: ((M i).map g ++ [g (y i)])) =
      g '' pathSet (x i :: (M i ++ [y i])) := fun i => by
    rw [show g (x i) :: ((M i).map g ++ [g (y i)]) = (x i :: (M i ++ [y i])).map g by simp,
      pathSet_map]
  refine ⟨l₂.map g, hl₂'.map_of_injOn g (hgi.mono (subset_univ _)), ?_, s, fun i => g (x i),
    fun i => g (y i), fun i => (M i).map g, fun i hi => ?_, ?_, ?_⟩
  · rw [polygonSet_map, hP₂', hP₂, hgT _ subset_rfl]
  · have := (hc i hi).map g hgi (subset_univ _) (subset_univ _) (subset_univ _)
    rwa [hface, hrim] at this
  · intro i hi j hj hij
    simp only [Function.onFun, hpath]
    exact (hd hi hj hij).image (chartLift_injective r).injOn (subset_univ _) (subset_univ _)
  · simp only [hpath]
    rw [← image_iUnion₂, hU, image_inter (chartLift_injective r), hface, hP₂, hgT _ subset_rfl]

end Face

end FCT.Geometry
