module

public import FCT.Alexander.PetalWalled

/-!
# Planar disks minus a small square at a rim point

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10). A
cap through the saddle vertex `p` loses a small box around `p` in the excised sphere; this file
proves the planar statement that the rest is again a PL disk.

* **Polygon surgery** (`IsSimplePolygon.insert_openSegment`, `IsSimplePolygon.exists_insert`,
  `IsSimplePolygon.cons_reverse`, `isSimplePolygon_append`): a point of an edge can be made a
  vertex, a vertex cycle can be read backwards, and two paths along simple polygons with common
  endpoints and no other common point close up to a simple polygon.
* **Rim of a polygon near a vertex** (`segment_inter_closedBall_eq`,
  `IsSimplePolygon.eventually_rim`): near a vertex, a simple polygon meets a small square in the
  two edge germs, and cutting them at the square boundary leaves a simple polygon.
* **Planar excision** (`exists_sphere_polygon`, `inter_sphere_eq_or_eq`, `frontier_sdiff_ball`,
  `PLHomeo.eventually_isPLBallFilling_sdiff_ball`): for a planar PL disk `B` and a frontier point
  `z`, every small `B \ ball z ρ` (sup norm, so an open square) is a PL disk filling the frontier
  of `B` off the square together with the trace of `B` on the square boundary.
* **Caps minus a box** (`norm_eq_norm_tail`, `dist_eq_dist_tail`, `levelChart`,
  `PLHomeo.eventually_disk_sdiff_box`): the same in a level `{ℓ = r}` of `ℝ³`, for the box
  `e ⁻¹' ball (e p) ρ` of an affine chart `e` whose first coordinate is `ℓ`, at a rim point `p`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Polygon surgery -/

section Surgery

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
/-- The edges of a reversed path are the reversed swapped edges. -/
theorem pathEdges_reverse : ∀ l : List E,
    pathEdges l.reverse = (pathEdges l).reverse.map Prod.swap
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by
    have h : (p :: q :: l).reverse = l.reverse ++ q :: [p] := by simp
    rw [h, pathEdges_append_cons, ← List.reverse_cons, pathEdges_reverse (q :: l)]
    simp

omit [AddCommGroup E] [Module ℝ E] in
/-- The edges of a path are edges of every longer path. -/
theorem mem_pathEdges_append : ∀ {l : List E} (m : List E) {e : E × E},
    e ∈ pathEdges l → e ∈ pathEdges (l ++ m)
  | p :: q :: l, m, e, he => by
    rw [pathEdges_cons_cons] at he
    rw [List.cons_append, List.cons_append, pathEdges_cons_cons, ← List.cons_append]
    rcases List.mem_cons.1 he with rfl | he
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_pathEdges_append m he)

omit [AddCommGroup E] [Module ℝ E] in
/-- The edges of a path `w` are edges of the cycle `p :: w`. -/
theorem mem_cycleEdges_cons_of_mem_pathEdges {p : E} {w : List E} {e : E × E}
    (he : e ∈ pathEdges w) : e ∈ cycleEdges (p :: w) := by
  rcases w with _ | ⟨q, w⟩
  · simp at he
  · rw [cycleEdges_cons, List.cons_append, pathEdges_cons_cons]
    exact List.mem_cons_of_mem _ (mem_pathEdges_append [p] he)

/-- A reversed path has the same set. -/
theorem pathSet_reverse : ∀ l : List E, pathSet l.reverse = pathSet l
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by
    have h : (p :: q :: l).reverse = l.reverse ++ q :: [p] := by simp
    rw [h, pathSet_append_cons, ← List.reverse_cons, pathSet_reverse (q :: l), pathSet_cons_cons,
      pathSet_cons_cons, pathSet_singleton, segment_symm ℝ q p,
      union_eq_left.2 (singleton_subset_iff.2 (left_mem_segment ℝ p q)), union_comm]

/-- The points of a path lie on its set. -/
theorem mem_pathSet_of_mem : ∀ {l : List E} {x : E}, x ∈ l → x ∈ pathSet l
  | [_], _, hx => by
    rw [List.mem_singleton] at hx
    rw [hx, pathSet_singleton]
    exact mem_singleton _
  | p :: q :: l, x, hx => by
    rw [pathSet_cons_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (mem_pathSet_of_mem hx)

omit [AddCommGroup E] [Module ℝ E] in
/-- A point of a list starts a rotation of it. -/
theorem exists_isRotated_cons {l : List E} {x : E} (hx : x ∈ l) : ∃ m, l ~r x :: m := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  exact ⟨t ++ s, by simpa using (List.isRotated_append (l := s) (l' := x :: t))⟩

/-- On a segment, the sub-segments are images of intervals of the parameter. -/
theorem segment_lineMap_eq_image {v w : E} {s t : ℝ} (hst : s ≤ t) :
    segment ℝ (AffineMap.lineMap v w s) (AffineMap.lineMap v w t) =
      AffineMap.lineMap v w '' Icc s t := by
  rw [← segment_eq_Icc hst, image_segment]

/-- **Splitting a segment at an inner point.** -/
theorem segment_split {v w x : E} (hvw : v ≠ w) (hx : x ∈ openSegment ℝ v w) :
    segment ℝ v x ∪ segment ℝ x w = segment ℝ v w ∧ segment ℝ v x ∩ segment ℝ x w ⊆ {x} ∧
      w ∉ segment ℝ v x ∧ v ∉ segment ℝ x w ∧ segment ℝ v x ⊆ segment ℝ v w ∧
      segment ℝ x w ⊆ segment ℝ v w := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  set f := AffineMap.lineMap (k := ℝ) v w with hf
  have hinj : Function.Injective f := AffineMap.lineMap_injective ℝ hvw
  have h0 : f 0 = v := AffineMap.lineMap_apply_zero v w
  have h1 : f 1 = w := AffineMap.lineMap_apply_one v w
  have e1 : segment ℝ v (f t) = f '' Icc 0 t := by
    rw [← segment_lineMap_eq_image ht0.le, h0]
  have e2 : segment ℝ (f t) w = f '' Icc t 1 := by
    rw [← segment_lineMap_eq_image ht1.le, h1]
  have e3 : segment ℝ v w = f '' Icc 0 1 := by
    rw [← segment_lineMap_eq_image zero_le_one, h0, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2, e3, ← image_union, Icc_union_Icc_eq_Icc ht0.le ht1.le]
  · rw [e1, e2, ← image_inter hinj, Icc_inter_Icc_eq_singleton ht0.le ht1.le, image_singleton]
  · rw [e1, ← h1, hinj.mem_set_image]
    exact fun h => absurd h.2 (not_le.2 ht1)
  · rw [e2, ← h0, hinj.mem_set_image]
    exact fun h => absurd h.1 (not_le.2 ht0)
  · rw [e1, e3]
    exact image_mono (Icc_subset_Icc le_rfl ht1.le)
  · rw [e2, e3]
    exact image_mono (Icc_subset_Icc ht0.le le_rfl)

/-- **A point of an edge becomes a vertex.** Inserting a point of the open edge `(v, w)` of a
simple polygon between `v` and `w` gives a simple polygon with the same set. -/
theorem IsSimplePolygon.insert_openSegment {v w x : E} {m : List E}
    (h : IsSimplePolygon (v :: w :: m)) (hx : x ∈ openSegment ℝ v w) :
    IsSimplePolygon (v :: x :: w :: m) ∧ polygonSet (v :: x :: w :: m) = polygonSet (v :: w :: m) := by
  have hnd := h.nodup
  have hvw : v ≠ w := by
    intro hvw
    rw [hvw] at hnd
    simp at hnd
  obtain ⟨hU, hI, hwvx, hvxw, hsub₁, hsub₂⟩ := segment_split hvw hx
  have hxv : x ≠ v := fun h' => by
    rw [h'] at hx
    exact hvw (left_mem_openSegment_iff.1 hx)
  have hxw : x ≠ w := fun h' => by
    rw [h'] at hx
    exact hvw (right_mem_openSegment_iff.1 hx)
  have hvwe : (v, w) ∈ cycleEdges (v :: w :: m) := by simp [cycleEdges_cons]
  have hxl : x ∉ v :: w :: m := fun hxl => by
    rcases h.eq_or_eq_of_mem_segment hxl hvwe (openSegment_subset_segment ℝ v w hx) with h' | h'
    · exact hxv h'
    · exact hxw h'
  set O := pathEdges (w :: (m ++ [v])) with hO
  have hold : cycleEdges (v :: w :: m) = (v, w) :: O := rfl
  have hnew : cycleEdges (v :: x :: w :: m) = (v, x) :: (x, w) :: O := rfl
  have hvwO : (v, w) ∉ O := fun hm => by
    have h1 : v ∈ (w :: (m ++ [v])).dropLast :=
      map_fst_pathEdges (w :: (m ++ [v])) ▸ List.mem_map_of_mem (f := Prod.fst) hm
    rw [← List.cons_append, List.dropLast_concat] at h1
    exact (List.nodup_cons.1 hnd).1 h1
  have hOold : ∀ f ∈ O, f ∈ cycleEdges (v :: w :: m) := fun f hf => by
    rw [hold]; exact List.mem_cons_of_mem _ hf
  -- the new edges against the old ones
  have key : ∀ e, (e = (v, x) ∨ e = (x, w)) → ∀ f ∈ O,
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
    intro e he f hf q ⟨hqe, hqf⟩
    have hfne : (v, w) ≠ f := fun h' => hvwO (h' ▸ hf)
    have hq := h.segment_inter_subset (v, w) hvwe f (hOold f hf) hfne
      ⟨by rcases he with rfl | rfl
          · exact hsub₁ hqe
          · exact hsub₂ hqe, hqf⟩
    refine ⟨?_, hq.2⟩
    rcases he with rfl | rfl
    · rcases hq.1 with rfl | rfl
      · exact Or.inl rfl
      · exact absurd hqe hwvx
    · rcases hq.1 with rfl | rfl
      · exact absurd hqe hvxw
      · exact Or.inr rfl
  refine ⟨⟨by simp only [List.length_cons] at h ⊢; have := h.three_le_length; simp at this; omega,
    ?_, ?_⟩, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, List.nodup_cons.2 ⟨hxl ∘ List.mem_cons_of_mem _, (List.nodup_cons.1 hnd).2⟩⟩
    intro h'
    rcases List.mem_cons.1 h' with h' | h'
    · exact hxv h'.symm
    · exact (List.nodup_cons.1 hnd).1 h'
  · intro e he f hf hef
    rw [hnew] at he hf
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 hf with rfl | hf
    · exact absurd rfl hef
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact hI.trans fun q hq => by
          rw [mem_singleton_iff.1 hq]
          exact ⟨Or.inr rfl, Or.inl rfl⟩
      · exact key _ (Or.inl rfl) f hf
    · rcases List.mem_cons.1 he with rfl | he
      · rw [inter_comm, inter_comm {(x, w).1, _}]
        exact hI.trans fun q hq => by
          rw [mem_singleton_iff.1 hq]
          exact ⟨Or.inr rfl, Or.inl rfl⟩
      · rw [inter_comm, inter_comm {e.1, e.2}]
        exact key _ (Or.inl rfl) e he
    · rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd rfl hef
      · exact key _ (Or.inr rfl) f hf
      · rw [inter_comm, inter_comm {e.1, e.2}]
        exact key _ (Or.inr rfl) e he
      · exact h.segment_inter_subset e (hOold e he) f (hOold f hf) hef
  · simp only [polygonSet, List.cons_append, pathSet_cons_cons]
    rw [← union_assoc, hU]

/-- **Any point of a simple polygon can be made a vertex**, keeping the polygon and the old
vertices. -/
theorem IsSimplePolygon.exists_insert {l : List E} (h : IsSimplePolygon l) {z : E}
    (hz : z ∈ polygonSet l) :
    ∃ l', IsSimplePolygon l' ∧ polygonSet l' = polygonSet l ∧ z ∈ l' ∧ ∀ y ∈ l, y ∈ l' := by
  obtain ⟨e, he, hze⟩ := (mem_polygonSet_iff h.ne_nil).1 hz
  by_cases hend : z = e.1 ∨ z = e.2
  · refine ⟨l, h, rfl, ?_, fun y hy => hy⟩
    rcases hend with rfl | rfl
    · exact fst_mem_of_mem_cycleEdges he
    · exact snd_mem_of_mem_cycleEdges he
  push Not at hend
  obtain ⟨c, hc⟩ := exists_mem_cycleEdges_fst (snd_mem_of_mem_cycleEdges he)
  obtain ⟨l'', hr⟩ := exists_isRotated_of_mem_cycleEdges h.nodup h.three_le_length he hc
  have h' := h.of_isRotated hr
  obtain ⟨hs, hp⟩ := h'.insert_openSegment
    (mem_openSegment_of_ne_left_right (Ne.symm hend.1) (Ne.symm hend.2) hze)
  refine ⟨_, hs, hp.trans (polygonSet_eq_of_isRotated hr).symm, by simp, fun y hy => ?_⟩
  have := hr.mem_iff.1 hy
  simp only [List.mem_cons] at this ⊢
  tauto

/-- **Reading a vertex cycle backwards** gives a simple polygon with the same set. -/
theorem IsSimplePolygon.cons_reverse {p : E} {l : List E} (h : IsSimplePolygon (p :: l)) :
    IsSimplePolygon (p :: l.reverse) ∧ polygonSet (p :: l.reverse) = polygonSet (p :: l) := by
  have hrev : (p :: (l ++ [p])).reverse = p :: (l.reverse ++ [p]) := by simp
  have hE : cycleEdges (p :: l.reverse) = (cycleEdges (p :: l)).reverse.map Prod.swap := by
    rw [cycleEdges_cons, cycleEdges_cons, ← hrev, pathEdges_reverse]
  have hmem : ∀ e, e ∈ cycleEdges (p :: l.reverse) → e.swap ∈ cycleEdges (p :: l) := by
    intro e he
    rw [hE, List.mem_map] at he
    obtain ⟨f, hf, rfl⟩ := he
    rw [Prod.swap_swap]
    exact List.mem_reverse.1 hf
  refine ⟨⟨by have := h.three_le_length; simpa using this, ?_, ?_⟩, ?_⟩
  · have := h.nodup
    rw [List.nodup_cons] at this ⊢
    exact ⟨fun h' => this.1 (List.mem_reverse.1 h'), List.nodup_reverse.2 this.2⟩
  · intro e he f hf hef
    have := h.segment_inter_subset e.swap (hmem e he) f.swap (hmem f hf)
      (fun h' => hef (Prod.swap_injective h'))
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    rw [segment_symm ℝ e.1, segment_symm ℝ f.1, pair_comm e.1, pair_comm f.1]
    exact this
  · simp only [polygonSet]
    rw [← hrev, pathSet_reverse]

/-- **Two paths close up to a simple polygon.** A path from `x` to `y` along edges of a simple
polygon `L₁` and a path from `y` back to `x` along edges of a simple polygon `L₂`, through
distinct points each and meeting only in `x` and `y`, form a simple polygon. -/
theorem isSimplePolygon_append {L₁ L₂ : List E} (h₁ : IsSimplePolygon L₁)
    (h₂ : IsSimplePolygon L₂) {x y : E} {m₁ m₂ : List E}
    (hw₁ : ∀ e ∈ pathEdges (x :: (m₁ ++ [y])), e ∈ cycleEdges L₁)
    (hw₂ : ∀ e ∈ pathEdges (y :: (m₂ ++ [x])), e ∈ cycleEdges L₂)
    (hn₁ : (x :: (m₁ ++ [y])).Nodup) (hn₂ : (y :: (m₂ ++ [x])).Nodup)
    (hx₁ : x ∈ L₁) (hy₁ : y ∈ L₁) (hx₂ : x ∈ L₂) (hy₂ : y ∈ L₂)
    (hI : pathSet (x :: (m₁ ++ [y])) ∩ pathSet (y :: (m₂ ++ [x])) ⊆ {x, y})
    (h3 : 1 ≤ m₁.length + m₂.length) :
    IsSimplePolygon (x :: (m₁ ++ y :: m₂)) := by
  have hE : cycleEdges (x :: (m₁ ++ y :: m₂)) =
      pathEdges (x :: (m₁ ++ [y])) ++ pathEdges (y :: (m₂ ++ [x])) := by
    rw [cycleEdges_cons, List.append_assoc, List.cons_append, ← List.cons_append,
      pathEdges_append_cons, List.cons_append]
  have hq₁ : ∀ e ∈ pathEdges (x :: (m₁ ++ [y])), ∀ q ∈ segment ℝ e.1 e.2, q ∈ ({x, y} : Set E) →
      q = e.1 ∨ q = e.2 := fun e he q hq hxy =>
    h₁.eq_or_eq_of_mem_segment (by rcases hxy with rfl | rfl <;> assumption) (hw₁ e he) hq
  have hq₂ : ∀ e ∈ pathEdges (y :: (m₂ ++ [x])), ∀ q ∈ segment ℝ e.1 e.2, q ∈ ({x, y} : Set E) →
      q = e.1 ∨ q = e.2 := fun e he q hq hxy =>
    h₂.eq_or_eq_of_mem_segment (by rcases hxy with rfl | rfl <;> assumption) (hw₂ e he) hq
  have cross : ∀ e ∈ pathEdges (x :: (m₁ ++ [y])), ∀ f ∈ pathEdges (y :: (m₂ ++ [x])),
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
    intro e he f hf q ⟨hqe, hqf⟩
    have hxy := hI ⟨segment_subset_pathSet he hqe, segment_subset_pathSet hf hqf⟩
    exact ⟨hq₁ e he q hqe hxy, hq₂ f hf q hqf hxy⟩
  refine ⟨by simp; omega, ?_, ?_⟩
  · have hA : (x :: m₁).Nodup := List.Nodup.sublist (List.sublist_append_left _ [y]) hn₁
    have hB : (y :: m₂).Nodup := List.Nodup.sublist (List.sublist_append_left _ [x]) hn₂
    have hn₁' := List.nodup_append.1 (show ((x :: m₁) ++ [y]).Nodup from hn₁)
    have hn₂' := List.nodup_append.1 (show ((y :: m₂) ++ [x]).Nodup from hn₂)
    rw [show x :: (m₁ ++ y :: m₂) = (x :: m₁) ++ (y :: m₂) from rfl, List.nodup_append]
    refine ⟨hA, hB, fun a ha b hb hab => ?_⟩
    subst hab
    have hq := hI ⟨mem_pathSet_of_mem (List.mem_append_left [y] ha),
      mem_pathSet_of_mem (List.mem_append_left [x] hb)⟩
    rcases hq with rfl | rfl
    · exact hn₂'.2.2 a hb a (List.mem_singleton_self a) rfl
    · exact hn₁'.2.2 a ha a (List.mem_singleton_self a) rfl
  · intro e he f hf hef
    rw [hE, List.mem_append] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact h₁.segment_inter_subset e (hw₁ e he) f (hw₁ f hf) hef
    · exact cross e he f hf
    · rw [inter_comm, inter_comm {e.1, e.2}]
      exact cross f hf e he
    · exact h₂.segment_inter_subset e (hw₂ e he) f (hw₂ f hf) hef

end Surgery

/-! ### A simple polygon near one of its vertices -/

section Rim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A segment from the centre of a ball**: its parts inside, outside and on the sphere. -/
theorem segment_inter_closedBall_eq {z u : E} {ρ : ℝ} (hρ : 0 < ρ) (hρu : ρ < dist z u) :
    segment ℝ z u ∩ closedBall z ρ = segment ℝ z (AffineMap.lineMap z u (ρ / dist z u)) ∧
      segment ℝ z u \ ball z ρ = segment ℝ (AffineMap.lineMap z u (ρ / dist z u)) u ∧
      segment ℝ z u ∩ sphere z ρ = {AffineMap.lineMap z u (ρ / dist z u)} ∧
      AffineMap.lineMap z u (ρ / dist z u) ∈ openSegment ℝ z u := by
  have hd : 0 < dist z u := hρ.trans hρu
  set t := ρ / dist z u with ht
  have ht0 : 0 < t := div_pos hρ hd
  have ht1 : t < 1 := (div_lt_one hd).2 hρu
  set f := AffineMap.lineMap (k := ℝ) z u with hf
  have h0 : f 0 = z := AffineMap.lineMap_apply_zero z u
  have h1 : f 1 = u := AffineMap.lineMap_apply_one z u
  have hdist : ∀ s, 0 ≤ s → dist (f s) z = s * dist z u := fun s hs => by
    rw [hf, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs]
  have hle : ∀ s, 0 ≤ s → (dist (f s) z ≤ ρ ↔ s ≤ t) := fun s hs => by
    rw [hdist s hs, ht, le_div_iff₀ hd]
  have hlt : ∀ s, 0 ≤ s → (dist (f s) z < ρ ↔ s < t) := fun s hs => by
    rw [hdist s hs, ht, lt_div_iff₀ hd]
  have hseg : segment ℝ z u = f '' Icc 0 1 := by
    rw [← segment_lineMap_eq_image zero_le_one, h0, h1]
  have hseg₁ : segment ℝ z (f t) = f '' Icc 0 t := by
    rw [← segment_lineMap_eq_image ht0.le, h0]
  have hseg₂ : segment ℝ (f t) u = f '' Icc t 1 := by
    rw [← segment_lineMap_eq_image ht1.le, h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hseg, hseg₁]
    ext y
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hy⟩
      exact ⟨s, ⟨hs.1, (hle s hs.1).1 (mem_closedBall.1 hy)⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, ⟨hs.1, hs.2.trans ht1.le⟩, rfl⟩, mem_closedBall.2 ((hle s hs.1).2 hs.2)⟩
  · rw [hseg, hseg₂]
    ext y
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hy⟩
      exact ⟨s, ⟨not_lt.1 fun h => hy (mem_ball.2 ((hlt s hs.1).2 h)), hs.2⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, ⟨ht0.le.trans hs.1, hs.2⟩, rfl⟩, fun hy =>
        (not_lt.2 hs.1) ((hlt s (ht0.le.trans hs.1)).1 (mem_ball.1 hy))⟩
  · rw [hseg]
    ext y
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hy⟩
      rw [mem_singleton_iff]
      congr 1
      rw [mem_sphere] at hy
      have := hdist s hs.1
      rw [hy] at this
      rw [ht, this, mul_div_cancel_right₀ _ hd.ne']
    · rintro rfl
      exact ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, by
        rw [mem_sphere, hdist t ht0.le, ht, div_mul_cancel₀ _ hd.ne']⟩
  · rw [openSegment_eq_image_lineMap]
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- **A simple polygon near a vertex.** Let `z, c, …, a` be a simple polygon. For every small
`ρ > 0`, the polygon meets the closed ball of radius `ρ` about `z` in the two segments from `z`
to the points `c_ρ`, `a_ρ` of its two edges at distance `ρ`, the rest of the polygon is the path
`c_ρ, c, …, a, a_ρ`, the polygon meets the sphere in these two points, and the vertex cycle
`z, c_ρ, c, …, a, a_ρ` is a simple polygon with the same set. -/
theorem IsSimplePolygon.eventually_rim {z c a : E} {m : List E}
    (h : IsSimplePolygon (z :: c :: (m ++ [a]))) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      polygonSet (z :: c :: (m ++ [a])) ∩ closedBall z ρ =
          segment ℝ z (AffineMap.lineMap z c (ρ / dist z c)) ∪
            segment ℝ z (AffineMap.lineMap z a (ρ / dist z a)) ∧
        polygonSet (z :: c :: (m ++ [a])) \ ball z ρ =
          pathSet (AffineMap.lineMap z c (ρ / dist z c) :: c ::
            (m ++ [a, AffineMap.lineMap z a (ρ / dist z a)])) ∧
        polygonSet (z :: c :: (m ++ [a])) ∩ sphere z ρ =
          {AffineMap.lineMap z c (ρ / dist z c), AffineMap.lineMap z a (ρ / dist z a)} ∧
        IsSimplePolygon (z :: AffineMap.lineMap z c (ρ / dist z c) :: c ::
          (m ++ [a, AffineMap.lineMap z a (ρ / dist z a)])) := by
  have hnd := h.nodup
  have hzc : z ≠ c := by
    rintro rfl
    simp at hnd
  have hza : z ≠ a := by
    rintro rfl
    simp at hnd
  -- the middle path misses `z`
  set K := pathSet (c :: (m ++ [a])) with hK
  have hpe : ∀ e ∈ pathEdges (c :: (m ++ [a])), e ∈ cycleEdges (z :: c :: (m ++ [a])) := by
    intro e he
    rw [cycleEdges_cons, show z :: (c :: (m ++ [a]) ++ [z]) = [z] ++ c :: (m ++ [a] ++ [z]) by
      simp, pathEdges_append_cons, List.mem_append]
    right
    rw [show c :: (m ++ [a] ++ [z]) = (c :: m) ++ a :: [z] by simp, pathEdges_append_cons,
      List.mem_append]
    left
    simpa using he
  have hzK : z ∉ K := fun hz => by
    have := h.mem_of_mem_pathSet (List.mem_cons_self) hpe hz
    exact (List.nodup_cons.1 hnd).1 this
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 (isCompact_pathSet _).isClosed.isOpen_compl z hzK
  have hpoly : polygonSet (z :: c :: (m ++ [a])) =
      segment ℝ z c ∪ (K ∪ (segment ℝ z a ∪ {z})) := by
    simp only [polygonSet]
    rw [List.cons_append, pathSet_cons_cons, show c :: (m ++ [a] ++ [z]) = (c :: m) ++ a :: [z] by
      simp, pathSet_append_cons, pathSet_cons_cons, pathSet_singleton, segment_symm ℝ a z]
    simp [hK]
  have hmin : 0 < min ε (min (dist z c) (dist z a)) :=
    lt_min hε (lt_min (dist_pos.2 hzc) (dist_pos.2 hza))
  filter_upwards [Ioo_mem_nhdsGT hmin] with ρ ⟨hρ, hρε⟩
  have hρε' : ρ < ε := hρε.trans_le (min_le_left _ _)
  have hρc : ρ < dist z c := hρε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρa : ρ < dist z a := hρε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := segment_inter_closedBall_eq hρ hρc
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := segment_inter_closedBall_eq hρ hρa
  set cρ := AffineMap.lineMap z c (ρ / dist z c) with hcρ
  set aρ := AffineMap.lineMap z a (ρ / dist z a) with haρ
  have hKB : K ∩ closedBall z ρ = ∅ := eq_empty_of_forall_notMem fun y ⟨hyK, hyB⟩ =>
    hεK (mem_ball.2 ((mem_closedBall.1 hyB).trans_lt hρε')) hyK
  have hzB : z ∈ closedBall z ρ := mem_closedBall_self hρ.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpoly, union_inter_distrib_right, union_inter_distrib_right, union_inter_distrib_right,
      hc₁, ha₁, hKB, empty_union, inter_eq_left.2 (singleton_subset_iff.2 hzB),
      union_eq_left.2 (singleton_subset_iff.2 (left_mem_segment ℝ z aρ))]
  · rw [hpoly, union_sdiff_distrib, union_sdiff_distrib, union_sdiff_distrib, hc₂, ha₂,
      sdiff_eq_left.2 (disjoint_left.2 fun y hyK hyb => hεK (ball_subset_ball hρε'.le hyb) hyK),
      sdiff_eq_empty.2 (singleton_subset_iff.2 (mem_ball_self hρ)), union_empty,
      pathSet_cons_cons, show c :: (m ++ [a, aρ]) = (c :: m) ++ a :: [aρ] by simp,
      pathSet_append_cons, pathSet_cons_cons, pathSet_singleton, segment_symm ℝ aρ a,
      union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ a aρ))]
    rfl
  · have hKS : K ∩ sphere z ρ = ∅ := eq_empty_of_forall_notMem fun y ⟨hyK, hyS⟩ =>
      hεK (mem_ball.2 ((mem_sphere.1 hyS).trans_lt hρε')) hyK
    have hzS : ({z} : Set E) ∩ sphere z ρ = ∅ := by
      rw [singleton_inter_eq_empty, mem_sphere, dist_self]
      exact hρ.ne
    rw [hpoly, union_inter_distrib_right, union_inter_distrib_right, union_inter_distrib_right,
      hc₃, ha₃, hKS, hzS, empty_union, union_empty, insert_eq]
  · obtain ⟨h₁, -⟩ := h.insert_openSegment hc₄
    have h₂ := h₁.of_isRotated
      (List.isRotated_concat a (z :: cρ :: c :: m) : z :: cρ :: c :: (m ++ [a]) ~r _)
    obtain ⟨h₃, -⟩ := h₂.insert_openSegment (openSegment_symm ℝ z a ▸ ha₄)
    exact h₃.of_isRotated (List.isRotated_append (l := [a, aρ]) (l' := z :: cρ :: c :: m))

end Rim

/-! ### Planar disks minus a small square at a rim point -/

section Excision

/-- **The square about a point is a simple polygon through any two of its points.** -/
theorem exists_sphere_polygon {z a c : Fin 2 → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (ha : a ∈ sphere z ρ)
    (hc : c ∈ sphere z ρ) (hac : a ≠ c) :
    ∃ m₁ m₂ : List (Fin 2 → ℝ), IsSimplePolygon (a :: (m₁ ++ c :: m₂)) ∧
      polygonSet (a :: (m₁ ++ c :: m₂)) = sphere z ρ := by
  obtain ⟨L, hL, hLP⟩ := (PLHomeo.refl (diskBoundary 2)).exists_isSimplePolygon
  set f : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
    (AffineEquiv.constVAdd ℝ (Fin 2 → ℝ) z).toAffineMap.comp (ρ • LinearMap.id).toAffineMap
    with hfdef
  have hf : ∀ y, f y = z + ρ • y := fun y => by
    simp [hfdef, vadd_eq_add]
  have himg : f '' diskBoundary 2 = sphere z ρ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [diskBoundary, mem_sphere_zero_iff_norm] at hy
      rw [mem_sphere, hf, dist_eq_norm, add_sub_cancel_left, norm_smul, hy, mul_one,
        Real.norm_eq_abs, abs_of_pos hρ]
    · intro hx
      refine ⟨ρ⁻¹ • (x - z), ?_, ?_⟩
      · rw [diskBoundary, mem_sphere_zero_iff_norm, norm_smul, ← dist_eq_norm, mem_sphere.1 hx,
          Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), inv_mul_cancel₀ hρ.ne']
      · rw [hf, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
  have hinj : InjOn f (polygonSet L) := fun y _ y' _ h => by
    rw [hf, hf] at h
    exact smul_right_injective _ hρ.ne' (add_left_cancel h)
  have hL' := hL.map_of_injOn f hinj
  have hP' : polygonSet (L.map f) = sphere z ρ := by rw [polygonSet_map, hLP, himg]
  obtain ⟨L₁, h₁, hP₁, ha₁, -⟩ := hL'.exists_insert (hP'.symm ▸ ha)
  obtain ⟨L₂, h₂, hP₂, hc₂, ha₂⟩ := h₁.exists_insert (by rw [hP₁, hP']; exact hc)
  obtain ⟨r, hr⟩ := exists_isRotated_cons (ha₂ a ha₁)
  have hcr : c ∈ r := by
    rcases List.mem_cons.1 (hr.mem_iff.1 hc₂) with h | h
    · exact absurd h.symm hac
    · exact h
  obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hcr
  exact ⟨m₁, m₂, h₂.of_isRotated hr,
    (polygonSet_eq_of_isRotated hr).symm.trans (hP₂.trans (hP₁.trans hP'))⟩

/-- **The trace of a planar set on a small square about a frontier point is one of two arcs.**
Let `B ⊆ ℝ²` be closed with `B ⊆ closure (interior B)`, `z` a frontier point, `B` a cone from `z`
within radius `ρ`, the frontier meeting the square `sphere z ρ` exactly in `a`, `c` and
containing the segments from `z` to `a` and `c`. If the square is the union of two arcs from `a`
to `c` with connected open parts, then `B` meets the square in one of them. -/
theorem inter_sphere_eq_or_eq {B : Set (Fin 2 → ℝ)} (hBc : IsClosed B)
    (hBi : B ⊆ closure (interior B)) {z : Fin 2 → ℝ} (hz : z ∈ frontier B) {ρ : ℝ} (hρ : 0 < ρ)
    (hcone : IsLocalCone B z ρ) {a c : Fin 2 → ℝ} {P₁ P₂ : Set (Fin 2 → ℝ)}
    (hU : P₁ ∪ P₂ = sphere z ρ) (hI : P₁ ∩ P₂ = {a, c}) (hp₁ : IsPreconnected (P₁ \ {a, c}))
    (hp₂ : IsPreconnected (P₂ \ {a, c})) (hfS : frontier B ∩ sphere z ρ = {a, c})
    (hseg : segment ℝ z a ∪ segment ℝ z c ⊆ frontier B) :
    B ∩ sphere z ρ = P₁ ∨ B ∩ sphere z ρ = P₂ := by
  have hfB : frontier B ⊆ B := hBc.frontier_subset
  have hzB : z ∈ B := hfB hz
  have hacB : ∀ y ∈ ({a, c} : Set (Fin 2 → ℝ)), y ∈ B := fun y hy =>
    hfB (hfS.symm ▸ hy : y ∈ frontier B ∩ sphere z ρ).1
  have hside : ∀ P ⊆ sphere z ρ, IsPreconnected (P \ {a, c}) →
      P \ {a, c} ⊆ interior B ∨ P \ {a, c} ⊆ Bᶜ := by
    intro P hP hp
    refine hp.subset_or_subset isOpen_interior hBc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) fun y ⟨hyP, hyac⟩ => ?_
    by_cases hyB : y ∈ B
    · left
      have : y ∈ interior B ∪ frontier B := by
        rw [← closure_eq_interior_union_frontier, hBc.closure_eq]; exact hyB
      rcases this with h | h
      · exact h
      · exact absurd (hfS ▸ ⟨h, hP hyP⟩ : y ∈ ({a, c} : Set _)) hyac
    · exact Or.inr hyB
  have hP₁ : P₁ ⊆ sphere z ρ := hU ▸ subset_union_left
  have hP₂ : P₂ ⊆ sphere z ρ := hU ▸ subset_union_right
  have hacP₁ : ({a, c} : Set (Fin 2 → ℝ)) ⊆ P₁ := hI ▸ inter_subset_left
  have hacP₂ : ({a, c} : Set (Fin 2 → ℝ)) ⊆ P₂ := hI ▸ inter_subset_right
  -- scaling a point of the open ball out to the square
  have hscale : ∀ y ∈ ball z ρ, y ≠ z →
      ∃ w ∈ sphere z ρ, y ∈ segment ℝ z w ∧ (y ∈ B → w ∈ B) ∧ (w ∈ B → y ∈ B) := by
    intro y hy hyz
    have hn : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
    have hlt : ‖y - z‖ < ρ := by rw [← dist_eq_norm]; exact mem_ball.1 hy
    set w' := (ρ / ‖y - z‖) • (y - z) with hw'
    have hw'n : ‖w'‖ = ρ := by
      rw [hw', norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hn), div_mul_cancel₀ _ hn.ne']
    have hyw : (‖y - z‖ / ρ) • w' = y - z := by
      rw [hw', smul_smul, div_mul_div_cancel₀ hρ.ne', div_self hn.ne', one_smul]
    refine ⟨z + w', by rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, hw'n], ?_, ?_, ?_⟩
    · rw [segment_eq_image']
      refine ⟨‖y - z‖ / ρ, ⟨div_nonneg hn.le hρ.le, (div_le_one hρ).2 hlt.le⟩, ?_⟩
      simp only [add_sub_cancel_left]
      rw [hyw, add_sub_cancel]
    · intro hyB
      have := hcone (y - z) hlt.le (ρ / ‖y - z‖) (div_pos hρ hn).le (by rw [← hw', hw'n])
        (by rw [add_sub_cancel]; exact hyB)
      exact this
    · intro hwB
      have := hcone w' hw'n.le (‖y - z‖ / ρ) (div_nonneg hn.le hρ.le)
        (by rw [hyw]; exact hlt.le) hwB
      rw [hyw, add_sub_cancel] at this
      exact this
  rcases hside P₁ hP₁ hp₁ with h₁ | h₁ <;> rcases hside P₂ hP₂ hp₂ with h₂ | h₂
  · -- both open arcs inside: the open ball lies in `B`
    exfalso
    have hS : sphere z ρ ⊆ B := fun y hy => by
      by_cases hyac : y ∈ ({a, c} : Set (Fin 2 → ℝ))
      · exact hacB y hyac
      · rw [← hU] at hy
        rcases hy with hy | hy
        · exact interior_subset (h₁ ⟨hy, hyac⟩)
        · exact interior_subset (h₂ ⟨hy, hyac⟩)
    have hball : ball z ρ ⊆ B := fun y hy => by
      by_cases hyz : y = z
      · exact hyz ▸ hzB
      · obtain ⟨w, hw, -, -, h⟩ := hscale y hy hyz
        exact h (hS hw)
    exact hz.2 (mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩)
  · left
    refine Subset.antisymm (fun y ⟨hyB, hyS⟩ => ?_) fun y hy => ⟨?_, hP₁ hy⟩
    · rw [← hU] at hyS
      rcases hyS with hy | hy
      · exact hy
      · by_cases hyac : y ∈ ({a, c} : Set (Fin 2 → ℝ))
        · exact hacP₁ hyac
        · exact absurd hyB (h₂ ⟨hy, hyac⟩)
    · by_cases hyac : y ∈ ({a, c} : Set (Fin 2 → ℝ))
      · exact hacB y hyac
      · exact interior_subset (h₁ ⟨hy, hyac⟩)
  · right
    refine Subset.antisymm (fun y ⟨hyB, hyS⟩ => ?_) fun y hy => ⟨?_, hP₂ hy⟩
    · rw [← hU] at hyS
      rcases hyS with hy | hy
      · by_cases hyac : y ∈ ({a, c} : Set (Fin 2 → ℝ))
        · exact hacP₂ hyac
        · exact absurd hyB (h₁ ⟨hy, hyac⟩)
      · exact hy
    · by_cases hyac : y ∈ ({a, c} : Set (Fin 2 → ℝ))
      · exact hacB y hyac
      · exact interior_subset (h₂ ⟨hy, hyac⟩)
  · -- both open arcs outside: near `z`, `B` is the two segments, which lie in the frontier
    exfalso
    have hBS : B ∩ sphere z ρ ⊆ {a, c} := fun y ⟨hyB, hyS⟩ => by
      by_contra hyac
      rw [← hU] at hyS
      rcases hyS with hy | hy
      · exact h₁ ⟨hy, hyac⟩ hyB
      · exact h₂ ⟨hy, hyac⟩ hyB
    obtain ⟨q, hqi, hqz⟩ := Metric.mem_closure_iff.1 (hBi hzB) ρ hρ
    have hqb : q ∈ ball z ρ := by rw [mem_ball, dist_comm]; exact hqz
    have hqf : q ∈ frontier B := by
      by_cases hqz' : q = z
      · exact hqz' ▸ hz
      · obtain ⟨w, hw, hqw, h, -⟩ := hscale q hqb hqz'
        have hwac := hBS ⟨h (interior_subset hqi), hw⟩
        rcases hwac with rfl | rfl
        · exact hseg (Or.inl hqw)
        · exact hseg (Or.inr hqw)
    exact hqf.2 hqi

/-- **The frontier of a closed set minus an open ball.** -/
theorem frontier_sdiff_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}
    (hBc : IsClosed B) (z : E) {ρ : ℝ} (hρ : ρ ≠ 0) :
    frontier (B \ ball z ρ) = (frontier B \ ball z ρ) ∪ (B ∩ sphere z ρ) := by
  refine Subset.antisymm ?_ ?_
  · refine (frontier_inter_subset B (ball z ρ)ᶜ).trans ?_
    rw [isOpen_ball.isClosed_compl.closure_eq, hBc.closure_eq, frontier_compl, frontier_ball z hρ]
    exact union_subset_union le_rfl le_rfl
  · have hcl : B \ ball z ρ ⊆ closure (B \ ball z ρ) := subset_closure
    rintro y (⟨hyf, hyb⟩ | ⟨hyB, hyS⟩)
    · refine ⟨hcl ⟨hBc.frontier_subset hyf, hyb⟩, fun hyi => hyf.2 ?_⟩
      exact interior_mono sdiff_subset hyi
    · refine ⟨hcl ⟨hyB, fun h => (mem_sphere.1 hyS).not_lt (mem_ball.1 h)⟩, fun hyi => ?_⟩
      have h1 : interior (B \ ball z ρ) ⊆ (closedBall z ρ)ᶜ := by
        rw [← closure_ball z hρ, ← interior_compl]
        exact interior_mono (fun x hx => hx.2)
      exact h1 hyi (sphere_subset_closedBall hyS)

/-- **A planar PL disk minus a small square at a rim point is a PL disk.** For every small
`ρ > 0`, the set `B \ ball z ρ` fills the PL circle made of the frontier of `B` off the open
square and the trace of `B` on the square. -/
theorem PLHomeo.eventually_isPLBallFilling_sdiff_ball {B : Set (Fin 2 → ℝ)}
    (Φ : PLHomeo B (closedDisk 2)) {z : Fin 2 → ℝ} (hz : z ∈ frontier B) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      IsPLBallFilling 2 ((frontier B \ ball z ρ) ∪ (B ∩ sphere z ρ)) (B \ ball z ρ) := by
  have hBf := Φ.isPLBallFilling_frontier
  obtain ⟨φ⟩ := hBf.nonempty_plHomeo_diskBoundary
  obtain ⟨l, hl, hlC⟩ := φ.exists_isSimplePolygon
  obtain ⟨l₁, hl₁, hP₁, hz₁, -⟩ := hl.exists_insert (hlC.symm ▸ hz)
  obtain ⟨r, hr⟩ := exists_isRotated_cons hz₁
  have hl₂ := hl₁.of_isRotated hr
  have hC : polygonSet (z :: r) = frontier B :=
    (polygonSet_eq_of_isRotated hr).symm.trans (hP₁.trans hlC)
  have hlen := hl₂.three_le_length
  obtain ⟨c, r', rfl⟩ : ∃ c r', r = c :: r' := by
    rcases r with _ | ⟨c, r'⟩
    · simp at hlen
    · exact ⟨c, r', rfl⟩
  obtain ⟨m, a, rfl⟩ : ∃ m a, r' = m ++ [a] := by
    rcases List.eq_nil_or_concat r' with h | ⟨m, a, h⟩
    · subst h
      simp at hlen
    · exact ⟨m, a, by rw [h, List.concat_eq_append]⟩
  obtain ⟨hBp, hBk⟩ := Φ.isPolyhedralSet_of_closedDisk
  have hBc := hBk.isClosed
  have hzB : z ∈ B := hBc.frontier_subset hz
  obtain ⟨y₀, hy₀⟩ := Φ.interior_nonempty
  have hy₀z : y₀ ≠ z := fun h => hz.2 (h ▸ hy₀)
  filter_upwards [hl₂.eventually_rim, hBp.eventually_cone hzB, Ioo_mem_nhdsGT (dist_pos.2 hy₀z)]
    with ρ ⟨hR₁, hR₂, hR₃, hR₄⟩ hcone ⟨hρ, hρy⟩
  set cρ := AffineMap.lineMap z c (ρ / dist z c) with hcρ
  set aρ := AffineMap.lineMap z a (ρ / dist z a) with haρ
  rw [hC] at hR₁ hR₂ hR₃
  have hnd₄ := hR₄.nodup
  have hca : cρ ≠ aρ := by
    intro h
    have := (List.nodup_cons.1 (List.nodup_cons.1 hnd₄).2).1
    exact this (by rw [h]; simp)
  have hcS : cρ ∈ sphere z ρ := by
    have : cρ ∈ frontier B ∩ sphere z ρ := by rw [hR₃]; exact Or.inl rfl
    exact this.2
  have haS : aρ ∈ sphere z ρ := by
    have : aρ ∈ frontier B ∩ sphere z ρ := by rw [hR₃]; exact Or.inr rfl
    exact this.2
  obtain ⟨n₁, n₂, hsq, hsqP⟩ := exists_sphere_polygon hρ haS hcS hca.symm
  -- the two arcs of the square between `aρ` and `cρ`
  set Q₁ := pathSet (aρ :: (n₁ ++ [cρ])) with hQ₁
  set Q₂ := pathSet (cρ :: (n₂ ++ [aρ])) with hQ₂
  have hsplit : aρ :: (n₁ ++ cρ :: n₂ ++ [aρ]) = (aρ :: n₁) ++ cρ :: (n₂ ++ [aρ]) := by simp
  have hQU : Q₁ ∪ Q₂ = sphere z ρ := by
    rw [← hsqP]
    simp only [polygonSet]
    rw [hsplit, pathSet_append_cons]
    rfl
  have hcyc : cycleEdges (aρ :: (n₁ ++ cρ :: n₂)) =
      pathEdges (aρ :: (n₁ ++ [cρ])) ++ pathEdges (cρ :: (n₂ ++ [aρ])) := by
    rw [cycleEdges_cons, hsplit, pathEdges_append_cons]
    rfl
  have hE₁ : ∀ e ∈ pathEdges (aρ :: (n₁ ++ [cρ])), e ∈ cycleEdges (aρ :: (n₁ ++ cρ :: n₂)) :=
    fun e he => by rw [hcyc]; exact List.mem_append_left _ he
  have hE₂ : ∀ e ∈ pathEdges (cρ :: (n₂ ++ [aρ])), e ∈ cycleEdges (aρ :: (n₁ ++ cρ :: n₂)) :=
    fun e he => by rw [hcyc]; exact List.mem_append_right _ he
  have hsqnd := hsq.nodup
  have hsqnd' := hsqnd
  rw [List.nodup_cons, List.nodup_append] at hsqnd'
  obtain ⟨haρn, -, hcn₂, hdisj⟩ := hsqnd'
  have hnd₁ : (aρ :: (n₁ ++ [cρ])).Nodup :=
    List.Nodup.sublist ((List.cons_sublist_cons.2 (List.nil_sublist n₂)).append_left
      (aρ :: n₁)) hsqnd
  have hrot : aρ :: (n₁ ++ cρ :: n₂) ~r (cρ :: n₂) ++ (aρ :: n₁) :=
    List.isRotated_append (l := aρ :: n₁) (l' := cρ :: n₂)
  have hnd₂ : (cρ :: (n₂ ++ [aρ])).Nodup :=
    List.Nodup.sublist ((List.cons_sublist_cons.2 (List.nil_sublist n₁)).append_left
      (cρ :: n₂)) (hrot.nodup_iff.1 hsqnd)
  have hQI : Q₁ ∩ Q₂ = {aρ, cρ} := by
    refine Subset.antisymm ?_ ?_
    · refine (hsq.pathSet_inter_pathSet_subset hE₁ hE₂ (fun e he he' => ?_) (by simp)
        (by simp)).trans ?_
      · have h1 : e.1 ∈ (aρ :: (n₁ ++ [cρ])).dropLast :=
          map_fst_pathEdges _ ▸ List.mem_map_of_mem (f := Prod.fst) he
        have h2 : e.1 ∈ (cρ :: (n₂ ++ [aρ])).dropLast :=
          map_fst_pathEdges _ ▸ List.mem_map_of_mem (f := Prod.fst) he'
        rw [← List.cons_append, List.dropLast_concat] at h1 h2
        rcases List.mem_cons.1 h1 with h1 | h1
        · exact haρn (List.mem_append_right _ (h1 ▸ h2))
        · exact hdisj _ h1 _ h2 rfl
      · rintro x ⟨hx₁, hx₂⟩
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | hx₁ | rfl
        · exact Or.inl rfl
        · exfalso
          rcases hx₂ with rfl | hx₂ | rfl
          · exact hdisj _ hx₁ _ List.mem_cons_self rfl
          · exact hdisj _ hx₁ _ (List.mem_cons_of_mem _ hx₂) rfl
          · exact haρn (List.mem_append_left _ hx₁)
        · exact Or.inr rfl
    · rintro x (rfl | rfl)
      · exact ⟨mem_pathSet_of_mem List.mem_cons_self, mem_pathSet_of_mem (by simp)⟩
      · exact ⟨mem_pathSet_of_mem (by simp), mem_pathSet_of_mem List.mem_cons_self⟩
  have hp₁ := hsq.isPreconnected_pathSet_diff List.mem_cons_self (by simp) hnd₁ hE₁
  have hp₂ := hsq.isPreconnected_pathSet_diff (by simp) List.mem_cons_self hnd₂ hE₂
  rw [pair_comm] at hp₂
  have hseg : segment ℝ z aρ ∪ segment ℝ z cρ ⊆ frontier B := by
    rw [union_comm]
    exact hR₁ ▸ inter_subset_left
  have hfS : frontier B ∩ sphere z ρ = {aρ, cρ} := by rw [hR₃, pair_comm]
  have hside := inter_sphere_eq_or_eq hBc hBf.subset_closure_interior hz hρ hcone hQU hQI hp₁ hp₂
    hfS hseg
  -- a path from `aρ` to `cρ` along a simple polygon, tracing `B` on the square
  obtain ⟨L₂, n, hL₂, haL, hcL, hEn, hndn, hpn⟩ : ∃ (L₂ n : List (Fin 2 → ℝ)), IsSimplePolygon L₂ ∧
      aρ ∈ L₂ ∧ cρ ∈ L₂ ∧ (∀ e ∈ pathEdges (aρ :: (n ++ [cρ])), e ∈ cycleEdges L₂) ∧
      (aρ :: (n ++ [cρ])).Nodup ∧ pathSet (aρ :: (n ++ [cρ])) = B ∩ sphere z ρ := by
    rcases hside with h | h
    · exact ⟨_, n₁, hsq, List.mem_cons_self, by simp, hE₁, hnd₁, h.symm⟩
    · obtain ⟨hrev, -⟩ := hsq.cons_reverse
      have hre : (n₁ ++ cρ :: n₂).reverse = n₂.reverse ++ cρ :: n₁.reverse := by simp
      rw [hre] at hrev
      have hre₂ : (cρ :: (n₂ ++ [aρ])).reverse = aρ :: (n₂.reverse ++ [cρ]) := by simp
      refine ⟨_, n₂.reverse, hrev, List.mem_cons_self, by simp, fun e he => ?_, ?_, ?_⟩
      · rw [cycleEdges_cons, show aρ :: (n₂.reverse ++ cρ :: n₁.reverse ++ [aρ]) =
          (aρ :: n₂.reverse) ++ cρ :: (n₁.reverse ++ [aρ]) by simp, pathEdges_append_cons]
        exact List.mem_append_left _ he
      · rw [← hre₂]
        exact List.nodup_reverse.2 hnd₂
      · rw [← hre₂, pathSet_reverse]
        exact h.symm
  -- the closed curve
  have hL₁eq : z :: cρ :: c :: (m ++ [a, aρ]) = z :: (cρ :: (c :: (m ++ [a]) ++ [aρ])) := by simp
  rw [hL₁eq] at hR₄ hnd₄
  have hw₁ : ∀ e ∈ pathEdges (cρ :: (c :: (m ++ [a]) ++ [aρ])),
      e ∈ cycleEdges (z :: (cρ :: (c :: (m ++ [a]) ++ [aρ]))) :=
    fun e he => mem_cycleEdges_cons_of_mem_pathEdges he
  have hpw₁ : pathSet (cρ :: (c :: (m ++ [a]) ++ [aρ])) = frontier B \ ball z ρ := by
    rw [hR₂]
    simp
  have hI : pathSet (cρ :: (c :: (m ++ [a]) ++ [aρ])) ∩ pathSet (aρ :: (n ++ [cρ])) ⊆
      {cρ, aρ} := by
    rw [hpw₁, hpn, ← hR₃]
    exact fun y ⟨⟨hy, _⟩, hyS⟩ => ⟨hy, hyS.2⟩
  have hF := isSimplePolygon_append hR₄ hL₂ hw₁ hEn (List.nodup_cons.1 hnd₄).2 hndn (by simp)
    (by simp) hcL haL hI (by simp only [List.length_cons, List.length_append]; omega)
  have hFset : polygonSet (cρ :: (c :: (m ++ [a]) ++ aρ :: n)) =
      (frontier B \ ball z ρ) ∪ (B ∩ sphere z ρ) := by
    simp only [polygonSet]
    rw [show cρ :: (c :: (m ++ [a]) ++ aρ :: n ++ [cρ]) =
      (cρ :: (c :: (m ++ [a]))) ++ aρ :: (n ++ [cρ]) by simp, pathSet_append_cons, ← hpw₁, ← hpn]
    rfl
  obtain ⟨φF⟩ := hF.nonempty_plHomeo
  obtain ⟨B', hB'⟩ := ballFilling_two ⟨φF⟩
  have hint : (interior (B \ ball z ρ)).Nonempty := by
    refine ⟨y₀, interior_maximal (t := interior B ∩ (closedBall z ρ)ᶜ) ?_
      (isOpen_interior.inter isClosed_closedBall.isOpen_compl) ⟨hy₀, ?_⟩⟩
    · exact fun y ⟨hyi, hyb⟩ => ⟨interior_subset hyi, fun h => hyb (ball_subset_closedBall h)⟩
    · rw [mem_compl_iff, mem_closedBall, not_le]
      exact hρy
  have heq : B \ ball z ρ = B' := hB'.eq_of_frontier_eq φF (hBk.diff isOpen_ball) hint
    ((frontier_sdiff_ball hBc z hρ.ne').trans hFset.symm)
  rw [← hFset, heq]
  exact hB'

end Excision

/-! ### Caps minus a small box -/

section Box

/-- A point of `ℝⁿ⁺¹` with vanishing first coordinate has the sup norm of its tail. -/
theorem norm_eq_norm_tail {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : w 0 = 0) : ‖w‖ = ‖Fin.tail w‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm w j.succ)
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [hw, norm_zero]; exact norm_nonneg _
  · exact norm_le_pi_norm (Fin.tail w) j

/-- Two points of `ℝⁿ⁺¹` with the same first coordinate are as far apart as their tails. -/
theorem dist_eq_dist_tail {n : ℕ} {u v : Fin (n + 1) → ℝ} (h : u 0 = v 0) :
    dist u v = dist (Fin.tail u) (Fin.tail v) := by
  rw [dist_eq_norm, dist_eq_norm, norm_eq_norm_tail (by simp [h])]
  rfl

/-- The level `{ℓ = r}` read in a chart `e` with first coordinate `ℓ`: the bi-PL homeomorphism
`x ↦ tail (e x)` onto the plane. -/
noncomputable def levelChart {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) (r : ℝ) :
    PLHomeo {x : Fin 3 → ℝ | ℓ x = r} (univ : Set (Fin 2 → ℝ)) :=
  PLHomeo.ofIsPLOn (fun x => Fin.tail (e x)) (fun z => e.symm (levelMap r z))
    ((isPLOn_tail univ).comp (TauCeti.isPLOn_continuousAffineMap e.toContinuousAffineMap _)
      fun _ _ => mem_univ _)
    ((TauCeti.isPLOn_continuousAffineMap e.symm.toContinuousAffineMap univ).comp
      (isPLOn_levelMap r _) fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _)
    (fun z _ => by
      change ℓ (e.symm (Fin.cons r z)) = r
      rw [← he, ContinuousAffineEquiv.apply_symm_apply, Fin.cons_zero])
    (fun x hx => by
      change e.symm (Fin.cons r (Fin.tail (e x))) = x
      have h0 : e x 0 = r := (he x).trans hx
      rw [← h0, Fin.cons_self_tail, ContinuousAffineEquiv.symm_apply_apply])
    (fun z _ => by
      change Fin.tail (e (e.symm (Fin.cons r z))) = z
      rw [ContinuousAffineEquiv.apply_symm_apply, Fin.tail_cons])

theorem levelChart_apply {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) (r : ℝ) (x : {x : Fin 3 → ℝ | ℓ x = r}) :
    ((levelChart he r).homeo x : Fin 2 → ℝ) = Fin.tail (e x) := rfl

/-- **A cap minus a small box at a rim point is a PL disk.** Let `E` be a planar PL disk in the
level `{ℓ = r}`, `e` an affine chart whose first coordinate is `ℓ`, and `p` a rim point. For every
small `ρ > 0`, the part of `E` off the open box `e⁻¹' ball (e p) ρ` is a PL disk whose rim is the
old rim off the box together with the trace of `E` on the box boundary. -/
theorem PLHomeo.eventually_disk_sdiff_box {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x) {E : Set (Fin 3 → ℝ)} {r : ℝ}
    (hE : E ⊆ {x | ℓ x = r}) (Ψ : PLHomeo E (closedDisk 2)) {p : Fin 3 → ℝ}
    (hp : p ∈ chartRim Ψ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ Ψ' : PLHomeo (E \ e ⁻¹' ball (e p) ρ) (closedDisk 2),
      chartRim Ψ' = (chartRim Ψ \ e ⁻¹' ball (e p) ρ) ∪ (E ∩ e ⁻¹' sphere (e p) ρ) := by
  set Λ := levelChart he r
  have hpr : p ∈ {x : Fin 3 → ℝ | ℓ x = r} := hE (chartRim_subset Ψ hp)
  have hfill : IsPLBallFilling 2 (Λ.imageSet (chartRim Ψ)) (Λ.imageSet E) := by
    refine isPLBallFilling_iff.2 ⟨Λ.imageSet_mono (chartRim_subset _), Λ.transport hE Ψ,
      fun y => ?_⟩
    obtain ⟨y, hyT, hyD⟩ := y
    rw [PLHomeo.transport_apply]
    exact ⟨fun hy => ⟨hyT, hyD, hy⟩, fun ⟨_, _, hy⟩ => hy⟩
  have hz : Fin.tail (e p) ∈ frontier (Λ.imageSet E) := by
    rw [hfill.1]
    exact (Λ.mem_imageSet _ ⟨p, hpr⟩).2 hp
  -- membership in the planar picture
  have hmem : ∀ (X : Set (Fin 3 → ℝ)) (x : {x : Fin 3 → ℝ | ℓ x = r}),
      Fin.tail (e x) ∈ Λ.imageSet X ↔ (x : Fin 3 → ℝ) ∈ X := fun X x => Λ.mem_imageSet X x
  have hdist : ∀ x : {x : Fin 3 → ℝ | ℓ x = r},
      dist (Fin.tail (e x)) (Fin.tail (e p)) = dist (e x) (e p) := fun x =>
    (dist_eq_dist_tail (by rw [he, he]; exact x.2.trans hpr.symm)).symm
  filter_upwards [(Λ.transport hE Ψ).eventually_isPLBallFilling_sdiff_ball hz] with ρ hρ
  rw [hfill.1] at hρ
  obtain ⟨-, F, hF⟩ := hρ
  have hD : E \ e ⁻¹' ball (e p) ρ ⊆ {x | ℓ x = r} := fun x hx => hE hx.1
  have hY : Λ.imageSet E \ ball (Fin.tail (e p)) ρ ⊆ (univ : Set (Fin 2 → ℝ)) :=
    fun _ _ => mem_univ _
  have hiff : ∀ x : {x : Fin 3 → ℝ | ℓ x = r},
      (Λ.homeo x : Fin 2 → ℝ) ∈ Λ.imageSet E \ ball (Fin.tail (e p)) ρ ↔
        (x : Fin 3 → ℝ) ∈ E \ e ⁻¹' ball (e p) ρ := fun x => by
    rw [levelChart_apply, Set.mem_sdiff, hmem, mem_ball, hdist]
    rfl
  refine ⟨(Λ.restrictIff hD hY hiff).trans F, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    have h := (hF ((Λ.restrictIff hD hY hiff).homeo ⟨x, hx⟩)).1 hxb
    rw [PLHomeo.restrictIff_apply, levelChart_apply] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨(hmem _ ⟨x, hD hx⟩).1 h1, ?_⟩
      rw [mem_ball, hdist ⟨x, hD hx⟩] at h2
      exact h2
    · refine Or.inr ⟨hx.1, ?_⟩
      rw [mem_sphere, hdist ⟨x, hD hx⟩] at h2
      exact h2
  · intro hx
    have hxD : x ∈ E \ e ⁻¹' ball (e p) ρ := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨chartRim_subset Ψ h1, h2⟩
      · refine ⟨h1, fun h => ?_⟩
        rw [mem_preimage, mem_ball] at h
        rw [mem_preimage, mem_sphere] at h2
        exact (lt_irrefl _) (h2 ▸ h)
    refine ⟨hxD, (hF ((Λ.restrictIff hD hY hiff).homeo ⟨x, hxD⟩)).2 ?_⟩
    rw [PLHomeo.restrictIff_apply, levelChart_apply]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨(hmem _ ⟨x, hD hxD⟩).2 h1, ?_⟩
      rw [mem_ball, hdist ⟨x, hD hxD⟩]
      exact h2
    · refine Or.inr ⟨(hmem _ ⟨x, hD hxD⟩).2 h1, ?_⟩
      rw [mem_sphere, hdist ⟨x, hD hxD⟩]
      exact h2

end Box

end FCT.Geometry
