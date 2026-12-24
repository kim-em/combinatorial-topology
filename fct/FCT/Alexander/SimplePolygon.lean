module

public import FCT.Alexander.Ear

/-!
# Simple polygons as vertex cycles

The planar step of the native Alexander theorem (PLAN §5.2 W3, step 5) cuts ears off simple
polygons. This file sets up the combinatorics of a polygon given by its vertex cycle, a list `l`
of points (`polygonSet l`, from `FCT.Alexander.Ear`), in the form the ear argument consumes.

* **Edges.** `pathEdges l` lists the edges of the polygonal path through `l` as ordered pairs,
  `cycleEdges l` those of the closed polygon. The polygon is the union of the segments of its edges
  (`polygonSet_eq_biUnion`), and relabelling the cycle (`List.IsRotated`) relabels its edges
  (`isRotated_cycleEdges`), so that `polygonSet` is invariant (`polygonSet_eq_of_isRotated`).
* **Simplicity.** `IsSimplePolygon l`: at least three distinct vertices, and two distinct edges
  meet at most in common endpoints. A vertex lies on no edge but its own
  (`IsSimplePolygon.eq_or_eq_of_mem_segment`), every vertex can be brought to the middle of a
  relabelled cycle `a :: b :: c :: l'` (`IsSimplePolygon.exists_isRotated`), and the two edges
  at `b` meet the rest only in `a` and `c` (`IsSimplePolygon.pathSet_inter_subset`).
* **New polygons from old.** A cycle of distinct vertices whose edges are old edges or one new
  edge meeting the polygon only in its endpoints, both of them vertices, is simple
  (`IsSimplePolygon.of_cycleEdges_subset`). This covers cutting off an ear along its diagonal and
  splitting a polygon along a diagonal.
* **Open arcs.** The polygonal path through distinct vertices, edges of a simple polygon, minus
  its two endpoints is preconnected (`IsSimplePolygon.isPreconnected_pathSet_diff`).

Only Mathlib and `TauCeti` are imported (with the sibling `FCT.Alexander.Ear`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### Edges of paths and cycles -/

section Edges

variable {E : Type*}

/-- The **edges of the polygonal path** through a list of points, as ordered pairs. -/
def pathEdges : List E → List (E × E)
  | p :: q :: l => (p, q) :: pathEdges (q :: l)
  | _ => []

@[simp]
theorem pathEdges_nil : pathEdges ([] : List E) = [] := rfl

@[simp]
theorem pathEdges_singleton (p : E) : pathEdges [p] = [] := rfl

@[simp]
theorem pathEdges_cons_cons (p q : E) (l : List E) :
    pathEdges (p :: q :: l) = (p, q) :: pathEdges (q :: l) := rfl

/-- Splitting a path at a point. -/
theorem pathEdges_append_cons : ∀ (l : List E) (x : E) (m : List E),
    pathEdges (l ++ x :: m) = pathEdges (l ++ [x]) ++ pathEdges (x :: m)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | p :: q :: l, x, m => by
    have := pathEdges_append_cons (q :: l) x m
    simp only [List.cons_append] at this ⊢
    rw [pathEdges_cons_cons, pathEdges_cons_cons, this, List.cons_append]

theorem map_fst_pathEdges : ∀ l : List E, (pathEdges l).map Prod.fst = l.dropLast
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by
    rw [pathEdges_cons_cons, List.map_cons, map_fst_pathEdges (q :: l)]
    rfl

theorem map_snd_pathEdges : ∀ l : List E, (pathEdges l).map Prod.snd = l.tail
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by
    rw [pathEdges_cons_cons, List.map_cons, map_snd_pathEdges (q :: l)]
    rfl

theorem fst_mem_of_mem_pathEdges {l : List E} {e : E × E} (he : e ∈ pathEdges l) : e.1 ∈ l :=
  List.mem_of_mem_dropLast (map_fst_pathEdges l ▸ List.mem_map_of_mem he)

theorem snd_mem_of_mem_pathEdges {l : List E} {e : E × E} (he : e ∈ pathEdges l) : e.2 ∈ l :=
  List.mem_of_mem_tail (map_snd_pathEdges l ▸ List.mem_map_of_mem he)

/-- The **edges of the closed polygon** with vertex cycle `l`, as ordered pairs: from each vertex
to the next, and from the last back to the first. -/
def cycleEdges : List E → List (E × E)
  | [] => []
  | p :: l => pathEdges (p :: (l ++ [p]))

@[simp]
theorem cycleEdges_nil : cycleEdges ([] : List E) = [] := rfl

theorem cycleEdges_cons (p : E) (l : List E) : cycleEdges (p :: l) = pathEdges (p :: (l ++ [p])) :=
  rfl

/-- The edges of `a :: b :: c :: l`: the two at `b`, then those of the path `c, …, a`. -/
theorem cycleEdges_cons_cons_cons (a b c : E) (l : List E) :
    cycleEdges (a :: b :: c :: l) = (a, b) :: (b, c) :: pathEdges (c :: (l ++ [a])) := rfl

theorem map_fst_cycleEdges : ∀ l : List E, (cycleEdges l).map Prod.fst = l
  | [] => rfl
  | p :: l => by
    rw [cycleEdges_cons, map_fst_pathEdges, ← List.cons_append, List.dropLast_concat]

theorem map_snd_cycleEdges : ∀ l : List E, (cycleEdges l).map Prod.snd = l.rotate 1
  | [] => rfl
  | p :: l => by
    rw [cycleEdges_cons, map_snd_pathEdges, List.tail_cons, List.rotate_cons_succ,
      List.rotate_zero]

theorem fst_mem_of_mem_cycleEdges {l : List E} {e : E × E} (he : e ∈ cycleEdges l) : e.1 ∈ l :=
  map_fst_cycleEdges l ▸ List.mem_map_of_mem he

theorem snd_mem_of_mem_cycleEdges {l : List E} {e : E × E} (he : e ∈ cycleEdges l) : e.2 ∈ l :=
  List.mem_rotate.1 (map_snd_cycleEdges l ▸ List.mem_map_of_mem he)

theorem exists_mem_cycleEdges_fst {l : List E} {x : E} (hx : x ∈ l) :
    ∃ y, (x, y) ∈ cycleEdges l := by
  rw [← map_fst_cycleEdges l, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  exact ⟨e.2, he⟩

theorem exists_mem_cycleEdges_snd {l : List E} {x : E} (hx : x ∈ l) :
    ∃ y, (y, x) ∈ cycleEdges l := by
  rw [← List.mem_rotate (n := 1), ← map_snd_cycleEdges l, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  exact ⟨e.1, he⟩

/-- Relabelling a cycle by one step relabels its edges by one step. -/
theorem cycleEdges_rotate_one : ∀ l : List E, cycleEdges (l.rotate 1) = (cycleEdges l).rotate 1
  | [] => rfl
  | [_] => by simp [cycleEdges]
  | p :: q :: l => by
    rw [List.rotate_cons_succ, List.rotate_zero, List.cons_append, cycleEdges_cons,
      cycleEdges_cons, List.cons_append, pathEdges_cons_cons, List.rotate_cons_succ,
      List.rotate_zero]
    simpa [List.append_assoc] using pathEdges_append_cons (q :: l) p [q]

theorem cycleEdges_rotate (l : List E) : ∀ n : ℕ, cycleEdges (l.rotate n) = (cycleEdges l).rotate n
  | 0 => by simp
  | n + 1 => by
    rw [← List.rotate_rotate, cycleEdges_rotate_one, cycleEdges_rotate l n, List.rotate_rotate]

theorem isRotated_cycleEdges {l l' : List E} (h : l ~r l') : cycleEdges l ~r cycleEdges l' := by
  obtain ⟨n, rfl⟩ := h
  rw [cycleEdges_rotate]
  exact (List.IsRotated.forall _ n).symm

theorem mem_cycleEdges_iff_of_isRotated {l l' : List E} (h : l ~r l') {e : E × E} :
    e ∈ cycleEdges l ↔ e ∈ cycleEdges l' :=
  (isRotated_cycleEdges h).mem_iff

theorem nodup_cycleEdges {l : List E} (hl : l.Nodup) : (cycleEdges l).Nodup :=
  List.Nodup.of_map Prod.fst (by rwa [map_fst_cycleEdges])

/-- In a list of pairs with distinct first components, the first component determines the
pair. -/
theorem snd_eq_of_mem_of_nodup_map_fst {L : List (E × E)} (hL : (L.map Prod.fst).Nodup)
    {x y y' : E} (hy : (x, y) ∈ L) (hy' : (x, y') ∈ L) : y = y' := by
  induction L with
  | nil => simp at hy
  | cons e L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    rcases List.mem_cons.1 hy with rfl | h1 <;> rcases List.mem_cons.1 hy' with h | h2
    · exact (Prod.ext_iff.1 h).2.symm
    · exact (hL.1 (List.mem_map.2 ⟨_, h2, rfl⟩)).elim
    · subst h
      exact (hL.1 (List.mem_map.2 ⟨_, h1, rfl⟩)).elim
    · exact ih hL.2 h1 h2

/-- In a cycle of distinct vertices, each vertex has one successor. -/
theorem snd_eq_of_mem_cycleEdges {l : List E} (hl : l.Nodup) {x y y' : E}
    (hy : (x, y) ∈ cycleEdges l) (hy' : (x, y') ∈ cycleEdges l) : y = y' :=
  snd_eq_of_mem_of_nodup_map_fst (by rwa [map_fst_cycleEdges]) hy hy'

/-- In a cycle of distinct vertices, each vertex has one predecessor. -/
theorem fst_eq_of_mem_cycleEdges {l : List E} (hl : l.Nodup) {x x' y : E}
    (hx : (x, y) ∈ cycleEdges l) (hx' : (x', y) ∈ cycleEdges l) : x = x' := by
  have hL : ((cycleEdges l).map Prod.swap |>.map Prod.fst).Nodup := by
    rw [List.map_map]
    have : Prod.fst ∘ Prod.swap = (Prod.snd : E × E → E) := rfl
    rw [this, map_snd_cycleEdges]
    exact List.nodup_rotate.2 hl
  exact snd_eq_of_mem_of_nodup_map_fst hL (List.mem_map_of_mem (f := Prod.swap) hx)
    (List.mem_map_of_mem (f := Prod.swap) hx')

/-- Every vertex of a cycle with at least three vertices is the middle of a relabelled cycle
`a :: b :: c :: l'`. -/
theorem exists_isRotated_cons_cons_cons {l : List E} (hl : 3 ≤ l.length) {b : E} (hb : b ∈ l) :
    ∃ a c l', l ~r a :: b :: c :: l' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
  have h1 : s ++ b :: t ~r b :: (t ++ s) := by
    simpa using (List.isRotated_append (l := s) (l' := b :: t))
  obtain ⟨c, m, hm⟩ : ∃ c m, t ++ s = c :: m := by
    rcases h : t ++ s with _ | ⟨c, m⟩
    · have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      simp only [List.length_append, List.length_cons] at hl
      omega
    · exact ⟨c, m, rfl⟩
  obtain ⟨m', a, hm'⟩ : ∃ m' a, m = m' ++ [a] := by
    rcases List.eq_nil_or_concat m with h | ⟨m', a, h⟩
    · subst h
      have := congrArg List.length hm
      simp only [List.length_append, List.length_cons, List.length_nil] at this hl
      omega
    · exact ⟨m', a, by rw [h, List.concat_eq_append]⟩
  refine ⟨a, c, m', h1.trans ?_⟩
  rw [hm, hm']
  simpa using (List.isRotated_append (l := b :: c :: m') (l' := [a]))

/-- The edges in and out of `b` determine the relabelling `a :: b :: c :: l'`. -/
theorem exists_isRotated_of_mem_cycleEdges {l : List E} (hl : l.Nodup) (h3 : 3 ≤ l.length)
    {a b c : E} (hab : (a, b) ∈ cycleEdges l) (hbc : (b, c) ∈ cycleEdges l) :
    ∃ l', l ~r a :: b :: c :: l' := by
  obtain ⟨a', c', l', h⟩ := exists_isRotated_cons_cons_cons h3 (fst_mem_of_mem_cycleEdges hbc)
  have hab' : (a', b) ∈ cycleEdges l :=
    (mem_cycleEdges_iff_of_isRotated h).2 (by simp [cycleEdges_cons])
  have hbc' : (b, c') ∈ cycleEdges l :=
    (mem_cycleEdges_iff_of_isRotated h).2 (by simp [cycleEdges_cons])
  rw [fst_eq_of_mem_cycleEdges hl hab hab', snd_eq_of_mem_cycleEdges hl hbc hbc']
  exact ⟨l', h⟩

/-- The edges of `a :: b :: c :: l'` other than the two at `b` form the path `c, …, a`. -/
theorem mem_cycleEdges_of_mem_pathEdges {a b c : E} {l' : List E} {e : E × E}
    (he : e ∈ pathEdges (c :: (l' ++ [a]))) : e ∈ cycleEdges (a :: b :: c :: l') := by
  rw [cycleEdges_cons_cons_cons]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)

end Edges

/-! ### Polygons as unions of edges -/

section Sets

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem pathSet_cons_eq : ∀ (p : E) (l : List E),
    pathSet (p :: l) = {p} ∪ ⋃ e ∈ pathEdges (p :: l), segment ℝ e.1 e.2
  | p, [] => by simp
  | p, q :: l => by
    ext x
    simp only [pathSet_cons_cons, pathSet_cons_eq q l, pathEdges_cons_cons, List.mem_cons,
      mem_union, mem_singleton_iff, mem_iUnion, exists_prop, exists_eq_or_imp]
    constructor
    · rintro (h | rfl | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl (right_mem_segment ℝ p x))
      · exact Or.inr (Or.inr h)
    · rintro (rfl | h | h)
      · exact Or.inl (left_mem_segment ℝ x q)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-- A path through at least two points is the union of its edges. -/
theorem pathSet_cons_cons_eq (p q : E) (l : List E) :
    pathSet (p :: q :: l) = ⋃ e ∈ pathEdges (p :: q :: l), segment ℝ e.1 e.2 := by
  rw [pathSet_cons_eq, union_eq_right, singleton_subset_iff, mem_iUnion₂]
  exact ⟨(p, q), by simp, left_mem_segment ℝ p q⟩

theorem segment_subset_pathSet {l : List E} {e : E × E} (he : e ∈ pathEdges l) :
    segment ℝ e.1 e.2 ⊆ pathSet l := by
  match l, he with
  | p :: q :: l, he =>
    rw [pathSet_cons_cons_eq]
    exact fun x hx => mem_iUnion₂.2 ⟨e, he, hx⟩

theorem mem_pathSet_iff {p q : E} {l : List E} {x : E} :
    x ∈ pathSet (p :: q :: l) ↔ ∃ e ∈ pathEdges (p :: q :: l), x ∈ segment ℝ e.1 e.2 := by
  rw [pathSet_cons_cons_eq, mem_iUnion₂]
  simp only [exists_prop]

theorem pathSet_append_cons (l : List E) (x : E) (m : List E) :
    pathSet (l ++ x :: m) = pathSet (l ++ [x]) ∪ pathSet (x :: m) := by
  induction l with
  | nil =>
    simp only [List.nil_append, pathSet_singleton]
    refine (union_eq_right.2 (singleton_subset_iff.2 ?_)).symm
    rw [pathSet_cons_eq]
    exact Or.inl rfl
  | cons p l ih =>
    rcases l with _ | ⟨q, l⟩
    · simp only [List.cons_append, List.nil_append, pathSet_cons_cons, pathSet_singleton]
      rw [union_assoc, union_eq_right.2 (singleton_subset_iff.2 ?_)]
      rw [pathSet_cons_eq]
      exact Or.inl rfl
    · simp only [List.cons_append] at ih ⊢
      rw [pathSet_cons_cons, pathSet_cons_cons, ih, union_assoc]

omit [AddCommGroup E] [Module ℝ E] in
theorem pathEdges_map {F : Type*} (f : E → F) : ∀ l : List E,
    pathEdges (l.map f) = (pathEdges l).map (Prod.map f f)
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by
    rw [List.map_cons, List.map_cons, pathEdges_cons_cons, pathEdges_cons_cons, List.map_cons,
      ← List.map_cons, pathEdges_map f (q :: l)]
    rfl

theorem pathSet_map {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) :
    ∀ l : List E, pathSet (l.map f) = f '' pathSet l
  | [] => by simp
  | [_] => by simp
  | p :: q :: l => by
    rw [List.map_cons, List.map_cons, pathSet_cons_cons, pathSet_cons_cons, image_union,
      image_segment, ← List.map_cons, pathSet_map f (q :: l)]

theorem polygonSet_eq_biUnion {l : List E} (hl : l ≠ []) :
    polygonSet l = ⋃ e ∈ cycleEdges l, segment ℝ e.1 e.2 := by
  obtain ⟨p, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rcases l with _ | ⟨q, l⟩
  · simp only [polygonSet, List.nil_append, cycleEdges_cons, pathSet_cons_cons,
      pathSet_singleton, segment_same, union_self, pathEdges_cons_cons, pathEdges_singleton,
      List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_left]
  · rw [polygonSet, cycleEdges_cons, List.cons_append, pathSet_cons_cons_eq]

theorem mem_polygonSet_iff {l : List E} (hl : l ≠ []) {x : E} :
    x ∈ polygonSet l ↔ ∃ e ∈ cycleEdges l, x ∈ segment ℝ e.1 e.2 := by
  rw [polygonSet_eq_biUnion hl, mem_iUnion₂]
  simp only [exists_prop]

theorem segment_subset_polygonSet {l : List E} {e : E × E} (he : e ∈ cycleEdges l) :
    segment ℝ e.1 e.2 ⊆ polygonSet l := by
  have hl : l ≠ [] := by rintro rfl; simp at he
  rw [polygonSet_eq_biUnion hl]
  exact fun x hx => mem_iUnion₂.2 ⟨e, he, hx⟩

theorem mem_polygonSet_of_mem {l : List E} {x : E} (hx : x ∈ l) : x ∈ polygonSet l := by
  obtain ⟨y, hy⟩ := exists_mem_cycleEdges_fst hx
  exact segment_subset_polygonSet hy (left_mem_segment ℝ x y)

/-- Relabelling a cycle does not change its polygon. -/
theorem polygonSet_eq_of_isRotated {l l' : List E} (h : l ~r l') :
    polygonSet l = polygonSet l' := by
  rcases l with _ | ⟨p, l⟩
  · rw [← List.isRotated_nil_iff'.1 h]
  · have hl' : l' ≠ [] := by
      rintro rfl
      exact List.cons_ne_nil _ _ (List.isRotated_nil_iff.1 h)
    rw [polygonSet_eq_biUnion (List.cons_ne_nil p l), polygonSet_eq_biUnion hl']
    ext x
    simp only [mem_iUnion₂, exists_prop, mem_cycleEdges_iff_of_isRotated h]

end Sets

/-! ### Simple polygons -/

section Simple

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {l l' : List E}

/-- A vertex cycle is a **simple polygon** when it has at least three vertices, all distinct, and
two distinct edges meet at most in common endpoints. -/
structure IsSimplePolygon (l : List E) : Prop where
  three_le_length : 3 ≤ l.length
  nodup : l.Nodup
  segment_inter_subset : ∀ e ∈ cycleEdges l, ∀ f ∈ cycleEdges l, e ≠ f →
    segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2}

theorem IsSimplePolygon.of_isRotated (h : IsSimplePolygon l) (hr : l ~r l') :
    IsSimplePolygon l' where
  three_le_length := hr.perm.length_eq ▸ h.three_le_length
  nodup := hr.nodup_iff.1 h.nodup
  segment_inter_subset e he f hf hef :=
    h.segment_inter_subset e ((mem_cycleEdges_iff_of_isRotated hr).2 he) f
      ((mem_cycleEdges_iff_of_isRotated hr).2 hf) hef

theorem isSimplePolygon_iff_of_isRotated (hr : l ~r l') :
    IsSimplePolygon l ↔ IsSimplePolygon l' :=
  ⟨fun h => h.of_isRotated hr, fun h => h.of_isRotated hr.symm⟩

theorem IsSimplePolygon.ne_nil (h : IsSimplePolygon l) : l ≠ [] := by
  rintro rfl
  simpa using h.three_le_length

/-- **A vertex lies on no edge but its own.** -/
theorem IsSimplePolygon.eq_or_eq_of_mem_segment (h : IsSimplePolygon l) {x : E} (hx : x ∈ l)
    {e : E × E} (he : e ∈ cycleEdges l) (hxe : x ∈ segment ℝ e.1 e.2) : x = e.1 ∨ x = e.2 := by
  obtain ⟨y, hy⟩ := exists_mem_cycleEdges_fst hx
  by_cases hey : e = (x, y)
  · exact Or.inl (by rw [hey])
  · exact (h.segment_inter_subset e he (x, y) hy hey ⟨hxe, left_mem_segment ℝ x y⟩).1

/-- A vertex on a path of edges is a vertex of the path. -/
theorem IsSimplePolygon.mem_of_mem_pathSet (h : IsSimplePolygon l) {x : E} (hx : x ∈ l)
    {w : List E} (hw : ∀ e ∈ pathEdges w, e ∈ cycleEdges l) (hxw : x ∈ pathSet w) : x ∈ w := by
  rcases w with _ | ⟨p, m⟩
  · simp at hxw
  · rw [pathSet_cons_eq] at hxw
    rcases hxw with rfl | hxw
    · exact List.mem_cons_self
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hxw
      rcases h.eq_or_eq_of_mem_segment hx (hw e he) hxe with rfl | rfl
      · exact fst_mem_of_mem_pathEdges he
      · exact snd_mem_of_mem_pathEdges he

/-- Two paths of edges of a simple polygon with no common edge meet only in common vertices. -/
theorem IsSimplePolygon.pathSet_inter_pathSet_subset (h : IsSimplePolygon l) {w₁ w₂ : List E}
    (hw₁ : ∀ e ∈ pathEdges w₁, e ∈ cycleEdges l) (hw₂ : ∀ e ∈ pathEdges w₂, e ∈ cycleEdges l)
    (hd : ∀ e ∈ pathEdges w₁, e ∉ pathEdges w₂) (h₁ : 2 ≤ w₁.length) (h₂ : 2 ≤ w₂.length) :
    pathSet w₁ ∩ pathSet w₂ ⊆ {x | x ∈ w₁ ∧ x ∈ w₂} := by
  match w₁, w₂, h₁, h₂ with
  | p :: q :: m, p' :: q' :: m', _, _ =>
    rintro x ⟨hx₁, hx₂⟩
    obtain ⟨e, he, hxe⟩ := mem_pathSet_iff.1 hx₁
    obtain ⟨f, hf, hxf⟩ := mem_pathSet_iff.1 hx₂
    have hef : e ≠ f := fun hef => hd e he (hef ▸ hf)
    obtain ⟨h1, h2⟩ := h.segment_inter_subset e (hw₁ e he) f (hw₂ f hf) hef ⟨hxe, hxf⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with rfl | rfl
      · exact fst_mem_of_mem_pathEdges he
      · exact snd_mem_of_mem_pathEdges he
    · rcases h2 with rfl | rfl
      · exact fst_mem_of_mem_pathEdges hf
      · exact snd_mem_of_mem_pathEdges hf

/-- **The two edges at a vertex meet the rest only in the two neighbours.** -/
theorem IsSimplePolygon.pathSet_inter_subset {a b c : E} {l' : List E}
    (h : IsSimplePolygon (a :: b :: c :: l')) :
    pathSet (c :: (l' ++ [a])) ∩ (segment ℝ a b ∪ segment ℝ b c) ⊆ {a, c} := by
  have hnd := h.nodup
  have hb : b ∉ c :: (l' ++ [a]) := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_append] at hnd ⊢
    tauto
  have hsub := h.pathSet_inter_pathSet_subset (w₁ := c :: (l' ++ [a])) (w₂ := [a, b, c])
    (fun e he => mem_cycleEdges_of_mem_pathEdges he)
    (fun e he => by simp only [pathEdges_cons_cons, pathEdges_singleton, List.mem_cons,
      List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> simp [cycleEdges_cons])
    (fun e he he' => by
      have h1 := fst_mem_of_mem_pathEdges (l := c :: (l' ++ [a])) he
      have h1' : e.1 ∈ (c :: (l' ++ [a])).dropLast :=
        map_fst_pathEdges (c :: (l' ++ [a])) ▸ List.mem_map_of_mem he
      simp only [pathEdges_cons_cons, pathEdges_singleton, List.mem_cons, List.not_mem_nil,
        or_false] at he'
      rcases he' with rfl | rfl
      · rw [← List.cons_append, List.dropLast_concat] at h1'
        simp only [List.nodup_cons, List.mem_cons] at hnd
        simp only [List.mem_cons] at h1'
        tauto
      · exact hb h1)
    (by simp) (by simp)
  intro x hx
  have hx' : x ∈ pathSet [a, b, c] := by
    rw [pathSet_cons_cons, pathSet_cons_cons, pathSet_singleton,
      union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ b c))]
    exact hx.2
  obtain ⟨hx₁, hx₂⟩ := hsub ⟨hx.1, hx'⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₂
  rcases hx₂ with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (hb hx₁).elim
  · exact Or.inr rfl

/-- **New simple polygons from old.** A cycle of at least three distinct vertices whose edges are
edges of a simple polygon or one new edge `d`, whose segment meets the polygon only in its
endpoints, both vertices, is simple. -/
theorem IsSimplePolygon.of_cycleEdges_subset (h : IsSimplePolygon l) {l₀ : List E}
    (h3 : 3 ≤ l₀.length) (hnd : l₀.Nodup) {d : E × E} (hd₁ : d.1 ∈ l) (hd₂ : d.2 ∈ l)
    (hdP : segment ℝ d.1 d.2 ∩ polygonSet l ⊆ {d.1, d.2})
    (hE : ∀ e ∈ cycleEdges l₀, e ∈ cycleEdges l ∨ e = d) : IsSimplePolygon l₀ := by
  refine ⟨h3, hnd, fun e he f hf hef => ?_⟩
  have key : ∀ f ∈ cycleEdges l, f ≠ d →
      segment ℝ d.1 d.2 ∩ segment ℝ f.1 f.2 ⊆ {d.1, d.2} ∩ {f.1, f.2} := by
    rintro f hf - x ⟨hxd, hxf⟩
    have hx := hdP ⟨hxd, segment_subset_polygonSet hf hxf⟩
    have hxl : x ∈ l := by rcases hx with rfl | rfl <;> assumption
    exact ⟨hx, h.eq_or_eq_of_mem_segment hxl hf hxf⟩
  rcases hE e he with he' | rfl <;> rcases hE f hf with hf' | rfl
  · exact h.segment_inter_subset e he' f hf' hef
  · rw [inter_comm, inter_comm {e.1, e.2}]
    exact key e he' hef
  · exact key f hf' (Ne.symm hef)
  · exact (hef rfl).elim

/-! ### Open arcs -/

end Simple

section OpenArc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : List E}

theorem isPreconnected_of_openSegment_subset {x y : E} {t : Set E} (h₁ : openSegment ℝ x y ⊆ t)
    (h₂ : t ⊆ segment ℝ x y) : IsPreconnected t :=
  ((convex_openSegment x y).isPreconnected).subset_closure h₁ (by rwa [closure_openSegment])

/-- A path of edges of a simple polygon through distinct vertices, minus its last point, is
preconnected. -/
theorem IsSimplePolygon.isPreconnected_pathSet_diff_singleton (h : IsSimplePolygon l) {z : E}
    (hz : z ∈ l) : ∀ (x : E) (m : List E), (x :: (m ++ [z])).Nodup →
      (∀ e ∈ pathEdges (x :: (m ++ [z])), e ∈ cycleEdges l) →
      IsPreconnected (pathSet (x :: (m ++ [z])) \ {z})
  | x, [], hnd, _ => by
    have hxz : x ≠ z := by simpa using hnd
    refine isPreconnected_of_openSegment_subset (x := x) (y := z) (fun p hp => ⟨?_, ?_⟩) ?_
    · simp only [List.nil_append, pathSet_cons_cons, pathSet_singleton]
      exact Or.inl (openSegment_subset_segment ℝ x z hp)
    · rintro rfl
      exact hxz (right_mem_openSegment_iff.1 hp)
    · simp only [List.nil_append, pathSet_cons_cons, pathSet_singleton,
        union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ x z))]
      exact sdiff_subset
  | x, y :: m, hnd, hE => by
    have hxy : (x, y) ∈ cycleEdges l := hE _ (by simp)
    have hzseg : z ∉ segment ℝ x y := fun hzs => by
      rcases h.eq_or_eq_of_mem_segment hz hxy hzs with rfl | rfl <;> simp at hnd
    have ih := h.isPreconnected_pathSet_diff_singleton hz y m (List.Nodup.of_cons hnd)
      (fun e he => hE e (by
        rw [List.cons_append, pathEdges_cons_cons]; exact List.mem_cons_of_mem _ he))
    have hyz : y ≠ z := by
      intro hyz
      subst hyz
      simp at hnd
    have heq : pathSet (x :: ((y :: m) ++ [z])) \ {z} =
        segment ℝ x y ∪ (pathSet (y :: (m ++ [z])) \ {z}) := by
      rw [List.cons_append, pathSet_cons_cons, union_sdiff_distrib,
        sdiff_singleton_eq_self hzseg]
    rw [heq]
    refine (convex_segment x y).isPreconnected.union y (right_mem_segment ℝ x y) ⟨?_, hyz⟩ ih
    rw [pathSet_cons_eq]
    exact Or.inl rfl

/-- **Open arcs are preconnected.** A path of edges of a simple polygon through distinct vertices,
minus its two endpoints, is preconnected. -/
theorem IsSimplePolygon.isPreconnected_pathSet_diff (h : IsSimplePolygon l) {x z : E} {m : List E}
    (hx : x ∈ l) (hz : z ∈ l) (hnd : (x :: (m ++ [z])).Nodup)
    (hE : ∀ e ∈ pathEdges (x :: (m ++ [z])), e ∈ cycleEdges l) :
    IsPreconnected (pathSet (x :: (m ++ [z])) \ {x, z}) := by
  rcases m with _ | ⟨y, m⟩
  · have hxz : x ≠ z := by simpa using hnd
    refine isPreconnected_of_openSegment_subset (x := x) (y := z) (fun p hp => ⟨?_, ?_⟩) ?_
    · simp only [List.nil_append, pathSet_cons_cons, pathSet_singleton]
      exact Or.inl (openSegment_subset_segment ℝ x z hp)
    · rintro (rfl | rfl)
      · exact hxz (left_mem_openSegment_iff.1 hp)
      · exact hxz (right_mem_openSegment_iff.1 hp)
    · simp only [List.nil_append, pathSet_cons_cons, pathSet_singleton,
        union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ x z))]
      exact sdiff_subset
  · have hxy : (x, y) ∈ cycleEdges l := hE _ (by simp)
    have hzseg : z ∉ segment ℝ x y := fun hzs => by
      rcases h.eq_or_eq_of_mem_segment hz hxy hzs with rfl | rfl <;> simp at hnd
    have hE' : ∀ e ∈ pathEdges (y :: (m ++ [z])), e ∈ cycleEdges l := fun e he =>
      hE e (by rw [List.cons_append, pathEdges_cons_cons]; exact List.mem_cons_of_mem _ he)
    have hxrest : x ∉ pathSet (y :: (m ++ [z])) := fun hxs => by
      have := h.mem_of_mem_pathSet hx hE' hxs
      exact (List.nodup_cons.1 hnd).1 (by rw [List.cons_append]; exact this)
    have ih := h.isPreconnected_pathSet_diff_singleton hz y m (List.Nodup.of_cons hnd) hE'
    have hyz : y ≠ z := by
      intro hyz
      subst hyz
      simp at hnd
    have hxy' : x ≠ y := by
      intro hxy'
      subst hxy'
      simp at hnd
    have heq : pathSet (x :: ((y :: m) ++ [z])) \ {x, z} =
        (segment ℝ x y \ {x}) ∪ (pathSet (y :: (m ++ [z])) \ {z}) := by
      rw [List.cons_append, pathSet_cons_cons, union_sdiff_distrib]
      congr 1
      · ext p
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun hp => ⟨hp.1, hp.2, fun hpz => hzseg (hpz ▸ hp.1)⟩⟩
      · ext p
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun hp => ⟨hp.1, hp.2.2⟩, fun hp => ⟨hp.1, fun hpx => hxrest (hpx ▸ hp.1), hp.2⟩⟩
    rw [heq]
    have hseg : IsPreconnected (segment ℝ x y \ {x}) :=
      isPreconnected_of_openSegment_subset (x := x) (y := y)
        (fun p hp => ⟨openSegment_subset_segment ℝ x y hp, fun hpx => hxy'
          (left_mem_openSegment_iff.1 (by rw [mem_singleton_iff] at hpx; exact hpx ▸ hp))⟩)
        sdiff_subset
    refine hseg.union y ⟨right_mem_segment ℝ x y, fun h => hxy' (mem_singleton_iff.1 h).symm⟩
      ⟨?_, hyz⟩ ih
    rw [pathSet_cons_eq]
    exact Or.inl rfl

end OpenArc

end FCT.Geometry
