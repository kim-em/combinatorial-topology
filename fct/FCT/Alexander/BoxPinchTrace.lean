module

public import FCT.Alexander.BoxTop

/-!
# The pinched thin filling in normal form

Part of the box-cut plan for the pinched thin fillings of the saddle case of the native Alexander
theorem (`StackPinchThinFillingNormal`, `FCT.Alexander.BoxPinch`), steps E-G of the W3 brief §43a.
Near the pinch the capped stack of the normal form meets the boundary of the cube `[-δ, δ]³` in a
closed polygon: for each loop the gap arc at height `0` and the two vertical segments traced by
its crossing points, and at height `δ` the chains of the level polygon inside the box, from the
crossing point out of one loop to the crossing point into the next.

* **Joining simple paths** (`IsSimplePath.append`, `IsSimplePath.map`), and **cyclic joins**
  (`isSimplePolygon_flatMap`, `mem_polygonSet_flatMap`): paths `a m → b m` and `b m → a (m + 1)`
  close up to a simple polygon when they meet only in common ends.
* **Gap arcs as paths** (`exists_gapPath`): the gap arc between two points of the open top and
  bottom sides of the box is a simple path, a segment or the left arc through two corners.
* **Chains of a simple polygon** (`IsCutChain`, `cutChain`): the vertices strictly between two
  points on edges, with the two points, form a simple path meeting the rest of the polygon only in
  its ends; for the level polygon these are the chains between loops (`pinchChain`,
  `isSimplePath_pinchChain`, `disjoint_pinchChain`), and the vertical segments of the crossing
  points are the tracks (`trackPath`).
* **The trace** (`exists_isSimplePolygon_trace`): the capped stack meets the boundary of the cube
  in one simple polygon.
* **The excision** (`exists_filling_pinch`): the lid is a disk with that rim
  (`IsPLBallFilling.exists_chart_lid`), and the cone over it glues onto the excised ball
  (`IsPLBallFilling.boxExcision`). With no loops the stack is a prism over a disk
  (`exists_filling_pinch_zero`).
* **The normal form** (`stackPinchThinFillingNormal`), hence `stackPinchThinFilling`,
  `rimTouchFillingZero`, and Alexander's theorem from the blocked pieces alone
  (`ballFilling_three_of_blocked`) or from the flat moves and nested petals alone
  (`ballFilling_three_of_flatMove_nested`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Joining simple paths -/

section Join

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The image of a simple path under an injective affine map is a simple path.** -/
theorem IsSimplePath.map {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F)
    (hf : Function.Injective f) {l : List E} (h : IsSimplePath l) : IsSimplePath (l.map f) := by
  refine ⟨h.1.map hf, ?_⟩
  rw [pathEdges_map]
  intro e he e' he' hne y ⟨hy, hy'⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he'
  have hcd : c ≠ d := fun h => hne (h ▸ rfl)
  simp only [Prod.map_fst, Prod.map_snd, ← image_segment] at hy hy'
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨z', hz', hzz⟩ := hy'
  rw [hf hzz] at hz'
  obtain ⟨h1, h2⟩ := h.2 c hc d hd hcd ⟨hz, hz'⟩
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1 <;> rw [h1] <;> simp
  · rcases h2 with h2 | h2 <;> rw [h2] <;> simp

/-- **Two simple paths with a common end and no other common point join to a simple path.** -/
theorem IsSimplePath.append {A B : List E} {b : E} (hA : IsSimplePath (A ++ [b]))
    (hB : IsSimplePath (b :: B)) (hAB : pathSet (A ++ [b]) ∩ pathSet (b :: B) ⊆ {b}) :
    IsSimplePath (A ++ b :: B) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [show A ++ b :: B = (A ++ [b]) ++ B by simp, List.nodup_append]
    refine ⟨hA.1, (List.nodup_cons.1 hB.1).2, fun x hx y hy hxy => ?_⟩
    subst hxy
    have := hAB ⟨mem_pathSet_of_mem hx, mem_pathSet_of_mem (List.mem_cons_of_mem _ hy)⟩
    rw [mem_singleton_iff] at this
    subst this
    exact (List.nodup_cons.1 hB.1).1 hy
  · rw [pathEdges_append_cons]
    have hbA : ∀ e ∈ pathEdges (A ++ [b]), b ∈ segment ℝ e.1 e.2 → b = e.1 ∨ b = e.2 := by
      intro e he hbe
      rcases eq_or_ne A [] with rfl | hA0
      · simp at he
      · exact hA.last_mem hA0 he hbe
    have hbB : ∀ e ∈ pathEdges (b :: B), b ∈ segment ℝ e.1 e.2 → b = e.1 ∨ b = e.2 := by
      intro e he hbe
      rcases eq_or_ne B [] with rfl | hB0
      · simp at he
      · exact hB.head_mem hB0 he hbe
    have cross : ∀ e ∈ pathEdges (A ++ [b]), ∀ f ∈ pathEdges (b :: B),
        segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
      intro e he f hf y ⟨hye, hyf⟩
      have := hAB ⟨segment_subset_pathSet he hye, segment_subset_pathSet hf hyf⟩
      rw [mem_singleton_iff] at this
      subst this
      exact ⟨hbA e he hye, hbB f hf hyf⟩
    intro e he f hf hef
    rw [List.mem_append] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hA.2 e he f hf hef
    · exact cross e he f hf
    · rw [inter_comm, inter_comm {e.1, e.2}]; exact cross f hf e he
    · exact hB.2 e he f hf hef

variable {r : ℕ} {a b : ℕ → E} {A B : ℕ → List E}

/-- The points of the open chain of the first `j` pieces of a cyclic join. -/
theorem mem_pathSet_flatMap_append (j : ℕ) (y : E) :
    y ∈ pathSet ((List.range j).flatMap (fun m => a m :: (A m ++ b m :: B m)) ++ [a j]) ↔
      y = a j ∨ ∃ m < j, y ∈ pathSet (a m :: (A m ++ [b m])) ∨
        y ∈ pathSet (b m :: (B m ++ [a (m + 1)])) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
      show a j :: (A j ++ b j :: B j) ++ [a (j + 1)] = a j :: (A j ++ b j :: (B j ++ [a (j + 1)]))
        by simp, pathSet_append_cons, mem_union, ih,
      show a j :: (A j ++ b j :: (B j ++ [a (j + 1)])) = (a j :: A j) ++ b j :: (B j ++ [a (j + 1)])
        by simp, pathSet_append_cons, mem_union,
      show (a j :: A j) ++ [b j] = a j :: (A j ++ [b j]) by simp]
    constructor
    · rintro ((rfl | ⟨m, hm, h⟩) | h | h)
      · exact Or.inr ⟨j, by omega, Or.inl (mem_pathSet_of_mem List.mem_cons_self)⟩
      · exact Or.inr ⟨m, by omega, h⟩
      · exact Or.inr ⟨j, by omega, Or.inl h⟩
      · exact Or.inr ⟨j, by omega, Or.inr h⟩
    · rintro (rfl | ⟨m, hm, h⟩)
      · exact Or.inr (Or.inr (mem_pathSet_of_mem (by simp)))
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact Or.inl (Or.inr ⟨m, hm, h⟩)
        · rcases h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)

/-- **The points of a cyclic join**: the union of its pieces. -/
theorem mem_polygonSet_flatMap (hr : 1 ≤ r) (ha : a r = a 0) (y : E) :
    y ∈ polygonSet ((List.range r).flatMap (fun m => a m :: (A m ++ b m :: B m))) ↔
      ∃ m < r, y ∈ pathSet (a m :: (A m ++ [b m])) ∨
        y ∈ pathSet (b m :: (B m ++ [a (m + 1)])) := by
  obtain ⟨Y, hY⟩ : ∃ Y, (List.range r).flatMap (fun m => a m :: (A m ++ b m :: B m)) =
      a 0 :: Y := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [List.range_succ_eq_map, List.flatMap_cons]
    exact ⟨_, rfl⟩
  have e : polygonSet ((List.range r).flatMap (fun m => a m :: (A m ++ b m :: B m))) =
      pathSet ((List.range r).flatMap (fun m => a m :: (A m ++ b m :: B m)) ++ [a r]) := by
    rw [hY, ha, polygonSet, List.cons_append]
  rw [e, mem_pathSet_flatMap_append]
  constructor
  · rintro (rfl | h)
    · exact ⟨r - 1, by omega, Or.inr (mem_pathSet_of_mem (by
        rw [show r - 1 + 1 = r by omega]; simp))⟩
    · exact h
  · exact Or.inr

/-- **Cyclic joins of simple paths are simple polygons.** Paths `a m → b m` and `b m → a (m + 1)`
for `m < r` (with `a r = a 0`), all simple, with distinct ends, close up to a simple polygon if
paths of the same kind are disjoint and paths of different kinds meet only in common ends. -/
theorem isSimplePolygon_flatMap (hr : 1 ≤ r) (ha : a r = a 0)
    (hU : ∀ m < r, IsSimplePath (a m :: (A m ++ [b m])))
    (hC : ∀ m < r, IsSimplePath (b m :: (B m ++ [a (m + 1)])))
    (haa : ∀ m < r, ∀ m' < r, a m = a m' → m = m')
    (hbb : ∀ m < r, ∀ m' < r, b m = b m' → m = m')
    (hab : ∀ m < r, ∀ m' < r, a m ≠ b m')
    (hUU : ∀ m < r, ∀ m' < r, m ≠ m' →
      Disjoint (pathSet (a m :: (A m ++ [b m]))) (pathSet (a m' :: (A m' ++ [b m']))))
    (hCC : ∀ m < r, ∀ m' < r, m ≠ m' →
      Disjoint (pathSet (b m :: (B m ++ [a (m + 1)]))) (pathSet (b m' :: (B m' ++ [a (m' + 1)]))))
    (hUC : ∀ m < r, ∀ m' < r, ∀ y ∈ pathSet (a m :: (A m ++ [b m])),
      y ∈ pathSet (b m' :: (B m' ++ [a (m' + 1)])) → y = b m' ∨ y = a (m' + 1))
    (hUC' : ∀ m < r, ∀ m' < r, ∀ y ∈ pathSet (a m :: (A m ++ [b m])),
      y ∈ pathSet (b m' :: (B m' ++ [a (m' + 1)])) → y = a m ∨ y = b m)
    (hB : ∀ m < r, B m ≠ []) :
    IsSimplePolygon ((List.range r).flatMap (fun m => a m :: (A m ++ b m :: B m))) := by
  set f : ℕ → List E := fun m => a m :: (A m ++ b m :: B m) with hf
  set U : ℕ → List E := fun m => a m :: (A m ++ [b m]) with hUd
  set C : ℕ → List E := fun m => b m :: (B m ++ [a (m + 1)]) with hCd
  have mem := fun j y => mem_pathSet_flatMap_append (a := a) (b := b) (A := A) (B := B) j y
  -- the half step: the open chain followed by the next path `a j → b j`
  have half : ∀ j < r, IsSimplePath ((List.range j).flatMap f ++ [a j]) →
      IsSimplePath ((List.range j).flatMap f ++ a j :: (A j ++ [b j])) := by
    intro j hj hO
    refine hO.append (hU j hj) fun y ⟨hy, hy'⟩ => ?_
    rcases (mem j y).1 hy with rfl | ⟨m, hm, h | h⟩
    · rfl
    · exact absurd hy' (Set.disjoint_left.1 (hUU m (by omega) j hj (by omega)) h)
    · rcases hUC' j hj m (by omega) y hy' h with rfl | rfl
      · rfl
      · rcases hUC j hj m (by omega) _ hy' h with e | e
        · exact absurd (hbb j hj m (by omega) e) (by omega)
        · exact absurd e.symm (hab (m + 1) (by omega) j hj)
  have hX : ∀ j < r, ∀ y ∈ pathSet ((List.range j).flatMap f ++ a j :: (A j ++ [b j])),
      y = a j ∨ (∃ m < j, y ∈ pathSet (U m) ∨ y ∈ pathSet (C m)) ∨ y ∈ pathSet (U j) := by
    intro j hj y hy
    rw [pathSet_append_cons] at hy
    rcases hy with hy | hy
    · rcases (mem j y).1 hy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hy)
  have open_ : ∀ j < r, IsSimplePath ((List.range j).flatMap f ++ [a j]) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simp, by simp⟩
    | succ j ih =>
      intro hj
      have h1 := half j (by omega) (ih (by omega))
      have e : (List.range (j + 1)).flatMap f ++ [a (j + 1)] =
          ((List.range j).flatMap f ++ a j :: A j) ++ b j :: (B j ++ [a (j + 1)]) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp [hf]
      rw [e]
      refine IsSimplePath.append (by simpa using h1) (hC j (by omega)) fun y ⟨hy, hy'⟩ => ?_
      rw [show (List.range j).flatMap f ++ a j :: A j ++ [b j] =
        (List.range j).flatMap f ++ a j :: (A j ++ [b j]) by simp] at hy
      rcases hX j (by omega) y hy with rfl | ⟨m, hm, h | h⟩ | h
      · rcases hUC j (by omega) j (by omega) _ (mem_pathSet_of_mem List.mem_cons_self) hy' with
          e | e
        · exact absurd e (hab j (by omega) j (by omega))
        · exact absurd (haa j (by omega) (j + 1) hj e) (by omega)
      · rcases hUC m (by omega) j (by omega) y h hy' with rfl | rfl
        · rfl
        · rcases hUC' m (by omega) j (by omega) _ h hy' with e | e
          · exact absurd (haa (j + 1) hj m (by omega) e) (by omega)
          · exact absurd e (hab (j + 1) hj m (by omega))
      · exact absurd hy' (Set.disjoint_left.1 (hCC m (by omega) j (by omega) (by omega)) h)
      · rcases hUC j (by omega) j (by omega) y h hy' with rfl | rfl
        · rfl
        · rcases hUC' j (by omega) j (by omega) _ h hy' with e | e
          · exact absurd (haa (j + 1) hj j (by omega) e) (by omega)
          · exact absurd e (hab (j + 1) hj j (by omega))
  -- close up
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hfin := half r' (by omega) (open_ r' (by omega))
  obtain ⟨Y, hY⟩ : ∃ Y, (List.range r').flatMap f ++ a r' :: A r' = a 0 :: Y := by
    rcases r' with _ | r''
    · exact ⟨A 0, rfl⟩
    · rw [List.range_succ_eq_map, List.flatMap_cons]
      exact ⟨_, rfl⟩
  have hpoly : (List.range (r' + 1)).flatMap f = a 0 :: (Y ++ b r' :: B r') := by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      show f r' = a r' :: (A r' ++ b r' :: B r') from rfl,
      show (List.range r').flatMap f ++ a r' :: (A r' ++ b r' :: B r') =
        ((List.range r').flatMap f ++ a r' :: A r') ++ b r' :: B r' by simp, hY]
    simp
  have hA' : IsSimplePath (a 0 :: (Y ++ [b r'])) := by
    rw [show a 0 :: (Y ++ [b r']) = (a 0 :: Y) ++ [b r'] by simp, ← hY]
    simpa using hfin
  have hB' : IsSimplePath (b r' :: (B r' ++ [a 0])) := by
    rw [← ha]; exact hC r' (by omega)
  rw [hpoly]
  refine IsSimplePolygon.of_join hA' hB' (fun y ⟨hy, hy'⟩ => ?_) ?_
  · rw [show a 0 :: (Y ++ [b r']) = (a 0 :: Y) ++ [b r'] by simp, ← hY,
      show (List.range r').flatMap f ++ a r' :: A r' ++ [b r'] =
        (List.range r').flatMap f ++ a r' :: (A r' ++ [b r']) by simp] at hy
    rw [← ha] at hy'
    have key : ∀ m < r' + 1, y ∈ pathSet (U m) → y = a 0 ∨ y = b r' := fun m hm h => by
      rcases hUC m hm r' (by omega) y h hy' with e | e
      · exact Or.inr e
      · exact Or.inl (e.trans ha)
    rcases hX r' (by omega) y hy with rfl | ⟨m, hm, h | h⟩ | h
    · exact key r' (by omega) (mem_pathSet_of_mem List.mem_cons_self)
    · exact key m (by omega) h
    · exact absurd hy' (Set.disjoint_left.1 (hCC m (by omega) r' (by omega) (by omega)) h)
    · exact key r' (by omega) h
  · have := hB r' (by omega)
    have : 1 ≤ (B r').length := List.length_pos_iff.2 this
    omega

end Join

/-! ### Gap arcs as paths -/

section GapPath

variable {δ : ℝ}

/-- A two-point path is simple. -/
theorem isSimplePath_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {p q : E} (hpq : p ≠ q) :
    IsSimplePath [p, q] := by
  refine ⟨by simpa using hpq, ?_⟩
  simp only [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton]
  rintro e rfl f rfl hef
  exact absurd rfl hef

/-- The path from a point of the open top side through the two left corners to a point of the
open bottom side is simple. -/
theorem isSimplePath_leftArc (hδ : 0 < δ) {p q : Fin 2 → ℝ} (hp1 : p 1 = δ) (hp0 : |p 0| < δ)
    (hq1 : q 1 = -δ) (hq0 : |q 0| < δ) : IsSimplePath (p :: ([![-δ, δ], ![-δ, -δ]] ++ [q])) := by
  have hp := abs_lt.1 hp0
  have hq := abs_lt.1 hq0
  have hne : ∀ {y z : Fin 2 → ℝ} (j : Fin 2), y j ≠ z j → y ≠ z := fun j h e => h (e ▸ rfl)
  have hext : ∀ {y z : Fin 2 → ℝ}, y 0 = z 0 → y 1 = z 1 → y = z := fun h0 h1 => by
    ext j; fin_cases j
    · exact h0
    · exact h1
  have s1 : ∀ y ∈ segment ℝ p ![-δ, δ], y 1 = δ := fun y hy => segment_apply_eq hp1 (by simp) hy
  have s2 : ∀ y ∈ segment ℝ ![-δ, δ] ![-δ, -δ], y 0 = -δ := fun y hy =>
    segment_apply_eq (j := 0) (by simp) (by simp) hy
  have s3 : ∀ y ∈ segment ℝ ![-δ, -δ] q, y 1 = -δ := fun y hy =>
    segment_apply_eq (by simp) hq1 hy
  refine ⟨?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_or]
    refine ⟨⟨hne 0 (by simp; linarith), hne 1 (by simp; linarith), hne 1 (by linarith)⟩,
      ⟨hne 1 (by simp; linarith), hne 1 (by simp; linarith)⟩, hne 0 (by simp; linarith), ?_,
      trivial⟩
    simp
  · simp only [List.cons_append, List.nil_append, pathEdges_cons_cons, pathEdges_singleton,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl) f (rfl | rfl | rfl) hef y ⟨hy1, hy2⟩ <;>
      simp only [ne_eq, not_true_eq_false] at hef
    · have := s1 y hy1; have := s2 y hy2
      have e : y = ![-δ, δ] := hext (by simp; linarith) (by simp; linarith)
      exact ⟨Or.inr e, Or.inl e⟩
    · have := s1 y hy1; have := s3 y hy2; linarith
    · have := s2 y hy1; have := s1 y hy2
      have e : y = ![-δ, δ] := hext (by simp; linarith) (by simp; linarith)
      exact ⟨Or.inl e, Or.inr e⟩
    · have := s2 y hy1; have := s3 y hy2
      have e : y = ![-δ, -δ] := hext (by simp; linarith) (by simp; linarith)
      exact ⟨Or.inr e, Or.inl e⟩
    · have := s3 y hy1; have := s1 y hy2; linarith
    · have := s3 y hy1; have := s2 y hy2
      have e : y = ![-δ, -δ] := hext (by simp; linarith) (by simp; linarith)
      exact ⟨Or.inl e, Or.inr e⟩

theorem flipEquiv_mem_sphere {y : Fin 2 → ℝ} (hy : y ∈ sphere (0 : Fin 2 → ℝ) δ) :
    flipEquiv y ∈ sphere (0 : Fin 2 → ℝ) δ := by
  rw [mem_sphere_zero_iff_norm, norm_flipEquiv]; exact mem_sphere_zero_iff_norm.1 hy

/-- A point of the closed top or bottom side lies on the box boundary, off the gap. -/
theorem mem_sphere_of_side (hδ : 0 < δ) {p : Fin 2 → ℝ} (hp1 : p 1 = δ ∨ p 1 = -δ)
    (hp0 : |p 0| < δ) : p ∈ sphere (0 : Fin 2 → ℝ) δ ∧ p ≠ ![δ, 0] := by
  have h1 : |p 1| = δ := by rcases hp1 with h | h <;> rw [h] <;> simp [abs_of_pos hδ]
  exact ⟨(mem_sphere_zero_two hδ).2 ⟨⟨hp0.le, h1.le⟩, Or.inr h1⟩, ne_gap_of_side hδ hp1⟩

/-- **The gap arc from a point of the open top side is a simple path.** -/
theorem exists_gapPath_top (hδ : 0 < δ) {p q : Fin 2 → ℝ} (hp1 : p 1 = δ) (hp0 : |p 0| < δ)
    (hq1 : q 1 = δ ∨ q 1 = -δ) (hq0 : |q 0| < δ) (hpq : p ≠ q) :
    ∃ G : List (Fin 2 → ℝ), IsSimplePath (p :: (G ++ [q])) ∧
      pathSet (p :: (G ++ [q])) = gapArc δ p q := by
  rcases hq1 with hq1 | hq1
  · refine ⟨[], isSimplePath_pair hpq, ?_⟩
    rw [List.nil_append, pathSet_cons_cons, pathSet_singleton,
      union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ p q))]
    exact segment_eq_gapArc hδ hp1 hp0 hq1 hq0
  · exact ⟨_, isSimplePath_leftArc hδ hp1 hp0 hq1 hq0, boxArc_eq_gapArc hδ hp1 hp0 hq1 hq0⟩

/-- **The gap arc between two points of the open top and bottom sides is a simple path**: a
segment of a side, or the left arc through the two corners; from the bottom side by the flip. -/
theorem exists_gapPath (hδ : 0 < δ) {p q : Fin 2 → ℝ} (hp1 : p 1 = δ ∨ p 1 = -δ)
    (hp0 : |p 0| < δ) (hq1 : q 1 = δ ∨ q 1 = -δ) (hq0 : |q 0| < δ) (hpq : p ≠ q) :
    ∃ G : List (Fin 2 → ℝ), IsSimplePath (p :: (G ++ [q])) ∧
      pathSet (p :: (G ++ [q])) = gapArc δ p q := by
  rcases hp1 with hp1 | hp1
  · exact exists_gapPath_top hδ hp1 hp0 hq1 hq0 hpq
  · have hf : ∀ y : Fin 2 → ℝ, flipEquiv y 0 = y 0 ∧ flipEquiv y 1 = -y 1 := fun y => by
      simp
    obtain ⟨G, hG, hGs⟩ := exists_gapPath_top hδ (p := flipEquiv p) (q := flipEquiv q)
      (by rw [(hf p).2, hp1, neg_neg]) (by rw [(hf p).1]; exact hp0)
      (by rw [(hf q).2]; rcases hq1 with h | h <;> rw [h] <;> simp)
      (by rw [(hf q).1]; exact hq0) (fun e => hpq (flipEquiv.injective e))
    refine ⟨G.map flipEquiv, ?_, ?_⟩
    · have := hG.map flipEquiv.toLinearMap.toAffineMap flipEquiv.injective
      simpa using this
    · obtain ⟨hps, hpg⟩ := mem_sphere_of_side hδ (Or.inr hp1) hp0
      obtain ⟨hqs, hqg⟩ := mem_sphere_of_side hδ hq1 hq0
      have e := congrArg (fun S => flipEquiv '' S) hGs
      rw [image_flipEquiv_gapArc hδ (flipEquiv_mem_sphere hps)
        (fun h => hpg (by rw [← flipEquiv_flipEquiv p, h, flipEquiv_gap]))
        (flipEquiv_mem_sphere hqs)
        (fun h => hqg (by rw [← flipEquiv_flipEquiv q, h, flipEquiv_gap])),
        flipEquiv_flipEquiv, flipEquiv_flipEquiv, ← pathSet_map_flipEquiv] at e
      simpa using e

end GapPath

/-! ### Chains of a simple polygon between two cut points -/

section Chain

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An end of a segment is not on the part beyond an inner point. -/
theorem notMem_segment_of_mem {p q y : E} (hy : y ∈ segment ℝ p q) (hyp : y ≠ p) :
    p ∉ segment ℝ y q := by
  intro hp
  rw [mem_segment_iff_wbtw] at hy hp
  exact hyp ((wbtw_swap_left_iff ℝ q).1 ⟨hp, hy⟩)

theorem cycSucc_mod {n k : ℕ} (hn : n ≠ 0) : cycSucc n (k % n) = (k + 1) % n := by
  have hk := Nat.mod_lt k (Nat.pos_of_ne_zero hn)
  rw [← Nat.mod_add_mod]
  unfold cycSucc
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
  · rw [show k % n + 1 = n by omega, Nat.mod_self]

/-- The vertices of the **chain of a polygon** `f 0, …, f (n - 1)` between a cut point `y` on the
edge `s` and a cut point `y'` on the edge `s + L` (indices mod `n`): `y`, the vertices
`s + 1, …, s + L`, and `y'`. -/
def chainVertex (f : ℕ → E) (n s L : ℕ) (y y' : E) (j : ℕ) : E :=
  if j = 0 then y else if j ≤ L then f ((s + j) % n) else y'

/-- The **chain of a polygon** between two cut points (`chainVertex`). -/
def cutChain (f : ℕ → E) (n s L : ℕ) (y y' : E) : List E :=
  (List.range (L + 2)).map (chainVertex f n s L y y')

omit [AddCommGroup E] [Module ℝ E] in
theorem cutChain_eq (f : ℕ → E) (n s L : ℕ) (y y' : E) :
    cutChain f n s L y y' = y :: ((List.range L).map (fun i => f ((s + (i + 1)) % n)) ++ [y']) := by
  rw [cutChain, map_range_eq_cons_append]
  simp only [chainVertex, ↓reduceIte, show L + 1 ≠ 0 by omega, show ¬ (L + 1 ≤ L) by omega]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  simp [show i + 1 ≤ L by omega]

variable {f : ℕ → E} {n s L : ℕ} {y y' : E}

/-- A point inside an edge of a simple polygon is not a vertex. -/
theorem IsSimplePolygon.ne_vertex_of_mem_edge (h : IsSimplePolygon ((List.range n).map f))
    {k : ℕ} (hk : k < n) {z : E} (hz : z ∈ segment ℝ (f k) (f (cycSucc n k))) (hz₁ : z ≠ f k)
    (hz₂ : z ≠ f (cycSucc n k)) {i : ℕ} (hi : i < n) : z ≠ f i := by
  rintro rfl
  have he := (mem_cycleEdges_map_range (f := f) (by omega)).2 ⟨k, hk, rfl⟩
  rcases h.eq_or_eq_of_mem_segment (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) he hz with
    e | e
  · exact hz₁ e
  · exact hz₂ e

/-- The data of a chain: cut points inside the edges `s` and `s + L`, and `1 ≤ L < n`. -/
structure IsCutChain (f : ℕ → E) (n s L : ℕ) (y y' : E) : Prop where
  one_le : 1 ≤ L
  lt : L < n
  mem : y ∈ segment ℝ (f (s % n)) (f ((s + 1) % n))
  ne₁ : y ≠ f (s % n)
  ne₂ : y ≠ f ((s + 1) % n)
  mem' : y' ∈ segment ℝ (f ((s + L) % n)) (f ((s + L + 1) % n))
  ne₁' : y' ≠ f ((s + L) % n)
  ne₂' : y' ≠ f ((s + L + 1) % n)

namespace IsCutChain

theorem n_ne_zero (hc : IsCutChain f n s L y y') : n ≠ 0 := by have := hc.lt; omega

/-- Each edge of a chain lies in an edge of the polygon. -/
theorem segment_subset (hc : IsCutChain f n s L y y') {i : ℕ} (hi : i < L + 1) :
    segment ℝ (chainVertex f n s L y y' i) (chainVertex f n s L y y' (i + 1)) ⊆
      segment ℝ (f ((s + i) % n)) (f (cycSucc n ((s + i) % n))) := by
  have hL := hc.one_le
  rw [cycSucc_mod hc.n_ne_zero]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [chainVertex, ↓reduceIte, show (0 + 1 : ℕ) ≠ 0 by omega, show 0 + 1 ≤ L by omega,
      add_zero]
    exact (convex_segment _ _).segment_subset hc.mem (right_mem_segment ℝ _ _)
  · rcases Nat.lt_or_ge i L with hiL | hiL
    · simp only [chainVertex, show i ≠ 0 by omega, show i ≤ L by omega, show i + 1 ≠ 0 by omega,
        show i + 1 ≤ L by omega, ↓reduceIte, ← add_assoc]
      exact subset_rfl
    · obtain rfl : i = L := by omega
      simp only [chainVertex, show i ≠ 0 by omega, le_rfl, show i + 1 ≠ 0 by omega,
        show ¬ (i + 1 ≤ i) by omega, ↓reduceIte]
      exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hc.mem'

/-- A vertex of the polygon on an edge of a chain is an end of that edge. -/
theorem eq_of_vertex_mem (h : IsSimplePolygon ((List.range n).map f))
    (hc : IsCutChain f n s L y y') {i : ℕ} (hi : i < L + 1) {k : ℕ} (hk : k < n)
    (hfk : f k ∈ segment ℝ (chainVertex f n s L y y' i) (chainVertex f n s L y y' (i + 1))) :
    f k = chainVertex f n s L y y' i ∨ f k = chainVertex f n s L y y' (i + 1) := by
  have hL := hc.one_le
  have hn := hc.n_ne_zero
  have he := (mem_cycleEdges_map_range (f := f) hn).2
    ⟨(s + i) % n, Nat.mod_lt _ (by omega), rfl⟩
  have hv := h.eq_or_eq_of_mem_segment (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩) he
    (hc.segment_subset hi hfk)
  rw [cycSucc_mod hn] at hv
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [chainVertex, ↓reduceIte, show (0 + 1 : ℕ) ≠ 0 by omega, show 0 + 1 ≤ L by omega,
      add_zero] at hfk hv ⊢
    rcases hv with e | e
    · rw [e] at hfk
      exact absurd hfk (notMem_segment_of_mem hc.mem hc.ne₁)
    · exact Or.inr e
  · rcases Nat.lt_or_ge i L with hiL | hiL
    · simp only [chainVertex, show i ≠ 0 by omega, show i ≤ L by omega, show i + 1 ≠ 0 by omega,
        show i + 1 ≤ L by omega, ↓reduceIte, ← add_assoc]
      exact hv
    · obtain rfl : i = L := by omega
      simp only [chainVertex, show i ≠ 0 by omega, le_rfl, show i + 1 ≠ 0 by omega,
        show ¬ (i + 1 ≤ i) by omega, ↓reduceIte] at hfk hv ⊢
      rcases hv with e | e
      · exact Or.inl e
      · rw [e, segment_symm] at hfk
        exact absurd hfk (notMem_segment_of_mem (by rw [segment_symm]; exact hc.mem') hc.ne₂')

/-- The cut points are not vertices of the polygon. -/
theorem left_ne_vertex (h : IsSimplePolygon ((List.range n).map f))
    (hc : IsCutChain f n s L y y') {k : ℕ} (hk : k < n) : y ≠ f k := by
  have hn := hc.n_ne_zero
  have hm := hc.mem
  rw [← cycSucc_mod hn] at hm
  exact h.ne_vertex_of_mem_edge (Nat.mod_lt _ (by omega)) hm hc.ne₁
    (by rw [cycSucc_mod hn]; exact hc.ne₂) hk

theorem right_ne_vertex (h : IsSimplePolygon ((List.range n).map f))
    (hc : IsCutChain f n s L y y') {k : ℕ} (hk : k < n) : y' ≠ f k := by
  have hn := hc.n_ne_zero
  have hm := hc.mem'
  rw [← cycSucc_mod hn] at hm
  exact h.ne_vertex_of_mem_edge (Nat.mod_lt _ (by omega)) hm hc.ne₁'
    (by rw [cycSucc_mod hn]; exact hc.ne₂') hk

/-- A chain vertex which is a polygon vertex is an inner vertex of the chain. -/
theorem eq_inner_of_eq_vertex (h : IsSimplePolygon ((List.range n).map f))
    (hc : IsCutChain f n s L y y') {j k : ℕ} (hk : k < n)
    (e : chainVertex f n s L y y' j = f k) : 1 ≤ j ∧ j ≤ L ∧ f k = f ((s + j) % n) := by
  unfold chainVertex at e
  split_ifs at e with h0 h1
  · exact absurd e (hc.left_ne_vertex h hk)
  · exact ⟨by omega, h1, e.symm⟩
  · exact absurd e (hc.right_ne_vertex h hk)

end IsCutChain

/-- **Edges of two chains on different edges of a simple polygon** meet only in common ends which
are vertices of the polygon. -/
theorem IsCutChain.inter_subset {s' L' : ℕ} {z z' : E} (h : IsSimplePolygon ((List.range n).map f))
    (hc : IsCutChain f n s L y y') (hc' : IsCutChain f n s' L' z z') {i i' : ℕ} (hi : i < L + 1)
    (hi' : i' < L' + 1) (hii : (s + i) % n ≠ (s' + i') % n) {p : E}
    (hp : p ∈ segment ℝ (chainVertex f n s L y y' i) (chainVertex f n s L y y' (i + 1)))
    (hp' : p ∈ segment ℝ (chainVertex f n s' L' z z' i') (chainVertex f n s' L' z z' (i' + 1))) :
    ∃ k < n, p = f k ∧ (p = chainVertex f n s L y y' i ∨ p = chainVertex f n s L y y' (i + 1)) ∧
      (p = chainVertex f n s' L' z z' i' ∨ p = chainVertex f n s' L' z z' (i' + 1)) := by
  have hn := hc.n_ne_zero
  have hlt : ∀ m, m % n < n := fun m => Nat.mod_lt _ (by omega)
  have he := (mem_cycleEdges_map_range (f := f) hn).2 ⟨(s + i) % n, hlt _, rfl⟩
  have he' := (mem_cycleEdges_map_range (f := f) hn).2 ⟨(s' + i') % n, hlt _, rfl⟩
  have hne : (f ((s + i) % n), f (cycSucc n ((s + i) % n))) ≠
      (f ((s' + i') % n), f (cycSucc n ((s' + i') % n))) := fun e =>
    hii (List.inj_on_of_nodup_map h.nodup (List.mem_range.2 (hlt _)) (List.mem_range.2 (hlt _))
      (Prod.mk.inj e).1)
  obtain ⟨h1, -⟩ := h.segment_inter_subset _ he _ he' hne
    ⟨hc.segment_subset hi hp, hc'.segment_subset hi' hp'⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k < n, p = f k := by
    rcases h1 with e | e
    · exact ⟨_, hlt _, e⟩
    · exact ⟨_, cycSucc_lt hn, e⟩
  exact ⟨k, hk, rfl, hc.eq_of_vertex_mem h hi hk hp, hc'.eq_of_vertex_mem h hi' hk hp'⟩

/-- **A chain of a simple polygon is a simple path.** -/
theorem IsCutChain.isSimplePath (h : IsSimplePolygon ((List.range n).map f))
    (hc : IsCutChain f n s L y y') : IsSimplePath (cutChain f n s L y y') := by
  have hn := hc.n_ne_zero
  have hL := hc.one_le
  have hLn := hc.lt
  have hlt : ∀ m, m % n < n := fun m => Nat.mod_lt _ (by omega)
  -- the edge indices of the chain differ
  have hidx : ∀ i < L + 1, ∀ i' < L + 1, (s + i) % n = (s + i') % n → i = i' := by
    intro i hi i' hi' e
    rcases le_total i i' with hle | hle
    · have := Nat.sub_mod_eq_zero_of_mod_eq e.symm
      rw [show s + i' - (s + i) = i' - i by omega] at this
      rcases Nat.eq_zero_or_pos (i' - i) with h0 | h0
      · omega
      · exact absurd (Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero this)) (by omega)
    · have := Nat.sub_mod_eq_zero_of_mod_eq e
      rw [show s + i - (s + i') = i - i' by omega] at this
      rcases Nat.eq_zero_or_pos (i - i') with h0 | h0
      · omega
      · exact absurd (Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero this)) (by omega)
  refine ⟨?_, ?_⟩
  · rw [cutChain]
    refine List.Nodup.map_on (fun j hj j' hj' e => ?_) List.nodup_range
    have hj := List.mem_range.1 hj
    have hj' := List.mem_range.1 hj'
    -- inner vertices are vertices; the cut points are not, and they differ
    have hyy : y ≠ y' := by
      have hm := hc.mem
      have hm' := hc.mem'
      rw [← cycSucc_mod hn] at hm hm'
      refine h.ne_of_mem_edge (hlt s) (hlt (s + L)) (fun e => ?_) hm hc.ne₁
        (by rw [cycSucc_mod hn]; exact hc.ne₂) hm'
      have := hidx 0 (by omega) L (by omega) (by simpa using e)
      omega
    unfold chainVertex at e
    split_ifs at e <;> try omega
    · exact absurd e (hc.left_ne_vertex h (hlt _))
    · exact absurd e hyy
    · exact absurd e.symm (hc.left_ne_vertex h (hlt _))
    · have := hidx j (by omega) j' (by omega)
        (List.inj_on_of_nodup_map h.nodup (List.mem_range.2 (hlt _))
          (List.mem_range.2 (hlt _)) e)
      exact this
    · exact absurd e.symm (hc.right_ne_vertex h (hlt _))
    · exact absurd e.symm hyy
    · exact absurd e (hc.right_ne_vertex h (hlt _))
  · rw [cutChain, show L + 2 = (L + 1) + 1 by omega, pathEdges_map_range]
    intro e he e' he' hee p ⟨hp, hp'⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 he'
    have hi := List.mem_range.1 hi
    have hi' := List.mem_range.1 hi'
    have hii : i ≠ i' := fun e => hee (by rw [e])
    obtain ⟨k, -, -, h1, h2⟩ := hc.inter_subset h hc hi hi' (fun e => hii (hidx i hi i' hi' e))
      hp hp'
    exact ⟨h1, h2⟩

/-- **Chains of a simple polygon on disjoint sets of edges are disjoint.** -/
theorem IsCutChain.disjoint {s' L' : ℕ} {z z' : E} (h : IsSimplePolygon ((List.range n).map f))
    (hc : IsCutChain f n s L y y') (hc' : IsCutChain f n s' L' z z')
    (hd : ∀ i < L + 1, ∀ i' < L' + 1, (s + i) % n ≠ (s' + i') % n) :
    Disjoint (pathSet (cutChain f n s L y y')) (pathSet (cutChain f n s' L' z z')) := by
  have hn := hc.n_ne_zero
  have hlt : ∀ m, m % n < n := fun m => Nat.mod_lt _ (by omega)
  rw [Set.disjoint_left]
  intro p hp hp'
  rw [cutChain] at hp hp'
  obtain ⟨i, hi, hpi⟩ := mem_pathSet_map_range hp
  obtain ⟨i', hi', hpi'⟩ := mem_pathSet_map_range hp'
  obtain ⟨k, hk, rfl, h1, h2⟩ := hc.inter_subset h hc' hi hi' (hd i hi i' hi') hpi hpi'
  have hj : ∃ j ≤ L, k = (s + j) % n := by
    rcases h1 with e | e
    · obtain ⟨-, hj, e'⟩ := hc.eq_inner_of_eq_vertex h (j := i) hk e.symm
      exact ⟨i, hj, List.inj_on_of_nodup_map h.nodup (List.mem_range.2 hk)
        (List.mem_range.2 (hlt _)) e'⟩
    · obtain ⟨-, hj, e'⟩ := hc.eq_inner_of_eq_vertex h (j := i + 1) hk e.symm
      exact ⟨i + 1, hj, List.inj_on_of_nodup_map h.nodup (List.mem_range.2 hk)
        (List.mem_range.2 (hlt _)) e'⟩
  have hj' : ∃ j ≤ L', k = (s' + j) % n := by
    rcases h2 with e | e
    · obtain ⟨-, hj, e'⟩ := hc'.eq_inner_of_eq_vertex h (j := i') hk e.symm
      exact ⟨i', hj, List.inj_on_of_nodup_map h.nodup (List.mem_range.2 hk)
        (List.mem_range.2 (hlt _)) e'⟩
    · obtain ⟨-, hj, e'⟩ := hc'.eq_inner_of_eq_vertex h (j := i' + 1) hk e.symm
      exact ⟨i' + 1, hj, List.inj_on_of_nodup_map h.nodup (List.mem_range.2 hk)
        (List.mem_range.2 (hlt _)) e'⟩
  obtain ⟨j, hjL, rfl⟩ := hj
  obtain ⟨j', hjL', e⟩ := hj'
  exact hd j (by omega) j' (by omega) e

end Chain

/-! ### The indices of the chains at the pinch -/

section Index

variable {n r : ℕ} {α β : ℕ → ℕ}

/-- The index of the first vertex of the loop after loop `m`, cyclically: `α (m + 1)`, or
`α 0 + n` after the last loop. -/
def nextStart (α : ℕ → ℕ) (r n m : ℕ) : ℕ := if m + 1 < r then α (m + 1) else α 0 + n

/-- The number of vertices of the chain after loop `m`, between the loops. -/
def pinchLen (α β : ℕ → ℕ) (r n m : ℕ) : ℕ := nextStart α r n m - β m - 1

theorem mod_eq_sub_of_lt_two_mul {k : ℕ} (h1 : n ≤ k) (h2 : k < n + n) : k % n = k - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

variable (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
  (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
include hαβ hsep

/-- The basic index facts of the chain after loop `m`. -/
theorem pinch_index {m : ℕ} (hm : m < r) :
    1 ≤ pinchLen α β r n m ∧ pinchLen α β r n m < n ∧ (m + 1) % r < r ∧
      (β m + pinchLen α β r n m) % n = (α ((m + 1) % r) + n - 1) % n ∧
      (β m + pinchLen α β r n m + 1) % n = α ((m + 1) % r) := by
  have hr : 0 < r := by omega
  have h0 := hαβ 0 hr
  have hm' := hαβ m hm
  have hb0 : β 0 ≤ β m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact le_rfl
    · have := hsep 0 hr m hm h; omega
  unfold pinchLen nextStart
  split_ifs with h
  · have h1 := hsep m hm (m + 1) h (by omega)
    have h2 := hαβ (m + 1) h
    rw [Nat.mod_eq_of_lt h]
    refine ⟨by omega, by omega, h, ?_, ?_⟩
    · rw [show β m + (α (m + 1) - β m - 1) = (α (m + 1) - 1) by omega,
        show α (m + 1) + n - 1 = (α (m + 1) - 1) + n by omega, Nat.add_mod_right]
    · rw [show β m + (α (m + 1) - β m - 1) + 1 = α (m + 1) by omega, Nat.mod_eq_of_lt (by omega)]
  · obtain rfl : m = r - 1 := by omega
    rw [show r - 1 + 1 = r by omega, Nat.mod_self]
    refine ⟨by omega, by omega, hr, ?_, ?_⟩
    · rw [show β (r - 1) + (α 0 + n - β (r - 1) - 1) = α 0 + n - 1 by omega]
    · rw [show β (r - 1) + (α 0 + n - β (r - 1) - 1) + 1 = α 0 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

/-- **The edges of different chains differ.** -/
theorem pinch_index_ne {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') {i i' : ℕ}
    (hi : i < pinchLen α β r n m + 1) (hi' : i' < pinchLen α β r n m' + 1) :
    (β m + i) % n ≠ (β m' + i') % n := by
  have key : ∀ {m m' : ℕ}, m < r → m' < r → m < m' → ∀ {i i' : ℕ},
      i < pinchLen α β r n m + 1 → i' < pinchLen α β r n m' + 1 →
        (β m + i) % n ≠ (β m' + i') % n := by
    intro m m' hm hm' hmm i i' hi hi'
    have hr : 0 < r := by omega
    have h0 := hαβ 0 hr
    have hmn := hαβ m hm
    have hb0 : β 0 ≤ β m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact le_rfl
      · have := hsep 0 hr m hm h; omega
    have hmn' := hαβ m' hm'
    have hm1 : m + 1 < r := by omega
    have h1 := hsep m hm (m + 1) hm1 (by omega)
    have h2 : α (m + 1) ≤ α m' := by
      rcases Nat.lt_or_ge (m + 1) m' with h | h
      · have := hsep (m + 1) hm1 m' hm' h; have := hαβ (m + 1) hm1; omega
      · rw [show m' = m + 1 by omega]
    unfold pinchLen nextStart at hi hi'
    simp only [hm1, ↓reduceIte] at hi
    rw [Nat.mod_eq_of_lt (a := β m + i) (by have := hαβ (m + 1) hm1; omega)]
    split_ifs at hi' with h'
    · have := hsep m' hm' (m' + 1) h' (by omega)
      have := hαβ (m' + 1) h'
      rw [Nat.mod_eq_of_lt (a := β m' + i') (by omega)]
      omega
    · rcases Nat.lt_or_ge (β m' + i') n with h3 | h3
      · rw [Nat.mod_eq_of_lt h3]; omega
      · rw [mod_eq_sub_of_lt_two_mul h3 (by omega)]; omega
  rcases lt_or_gt_of_ne hmm with h | h
  · exact key hm hm' h hi hi'
  · exact fun e => key hm' hm h hi' hi e.symm

/-- **The vertices of the chains lie at the pinch**: they belong to no loop. -/
theorem pinch_vertex_free {m : ℕ} (hm : m < r) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ pinchLen α β r n m) : ∀ m' < r, ¬ (α m' ≤ (β m + i) % n ∧ (β m + i) % n ≤ β m') := by
  intro m' hm' ⟨h1, h2⟩
  have hmn := hαβ m hm
  have hmn' := hαβ m' hm'
  have hr : 0 < r := by omega
  have h0 := hαβ 0 hr
  have hle : ∀ {j j' : ℕ}, j < r → j' < r → j ≤ j' → β j ≤ β j' ∧ α j ≤ α j' := by
    intro j j' hj hj' h
    rcases h.lt_or_eq with h | rfl
    · have := hsep j hj j' hj' h; have := hαβ j hj; have := hαβ j' hj'; omega
    · exact ⟨le_rfl, le_rfl⟩
  unfold pinchLen nextStart at hi
  split_ifs at hi with hm1
  · have h3 := hαβ (m + 1) hm1
    rw [Nat.mod_eq_of_lt (by omega)] at h1 h2
    rcases le_or_gt m' m with h | h
    · have := (hle hm' hm h).1; omega
    · have := (hle hm1 hm' (by omega)).2; omega
  · have hb := (hle hm' hm (by omega)).1
    rcases Nat.lt_or_ge (β m + i) n with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at h1 h2; omega
    · rw [mod_eq_sub_of_lt_two_mul h3 (by omega)] at h1 h2
      have := (hle hr hm' (Nat.zero_le _)).2; omega

omit hsep in
/-- **Every edge of the level polygon is an edge of a loop or of a chain.** -/
theorem pinch_cover (hr : 0 < r) {k : ℕ} (hk : k < n) :
    (∃ m < r, α m ≤ k ∧ k < β m) ∨ ∃ m < r, ∃ i < pinchLen α β r n m + 1, (β m + i) % n = k := by
  classical
  have h0 := hαβ 0 hr
  have hlast := hαβ (r - 1) (by omega)
  by_cases hk0 : k < α 0
  · refine Or.inr ⟨r - 1, by omega, k + n - β (r - 1), ?_, ?_⟩
    · unfold pinchLen nextStart; simp only [show ¬ (r - 1 + 1 < r) by omega, ↓reduceIte]; omega
    · rw [show β (r - 1) + (k + n - β (r - 1)) = k + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk]
  · set m := Nat.findGreatest (fun m => α m ≤ k) (r - 1) with hmdef
    have hmr : m ≤ r - 1 := Nat.findGreatest_le _
    have hmk : α m ≤ k := Nat.findGreatest_spec (P := fun m => α m ≤ k) (m := 0) (Nat.zero_le _)
      (by omega)
    by_cases hkb : k < β m
    · exact Or.inl ⟨m, by omega, hmk, hkb⟩
    · refine Or.inr ⟨m, by omega, k - β m, ?_, ?_⟩
      · unfold pinchLen nextStart
        split_ifs with hm1
        · have := Nat.findGreatest_is_greatest (P := fun m => α m ≤ k) (n := r - 1)
            (k := m + 1) (by omega) (by omega)
          simp only [not_le] at this
          omega
        · omega
      · rw [show β m + (k - β m) = k by omega, Nat.mod_eq_of_lt hk]

end Index

/-! ### The chains of the level polygon at the top of the box -/

section PinchChain

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
  {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}

/-- The **chain of the level-`δ` polygon after loop `m`**: from the crossing point out of loop `m`
through the vertices at the pinch to the crossing point into the next loop. -/
def pinchChain (n : ℕ) (P w : ℕ → Fin 2 → ℝ) (δ : ℝ) (r : ℕ) (α β : ℕ → ℕ)
    (x x' : ℕ → ℝ → Fin 2 → ℝ) (m : ℕ) : List (Fin 2 → ℝ) :=
  cutChain (stackVertex P w δ) n (β m) (pinchLen α β r n m) (x m δ) (x' ((m + 1) % r) δ)

variable (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
  (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
  (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
  (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
include hq hαβ hsep hoff hw hW

omit hq in
/-- The vertices of the chains lie in the open box. -/
theorem norm_pinch_vertex_lt {m : ℕ} (hm : m < r) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ pinchLen α β r n m) : ‖stackVertex P w δ ((β m + i) % n)‖ < δ := by
  have hδ := (hW m hm).pos
  have hn : 0 < n := by have := hαβ m hm; omega
  have hk := Nat.mod_lt (β m + i) hn
  have hP : P ((β m + i) % n) = 0 := not_not.1 fun h => by
    obtain ⟨m', hm', h'⟩ := (hoff _ hk).1 h
    exact pinch_vertex_free hαβ hsep hm hi1 hi m' hm' h'
  exact norm_stackVertex_lt hδ ⟨hδ.le, le_rfl⟩ hP (hw _ hk)

/-- **The chain after each loop cuts the level polygon at the crossing points** (`IsCutChain`). -/
theorem isCutChain_pinch {m : ℕ} (hm : m < r) :
    IsCutChain (stackVertex P w δ) n (β m) (pinchLen α β r n m) (x m δ)
      (x' ((m + 1) % r) δ) := by
  obtain ⟨h1, h2, hm1, h4, h5⟩ := pinch_index hαβ hsep (n := n) hm
  have hW' := hW m hm
  have hW'' := hW _ hm1
  have hδ := hW'.pos
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have hmn := hαβ m hm
  have hmn' := hαβ _ hm1
  have hx := mem_sphere_zero_iff_norm.1 (hW'.x_mem_sphere hδ')
  have hx' := mem_sphere_zero_iff_norm.1 (hW''.x'_mem_sphere hδ')
  have hb1 := norm_stackVertex_lt (P := P) (w := w) hδ hδ'
    (loop_ends_zero hq hαβ hsep hoff hm).1 (hw _ hmn.2)
  have hpr := norm_stackVertex_lt (P := P) (w := w) hδ hδ'
    (loop_ends_zero hq hαβ hsep hoff hm1).2 (hw _ (Nat.mod_lt _ (by omega)))
  have hβ : β m % n = β m := Nat.mod_eq_of_lt (by omega)
  have hβ1 : (β m + 1) % n = β m + 1 := Nat.mod_eq_of_lt hmn.2
  have hseg' := hW''.x'_seg δ hδ'
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hβ, hβ1]; exact hW'.x_seg δ hδ'
  · rw [hβ]; intro e; have := (hW'.far δ hδ').2; rw [← e, hx] at this; exact lt_irrefl _ this
  · rw [hβ1]; intro e; rw [e] at hx; rw [hx] at hb1; exact lt_irrefl _ hb1
  · rw [h4, h5]; exact hseg'
  · rw [h4]; intro e; rw [e] at hx'; rw [hx'] at hpr; exact lt_irrefl _ hpr
  · rw [h5]; intro e; have := (hW''.far δ hδ').1; rw [← e, hx'] at this
    exact lt_irrefl _ this

/-- The points of a chain lie on the level polygon, and inside the open box apart from its
ends. -/
theorem mem_pinchChain {m : ℕ} (hm : m < r) {y : Fin 2 → ℝ}
    (hy : y ∈ pathSet (pinchChain n P w δ r α β x x' m)) :
    y ∈ polygonSet (stackPolygon n P w δ) ∧
      (‖y‖ < δ ∨ y = x m δ ∨ y = x' ((m + 1) % r) δ) := by
  have hc := isCutChain_pinch hq hαβ hsep hoff hw hW hm
  have hn := hc.n_ne_zero
  have hL := hc.one_le
  obtain ⟨-, -, hm1, -, -⟩ := pinch_index hαβ hsep (n := n) hm
  have hδ := (hW m hm).pos
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  set L := pinchLen α β r n m
  set g := chainVertex (stackVertex P w δ) n (β m) L (x m δ) (x' ((m + 1) % r) δ)
  unfold pinchChain cutChain at hy
  obtain ⟨i, hi, hyi⟩ := mem_pathSet_map_range hy
  refine ⟨segment_subset_polygonSet ((mem_cycleEdges_map_range hn).2
    ⟨(β m + i) % n, Nat.mod_lt _ (by omega), rfl⟩) (hc.segment_subset hi hyi), ?_⟩
  have hin : ∀ j, 1 ≤ j → j ≤ L → ‖g j‖ < δ := fun j hj1 hjL => by
    simp only [g, chainVertex, show j ≠ 0 by omega, hjL, ↓reduceIte]
    exact norm_pinch_vertex_lt hαβ hsep hoff hw hW hm hj1 hjL
  have hg0 : g 0 = x m δ := by simp [g, chainVertex]
  have hgL : g (L + 1) = x' ((m + 1) % r) δ := by
    simp [g, chainVertex]
  have hx := mem_sphere_zero_iff_norm.1 ((hW m hm).x_mem_sphere hδ')
  have hx' := mem_sphere_zero_iff_norm.1 ((hW _ hm1).x'_mem_sphere hδ')
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · by_cases hy0 : y = g 0
    · exact Or.inr (Or.inl (hy0.trans hg0))
    · exact Or.inl (norm_lt_of_mem_segment (by show ‖g 0‖ ≤ δ; rw [hg0, hx]) (hin 1 le_rfl hL) hyi hy0)
  · rw [segment_symm] at hyi
    by_cases hy1 : y = g (i + 1)
    · rcases Nat.lt_or_ge i L with h | h
      · exact Or.inl (hy1 ▸ hin (i + 1) (by omega) (by omega))
      · obtain rfl : i = L := by omega
        exact Or.inr (Or.inr (hy1.trans hgL))
    · refine Or.inl (norm_lt_of_mem_segment ?_ (hin i hi0 (by omega)) hyi hy1)
      rcases Nat.lt_or_ge i L with h | h
      · exact (hin (i + 1) (by omega) (by omega)).le
      · obtain rfl : i = L := by omega
        show ‖g (L + 1)‖ ≤ δ
        rw [hgL, hx']

/-- **The chains are simple paths.** -/
theorem isSimplePath_pinchChain (hP : IsSimplePolygon (stackPolygon n P w δ)) {m : ℕ}
    (hm : m < r) : IsSimplePath (pinchChain n P w δ r α β x x' m) :=
  (isCutChain_pinch hq hαβ hsep hoff hw hW hm).isSimplePath hP

/-- **The chains after different loops are disjoint.** -/
theorem disjoint_pinchChain (hP : IsSimplePolygon (stackPolygon n P w δ)) {m m' : ℕ}
    (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') :
    Disjoint (pathSet (pinchChain n P w δ r α β x x' m))
      (pathSet (pinchChain n P w δ r α β x x' m')) :=
  (isCutChain_pinch hq hαβ hsep hoff hw hW hm).disjoint hP
    (isCutChain_pinch hq hαβ hsep hoff hw hW hm') fun _ hi _ hi' =>
      pinch_index_ne hαβ hsep hm hm' hmm hi hi'

/-- **In the closed box, the level-`δ` polygon is the union of the chains** (with the crossing
points). An edge of a loop meets the closed box only in crossing points; the edge out of a loop is
split by its crossing point into a part of the outer path and the first edge of the chain, and
the same for the edge into a loop; the other edges of the polygon are edges of chains. -/
theorem mem_pinchChain_of_mem (hr : 0 < r) {y : Fin 2 → ℝ}
    (hy : y ∈ polygonSet (stackPolygon n P w δ)) (hyb : ‖y‖ ≤ δ) :
    (∃ m < r, y ∈ pathSet (pinchChain n P w δ r α β x x' m)) ∨
      ∃ m < r, y = x m δ ∨ y = x' m δ := by
  have hn : 0 < n := by have := hαβ 0 hr; omega
  have hδ := (hW 0 hr).pos
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  set v := stackVertex P w δ
  rw [stackPolygon, polygonSet_map_range _ (by omega)] at hy
  obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
  rw [Finset.mem_range] at hk
  have houter : ∀ m < r, y ∈ pathSet (loopOuter P w (α m) (β m) δ (x m δ) (x' m δ)) →
      ∃ m < r, y = x m δ ∨ y = x' m δ := fun m hm h =>
    ⟨m, hm, (hW m hm).outer δ hδ' y h (mem_closedBall_zero_iff.2 hyb)⟩
  rcases pinch_cover hαβ hr hk with ⟨m, hm, h1, h2⟩ | ⟨m, hm, i, hi, rfl⟩
  · have hmn := hαβ m hm
    rw [show cycSucc n k = k + 1 by simp only [cycSucc, show k + 1 < n by omega, ↓reduceIte]]
      at hyk
    exact Or.inr (houter m hm (segment_subset_loopOuter_mid h1 h2 _ _ hyk))
  · have hc := isCutChain_pinch hq hαβ hsep hoff hw hW hm
    obtain ⟨hL, -, hm1, h4, h5⟩ := pinch_index hαβ hsep (n := n) hm
    have hmn := hαβ m hm
    set L := pinchLen α β r n m
    have hedge : ∀ j < L + 1, segment ℝ
        (chainVertex v n (β m) L (x m δ) (x' ((m + 1) % r) δ) j)
        (chainVertex v n (β m) L (x m δ) (x' ((m + 1) % r) δ) (j + 1)) ⊆
          pathSet (pinchChain n P w δ r α β x x' m) := fun j hj =>
      segment_subset_pathSet_map_range hj
    rw [cycSucc_mod (by omega)] at hyk
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hmn.2] at hyk
      rcases mem_segment_or_mem_segment ((hW m hm).x_seg δ hδ') hyk with h | h
      · exact Or.inr (houter m hm (segment_subset_loopOuter_last hmn.1 _ _ h))
      · refine Or.inl ⟨m, hm, hedge 0 (by omega) ?_⟩
        simpa [chainVertex, show 1 ≤ L by omega, Nat.mod_eq_of_lt hmn.2] using h
    · rcases Nat.lt_or_ge i L with hiL | hiL
      · refine Or.inl ⟨m, hm, hedge i (by omega) ?_⟩
        simpa [chainVertex, show i ≠ 0 by omega, show i ≤ L by omega, show i + 1 ≤ L by omega,
          ← add_assoc] using hyk
      · obtain rfl : i = L := by omega
        rw [h4, show (β m + L + 1) % n = α ((m + 1) % r) from h5] at hyk
        rcases mem_segment_or_mem_segment ((hW _ hm1).x'_seg δ hδ') hyk with h | h
        · refine Or.inl ⟨m, hm, hedge L (by omega) ?_⟩
          simpa [chainVertex, show L ≠ 0 by omega, h4] using h
        · obtain ⟨m', hm', e⟩ := houter _ hm1
            (segment_subset_loopOuter_first (hαβ _ hm1).1 _ _ h)
          exact Or.inr ⟨m', hm', e⟩

end PinchChain

/-! ### The track path of a loop -/

section Track

variable {δ : ℝ} {x x' : ℝ → Fin 2 → ℝ} {G : List (Fin 2 → ℝ)}

theorem levelAffine_injective (t : ℝ) : Function.Injective (levelAffine t) := fun y z e => by
  have := congrArg Fin.tail e
  simpa [levelAffine_apply] using this

theorem eq_levelAffine {p : Fin 3 → ℝ} {t : ℝ} {y : Fin 2 → ℝ} (h0 : p 0 = t)
    (h1 : Fin.tail p = y) : p = levelAffine t y := by
  rw [← h0, ← h1, levelAffine_tail]

/-- The **track path of a loop** in `ℝ³`: down the segment traced by the crossing point `x'`,
along a path `x' 0, G, x 0` at height `0`, and up the segment traced by `x`. -/
noncomputable def trackPath (δ : ℝ) (x x' : ℝ → Fin 2 → ℝ) (G : List (Fin 2 → ℝ)) :
    List (Fin 3 → ℝ) :=
  levelAffine δ (x' δ) :: ((levelAffine 0 (x' 0) :: (G.map (levelAffine 0) ++
    [levelAffine 0 (x 0)])) ++ [levelAffine δ (x δ)])

theorem pathSet_pair {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) :
    pathSet [p, q] = segment ℝ p q := by
  rw [pathSet_cons_cons, pathSet_singleton,
    union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ _ _))]

theorem pathSet_trackPath : pathSet (trackPath δ x x' G) =
    segment ℝ (levelAffine 0 (x' 0)) (levelAffine δ (x' δ)) ∪
      (levelAffine 0 '' pathSet (x' 0 :: (G ++ [x 0])) ∪
        segment ℝ (levelAffine 0 (x 0)) (levelAffine δ (x δ))) := by
  rw [trackPath, List.cons_append, pathSet_cons_cons, segment_symm,
    show levelAffine 0 (x' 0) :: ((G.map (levelAffine 0) ++ [levelAffine 0 (x 0)]) ++
      [levelAffine δ (x δ)]) = (levelAffine 0 (x' 0) :: G.map (levelAffine 0)) ++
        levelAffine 0 (x 0) :: [levelAffine δ (x δ)] by simp,
    pathSet_append_cons, pathSet_pair,
    show (levelAffine 0 (x' 0) :: G.map (levelAffine 0)) ++ [levelAffine 0 (x 0)] =
      (x' 0 :: (G ++ [x 0])).map (levelAffine 0) by simp, pathSet_map]

/-- **The points of a track path, by levels.** -/
theorem mem_pathSet_trackPath (hδ : 0 < δ) {u v u' v' : Fin 2 → ℝ}
    (hx : ∀ t, x t = u + t • v) (hx' : ∀ t, x' t = u' + t • v') (p : Fin 3 → ℝ) :
    p ∈ pathSet (trackPath δ x x' G) ↔
      (p 0 = 0 ∧ Fin.tail p ∈ pathSet (x' 0 :: (G ++ [x 0]))) ∨
        (p 0 ∈ Icc 0 δ ∧ (Fin.tail p = x (p 0) ∨ Fin.tail p = x' (p 0))) := by
  rw [pathSet_trackPath, mem_union, mem_union, mem_segment_levelAffine_iff_of_affine hδ hx',
    mem_segment_levelAffine_iff_of_affine hδ hx, mem_image_levelAffine]
  tauto

/-- **A track path is a simple path** when the two crossing points never meet and the path at
height `0` is simple. -/
theorem isSimplePath_trackPath (hδ : 0 < δ) {u v u' v' : Fin 2 → ℝ}
    (hx : ∀ t, x t = u + t • v) (hx' : ∀ t, x' t = u' + t • v')
    (hne : ∀ t ∈ Icc 0 δ, x t ≠ x' t) (hG : IsSimplePath (x' 0 :: (G ++ [x 0]))) :
    IsSimplePath (trackPath δ x x' G) := by
  have hlev : ∀ {s t : ℝ} {y z : Fin 2 → ℝ}, s ≠ t → levelAffine s y ≠ levelAffine t z :=
    fun hst e => hst (by simpa [levelAffine_apply] using congrArg (fun p : Fin 3 → ℝ => p 0) e)
  have hG' := hG.map (levelAffine 0) (levelAffine_injective 0)
  have hseg := mem_segment_levelAffine_iff_of_affine hδ hx
  have hseg' := mem_segment_levelAffine_iff_of_affine hδ hx'
  set M := (x' 0 :: (G ++ [x 0])).map (levelAffine 0) with hM
  have hMe : M = levelAffine 0 (x' 0) :: (G.map (levelAffine 0) ++ [levelAffine 0 (x 0)]) := by
    simp [hM]
  have hlow : ∀ q ∈ pathSet M, q 0 = 0 := fun q hq => by
    rw [hM, pathSet_map] at hq
    exact (mem_image_levelAffine.1 hq).1
  -- down the first segment, then along the bottom
  have h1 : IsSimplePath ([levelAffine δ (x' δ)] ++ levelAffine 0 (x' 0) ::
      (G.map (levelAffine 0) ++ [levelAffine 0 (x 0)])) := by
    refine IsSimplePath.append (isSimplePath_pair (hlev hδ.ne')) (hMe ▸ hG')
      fun q ⟨hq, hq'⟩ => ?_
    rw [List.singleton_append, pathSet_pair, segment_symm, hseg'] at hq
    have hq0 := hlow q (hMe ▸ hq')
    rw [mem_singleton_iff, eq_levelAffine hq0 (hq.2.trans (by rw [hq0]))]
  have e : trackPath δ x x' G = ([levelAffine δ (x' δ)] ++ levelAffine 0 (x' 0) ::
      G.map (levelAffine 0)) ++ levelAffine 0 (x 0) :: [levelAffine δ (x δ)] := by
    simp [trackPath]
  rw [e]
  refine IsSimplePath.append (by simpa using h1) (isSimplePath_pair (hlev hδ.ne)) ?_
  rintro q ⟨hq, hq'⟩
  rw [pathSet_pair, hseg] at hq'
  rw [show [levelAffine δ (x' δ)] ++ levelAffine 0 (x' 0) :: G.map (levelAffine 0) ++
      [levelAffine 0 (x 0)] = [levelAffine δ (x' δ)] ++ M by simp [hMe], hMe,
    pathSet_append_cons, List.singleton_append, pathSet_pair, segment_symm, mem_union, hseg',
    ← hMe] at hq
  rcases hq with hq | hq
  · exact absurd (hq'.2.symm.trans hq.2) (hne _ hq.1)
  · have hq0 := hlow q hq
    rw [mem_singleton_iff, eq_levelAffine hq0 (hq'.2.trans (by rw [hq0]))]

end Track

/-! ### The trace polygon -/

section TracePolygon

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
  {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}

/-- **The trace of the capped stack of the normal form on a small cube is a simple polygon**
(§43a E(b)). For each loop, the track path (down the segment traced by the crossing point into
the loop, along the gap arc at height `0`, up the segment traced by the crossing point out of the
loop) and the chain of the level-`δ` polygon to the next loop; these close up to a simple polygon
(`isSimplePolygon_flatMap`): the track paths of different loops are disjoint (`crossings_ne`,
`disjoint_gapArc`), so are the chains (`disjoint_pinchChain`), and a track path meets a chain only
in crossing points, which are ends of both. Its points are those of the capped stack on the cube
boundary: the gap arcs are the bottom caps on the box boundary (`IsLoopWall.bottom`), below the
top a point of a level polygon on the box boundary is a crossing point
(`polygonSet_subset_loopOuter`), and at the top the level polygon in the closed box is the union
of the chains (`mem_pinchChain_of_mem`). -/
theorem exists_isSimplePolygon_trace
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ < b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) (hr : 0 < r)
    (Ds : Set (Fin 2 → ℝ)) :
    ∃ l : List (Fin 3 → ℝ), IsSimplePolygon l ∧
      polygonSet l = stackSphere n P w 0 b (⋃ m < r, D m) Ds ∩ sphere 0 δ := by
  classical
  have hδ := (hW 0 hr).pos
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have hP := hsimple δ ⟨hδ, hδb.le⟩
  have hne := fun {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') {t : ℝ}
    (ht : t ∈ Icc 0 δ) =>
    crossings_ne hsimple hq hαβ hsep hoff hw hδb.le hW D hD hDd hm hm' hmm ht
  choose! u v u' v' hxa using fun m (hm : m < r) => (hW m hm).affine
  have hside : ∀ m < r, ∀ t ∈ Icc 0 δ, (x m t 1 = δ ∨ x m t 1 = -δ) ∧
      (x' m t 1 = δ ∨ x' m t 1 = -δ) := fun m hm t ht =>
    ⟨(hW m hm).x_side.elim (fun h => Or.inl (h t ht)) (fun h => Or.inr (h t ht)),
      (hW m hm).x'_side.elim (fun h => Or.inl (h t ht)) (fun h => Or.inr (h t ht))⟩
  choose! G hG hGs using fun m (hm : m < r) => exists_gapPath hδ (hside m hm 0 h0).2
    ((hW m hm).x'_zero 0 h0) (hside m hm 0 h0).1 ((hW m hm).x_zero 0 h0)
    (fun e => (hW m hm).ne 0 h0 e.symm)
  set a : ℕ → Fin 3 → ℝ := fun m => levelAffine δ (x' (m % r) δ) with ha_def
  set bb : ℕ → Fin 3 → ℝ := fun m => levelAffine δ (x m δ) with hb_def
  set A : ℕ → List (Fin 3 → ℝ) := fun m => levelAffine 0 (x' m 0) ::
    ((G m).map (levelAffine 0) ++ [levelAffine 0 (x m 0)]) with hA_def
  set B : ℕ → List (Fin 3 → ℝ) := fun m => (List.range (pinchLen α β r n m)).map
    (fun i => levelAffine δ (stackVertex P w δ ((β m + (i + 1)) % n))) with hB_def
  have hUe : ∀ m < r, a m :: (A m ++ [bb m]) = trackPath δ (x m) (x' m) (G m) := fun m hm => by
    simp only [ha_def, hA_def, hb_def, trackPath, Nat.mod_eq_of_lt hm]
  have hCe : ∀ m, bb m :: (B m ++ [a (m + 1)]) =
      (pinchChain n P w δ r α β x x' m).map (levelAffine δ) := fun m => by
    simp [hb_def, hB_def, ha_def, pinchChain, cutChain_eq, List.map_map, Function.comp_def]
  have hmemU : ∀ m < r, ∀ p, p ∈ pathSet (a m :: (A m ++ [bb m])) ↔
      (p 0 = 0 ∧ Fin.tail p ∈ gapArc δ (x m 0) (x' m 0)) ∨
        (p 0 ∈ Icc 0 δ ∧ (Fin.tail p = x m (p 0) ∨ Fin.tail p = x' m (p 0))) := fun m hm p => by
    rw [hUe m hm, mem_pathSet_trackPath hδ (fun t => ((hxa m hm) t).1) (fun t => ((hxa m hm) t).2),
      hGs m hm, gapArc_comm]
  have hmemC : ∀ m, ∀ p, p ∈ pathSet (bb m :: (B m ++ [a (m + 1)])) ↔
      p 0 = δ ∧ Fin.tail p ∈ pathSet (pinchChain n P w δ r α β x x' m) := fun m p => by
    rw [hCe, pathSet_map, mem_image_levelAffine]
  have hxs : ∀ m < r, ∀ t ∈ Icc 0 δ, ‖x m t‖ = δ ∧ ‖x' m t‖ = δ := fun m hm t ht =>
    ⟨mem_sphere_zero_iff_norm.1 ((hW m hm).x_mem_sphere ht),
      mem_sphere_zero_iff_norm.1 ((hW m hm).x'_mem_sphere ht)⟩
  have hgap : ∀ m < r, gapArc δ (x m 0) (x' m 0) = D m ∩ sphere 0 δ := fun m hm =>
    (((hW m hm).bottom _ (hD m hm)).1).symm
  have hxg : ∀ m < r, x m 0 ∈ gapArc δ (x m 0) (x' m 0) ∧ x' m 0 ∈ gapArc δ (x m 0) (x' m 0) :=
    fun m hm => ⟨left_mem_gapArc ((hW m hm).x_mem_sphere h0),
      right_mem_gapArc ((hW m hm).x'_mem_sphere h0)⟩
  have hdg := fun {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hmm : m ≠ m') =>
    disjoint_gapArc hsimple hq hαβ hsep hoff hw hδb.le hW D hD hDd hm hm' hmm h0
  have hlevδ : ∀ {p : Fin 3 → ℝ} {y : Fin 2 → ℝ}, p 0 = δ → Fin.tail p = y →
      p = levelAffine δ y := fun h0 h1 => eq_levelAffine h0 h1
  refine ⟨(List.range r).flatMap (fun m => a m :: (A m ++ bb m :: B m)), ?_, ?_⟩
  · refine isSimplePolygon_flatMap hr (by simp [ha_def, Nat.mod_self]) (fun m hm => ?_)
      (fun m hm => ?_) (fun m hm m' hm' e => ?_) (fun m hm m' hm' e => ?_)
      (fun m hm m' hm' e => ?_) (fun m hm m' hm' hmm => ?_) (fun m hm m' hm' hmm => ?_)
      (fun m hm m' hm' y hy hy' => ?_) (fun m hm m' hm' y hy hy' => ?_) (fun m hm => ?_)
    · rw [hUe m hm]
      exact isSimplePath_trackPath hδ (fun t => ((hxa m hm) t).1) (fun t => ((hxa m hm) t).2)
        (hW m hm).ne (hG m hm)
    · rw [hCe]
      exact (isSimplePath_pinchChain hq hαβ hsep hoff hw hW hP hm).map _ (levelAffine_injective δ)
    · simp only [ha_def, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm'] at e
      by_contra hmm
      exact (hne hm hm' hmm hδ').2.2.2 (levelAffine_injective δ e)
    · by_contra hmm
      exact (hne hm hm' hmm hδ').1 (levelAffine_injective δ e)
    · simp only [ha_def, hb_def, Nat.mod_eq_of_lt hm] at e
      have e' := levelAffine_injective δ e
      rcases eq_or_ne m m' with rfl | hmm
      · exact (hW m hm).ne δ hδ' e'.symm
      · exact (hne hm hm' hmm hδ').2.2.1 e'
    · rw [Set.disjoint_left]
      intro p hp hp'
      rw [hmemU m hm] at hp
      rw [hmemU m' hm'] at hp'
      rcases hp with ⟨hp0, hp⟩ | ⟨ht, hp⟩ <;> rcases hp' with ⟨hp0', hp'⟩ | ⟨ht', hp'⟩
      · exact Set.disjoint_left.1 (hdg hm hm' hmm) hp hp'
      · rw [hp0] at hp'
        rcases hp' with e | e <;> rw [e] at hp
        · exact Set.disjoint_left.1 (hdg hm hm' hmm) hp (hxg m' hm').1
        · exact Set.disjoint_left.1 (hdg hm hm' hmm) hp (hxg m' hm').2
      · rw [hp0'] at hp
        rcases hp with e | e <;> rw [e] at hp'
        · exact Set.disjoint_left.1 (hdg hm hm' hmm) (hxg m hm).1 hp'
        · exact Set.disjoint_left.1 (hdg hm hm' hmm) (hxg m hm).2 hp'
      · have h4 := hne hm hm' hmm ht
        rcases hp with e | e <;> rcases hp' with e' | e' <;> rw [e] at e'
        · exact h4.1 e'
        · exact h4.2.1 e'
        · exact h4.2.2.1 e'
        · exact h4.2.2.2 e'
    · rw [hCe, hCe, pathSet_map, pathSet_map]
      exact (disjoint_image_iff (levelAffine_injective δ)).2
        (disjoint_pinchChain hq hαβ hsep hoff hw hW hP hm hm' hmm)
    · rw [hmemC] at hy'
      rw [hmemU m hm] at hy
      have hyc := (mem_pinchChain hq hαβ hsep hoff hw hW hm' hy'.2).2
      rcases hy with ⟨hy0, -⟩ | ⟨-, hy⟩
      · exact absurd (hy0.symm.trans hy'.1) hδ.ne
      · rw [hy'.1] at hy
        have hn : ‖Fin.tail y‖ = δ := by
          rcases hy with e | e <;> rw [e]
          · exact (hxs m hm δ hδ').1
          · exact (hxs m hm δ hδ').2
        rcases hyc with h | h | h
        · exact absurd hn h.ne
        · exact Or.inl (hlevδ hy'.1 h)
        · exact Or.inr (hlevδ hy'.1 h)
    · rw [hmemC] at hy'
      rw [hmemU m hm] at hy
      rcases hy with ⟨hy0, -⟩ | ⟨-, hy⟩
      · exact absurd (hy0.symm.trans hy'.1) hδ.ne
      · rw [hy'.1] at hy
        rcases hy with e | e
        · exact Or.inr (hlevδ hy'.1 e)
        · refine Or.inl ?_
          simp only [ha_def, Nat.mod_eq_of_lt hm]
          exact hlevδ hy'.1 e
    · have := (pinch_index hαβ hsep (n := n) hm).1
      simp only [hB_def, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
      omega
  · ext p
    rw [mem_polygonSet_flatMap hr (by simp [ha_def, Nat.mod_self]), mem_inter_iff,
      mem_sphere_zero_iff_norm, stackSphere_eq_slabSphere, mem_slabSphere]
    have hball : ‖p‖ = δ ↔ |p 0| ≤ δ ∧ ‖Fin.tail p‖ ≤ δ ∧ (|p 0| = δ ∨ ‖Fin.tail p‖ = δ) := by
      constructor
      · intro h
        have hle := norm_le_iff_three.1 h.le
        refine ⟨hle.1, hle.2, ?_⟩
        by_cases h0 : |p 0| = δ
        · exact Or.inl h0
        · exact Or.inr (norm_tail_eq_of_norm_eq hδ h (lt_of_le_of_ne hle.1 h0))
      · rintro ⟨h1, h2, h3⟩
        exact norm_eq_three h1 h2 h3
    rw [hball]
    constructor
    · rintro ⟨m, hm, hp | hp⟩
      · rw [hmemU m hm] at hp
        rcases hp with ⟨hp0, hp⟩ | ⟨ht, hp⟩
        · rw [hgap m hm] at hp
          refine ⟨Or.inl ⟨hp0, mem_iUnion₂.2 ⟨m, hm, hp.1⟩⟩, by rw [hp0, abs_zero]; exact hδ.le,
            (mem_sphere_zero_iff_norm.1 hp.2).le, Or.inr (mem_sphere_zero_iff_norm.1 hp.2)⟩
        · have hn : ‖Fin.tail p‖ = δ := by
            rcases hp with e | e <;> rw [e]
            · exact (hxs m hm _ ht).1
            · exact (hxs m hm _ ht).2
          refine ⟨Or.inr (Or.inl ⟨⟨ht.1, ht.2.trans hδb.le⟩, ?_⟩),
            by rw [abs_of_nonneg ht.1]; exact ht.2, hn.le, Or.inr hn⟩
          refine pathSet_loopOuter_subset_polygonSet (hαβ m hm).1 (hαβ m hm).2
            ((hW m hm).x_seg _ ht) ((hW m hm).x'_seg _ ht) ?_
          rcases hp with e | e <;> rw [e]
          · exact mem_pathSet_of_mem (by simp [loopOuter])
          · exact mem_pathSet_of_mem List.mem_cons_self
      · rw [hmemC] at hp
        obtain ⟨hpP, hpn⟩ := mem_pinchChain hq hαβ hsep hoff hw hW hm hp.2
        obtain ⟨-, -, hm1, -, -⟩ := pinch_index hαβ hsep (n := n) hm
        have hle : ‖Fin.tail p‖ ≤ δ := by
          rcases hpn with h | h | h
          · exact h.le
          · rw [h]; exact (hxs m hm δ hδ').1.le
          · rw [h]; exact (hxs _ hm1 δ hδ').2.le
        refine ⟨Or.inr (Or.inl ⟨⟨by rw [hp.1]; exact hδ.le, by rw [hp.1]; exact hδb.le⟩,
          by rw [hp.1]; exact hpP⟩), by rw [hp.1, abs_of_pos hδ], hle,
          Or.inl (by rw [hp.1, abs_of_pos hδ])⟩
    · rintro ⟨hS, hp0, hpt, hpn⟩
      rcases hS with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, -⟩
      · obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
        have hn : ‖Fin.tail p‖ = δ := by
          rcases hpn with h | h
          · rw [ht, abs_zero] at h; exact absurd h hδ.ne
          · exact h
        refine ⟨m, hm, Or.inl ((hmemU m hm p).2 (Or.inl ⟨ht, ?_⟩))⟩
        rw [hgap m hm]
        exact ⟨hym, mem_sphere_zero_iff_norm.2 hn⟩
      · have htδ : p 0 ≤ δ := (le_abs_self _).trans hp0
        rcases htδ.lt_or_eq with htδ | htδ
        · have ht' : p 0 ∈ Icc 0 δ := ⟨ht.1, htδ.le⟩
          have hn : ‖Fin.tail p‖ = δ := by
            rcases hpn with h | h
            · rw [abs_of_nonneg ht.1] at h; exact absurd h htδ.ne
            · exact h
          obtain ⟨m, hm, hym⟩ := polygonSet_subset_loopOuter hq hαβ hsep hoff hw hδ hW ht' hy
            (fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hn.ge))
          exact ⟨m, hm, Or.inl ((hmemU m hm p).2 (Or.inr ⟨ht',
            (hW m hm).outer _ ht' _ hym (mem_closedBall_zero_iff.2 hn.le)⟩))⟩
        · rw [htδ] at hy
          rcases mem_pinchChain_of_mem hq hαβ hsep hoff hw hW hr hy hpt with
            ⟨m, hm, hym⟩ | ⟨m, hm, hym⟩
          · exact ⟨m, hm, Or.inr ((hmemC m p).2 ⟨htδ, hym⟩)⟩
          · refine ⟨m, hm, Or.inl ((hmemU m hm p).2 (Or.inr ⟨by rw [htδ]; exact hδ', ?_⟩))⟩
            rw [htδ]; exact hym
      · rw [ht, abs_of_pos (hδ.trans hδb)] at hp0
        exact absurd hp0 (not_le.2 hδb)

end TracePolygon

/-! ### The box excision at the pinch -/

section Excision

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
  {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}

/-- A finite union of polyhedral sets is polyhedral. -/
theorem isPolyhedralSet_biUnion_lt {k : ℕ} {f : ℕ → Set (Fin k → ℝ)} :
    ∀ {r : ℕ}, (∀ m < r, IsPolyhedralSet (f m)) → IsPolyhedralSet (⋃ m < r, f m)
  | 0, _ => by simpa using (isPolyhedralSet_empty : IsPolyhedralSet (∅ : Set (Fin k → ℝ)))
  | r + 1, hf => by
    have e : (⋃ m < r + 1, f m) = (⋃ m < r, f m) ∪ f r := by
      ext p
      simp only [mem_iUnion₂, mem_union, exists_prop]
      constructor
      · rintro ⟨m, hm, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact Or.inl ⟨m, hm, hp⟩
        · exact Or.inr hp
      · rintro (⟨m, hm, hp⟩ | hp)
        · exact ⟨m, by omega, hp⟩
        · exact ⟨r, by omega, hp⟩
    rw [e]
    exact (isPolyhedralSet_biUnion_lt fun m hm => hf m (by omega)).union (hf r (by omega))

/-- The level copy of a finite union of planar PL disks is polyhedral. -/
theorem isPolyhedralSet_prism_biUnion {C D : ℕ → Set (Fin 2 → ℝ)}
    (hD : ∀ m < r, IsPLBallFilling 2 (C m) (D m)) (c : ℝ) :
    IsPolyhedralSet (FCT.Geometry.prism {c} (⋃ m < r, D m)) := by
  have e : FCT.Geometry.prism {c} (⋃ m < r, D m) = ⋃ m < r, FCT.Geometry.prism {c} (D m) := by
    ext p
    simp only [mem_prism, mem_iUnion₂, exists_prop]
    constructor
    · rintro ⟨h1, m, hm, h2⟩; exact ⟨m, hm, h1, h2⟩
    · rintro ⟨m, hm, h1, h2⟩; exact ⟨h1, m, hm, h2⟩
  rw [e]
  exact isPolyhedralSet_biUnion_lt fun m hm => (hD m hm).isPolyhedralSet_prism c

/-- **The capped stack of the normal form is polyhedral**, with the union of the loop fillings at
the bottom. -/
theorem isPolyhedralSet_stackSphere_biUnion (hpl : IsStackPlanar n P w) {C D : ℕ → Set (Fin 2 → ℝ)}
    (hD : ∀ m < r, IsPLBallFilling 2 (C m) (D m)) {Cs Ds : Set (Fin 2 → ℝ)}
    (hDs : IsPLBallFilling 2 Cs Ds) (a b : ℝ) :
    IsPolyhedralSet (stackSphere n P w a b (⋃ m < r, D m) Ds) :=
  ((isPolyhedralSet_prism_biUnion hD a).union (hpl.isPolyhedralSet_stackSide a b)).union
    (hDs.isPolyhedralSet_prism b)

/-- The pinch lies on the capped stack of the normal form. -/
theorem zero_mem_stackSphere_pinch {D : ℕ → Set (Fin 2 → ℝ)}
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hr : 0 < r) (b : ℝ) (Ds : Set (Fin 2 → ℝ)) :
    (0 : Fin 3 → ℝ) ∈ stackSphere n P w 0 b (⋃ m < r, D m) Ds := by
  refine Or.inl (Or.inl ⟨by simp, mem_iUnion₂.2 ⟨0, hr, (hD 0 hr).subset ?_⟩⟩)
  rw [show Fin.tail (0 : Fin 3 → ℝ) = 0 from funext fun _ => rfl]
  exact mem_polygonSet_of_mem (by simp [stackLoop])

/-- **The excision at the pinch** (§43a E). In the normal form with `r ≥ 1` loops, let the loops
have walls (`IsLoopWall`) at a small `δ < b`, and let the capped stack be conical in the cube
`[-δ, δ]³`. Then the capped stack over `[0, b]` bounds a ball: the stack minus the open cube,
closed up by the lid, bounds a ball (`exists_filling_sdiff_union_pinch`); its trace on the cube
boundary is a PL circle (`exists_isSimplePolygon_trace`), so the lid is a disk with that rim
(`IsPLBallFilling.exists_chart_lid`), and the cone over the lid glues on
(`IsPLBallFilling.boxExcision`). -/
theorem exists_filling_pinch (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ < b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) (hr : 0 < r)
    {Ds : Set (Fin 2 → ℝ)} (hDs : IsPLBallFilling 2 (polygonSet (stackPolygon n P w b)) Ds)
    (hcone : stackSphere n P w 0 b (⋃ m < r, D m) Ds ∩ closedBall 0 δ =
      insert 0 (convexJoin ℝ {0} (stackSphere n P w 0 b (⋃ m < r, D m) Ds ∩ sphere 0 δ))) :
    ∃ B, IsPLBallFilling 3 (stackSphere n P w 0 b (⋃ m < r, D m) Ds) B := by
  classical
  have hδ := (hW 0 hr).pos
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  obtain ⟨Dδ, hDδ⟩ := (hsimple δ ⟨hδ, hδb.le⟩).exists_isPLBallFilling
  set S := stackSphere n P w 0 b (⋃ m < r, D m) Ds with hSdef
  set W : ℝ → Set (Fin 2 → ℝ) := fun t => ⋃ m < r, polygonSet (stackPolygon (N m) (Q m) (R m) t)
    with hWdef
  set Lid := runLid δ Dδ W with hLiddef
  obtain ⟨B, hB⟩ := exists_filling_sdiff_union_pinch hpl hsimple hq hαβ hsep hoff hw hδ hδb hW D
    hD hDd hDδ hDs
  -- the trace is a PL circle
  obtain ⟨l, hl, hle⟩ := exists_isSimplePolygon_trace hsimple hq hαβ hsep hoff hw hδb hW D hD hDd
    hr Ds
  obtain ⟨φ⟩ := hl.nonempty_plHomeo
  rw [hle] at φ
  -- the walled polygons inside the closed box lie on the box boundary
  have hWs : ∀ t ∈ Icc 0 δ, ∀ y ∈ W t, ‖y‖ ≤ δ → ‖y‖ = δ := by
    intro t ht y hy hyQ
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
    rw [(hW m hm).polygonSet_eq t ht] at hym
    rcases hym with hym | hym
    · rcases (hW m hm).outer t ht y hym (mem_closedBall_zero_iff.2 hyQ) with rfl | rfl
      · exact mem_sphere_zero_iff_norm.1 ((hW m hm).x_mem_sphere ht)
      · exact mem_sphere_zero_iff_norm.1 ((hW m hm).x'_mem_sphere ht)
    · exact mem_sphere_zero_iff_norm.1 (gapArc_subset_sphere _ _ _ hym)
  have hLid : Lid ⊆ sphere 0 δ := by
    rintro p (⟨ht, hy, hyQ⟩ | ⟨ht, hy, hyQ⟩)
    · have hyn := hWs _ ht _ hy (mem_closedBall_zero_iff.1 hyQ)
      exact mem_sphere_zero_iff_norm.2 (norm_eq_three (by rw [abs_of_nonneg ht.1]; exact ht.2)
        hyn.le (Or.inr hyn))
    · rw [mem_singleton_iff] at ht
      exact mem_sphere_zero_iff_norm.2 (norm_eq_three (by rw [ht, abs_of_pos hδ])
        (mem_closedBall_zero_iff.1 hyQ) (Or.inl (by rw [ht, abs_of_pos hδ])))
  have hLidc : IsClosed Lid := by
    have e : Lid = (⋃ m < r, (stackSide (N m) (Q m) (R m) 0 δ ∩
        Fin.tail ⁻¹' closedBall 0 δ)) ∪ ((fun p : Fin 3 → ℝ => p 0) ⁻¹' {δ} ∩
          Fin.tail ⁻¹' (Dδ ∩ closedBall 0 δ)) := by
      ext p
      simp only [hLiddef, runLid, hWdef, stackSide, mem_union, mem_ofPred_eq, mem_inter_iff,
        mem_preimage, mem_prism, mem_iUnion₂, exists_prop]
      constructor
      · rintro (⟨h1, ⟨i, hi, h2⟩, h3⟩ | h)
        · exact Or.inl ⟨i, hi, ⟨h1, h2⟩, h3⟩
        · exact Or.inr h
      · rintro (⟨i, hi, ⟨h1, h2⟩, h3⟩ | h)
        · exact Or.inl ⟨h1, ⟨i, hi, h2⟩, h3⟩
        · exact Or.inr h
    rw [e]
    refine IsClosed.union ((Set.finite_lt_nat r).isClosed_biUnion fun m (hm : m < r) =>
      (((hW m hm).planar.isPolyhedralSet_stackSide 0 δ).isClosed.inter
        (isClosed_closedBall.preimage continuous_tail_three))) ?_
    exact (isClosed_singleton.preimage (continuous_apply 0)).inter
      ((hDδ.isCompact.isClosed.inter isClosed_closedBall).preimage continuous_tail_three)
  -- the trace lies in the lid
  have hL : S ∩ sphere 0 δ ⊆ Lid := by
    rintro p ⟨hS, hp⟩
    rw [mem_sphere_zero_iff_norm] at hp
    have hle := norm_le_iff_three.1 hp.le
    rw [hSdef, stackSphere_eq_slabSphere, mem_slabSphere] at hS
    rcases hS with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, -⟩
    · obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
      have hyδ := norm_tail_eq_of_norm_eq hδ hp (by rw [ht, abs_zero]; exact hδ)
      have hA : Fin.tail p ∈ gapArc δ (x m 0) (x' m 0) := by
        rw [← ((hW m hm).bottom _ (hD m hm)).1]
        exact ⟨hym, mem_sphere_zero_iff_norm.2 hyδ⟩
      refine Or.inl ⟨by rw [ht]; exact h0, mem_iUnion₂.2 ⟨m, hm, ?_⟩,
        mem_closedBall_zero_iff.2 hle.2⟩
      rw [ht, (hW m hm).polygonSet_eq 0 h0]
      exact Or.inr hA
    · have htδ : p 0 ≤ δ := (le_abs_self _).trans hle.1
      rcases htδ.lt_or_eq with htδ | htδ
      · have ht' : p 0 ∈ Icc 0 δ := ⟨ht.1, htδ.le⟩
        have hyδ := norm_tail_eq_of_norm_eq hδ hp (by rw [abs_of_nonneg ht.1]; exact htδ)
        obtain ⟨m, hm, hym⟩ := polygonSet_subset_loopOuter hq hαβ hsep hoff hw hδ hW ht' hy
          (fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hyδ.ge))
        refine Or.inl ⟨ht', mem_iUnion₂.2 ⟨m, hm, ?_⟩, mem_closedBall_zero_iff.2 hle.2⟩
        rw [(hW m hm).polygonSet_eq _ ht']
        exact Or.inl hym
      · rw [htδ] at hy
        exact Or.inr ⟨htδ, hDδ.subset hy, mem_closedBall_zero_iff.2 hle.2⟩
    · have := hle.1
      rw [ht, abs_of_pos (hδ.trans hδb)] at this
      linarith
  -- the excised ball lies above the bottom
  have hBge := hB.ge_of_forall_ge (c := 0) (fun p hp => by
    rcases hp with ⟨hp, -⟩ | hp
    · exact (mem_Icc_of_mem_slabSphere (hδ.trans hδb).le
        (by rw [stackSphere_eq_slabSphere] at hp; exact hp)).1
    · rcases hp with ⟨ht, -⟩ | ⟨ht, -⟩
      · exact ht.1
      · rw [mem_singleton_iff] at ht; rw [ht]; exact hδ.le)
  have hout : ∃ y ∈ ball (0 : Fin 3 → ℝ) δ, y ∉ B := by
    refine ⟨Fin.cons (-(δ / 2)) 0, mem_ball_zero_iff.2 (norm_cons_lt hδ (by
      rw [abs_neg, abs_of_pos (by positivity)]; linarith) (by simpa using hδ)), fun hp => ?_⟩
    have := hBge _ hp
    simp only [Fin.cons_zero] at this
    linarith
  have hq' : ∃ q ∈ sphere (0 : Fin 3 → ℝ) δ, q ∉ Lid := by
    refine ⟨Fin.cons (-δ) 0, mem_sphere_zero_iff_norm.2 (norm_eq_three (by simp [abs_of_pos hδ])
      (by simpa using hδ.le) (Or.inl (by simp [abs_of_pos hδ]))), ?_⟩
    rintro (⟨ht, -⟩ | ⟨ht, -⟩)
    · simp only [Fin.cons_zero] at ht
      linarith [ht.1]
    · simp only [Fin.cons_zero, mem_singleton_iff] at ht
      linarith
  -- a point of the lid off the stack: inside the top gap arc of the first loop
  have hne : ∃ p ∈ Lid, p ∉ S := by
    have hW0 := hW 0 hr
    choose! EE hEE using fun m (hm : m < r) => ((hW m hm).simple δ hδ').exists_isPLBallFilling
    have hEsub := (top_subset_and_sdiff_ball_eq hsimple hq hαβ hsep hoff hw hδ hδb.le hW D hD
      hDd EE hEE hDδ).1
    set E := EE 0
    have hE := hEE 0 hr
    have hEDδ : E ⊆ Dδ := hEsub 0 hr
    have hxs := hW0.x_mem_sphere hδ'
    have hx's := hW0.x'_mem_sphere hδ'
    set θ := boxAngle δ (x 0 δ)
    set θ' := boxAngle δ (x' 0 δ)
    have hθ := boxAngle_mem_Ico hδ hxs
    have hθ' := boxAngle_mem_Ico hδ hx's
    have hθθ : θ ≠ θ' := fun e => hW0.ne δ hδ' (boxAngle_injOn hδ hxs hx's e)
    obtain ⟨hys, hyθ⟩ := boxPoint_mem_sphere_and_boxAngle hδ (θ := (θ + θ') / 2)
      (by linarith [hθ.1, hθ'.1]) (by linarith [hθ.2, hθ'.2])
    set y := boxPoint δ ((θ + θ') / 2)
    have hyA : y ∈ gapArc δ (x 0 δ) (x' 0 δ) := by
      refine ⟨hys, ?_⟩
      rw [hyθ, mem_uIcc]
      rcases le_total θ θ' with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    have hyE : y ∈ E := by
      rw [← hW0.top_inter_closedBall (hD 0 hr) hE] at hyA
      exact hyA.1
    have hyn := mem_sphere_zero_iff_norm.1 hys
    refine ⟨Fin.cons δ y, Or.inr ⟨by simp, by simpa using hEDδ hyE, by simpa using hyn.le⟩,
      fun hS => ?_⟩
    rw [hSdef, stackSphere_eq_slabSphere, mem_slabSphere] at hS
    simp only [Fin.cons_zero, Fin.tail_cons] at hS
    rcases hS with ⟨ht, -⟩ | ⟨-, hy⟩ | ⟨ht, -⟩
    · exact hδ.ne' ht
    · obtain ⟨m, hm, hym⟩ := polygonSet_subset_loopOuter hq hαβ hsep hoff hw hδ hW hδ' hy
        (fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hyn.ge))
      have hcr := (hW m hm).outer δ hδ' y hym (mem_closedBall_zero_iff.2 hyn.le)
      rcases eq_or_ne m 0 with rfl | hm0
      · rcases hcr with e | e
        · have := congrArg (boxAngle δ) e
          rw [hyθ] at this
          exact hθθ (by linarith)
        · have := congrArg (boxAngle δ) e
          rw [hyθ] at this
          exact hθθ (by linarith)
      · have hd := disjoint_gapArc hsimple hq hαβ hsep hoff hw hδb.le hW D hD hDd hr hm
          (Ne.symm hm0) hδ'
        rcases hcr with e | e
        · exact Set.disjoint_left.1 hd hyA
            (by rw [e]; exact left_mem_gapArc ((hW m hm).x_mem_sphere hδ'))
        · exact Set.disjoint_left.1 hd hyA
            (by rw [e]; exact right_mem_gapArc ((hW m hm).x'_mem_sphere hδ'))
    · exact hδb.ne ht
  have hSc : IsClosed S :=
    (isPolyhedralSet_stackSphere_biUnion hpl hD hDs 0 b).isClosed
  obtain ⟨d, hd⟩ := IsPLBallFilling.exists_chart_lid hδ hSc hLid hLidc hL φ hB hout hq' hne
  exact ⟨_, IsPLBallFilling.boxExcision hδ d hLid (by rw [hd]; exact hcone)
    (fun p hp => by rw [hd]; exact ⟨hp.2, hLid hp.1⟩) hB hout⟩

end Excision

/-! ### No loops -/

section Zero

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}

/-- Without loops the stack is the cone from the pinch: every level polygon is a scaled copy of
the top one. -/
theorem polygonSet_stackPolygon_of_zero (hb : 0 < b) (hP : ∀ i < n, P i = 0) (t : ℝ) :
    polygonSet (stackPolygon n P w t) =
      (fun y => (t / b) • y) '' polygonSet (stackPolygon n P w b) := by
  have e : stackPolygon n P w t =
      (stackPolygon n P w b).map ((t / b) • LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toAffineMap := by
    simp only [stackPolygon, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp only [Function.comp_apply, LinearMap.coe_toAffineMap, LinearMap.smul_apply,
      LinearMap.id_apply, stackVertex, hP i hi, zero_add, smul_smul]
    rw [div_mul_cancel₀ _ hb.ne']
  rw [e, polygonSet_map]
  rfl

/-- **The stack of the normal form without loops bounds a ball** (§43a F): it is the cone from the
pinch over the top disk, a ball by `isPLBallFilling_cone_sphere`. -/
theorem exists_filling_pinch_zero (hn : 0 < n) (hb : 0 < b) (hP : ∀ i < n, P i = 0)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) {Ds : Set (Fin 2 → ℝ)}
    (hDs : IsPLBallFilling 2 (polygonSet (stackPolygon n P w b)) Ds) (D : ℕ → Set (Fin 2 → ℝ)) :
    ∃ B, IsPLBallFilling 3 (stackSphere n P w 0 b (⋃ m < 0, D m) Ds) B := by
  set C := polygonSet (stackPolygon n P w b) with hC
  -- the top polygon and its filling lie in the box of radius `b`
  have hCb : C ⊆ closedBall 0 b := by
    intro y hy
    rw [hC, stackPolygon, polygonSet_map_range _ (by omega)] at hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    rw [Finset.mem_range] at hi
    have hv : ∀ j < n, stackVertex P w b j ∈ closedBall (0 : Fin 2 → ℝ) b := fun j hj => by
      rw [mem_closedBall_zero_iff, stackVertex, hP j hj, zero_add, norm_smul, Real.norm_eq_abs,
        abs_of_pos hb]
      nlinarith [hw j hj, norm_nonneg (w j)]
    exact (convex_closedBall _ _).segment_subset (hv i hi) (hv _ (cycSucc_lt (by omega))) hyi
  have hDsb : Ds ⊆ closedBall 0 b := by
    rcases hDs.subset_or_subset (isPreconnected_compl_closedBall hb)
      (fun y hy hyC => hy (hCb hyC)) with h | h
    · exfalso
      obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1
        (hDs.isCompact.union (isCompact_closedBall (0 : Fin 2 → ℝ) b)).ne_univ
      exact hy (Or.inl (interior_subset (h fun h' => hy (Or.inr h'))))
    · exact fun y hy => not_not.1 fun h' => h h' hy
  -- the top disk with its chart
  have hCDs := hDs.subset
  obtain ⟨-, Φ, hΦ⟩ := hDs
  set d : PLHomeo (FCT.Geometry.prism {b} Ds) (closedDisk 2) := (PLHomeo.levelPrism b Ds).trans Φ
  have hrim : chartRim d = FCT.Geometry.prism {b} C := by
    ext p
    constructor
    · rintro ⟨hp, hpr⟩
      exact ⟨hp.1, (hΦ ⟨Fin.tail p, hp.2⟩).1 hpr⟩
    · rintro ⟨hp0, hpC⟩
      have hp : p ∈ FCT.Geometry.prism {b} Ds := ⟨hp0, hCDs hpC⟩
      exact ⟨hp, (hΦ ⟨Fin.tail p, hp.2⟩).2 hpC⟩
  have hD : FCT.Geometry.prism {b} Ds ⊆ sphere 0 b := by
    rintro p ⟨hp0, hp⟩
    rw [mem_singleton_iff] at hp0
    exact mem_sphere_zero_iff_norm.2 (norm_eq_three (by rw [hp0, abs_of_pos hb])
      (mem_closedBall_zero_iff.1 (hDsb hp)) (Or.inl (by rw [hp0, abs_of_pos hb])))
  have hK := isPLBallFilling_cone_sphere hb d hD
  rw [hrim] at hK
  refine ⟨insert 0 (convexJoin ℝ {0} (FCT.Geometry.prism {b} Ds)), ?_⟩
  convert hK using 1
  ext p
  rw [stackSphere_eq_slabSphere, mem_slabSphere, mem_union, mem_insert_convexJoin_zero]
  have hC0 : (stackVertex P w b 0) ∈ C :=
    mem_polygonSet_of_mem (List.mem_map.2 ⟨0, List.mem_range.2 hn, rfl⟩)
  constructor
  · rintro (⟨-, hy⟩ | ⟨ht, hy⟩ | ⟨ht, hy⟩)
    · simp at hy
    · rw [polygonSet_stackPolygon_of_zero hb hP] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      refine Or.inr (Or.inr ⟨Fin.cons b z, ⟨by simp, by simpa using hz⟩, p 0 / b,
        ⟨div_nonneg ht.1 hb.le, (div_le_one hb).2 ht.2⟩, ?_⟩)
      rw [← Fin.cons_self_tail p, ← hzy]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [div_mul_cancel₀ _ hb.ne']
      · simp
    · exact Or.inl ⟨ht, hy⟩
  · rintro (h | rfl | ⟨z, ⟨hz0, hz⟩, s, hs, rfl⟩)
    · exact Or.inr (Or.inr ⟨h.1, h.2⟩)
    · refine Or.inr (Or.inl ⟨by simp [hb.le], ?_⟩)
      rw [polygonSet_stackPolygon_of_zero hb hP]
      exact ⟨_, hC0, by simp only [Pi.zero_apply, zero_div, zero_smul]; exact (funext fun _ => rfl)⟩
    · rw [mem_singleton_iff] at hz0
      have h0 : (s • z) 0 = s * b := by simp [hz0]
      refine Or.inr (Or.inl ⟨by rw [h0]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩)
      rw [polygonSet_stackPolygon_of_zero hb hP, h0, mul_div_cancel_right₀ _ hb.ne']
      exact ⟨Fin.tail z, hz, by ext j; simp [Fin.tail]⟩

end Zero

/-! ### The normal form -/

section Normal

/-- **The pinched thin filling in normal form** (§43a G). With no loops the stack is a prism
over the top disk (`exists_filling_pinch_zero`); otherwise the loops have walls at every small
radius (`exists_isLoopWall_all`), the capped stack is conical near the pinch
(`IsPolyhedralSet.exists_cone_nbhd`), and the excision at the pinch applies
(`exists_filling_pinch`). -/
theorem stackPinchThinFillingNormal : StackPinchThinFillingNormal := by
  intro n P w b r α β hn hb hpl hsimple hq hαβ hsep hoff hloop hsteep hw ⟨g, hg, hgap⟩
  refine ⟨b, ⟨hb, le_rfl⟩, fun D Ds hD hDd hDs => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact exists_filling_pinch_zero hn hb
      (fun i hi => not_not.1 fun h => by obtain ⟨m, hm, -⟩ := (hoff i hi).1 h; omega) hw hDs D
  obtain ⟨δ₀, hδ₀, hδ₀b, H⟩ :=
    exists_isLoopWall_all hb hpl hsimple hq hαβ hsep hoff hloop hsteep hw hg hgap
  obtain ⟨δ₁, hδ₁, hcone⟩ := (isPolyhedralSet_stackSphere_biUnion hpl hD hDs 0 b).exists_cone_nbhd
    (zero_mem_stackSphere_pinch hD hr b Ds)
  have hδ : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  choose! N Q R x x' hW using H (min δ₀ δ₁) hδ (min_le_left _ _)
  exact exists_filling_pinch hpl hsimple hq hαβ hsep hoff hw
    ((min_le_left _ _).trans_lt hδ₀b) hW D hD hDd hr hDs (hcone _ ⟨hδ, min_le_right _ _⟩)

/-- **The pinched thin filling**, now proved (`stackPinchThinFillingNormal`). -/
theorem stackPinchThinFilling : StackPinchThinFilling :=
  stackPinchThinFilling_of_normal stackPinchThinFillingNormal

/-- **The touching rim case**, now proved (`stackPinchThinFillingNormal`). -/
theorem rimTouchFillingZero : RimTouchFillingZero :=
  rimTouchFillingZero_of_stackPinchThinFillingNormal stackPinchThinFillingNormal

/-- **Alexander's theorem from the blocked pieces**: `ballFilling_three_of_stackPinch_blocked`
with the pinched thin filling now proved (`stackPinchThinFilling`). Of the saddle reduction only
the blocked relaxed thin pieces remain, at every saddle vertex for some radius. -/
theorem ballFilling_three_of_blocked
    (h : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) → ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ) :
    BallFilling 3 :=
  ballFilling_three_of_stackPinch_blocked stackPinchThinFilling h

/-- **Alexander's theorem from the flat moves and the nested petals**:
`ballFilling_three_of_stackPinch_flatMove_nested` with the pinched thin filling now proved
(`stackPinchThinFilling`). -/
theorem ballFilling_three_of_flatMove_nested
    (h : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, FlatCapMoveAt K₀ ℓ p δ ∧ PetalNestedAt K₀ ℓ p δ) :
    BallFilling 3 :=
  ballFilling_three_of_stackPinch_flatMove_nested stackPinchThinFilling h

end Normal

end FCT.Geometry
