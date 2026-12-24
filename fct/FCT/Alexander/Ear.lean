module

public import FCT.Alexander.Segment
public import FCT.Alexander.StarMove

/-!
# The ear step of the planar PL Schoenflies theorem

The planar step of the native Alexander theorem (PLAN §5.2 W3, step 5) proves `BallFilling 2` by
cutting ears off polygons. This file does the induction in the ambient form (`IsPLStandard 2`),
with the existence of ears isolated as a hypothesis on a class of vertex cycles.

* **Polygons.** `pathSet l` is the polygonal path through a list of points, `polygonSet l` the
  closed polygon with vertex cycle `l`; both are finite unions of segments (`IsSegmentUnion`,
  closed under unions and affine images).
* **The standard ear.** For the triangle `earTriangle` with vertices `earLeft = (1, 0)`, `0`,
  `earRight = (0, 1)` and `η ∈ (0, 1]`, the forms `earForm η` cut out a quadrilateral around it
  with `earLeft`, `earRight` on its frontier and `0`, `earMid` inside, contained in the thickened
  triangle `earNbhd η`. As `η → 0` it eventually lies in every convex neighbourhood of the
  triangle (`eventually_earNbhd_subset`) and its interior eventually misses every finite union of
  segments meeting the triangle at most in `earLeft`, `earRight`
  (`eventually_not_forall_earForm_lt`): away from the two vertices by compactness, at them by the
  cone conditions (`eventually_not_forall_earForm_lt_left`, `_right`), after splitting segments
  there (`segment_union_segment_of_mem`).
* **The ear step** (`IsPLStandard.of_stdEar`, and in general position `IsPLStandard.of_ear` by
  the affine chart `earChart`): if `K` is a finite union of segments meeting the triangle `abc`
  at most in `a`, `c` and `K ∪ [a, c]` is PL-standard, so is `K ∪ [a, b] ∪ [b, c]`. The star move
  of the quadrilateral from `b` to the midpoint of `[a, c]` (`starMove`) is supported in the
  given convex neighbourhood, fixes `K` and carries `[a, b] ∪ [b, c]` onto `[a, c]`.
* **Triangles** are PL-standard (`isPLStandard_triangle`): the frontier of the standard triangle is
  its three edges (`frontier_earTriangle`) and it is a solid polytope.
* **The induction** (`HasCleanEars.isPLStandard`): if a class of vertex cycles has clean ears
  (`HasCleanEars`: every polygon of the class is a triangle or has a nondegenerate vertex whose
  triangle meets the other edges only in its two neighbours, with the shortened cycle again in
  the class), all its polygons are PL-standard, hence filled.

Not yet here: that the vertex cycles of simple polygons have clean ears (Meisters' two-ears
theorem: G. H. Meisters, *Polygons have ears*, Amer. Math. Monthly 82 (1975), 648–651), and that a
subset of `ℝ²` bi-PL homeomorphic to the square boundary is a simple polygon.

Only Mathlib and `TauCeti` are imported (with the siblings `FCT.Alexander.Segment` and
`FCT.Alexander.StarMove`).
-/

@[expose] public section

open Set Topology Filter

namespace FCT.Geometry

/-! ### Finite unions of segments -/

section SegmentUnion

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- `K` is a **finite union of segments** (a compact one-dimensional polyhedron, given by its
edges). -/
def IsSegmentUnion (K : Set E) : Prop :=
  ∃ s : Finset (E × E), K = ⋃ e ∈ s, segment ℝ e.1 e.2

theorem isSegmentUnion_empty : IsSegmentUnion (∅ : Set E) := ⟨∅, by simp⟩

theorem isSegmentUnion_segment (x y : E) : IsSegmentUnion (segment ℝ x y) :=
  ⟨{(x, y)}, by simp⟩

theorem isSegmentUnion_singleton (x : E) : IsSegmentUnion ({x} : Set E) := by
  simpa using isSegmentUnion_segment x x

theorem IsSegmentUnion.union {K L : Set E} (hK : IsSegmentUnion K) (hL : IsSegmentUnion L) :
    IsSegmentUnion (K ∪ L) := by
  classical
  obtain ⟨s, rfl⟩ := hK
  obtain ⟨t, rfl⟩ := hL
  exact ⟨s ∪ t, by rw [Finset.set_biUnion_union]⟩

theorem IsSegmentUnion.image {K : Set E} (hK : IsSegmentUnion K) (f : E →ᵃ[ℝ] F) :
    IsSegmentUnion (f '' K) := by
  classical
  obtain ⟨s, rfl⟩ := hK
  refine ⟨s.image (Prod.map f f), ?_⟩
  rw [Finset.set_biUnion_finset_image, image_iUnion₂]
  simp only [Prod.map_fst, Prod.map_snd, image_segment]

end SegmentUnion

/-! ### Polygonal paths and closed polygons -/

section Polygon

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **polygonal path** through a list of points: the union of the segments between consecutive
points (a single point for a one-element list). -/
def pathSet : List E → Set E
  | [] => ∅
  | [p] => {p}
  | p :: q :: l => segment ℝ p q ∪ pathSet (q :: l)

@[simp]
theorem pathSet_nil : pathSet ([] : List E) = ∅ := rfl

@[simp]
theorem pathSet_singleton (p : E) : pathSet [p] = {p} := rfl

theorem pathSet_cons_cons (p q : E) (l : List E) :
    pathSet (p :: q :: l) = segment ℝ p q ∪ pathSet (q :: l) := rfl

theorem isSegmentUnion_pathSet : ∀ l : List E, IsSegmentUnion (pathSet l)
  | [] => isSegmentUnion_empty
  | [p] => isSegmentUnion_singleton p
  | p :: q :: l => (isSegmentUnion_segment p q).union (isSegmentUnion_pathSet (q :: l))

/-- The **closed polygon** with vertex cycle `l`: the polygonal path through `l` and back to its
first point. -/
def polygonSet : List E → Set E
  | [] => ∅
  | p :: l => pathSet (p :: (l ++ [p]))

theorem isSegmentUnion_polygonSet : ∀ l : List E, IsSegmentUnion (polygonSet l)
  | [] => isSegmentUnion_empty
  | p :: l => isSegmentUnion_pathSet (p :: (l ++ [p]))

/-- The polygon with an ear `a, b, c` at the front: the two edges at `b` and the rest. -/
theorem polygonSet_cons_cons_cons (a b c : E) (l : List E) :
    polygonSet (a :: b :: c :: l) =
      pathSet (c :: (l ++ [a])) ∪ (segment ℝ a b ∪ segment ℝ b c) := by
  simp only [polygonSet, List.cons_append, pathSet_cons_cons]
  rw [← union_assoc, union_comm]

/-- The polygon with the ear at the front cut off: the diagonal and the rest. -/
theorem polygonSet_cons_cons (a c : E) (l : List E) :
    polygonSet (a :: c :: l) = pathSet (c :: (l ++ [a])) ∪ segment ℝ a c := by
  simp only [polygonSet, List.cons_append, pathSet_cons_cons]
  rw [union_comm]

/-- A triangle: its three edges. -/
theorem polygonSet_triple (a b c : E) :
    polygonSet [a, b, c] = segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  simp only [polygonSet, List.cons_append, List.nil_append, pathSet_cons_cons, pathSet_singleton]
  rw [union_eq_self_of_subset_right (singleton_subset_iff.2 (right_mem_segment ℝ c a)), union_assoc]

end Polygon

/-! ### The standard ear

In `ℝ²` the standard ear is the triangle `earTriangle` with vertices `earLeft = (1, 0)`, the origin
and `earRight = (0, 1)`; the diagonal `[earLeft, earRight]` has midpoint `earMid`. For `η ∈ (0, 1]`
the four forms `earForm η` cut out a quadrilateral with vertices `earLeft`, `earRight`, a point
just behind the origin and a point just beyond `earMid`: its interior contains the origin and
`earMid`, `earLeft` and `earRight` lie on its frontier, and it shrinks to the triangle as
`η → 0` (it lies in the thickened triangle `earNbhd η`). Near `earLeft` it lies in a cone slightly
wider than the angle of the triangle there, so a segment leaving `earLeft` outside the triangle
misses its interior for small `η` (`eventually_not_mem_earInterior_of_left`).
-/

section StdEar

/-- The linear form `x ↦ p x₀ + q x₁` on `ℝ²`. -/
noncomputable def lin2 (p q : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  p • ContinuousLinearMap.proj 0 + q • ContinuousLinearMap.proj 1

@[simp]
theorem lin2_apply (p q : ℝ) (x : Fin 2 → ℝ) : lin2 p q x = p * x 0 + q * x 1 := rfl

/-- The vertex `(1, 0)` of the standard ear. -/
def earLeft : Fin 2 → ℝ := ![1, 0]

/-- The vertex `(0, 1)` of the standard ear. -/
def earRight : Fin 2 → ℝ := ![0, 1]

/-- The midpoint `(1/2, 1/2)` of the diagonal of the standard ear. -/
noncomputable def earMid : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The standard ear triangle, with vertices `earLeft`, `0`, `earRight`. -/
def earTriangle : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

/-- The triangle thickened by `η`. -/
def earNbhd (η : ℝ) : Set (Fin 2 → ℝ) := {x | -η ≤ x 0 ∧ -η ≤ x 1 ∧ x 0 + x 1 ≤ 1 + η}

/-- The forms of the quadrilateral around the standard ear. -/
noncomputable def earForm (η : ℝ) : Fin 4 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ![lin2 1 (-2 / η), lin2 (-2 / η) 1, lin2 1 (1 / (1 + η)), lin2 (1 / (1 + η)) 1]

@[simp] theorem earLeft_zero : earLeft 0 = 1 := rfl
@[simp] theorem earLeft_one : earLeft 1 = 0 := rfl
@[simp] theorem earRight_zero : earRight 0 = 0 := rfl
@[simp] theorem earRight_one : earRight 1 = 1 := rfl
@[simp] theorem earMid_zero : earMid 0 = 1 / 2 := rfl
@[simp] theorem earMid_one : earMid 1 = 1 / 2 := rfl

theorem earMid_mem_segment : earMid ∈ segment ℝ earLeft earRight :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext i; fin_cases i <;> simp [earLeft, earRight, earMid]⟩

/-- Membership in the open quadrilateral, with denominators cleared. -/
theorem forall_earForm_lt_iff {η : ℝ} (hη : 0 < η) (x : Fin 2 → ℝ) :
    (∀ j, earForm η j x < 1) ↔ η * x 0 - 2 * x 1 < η ∧ η * x 1 - 2 * x 0 < η ∧
      (1 + η) * x 0 + x 1 < 1 + η ∧ x 0 + (1 + η) * x 1 < 1 + η := by
  have h1 : 0 < 1 + η := by linarith
  have key : ∀ d a b : ℝ, 0 < d → d * a = b → (a < 1 ↔ b < d) := fun d a b hd h => by
    rw [← h, ← mul_lt_mul_iff_of_pos_left hd, mul_one]
  have e0 := key η (earForm η 0 x) (η * x 0 - 2 * x 1) hη (by simp [earForm]; field_simp; ring)
  have e1 := key η (earForm η 1 x) (η * x 1 - 2 * x 0) hη (by simp [earForm]; field_simp; ring)
  have e2 := key (1 + η) (earForm η 2 x) ((1 + η) * x 0 + x 1) h1 (by simp [earForm]; field_simp)
  have e3 := key (1 + η) (earForm η 3 x) (x 0 + (1 + η) * x 1) h1 (by simp [earForm]; field_simp)
  refine ⟨fun h => ⟨e0.1 (h 0), e1.1 (h 1), e2.1 (h 2), e3.1 (h 3)⟩,
    fun ⟨h0, h1, h2, h3⟩ j => ?_⟩
  fin_cases j
  exacts [e0.2 h0, e1.2 h1, e2.2 h2, e3.2 h3]

theorem earForm_earMid_lt {η : ℝ} (hη : 0 < η) (j : Fin 4) : earForm η j earMid < 1 := by
  revert j
  rw [forall_earForm_lt_iff hη]
  simp only [earMid_zero, earMid_one]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem polyGauge_earForm_earLeft {η : ℝ} (hη : 0 < η) : polyGauge (earForm η) earLeft = 1 := by
  refine le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨zero_le_one, fun j => ?_⟩) ?_
  · have h1 : 0 < 1 + η := by linarith
    fin_cases j <;> simp [earForm]
    · exact (div_neg_of_neg_of_pos (by norm_num) hη).le.trans zero_le_one
    · exact inv_le_one_of_one_le₀ (by linarith)
  · simpa [earForm] using le_polyGauge (earForm η) earLeft 0

theorem polyGauge_earForm_earRight {η : ℝ} (hη : 0 < η) : polyGauge (earForm η) earRight = 1 := by
  refine le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨zero_le_one, fun j => ?_⟩) ?_
  · have h1 : 0 < 1 + η := by linarith
    fin_cases j <;> simp [earForm]
    · exact (div_neg_of_neg_of_pos (by norm_num) hη).le.trans zero_le_one
    · exact inv_le_one_of_one_le₀ (by linarith)
  · simpa [earForm] using le_polyGauge (earForm η) earRight 1

/-- The open quadrilateral lies in the thickened triangle. -/
theorem mem_earNbhd_of_forall_earForm_lt {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) {x : Fin 2 → ℝ}
    (hx : ∀ j, earForm η j x < 1) : x ∈ earNbhd η := by
  obtain ⟨h0, h1, h2, h3⟩ := (forall_earForm_lt_iff hη x).1 hx
  -- `η x₀ - 2 x₁ < η` and `η x₁ - 2 x₀ < η` force `(2 - η) xᵢ + η > 0`, hence `xᵢ > -η`
  have bound : ∀ y z : ℝ, η * y - 2 * z < η → η * z - 2 * y < η → -η ≤ z := by
    intro y z hy hz
    have A : 0 < η * (2 * y - η * z + η) := mul_pos hη (by linarith)
    have B : 0 < (2 + η) * ((2 - η) * z + η) := by nlinarith
    have C : 0 < (2 - η) * z + η := pos_of_mul_pos_right B (by linarith)
    by_contra hz'
    push Not at hz'
    nlinarith [mul_nonneg (sub_nonneg.2 hη₁) (by linarith : (0 : ℝ) ≤ -z)]
  refine ⟨bound _ _ h1 h0, bound _ _ h0 h1, ?_⟩
  nlinarith

theorem earMid_mem_earTriangle : earMid ∈ earTriangle := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [earMid]

theorem earMid_ne_earLeft : earMid ≠ earLeft := fun h => by
  have := congrFun h 0; norm_num [earMid, earLeft] at this

theorem earMid_ne_earRight : earMid ≠ earRight := fun h => by
  have := congrFun h 0; simp at this

/-- **The thickened triangles shrink into every convex neighbourhood of the triangle.** -/
theorem eventually_earNbhd_subset {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) (hWc : Convex ℝ W)
    (h0 : (0 : Fin 2 → ℝ) ∈ W) (ha : earLeft ∈ W) (hc : earRight ∈ W) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), earNbhd η ⊆ W := by
  have key (p w : Fin 2 → ℝ) (hp : p ∈ W) : ∀ᶠ η in 𝓝[>] (0 : ℝ), p + η • w ∈ W := by
    have ht : Tendsto (fun η : ℝ => p + η • w) (𝓝 0) (𝓝 p) :=
      (by fun_prop : Continuous fun η : ℝ => p + η • w).tendsto' 0 p (by simp)
    exact (ht.eventually (hW.mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [key 0 ![-1, -1] h0, key earLeft ![2, -1] ha, key earRight ![-1, 2] hc,
    self_mem_nhdsWithin] with η h0' ha' hc' (hη : 0 < η)
  rintro x ⟨hx0, hx1, hx2⟩
  have hL : 0 < 1 + 3 * η := by linarith
  have := hWc.sum_mem (t := Finset.univ)
    (w := ![(1 + η - x 0 - x 1) / (1 + 3 * η), (x 0 + η) / (1 + 3 * η), (x 1 + η) / (1 + 3 * η)])
    (z := ![0 + η • ![-1, -1], earLeft + η • ![2, -1], earRight + η • ![-1, 2]]) ?_ ?_ ?_
  · convert this using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, earLeft, earRight] <;> field_simp <;> ring
  · intro i _
    fin_cases i <;> simp <;> exact div_nonneg (by linarith) hL.le
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  · intro i _
    fin_cases i
    exacts [h0', ha', hc']

/-- A segment missing the triangle misses the open quadrilateral for small `η`. -/
theorem eventually_not_forall_earForm_lt_of_disjoint {p q : Fin 2 → ℝ}
    (h : Disjoint (segment ℝ p q) earTriangle) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ segment ℝ p q, ¬ ∀ j, earForm η j x < 1 := by
  let f : (Fin 2 → ℝ) → ℝ := fun x => max (max (-x 0) (-x 1)) (x 0 + x 1 - 1)
  have hf : Continuous f := by fun_prop
  have hcpt : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨y, hy, hmin⟩ := hcpt.exists_isMinOn ⟨p, left_mem_segment ℝ p q⟩ hf.continuousOn
  have hpos : 0 < f y := by
    by_contra hle
    push Not at hle
    have h1 : -y 0 ≤ 0 := (le_max_left _ _).trans ((le_max_left _ _).trans hle)
    have h2 : -y 1 ≤ 0 := (le_max_right _ _).trans ((le_max_left _ _).trans hle)
    have h3 : y 0 + y 1 - 1 ≤ 0 := (le_max_right _ _).trans hle
    exact h.ne_of_mem hy ⟨by linarith, by linarith, by linarith⟩ rfl
  filter_upwards [Ioo_mem_nhdsGT (lt_min hpos one_pos)] with η ⟨hη, hη'⟩ x hx hall
  obtain ⟨h1, h2, h3⟩ := mem_earNbhd_of_forall_earForm_lt hη (hη'.le.trans (min_le_right _ _)) hall
  have hfx : f x ≤ η := max_le (max_le (by linarith) (by linarith)) (by linarith)
  have := hmin hx
  simp only [mem_ofPred_eq] at this
  linarith [min_le_left (f y) 1]

/-- **The cone condition at `earLeft`.** A segment from `earLeft` meeting the triangle only in
`earLeft` misses the open quadrilateral for small `η`: the quadrilateral's angle at `earLeft`
shrinks to the triangle's. -/
theorem eventually_not_forall_earForm_lt_left {p : Fin 2 → ℝ}
    (h : segment ℝ earLeft p ∩ earTriangle ⊆ {earLeft}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ segment ℝ earLeft p, ¬ ∀ j, earForm η j x < 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, p = earLeft + u := ⟨p - earLeft, by abel⟩
  rw [segment_eq_image', add_sub_cancel_left] at h ⊢
  have hu : u 1 < 0 ∨ 0 < u 0 + u 1 ∨ u = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    set s : ℝ := 1 / (1 + |u 0|) with hs
    have hd : 0 < 1 + |u 0| := by positivity
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hd]; linarith [abs_nonneg (u 0)]
    have hsu : s * |u 0| ≤ 1 := by
      rw [hs, div_mul_eq_mul_div, one_mul, div_le_one hd]; linarith
    have hmem := h ⟨⟨s, ⟨hs0.le, hs1⟩, rfl⟩, by
      refine ⟨?_, ?_, ?_⟩ <;> simp
      · nlinarith [neg_abs_le (u 0)]
      · exact mul_nonneg hs0.le h1
      · nlinarith⟩
    rw [mem_singleton_iff, add_eq_left, smul_eq_zero] at hmem
    exact hmem.elim hs0.ne' h3
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ¬ (η * u 0 < 2 * u 1 ∧ (1 + η) * u 0 + u 1 < 0) := by
    rcases hu with hu | hu | hu
    · have ht : Tendsto (fun η : ℝ => η * u 0) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun η : ℝ => η * u 0).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      filter_upwards [ht.eventually (lt_mem_nhds (by linarith : 2 * u 1 < 0))] with η hη
      exact fun h => lt_asymm hη h.1
    · have ht : Tendsto (fun η : ℝ => (1 + η) * u 0 + u 1) (𝓝[>] 0) (𝓝 (u 0 + u 1)) := by
        simpa using ((by fun_prop : Continuous fun η : ℝ => (1 + η) * u 0 + u 1).tendsto
          0).mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually (lt_mem_nhds hu)] with η hη
      exact fun h => lt_asymm hη h.2
    · exact Eventually.of_forall fun η h => by simp [hu] at h
  filter_upwards [hev, self_mem_nhdsWithin] with η hη (hη0 : 0 < η)
  rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ hall
  obtain ⟨h0, -, h2, -⟩ := (forall_earForm_lt_iff hη0 _).1 hall
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, earLeft_zero, earLeft_one] at h0 h2
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with hs | rfl
    · exact hs
    · simp at h0
  refine hη ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- **The cone condition at `earRight`** (the mirror image of the one at `earLeft`). -/
theorem eventually_not_forall_earForm_lt_right {p : Fin 2 → ℝ}
    (h : segment ℝ earRight p ∩ earTriangle ⊆ {earRight}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ segment ℝ earRight p, ¬ ∀ j, earForm η j x < 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, p = earRight + u := ⟨p - earRight, by abel⟩
  rw [segment_eq_image', add_sub_cancel_left] at h ⊢
  have hu : u 0 < 0 ∨ 0 < u 0 + u 1 ∨ u = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    set s : ℝ := 1 / (1 + |u 1|) with hs
    have hd : 0 < 1 + |u 1| := by positivity
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hd]; linarith [abs_nonneg (u 1)]
    have hsu : s * |u 1| ≤ 1 := by
      rw [hs, div_mul_eq_mul_div, one_mul, div_le_one hd]; linarith
    have hmem := h ⟨⟨s, ⟨hs0.le, hs1⟩, rfl⟩, by
      refine ⟨?_, ?_, ?_⟩ <;> simp
      · exact mul_nonneg hs0.le h1
      · nlinarith [neg_abs_le (u 1)]
      · nlinarith⟩
    rw [mem_singleton_iff, add_eq_left, smul_eq_zero] at hmem
    exact hmem.elim hs0.ne' h3
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ¬ (η * u 1 < 2 * u 0 ∧ u 0 + (1 + η) * u 1 < 0) := by
    rcases hu with hu | hu | hu
    · have ht : Tendsto (fun η : ℝ => η * u 1) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun η : ℝ => η * u 1).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      filter_upwards [ht.eventually (lt_mem_nhds (by linarith : 2 * u 0 < 0))] with η hη
      exact fun h => lt_asymm hη h.1
    · have ht : Tendsto (fun η : ℝ => u 0 + (1 + η) * u 1) (𝓝[>] 0) (𝓝 (u 0 + u 1)) := by
        simpa using ((by fun_prop : Continuous fun η : ℝ => u 0 + (1 + η) * u 1).tendsto
          0).mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually (lt_mem_nhds hu)] with η hη
      exact fun h => lt_asymm hη h.2
    · exact Eventually.of_forall fun η h => by simp [hu] at h
  filter_upwards [hev, self_mem_nhdsWithin] with η hη (hη0 : 0 < η)
  rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ hall
  obtain ⟨-, h1, -, h3⟩ := (forall_earForm_lt_iff hη0 _).1 hall
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, earRight_zero, earRight_one] at h1 h3
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with hs | rfl
    · exact hs
    · simp at h1
  refine hη ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- **A segment meeting the triangle at most in `earLeft`, `earRight` misses the open quadrilateral
for small `η`.** It cannot contain both (it would contain `earMid`); split it at the one it
contains (`segment_union_segment_of_mem`) and use the cone conditions. -/
theorem eventually_not_forall_earForm_lt_segment {p q : Fin 2 → ℝ}
    (h : segment ℝ p q ∩ earTriangle ⊆ {earLeft, earRight}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ segment ℝ p q, ¬ ∀ j, earForm η j x < 1 := by
  have hsub {y z : Fin 2 → ℝ} (hy : y ∈ segment ℝ p q) (hz : z ∈ segment ℝ p q) :
      segment ℝ y z ⊆ segment ℝ p q := (convex_segment p q).segment_subset hy hz
  have hboth (ha : earLeft ∈ segment ℝ p q) (hc : earRight ∈ segment ℝ p q) : False := by
    rcases h ⟨hsub ha hc earMid_mem_segment, earMid_mem_earTriangle⟩ with h' | h'
    exacts [earMid_ne_earLeft h', earMid_ne_earRight h']
  -- the part of the segment from an endpoint `r` to the point `y` it contains
  have hpart {y r : Fin 2 → ℝ} (hy : y ∈ segment ℝ p q) (hr : r ∈ segment ℝ p q)
      (hy' : y = earLeft ∨ y = earRight) :
      segment ℝ y r ∩ earTriangle ⊆ {y} := by
    rintro x ⟨hx, hxT⟩
    rcases h ⟨hsub hy hr hx, hxT⟩ with rfl | rfl
    · rcases hy' with rfl | rfl
      · rfl
      · exact (hboth (hsub hy hr hx) hy).elim
    · rcases hy' with rfl | rfl
      · exact (hboth hy (hsub hy hr hx)).elim
      · rfl
  have hp := left_mem_segment ℝ p q
  have hq := right_mem_segment ℝ p q
  by_cases ha : earLeft ∈ segment ℝ p q
  · rw [← segment_union_segment_of_mem ha, segment_symm ℝ p]
    filter_upwards [eventually_not_forall_earForm_lt_left (hpart ha hp (Or.inl rfl)),
      eventually_not_forall_earForm_lt_left (hpart ha hq (Or.inl rfl))] with η h1 h2
    rintro x (hx | hx)
    exacts [h1 x hx, h2 x hx]
  by_cases hc : earRight ∈ segment ℝ p q
  · rw [← segment_union_segment_of_mem hc, segment_symm ℝ p]
    filter_upwards [eventually_not_forall_earForm_lt_right (hpart hc hp (Or.inr rfl)),
      eventually_not_forall_earForm_lt_right (hpart hc hq (Or.inr rfl))] with η h1 h2
    rintro x (hx | hx)
    exacts [h1 x hx, h2 x hx]
  refine eventually_not_forall_earForm_lt_of_disjoint (Set.disjoint_left.2 fun x hx hxT => ?_)
  rcases h ⟨hx, hxT⟩ with rfl | rfl
  exacts [ha hx, hc hx]

/-- **The quadrilateral eventually misses the rest of the polygon**: a finite union of segments
meeting the triangle at most in `earLeft`, `earRight` misses the open quadrilateral for small
`η`. -/
theorem eventually_not_forall_earForm_lt {K : Set (Fin 2 → ℝ)} (hK : IsSegmentUnion K)
    (h : K ∩ earTriangle ⊆ {earLeft, earRight}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ¬ ∀ j, earForm η j x < 1 := by
  obtain ⟨s, rfl⟩ := hK
  have hs : ∀ e ∈ s, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ segment ℝ e.1 e.2, ¬ ∀ j, earForm η j x < 1 :=
    fun e he => eventually_not_forall_earForm_lt_segment fun x hx =>
      h ⟨mem_biUnion he hx.1, hx.2⟩
  filter_upwards [(eventually_all_finset s).2 hs] with η hη x hx
  obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 hx
  exact hη e he x hx

/-- **The standard ear step.** Let `K` be a finite union of segments meeting the standard ear
triangle at most in `earLeft` and `earRight`. If `K ∪ [earLeft, earRight]` is PL-standard, so is
`K ∪ [earLeft, 0] ∪ [0, earRight]`: inside a convex open `W`, the star move of a small
quadrilateral around the triangle from `0` to `earMid` is supported in `W`, fixes `K` and carries
the two edges at `0` onto the diagonal. -/
theorem IsPLStandard.of_stdEar {K : Set (Fin 2 → ℝ)} (hK : IsSegmentUnion K)
    (hKT : K ∩ earTriangle ⊆ {earLeft, earRight})
    (h : IsPLStandard 2 (K ∪ segment ℝ earLeft earRight)) :
    IsPLStandard 2 (K ∪ (segment ℝ earLeft 0 ∪ segment ℝ 0 earRight)) := by
  intro W hW hWc hPW
  have ha : earLeft ∈ W := hPW (Or.inr (Or.inl (left_mem_segment ℝ _ _)))
  have hb : (0 : Fin 2 → ℝ) ∈ W := hPW (Or.inr (Or.inl (right_mem_segment ℝ _ _)))
  have hc : earRight ∈ W := hPW (Or.inr (Or.inr (right_mem_segment ℝ _ _)))
  obtain ⟨η, hNW, hKη, hη0, hη1⟩ := ((eventually_earNbhd_subset hW hWc hb ha hc).and
    ((eventually_not_forall_earForm_lt hK hKT).and (Ioc_mem_nhdsGT one_pos))).exists
  let g := starMove (earForm_earMid_lt hη0)
  have hlt {x : Fin 2 → ℝ} (hx : polyGauge (earForm η) x < 1) : ∀ j, earForm η j x < 1 :=
    fun j => (le_polyGauge _ x j).trans_lt hx
  have hsupp : g.IsSupportedIn W := (starMove_isSupportedIn _).mono fun x hx =>
    hNW (mem_earNbhd_of_forall_earForm_lt hη0 hη1 (hlt hx))
  have hgK : g '' K = K := by
    rw [image_congr fun x hx => starMove_isSupportedIn (earForm_earMid_lt hη0) x
      fun hx' => hKη x hx (hlt hx'), image_id']
  have himg : g '' (K ∪ (segment ℝ earLeft 0 ∪ segment ℝ 0 earRight)) =
      K ∪ segment ℝ earLeft earRight := by
    rw [image_union, image_union, hgK, segment_symm ℝ earLeft,
      image_segment_starMove _ (polyGauge_earForm_earLeft hη0),
      image_segment_starMove _ (polyGauge_earForm_earRight hη0), segment_symm ℝ earMid,
      segment_union_segment_of_mem earMid_mem_segment]
  obtain ⟨k, hkW, P, hP, hkP⟩ := h W hW hWc
    (union_subset (subset_union_left.trans hPW) (hWc.segment_subset ha hc))
  exact ⟨g.trans k, hsupp.trans hkW, P, hP, by rw [PLAuto.image_trans, himg, hkP]⟩

end StdEar

/-! ### Triangles and ears in general position -/

section General

theorem image_segment_continuousAffineEquiv (e : (Fin 2 → ℝ) ≃ᴬ[ℝ] (Fin 2 → ℝ))
    (x y : Fin 2 → ℝ) : e '' segment ℝ x y = segment ℝ (e x) (e y) :=
  image_segment ℝ e.toAffineEquiv.toAffineMap x y

theorem convex_earTriangle : Convex ℝ earTriangle := by
  intro x hx y hy s t hs ht hst
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · positivity
  · positivity
  · nlinarith

/-- The standard ear triangle is the convex hull of its vertices. -/
theorem earTriangle_eq_convexHull : earTriangle = convexHull ℝ {earLeft, 0, earRight} := by
  refine Subset.antisymm (fun x ⟨hx0, hx1, hx2⟩ => ?_) (convexHull_min ?_ convex_earTriangle)
  · have := (convex_convexHull ℝ ({earLeft, 0, earRight} : Set (Fin 2 → ℝ))).sum_mem
      (t := Finset.univ) (w := ![x 0, 1 - x 0 - x 1, x 1]) (z := ![earLeft, 0, earRight]) ?_ ?_ ?_
    · convert this using 1
      ext i
      fin_cases i <;> simp [Fin.sum_univ_three]
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
      ring
    · intro i _
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp)
  · rintro x (rfl | rfl | rfl) <;> refine ⟨?_, ?_, ?_⟩ <;> simp

/-- The affine automorphism of `ℝ²` carrying `earLeft`, `0`, `earRight` to `a`, `b`, `c`, for
`a - b`, `c - b` linearly independent. -/
noncomputable def earChart (a b c : Fin 2 → ℝ) (h : LinearIndependent ℝ ![a - b, c - b]) :
    (Fin 2 → ℝ) ≃ᴬ[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.ofInjectiveEndo (Fintype.linearCombination ℝ ![a - b, c - b])
    h.fintypeLinearCombination_injective).toContinuousLinearEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ (Fin 2 → ℝ) b)

section EarChart

variable {a b c : Fin 2 → ℝ} (h : LinearIndependent ℝ ![a - b, c - b])

theorem earChart_apply (x : Fin 2 → ℝ) :
    earChart a b c h x = b + (x 0 • (a - b) + x 1 • (c - b)) := by
  simp [earChart, Fintype.linearCombination_apply, Fin.sum_univ_two, constVAdd_apply]

@[simp] theorem earChart_zero : earChart a b c h 0 = b := by simp [earChart_apply]

@[simp] theorem earChart_earLeft : earChart a b c h earLeft = a := by simp [earChart_apply]

@[simp] theorem earChart_earRight : earChart a b c h earRight = c := by simp [earChart_apply]

theorem image_earChart_earTriangle :
    earChart a b c h '' earTriangle = convexHull ℝ {a, b, c} := by
  have := (earChart a b c h).toAffineEquiv.toAffineMap.image_convexHull
    ({earLeft, 0, earRight} : Set (Fin 2 → ℝ))
  have e1 : ((earChart a b c h).toAffineEquiv.toAffineMap : (Fin 2 → ℝ) → Fin 2 → ℝ) =
    earChart a b c h := rfl
  rw [e1] at this
  simp only [image_insert_eq, image_singleton, earChart_earLeft, earChart_zero,
    earChart_earRight] at this
  rw [earTriangle_eq_convexHull, this]

end EarChart

/-- **The ear step.** Let `a, b, c ∈ ℝ²` span a triangle and let `K` be a finite union of segments
meeting the triangle at most in `a` and `c`. If `K ∪ [a, c]` is PL-standard, so is
`K ∪ [a, b] ∪ [b, c]`. -/
theorem IsPLStandard.of_ear {a b c : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![a - b, c - b])
    {K : Set (Fin 2 → ℝ)} (hK : IsSegmentUnion K) (hKT : K ∩ convexHull ℝ {a, b, c} ⊆ {a, c})
    (h : IsPLStandard 2 (K ∪ segment ℝ a c)) :
    IsPLStandard 2 (K ∪ (segment ℝ a b ∪ segment ℝ b c)) := by
  set e := earChart a b c hli
  have hea : e.symm a = earLeft := by rw [← earChart_earLeft hli, e.symm_apply_apply]
  have hec : e.symm c = earRight := by rw [← earChart_earRight hli, e.symm_apply_apply]
  have hK0 : IsSegmentUnion (e.symm '' K) := hK.image e.symm.toAffineEquiv.toAffineMap
  have hKT0 : e.symm '' K ∩ earTriangle ⊆ {earLeft, earRight} := by
    rintro _ ⟨⟨x, hx, rfl⟩, hT⟩
    have hx' : x ∈ convexHull ℝ {a, b, c} := by
      rw [← image_earChart_earTriangle hli]
      exact ⟨_, hT, e.apply_symm_apply x⟩
    rcases hKT ⟨hx, hx'⟩ with hxa | hxc
    · exact Or.inl (by rw [hxa, hea])
    · exact Or.inr (by rw [hxc, hec]; rfl)
  have h0 : IsPLStandard 2 (e.symm '' K ∪ segment ℝ earLeft earRight) := by
    have := h.image e.symm
    rwa [image_union, image_segment_continuousAffineEquiv, hea, hec] at this
  have := (IsPLStandard.of_stdEar hK0 hKT0 h0).image e
  rwa [image_union, image_union, e.image_symm_image,
    image_segment_continuousAffineEquiv, image_segment_continuousAffineEquiv, earChart_earLeft,
    earChart_zero, earChart_earRight] at this

end General

/-! ### Triangles -/

section Triangle

/-- An interior point can be moved a little in every direction without leaving the set. -/
theorem exists_add_smul_mem_of_mem_interior {S : Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hx : x ∈ interior S) (w : Fin 2 → ℝ) : ∃ t > (0 : ℝ), x + t • w ∈ S := by
  have ht := (by fun_prop : Continuous fun t : ℝ => x + t • w).tendsto' 0 x (by simp)
  obtain ⟨t, h1, h2⟩ := (((ht.eventually (mem_interior_iff_mem_nhds.1 hx)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨t, h2, h1⟩

theorem isOpen_earTriangle_interior :
    IsOpen {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (by fun_prop : Continuous fun x : Fin 2 → ℝ => x 0 + x 1) continuous_const))

theorem interior_earTriangle :
    interior earTriangle = {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} := by
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (fun x h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩) isOpen_earTriangle_interior)
  obtain ⟨t₀, ht₀, h₀, -, -⟩ := exists_add_smul_mem_of_mem_interior hx ![-1, 0]
  obtain ⟨t₁, ht₁, -, h₁, -⟩ := exists_add_smul_mem_of_mem_interior hx ![0, -1]
  obtain ⟨t₂, ht₂, -, -, h₂⟩ := exists_add_smul_mem_of_mem_interior hx ![1, 0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₀ h₁ h₂
  simp at h₀ h₁ h₂
  exact ⟨by linarith, by linarith, by linarith⟩

theorem isClosed_earTriangle : IsClosed earTriangle :=
  (isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply 0)).inter
    ((isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply 1)).inter
      (isClosed_le (by fun_prop : Continuous fun x : Fin 2 → ℝ => x 0 + x 1)
        (continuous_const (y := (1 : ℝ)))))

/-- The standard ear triangle is a solid polytope. -/
theorem isSolidPolytope_earTriangle : IsSolidPolytope earTriangle := by
  refine ⟨?_, ?_, ⟨![1 / 4, 1 / 4], ?_⟩⟩
  · convert TauCeti.isConvexPolyhedron_setOf_forall ![(lin2 (-1) 0).toContinuousAffineMap,
      (lin2 0 (-1)).toContinuousAffineMap,
      (lin2 1 1).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin 2 → ℝ) (1 : ℝ)] using 1
    ext x
    simp only [earTriangle, mem_ofPred_eq, Fin.forall_fin_succ]
    simp
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset
      fun x ⟨h0, h1, h2⟩ => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith
  · rw [interior_earTriangle]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- **The frontier of the standard ear triangle** is the union of its three edges. -/
theorem frontier_earTriangle : frontier earTriangle =
    segment ℝ earLeft 0 ∪ segment ℝ 0 earRight ∪ segment ℝ earRight earLeft := by
  rw [isClosed_earTriangle.frontier_eq, interior_earTriangle]
  ext x
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hni⟩
    simp only [mem_ofPred_eq, not_and, not_lt] at hni
    rcases h1.lt_or_eq with h1 | h1
    · rcases h0.lt_or_eq with h0 | h0
      · refine Or.inr ⟨x 1, x 0, h1.le, h0.le, by linarith [hni h0 h1], ?_⟩
        ext i; fin_cases i <;> simp
      · refine Or.inl (Or.inr ⟨1 - x 1, x 1, by linarith, h1.le, by ring, ?_⟩)
        ext i; fin_cases i <;> simp [← h0]
    · refine Or.inl (Or.inl ⟨x 0, 1 - x 0, h0, by linarith, by ring, ?_⟩)
      ext i; fin_cases i <;> simp [← h1]
  · rintro ((⟨s, t, hs, ht, hst, rfl⟩ | ⟨s, t, hs, ht, hst, rfl⟩) | ⟨s, t, hs, ht, hst, rfl⟩) <;>
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp <;> intros <;> linarith

theorem isPLStandard_earTriangle :
    IsPLStandard 2 (segment ℝ earLeft 0 ∪ segment ℝ 0 earRight ∪ segment ℝ earRight earLeft) :=
  frontier_earTriangle ▸ isSolidPolytope_earTriangle.isPLStandard_frontier

/-- **Triangles are PL-standard**: the boundary of a nondegenerate triangle in `ℝ²`. -/
theorem isPLStandard_triangle {a b c : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![a - b, c - b]) :
    IsPLStandard 2 (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) := by
  have := isPLStandard_earTriangle.image (earChart a b c hli)
  rwa [image_union, image_union, image_segment_continuousAffineEquiv,
    image_segment_continuousAffineEquiv, image_segment_continuousAffineEquiv, earChart_earLeft,
    earChart_zero, earChart_earRight] at this

end Triangle

/-! ### The ear induction -/

section Induction

/-- A class `C` of vertex cycles in `ℝ²` **has clean ears**: the polygon of every cycle in `C`
is also the polygon of a cycle `a, b, c, l'` (in practice a rotation) with a nondegenerate corner
at `b` which is either a triangle (`l' = []`) or has a **clean ear** at `b`: the triangle `abc`
meets the other edges only in `a` and `c`, and cutting the ear off gives a shorter cycle
`a, c, l'` in `C`. For simple polygons with at least four vertices this is Meisters' two-ears
theorem (G. H. Meisters, *Polygons have ears*, Amer. Math. Monthly 82 (1975)). -/
def HasCleanEars (C : List (Fin 2 → ℝ) → Prop) : Prop :=
  ∀ l, C l → ∃ a b c l', polygonSet l = polygonSet (a :: b :: c :: l') ∧
    LinearIndependent ℝ ![a - b, c - b] ∧
    (l' = [] ∨ (pathSet (c :: (l' ++ [a])) ∩ convexHull ℝ {a, b, c} ⊆ {a, c} ∧
      C (a :: c :: l') ∧ l'.length + 2 < l.length))

/-- **The ear induction.** If a class of vertex cycles has clean ears, all its polygons are
PL-standard (hence filled: `IsPLStandard.exists_isPLBallFilling`): cut off ears down to a
triangle (`isPLStandard_triangle`) and put them back by star moves (`IsPLStandard.of_ear`). -/
theorem HasCleanEars.isPLStandard {C : List (Fin 2 → ℝ) → Prop} (hC : HasCleanEars C)
    {l : List (Fin 2 → ℝ)} (hl : C l) : IsPLStandard 2 (polygonSet l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    obtain ⟨a, b, c, l', hP, hli, hl'⟩ := hC l hl
    rw [hP]
    rcases hl' with rfl | ⟨hKT, hC', hlen⟩
    · rw [polygonSet_triple]
      exact isPLStandard_triangle hli
    · rw [polygonSet_cons_cons_cons]
      refine IsPLStandard.of_ear hli (isSegmentUnion_pathSet _) hKT ?_
      rw [← polygonSet_cons_cons]
      exact ih _ (by simp only [List.length_cons]; omega) hC' rfl

/-- The polygons of a class of vertex cycles with clean ears have PL ball fillings. -/
theorem HasCleanEars.exists_isPLBallFilling {C : List (Fin 2 → ℝ) → Prop} (hC : HasCleanEars C)
    {l : List (Fin 2 → ℝ)} (hl : C l) : ∃ B, IsPLBallFilling 2 (polygonSet l) B :=
  (hC.isPLStandard hl).exists_isPLBallFilling

end Induction

end FCT.Geometry
