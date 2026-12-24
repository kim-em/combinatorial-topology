module

public import FCT.Alexander.Ambient
public import FCT.Alexander.MarkedArc
public import FCT.Alexander.Prism
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Gluing two PL balls along a marked disk

Step 6 of the native Alexander theorem (PLAN §5.2 W3): two PL balls meeting exactly in a disk of
their boundaries, each with a chart carrying the disk onto a face, glue to a PL ball whose
boundary is the union of the two boundaries with the open disk removed.

* **Charts determine frontiers** (`PLHomeo.coe_apply_mem_frontier_iff`): a bi-PL homeomorphism
  of subsets of `ℝⁿ` carries frontier points exactly onto frontier points. This is invariance of
  domain (Tau Ceti `Homeomorph.coe_apply_mem_frontier_iff`); with it, a chart of `B` onto the
  cube already makes `B` a filling of its frontier (`PLHomeo.isPLBallFilling_frontier`), and a
  filling of `S` is a set `B ⊇ S` with a chart carrying exactly `S` onto the cube boundary
  (`isPLBallFilling_iff`).
* **The marked-face form of chart extension** (`IsPLBallFilling.exists_extend_mem_iff`): a
  boundary chart of a filling carrying a marked set `D` exactly onto a set `F` of the cube
  boundary (for instance a face) extends to a filling chart doing the same.
* **The cube as two half cubes** (`closedDisk_succ_eq_prism`, `lowerHalf`, `upperHalf`): the
  cube of `ℝⁿ⁺¹` is the prism `[-1, 1] × closedDisk n`, the union of the half cubes
  `[-1, 0] × closedDisk n` and `[0, 1] × closedDisk n`, which meet in the level
  `{0} × closedDisk n`. Their frontiers (`mem_frontier_prism_Icc`) give the frontier of the cube
  as the two frontiers with the open middle square removed.
* **Gluing** (`PLHomeo.isPLBallFilling_union`): if `B₁ ∩ B₂ = D`, `χ₁ : B₁ ≅ [-1, 0] × closedDisk n`
  and `χ₂ : B₂ ≅ [0, 1] × closedDisk n` both carry `D` exactly onto the middle level, and `χ₁`
  carries `E ⊆ D` exactly onto the boundary of the middle level, then `B₁ ∪ B₂` fills
  `(frontier B₁ ∪ frontier B₂) \ (D \ E)`. The proof adjusts `χ₂` along the level to agree with
  `χ₁` on `D` (`PLHomeo.adjust`), pastes (`PLHomeo.glue`), and reads off the frontier through
  invariance of domain, so no boundary hypothesis on the charts is needed.
* **Gluing along cube faces** (`PLHomeo.isPLBallFilling_union_of_face`): the same with charts onto
  the cube carrying `D` onto the top face `{1} × closedDisk n` of the first and the bottom face
  `{-1} × closedDisk n` of the second, transported to the half cubes by affine maps of the first
  coordinate (`firstAffine`, `PLHomeo.prismIcc`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

variable {n : ℕ}

/-! ### Charts determine frontiers -/

section Frontier

/-- **Charts determine frontiers** (invariance of domain). A bi-PL homeomorphism between subsets of
`ℝⁿ` carries a point to the frontier exactly when the point lies in the frontier. -/
theorem PLHomeo.coe_apply_mem_frontier_iff {m : ℕ} {X Y : Set (Fin m → ℝ)} (χ : PLHomeo X Y)
    (x : X) : (χ.homeo x : Fin m → ℝ) ∈ frontier Y ↔ (x : Fin m → ℝ) ∈ frontier X :=
  Homeomorph.coe_apply_mem_frontier_iff (E := Fin m → ℝ) (F := Fin m → ℝ) χ.homeo rfl x

/-- A set bi-PL homeomorphic to a compact set is compact. -/
theorem PLHomeo.isCompact {m k : ℕ} {X : Set (Fin m → ℝ)} {Y : Set (Fin k → ℝ)} (χ : PLHomeo X Y)
    (hY : IsCompact Y) : IsCompact X := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
  have h := isCompact_range (continuous_subtypeVal.comp χ.homeo.symm.continuous)
  rwa [range_comp, χ.homeo.symm.surjective.range_eq, image_univ, Subtype.range_coe] at h

theorem isCompact_closedDisk (m : ℕ) : IsCompact (closedDisk m) := isCompact_closedBall 0 1

/-- **A chart onto the cube makes a filling of the frontier.** -/
theorem PLHomeo.isPLBallFilling_frontier {B : Set (Fin n → ℝ)} (Φ : PLHomeo B (closedDisk n)) :
    IsPLBallFilling n (frontier B) B := by
  refine ⟨rfl, Φ, fun x => ?_⟩
  rw [← frontier_closedDisk, Φ.coe_apply_mem_frontier_iff]

/-- **Fillings from charts.** `B` fills `S` exactly when `S ⊆ B` and some bi-PL chart of `B` onto the
cube carries exactly `S` onto the cube boundary: the frontier condition is automatic. -/
theorem isPLBallFilling_iff {S B : Set (Fin n → ℝ)} :
    IsPLBallFilling n S B ↔ S ⊆ B ∧ ∃ Φ : PLHomeo B (closedDisk n),
      ∀ x : B, (Φ.homeo x : Fin n → ℝ) ∈ diskBoundary n ↔ (x : Fin n → ℝ) ∈ S := by
  refine ⟨fun h => ⟨h.subset, h.2⟩, fun ⟨hSB, Φ, hΦ⟩ => ⟨?_, Φ, hΦ⟩⟩
  have hBc : IsClosed B := (Φ.isCompact (isCompact_closedDisk n)).isClosed
  ext x
  constructor
  · intro hx
    have hxB := hBc.frontier_subset hx
    rw [← hΦ ⟨x, hxB⟩, ← frontier_closedDisk]
    exact (Φ.coe_apply_mem_frontier_iff ⟨x, hxB⟩).2 hx
  · intro hx
    have := (hΦ ⟨x, hSB hx⟩).2 hx
    rw [← frontier_closedDisk] at this
    exact (Φ.coe_apply_mem_frontier_iff ⟨x, hSB hx⟩).1 this

/-- **The marked-face form of chart extension.** If `B` fills `S` and a boundary chart `φ` of `S`
carries `D` exactly onto `F ⊆ diskBoundary n` (for instance a face of the cube), some filling chart
of `B` carries `S` exactly onto the cube boundary and `D` exactly onto `F`. -/
theorem IsPLBallFilling.exists_extend_mem_iff {S B D F : Set (Fin n → ℝ)}
    (h : IsPLBallFilling n S B) (φ : PLHomeo S (diskBoundary n)) (hF : F ⊆ diskBoundary n)
    (hφ : ∀ x : S, (φ.homeo x : Fin n → ℝ) ∈ F ↔ (x : Fin n → ℝ) ∈ D) (hDS : D ⊆ S) :
    ∃ Φ : PLHomeo B (closedDisk n),
      (∀ x : B, (Φ.homeo x : Fin n → ℝ) ∈ diskBoundary n ↔ (x : Fin n → ℝ) ∈ S) ∧
      ∀ x : B, (Φ.homeo x : Fin n → ℝ) ∈ F ↔ (x : Fin n → ℝ) ∈ D := by
  obtain ⟨Φ, hΦ, hΦφ⟩ := h.exists_extend φ
  refine ⟨Φ, hΦ, fun x => ?_⟩
  constructor
  · intro hx
    have hxS := (hΦ x).1 (hF hx)
    rw [show x = ⟨x, h.subset hxS⟩ from rfl, hΦφ ⟨x, hxS⟩, hφ] at hx
    exact hx
  · intro hx
    rw [show x = ⟨x, h.subset (hDS hx)⟩ from rfl, hΦφ ⟨x, hDS hx⟩, hφ]
    exact hx

end Frontier

/-! ### The cube as a prism, and its two halves -/

section Halves

/-- The cube of `ℝⁿ⁺¹` is the prism `[-1, 1] × closedDisk n`. -/
theorem closedDisk_succ_eq_prism : closedDisk (n + 1) = prism (Icc (-1) 1) (closedDisk n) := by
  ext x
  simp only [closedDisk, Metric.mem_closedBall, dist_zero_right, mem_prism,
    pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_succ, Real.norm_eq_abs, mem_Icc, abs_le,
    Fin.tail]

/-- The frontier of a prism `[a, b] × closedDisk n`: its lateral wall and its two ends. -/
theorem mem_frontier_prism_Icc {a b : ℝ} (hab : a ≤ b) {x : Fin (n + 1) → ℝ} :
    x ∈ frontier (prism (Icc a b) (closedDisk n)) ↔
      x ∈ prism (Icc a b) (closedDisk n) ∧ (Fin.tail x ∈ diskBoundary n ∨ x 0 = a ∨ x 0 = b) := by
  rw [mem_frontier_prism_of_isClosed isClosed_Icc (isCompact_closedDisk n).isClosed,
    frontier_closedDisk, frontier_Icc hab]
  rfl

theorem mem_frontier_closedDisk_succ {x : Fin (n + 1) → ℝ} :
    x ∈ frontier (closedDisk (n + 1)) ↔
      x ∈ closedDisk (n + 1) ∧ (Fin.tail x ∈ diskBoundary n ∨ x 0 = -1 ∨ x 0 = 1) := by
  rw [closedDisk_succ_eq_prism]
  exact mem_frontier_prism_Icc (by norm_num)

/-- The lower half cube `[-1, 0] × closedDisk n`. -/
def lowerHalf (n : ℕ) : Set (Fin (n + 1) → ℝ) := prism (Icc (-1) 0) (closedDisk n)

/-- The upper half cube `[0, 1] × closedDisk n`. -/
def upperHalf (n : ℕ) : Set (Fin (n + 1) → ℝ) := prism (Icc 0 1) (closedDisk n)

theorem lowerHalf_union_upperHalf : lowerHalf n ∪ upperHalf n = closedDisk (n + 1) := by
  rw [closedDisk_succ_eq_prism]
  ext x
  simp only [lowerHalf, upperHalf, mem_union, mem_prism, mem_Icc]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨h1, by linarith⟩, h3⟩
    · exact ⟨⟨by linarith, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases le_total (x 0) 0 with h | h
    · exact Or.inl ⟨⟨h1, h⟩, h3⟩
    · exact Or.inr ⟨⟨h, h2⟩, h3⟩

theorem lowerHalf_inter_upperHalf : lowerHalf n ∩ upperHalf n = prism {0} (closedDisk n) := by
  ext x
  simp only [lowerHalf, upperHalf, mem_inter_iff, mem_prism, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, h⟩, ⟨h2, -⟩, -⟩
    exact ⟨le_antisymm h1 h2, h⟩
  · rintro ⟨h0, h⟩
    rw [h0]
    exact ⟨⟨⟨by norm_num, le_rfl⟩, h⟩, ⟨le_rfl, by norm_num⟩, h⟩

theorem isPolyhedralSet_prism_Icc_closedDisk (a b : ℝ) :
    IsPolyhedralSet (prism (Icc a b) (closedDisk n)) :=
  ((isConvexPolyhedron_Icc a b).prism (isConvexPolyhedron_closedDisk n)).isPolyhedralSet

theorem isCompact_prism_Icc_closedDisk (a b : ℝ) : IsCompact (prism (Icc a b) (closedDisk n)) := by
  rw [prism_eq_image]
  exact (isCompact_Icc.prod (isCompact_closedDisk n)).image (prismCLE n).continuous

/-- The top face of the cube in the sense of the pseudo-radial charts: `cubeFace (n + 1) (0, true)`
is `{1} × closedDisk n`. -/
theorem cubeFace_zero_true : cubeFace (n + 1) (0, true) = prism {1} (closedDisk n) := by
  ext x
  have key : ∀ s : ℝ, 0 ≤ s → ((∀ k, cubeForm (n + 1) k x ≤ s) ↔ ‖x‖ ≤ s) := fun s hs => by
    rw [pi_norm_le_iff_of_nonneg hs]
    simp only [Prod.forall, Bool.forall_bool, cubeForm_apply, Bool.false_eq_true, ↓reduceIte,
      Real.norm_eq_abs, abs_le]
    exact ⟨fun h i => ⟨by linarith [(h i).1], (h i).2⟩, fun h i => ⟨by linarith [(h i).1], (h i).2⟩⟩
  have h0 : |x 0| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x 0
  simp only [cubeFace, gaugeRegion, mem_inter_iff, diskBoundary, mem_sphere_zero_iff_norm,
    mem_ofPred_eq, mem_prism, mem_singleton_iff, closedDisk, Metric.mem_closedBall,
    dist_zero_right, cubeForm_apply, ↓reduceIte]
  constructor
  · rintro ⟨hx, hx0, hk⟩
    have h1 := (key _ hx0).1 hk
    have hx01 : x 0 = 1 := le_antisymm ((le_abs_self _).trans (h0.trans hx.le)) (hx ▸ h1)
    refine ⟨hx01, ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have := (pi_norm_le_iff_of_nonneg zero_le_one).1 hx.le i.succ
    exact this
  · rintro ⟨hx01, ht⟩
    have hle : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      refine Fin.cases ?_ (fun i => ?_)
      · rw [hx01, norm_one]
      · exact (pi_norm_le_iff_of_nonneg zero_le_one).1 ht i
    have hn : ‖x‖ = 1 := le_antisymm hle (by rw [hx01, abs_one] at h0; exact h0)
    refine ⟨hn, by rw [hx01]; exact zero_le_one, ?_⟩
    rw [hx01]
    exact (key 1 zero_le_one).2 hle

/-- The bottom face: `cubeFace (n + 1) (0, false)` is `{-1} × closedDisk n`. -/
theorem cubeFace_zero_false : cubeFace (n + 1) (0, false) = prism {-1} (closedDisk n) := by
  ext x
  have key : ∀ s : ℝ, 0 ≤ s → ((∀ k, cubeForm (n + 1) k x ≤ s) ↔ ‖x‖ ≤ s) := fun s hs => by
    rw [pi_norm_le_iff_of_nonneg hs]
    simp only [Prod.forall, Bool.forall_bool, cubeForm_apply, Bool.false_eq_true, ↓reduceIte,
      Real.norm_eq_abs, abs_le]
    exact ⟨fun h i => ⟨by linarith [(h i).1], (h i).2⟩, fun h i => ⟨by linarith [(h i).1], (h i).2⟩⟩
  have h0 : |x 0| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x 0
  simp only [cubeFace, gaugeRegion, mem_inter_iff, diskBoundary, mem_sphere_zero_iff_norm,
    mem_ofPred_eq, mem_prism, mem_singleton_iff, closedDisk, Metric.mem_closedBall,
    dist_zero_right, cubeForm_apply, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨hx, hx0, hk⟩
    have h1 := (key _ hx0).1 hk
    have hx01 : x 0 = -1 := by
      have := (neg_le_abs (x 0)).trans (h0.trans hx.le)
      linarith [hx ▸ h1]
    refine ⟨hx01, ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact (pi_norm_le_iff_of_nonneg zero_le_one).1 hx.le i.succ
  · rintro ⟨hx01, ht⟩
    have hle : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      refine Fin.cases ?_ (fun i => ?_)
      · rw [hx01, norm_neg, norm_one]
      · exact (pi_norm_le_iff_of_nonneg zero_le_one).1 ht i
    have hn : ‖x‖ = 1 := le_antisymm hle (by rw [hx01, abs_neg, abs_one] at h0; exact h0)
    refine ⟨hn, by rw [hx01]; norm_num, ?_⟩
    rw [hx01, neg_neg]
    exact (key 1 zero_le_one).2 hle

end Halves

/-! ### Gluing along the middle level -/

section Glue

/-- **Gluing two PL balls along a marked disk.** Let `B₁ ∩ B₂ = D`, and let
`χ₁ : B₁ ≅ [-1, 0] × closedDisk n`, `χ₂ : B₂ ≅ [0, 1] × closedDisk n` be bi-PL charts carrying `D`
exactly onto the middle level `{0} × closedDisk n`, with `χ₁` carrying `E` exactly onto the
boundary `{0} × diskBoundary n` of the level. Then `B₁ ∪ B₂` is a PL ball filling of
`(frontier B₁ ∪ frontier B₂) \ (D \ E)`. -/
theorem PLHomeo.isPLBallFilling_union {B₁ B₂ D E : Set (Fin (n + 1) → ℝ)}
    (χ₁ : PLHomeo B₁ (lowerHalf n)) (χ₂ : PLHomeo B₂ (upperHalf n))
    (hD₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {0} (closedDisk n) ↔
      (x : Fin (n + 1) → ℝ) ∈ D)
    (hD₂ : ∀ x : B₂, (χ₂.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {0} (closedDisk n) ↔
      (x : Fin (n + 1) → ℝ) ∈ D)
    (hE : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {0} (diskBoundary n) ↔
      (x : Fin (n + 1) → ℝ) ∈ E)
    (hB : B₁ ∩ B₂ = D) :
    IsPLBallFilling (n + 1) ((frontier B₁ ∪ frontier B₂) \ (D \ E)) (B₁ ∪ B₂) := by
  have hDB₁ : D ⊆ B₁ := hB ▸ inter_subset_left
  have hDB₂ : D ⊆ B₂ := hB ▸ inter_subset_right
  have ht₁ : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have ht₂ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hL := isPolyhedralSet_prism_Icc_closedDisk (n := n) (-1) 0
  have hU := isPolyhedralSet_prism_Icc_closedDisk (n := n) 0 1
  have hLc := isCompact_prism_Icc_closedDisk (n := n) (-1) 0
  have hUc := isCompact_prism_Icc_closedDisk (n := n) 0 1
  have hB₁ := (χ₁.symm.isPolyhedralSet hL hLc).1
  have hB₂ := (χ₂.symm.isPolyhedralSet hU hUc).1
  have hB₁c : IsClosed B₁ := (χ₁.isCompact hLc).isClosed
  have hB₂c : IsClosed B₂ := (χ₂.isCompact hUc).isClosed
  -- the adjusted second chart, agreeing with the first on `D`
  set χ₂' := χ₁.adjust χ₂ hD₁ hD₂ hDB₁ hDB₂ ht₁ ht₂ with hχ₂'
  have hag : ∀ x (h₁ : x ∈ B₁) (h₂ : x ∈ B₂),
      (χ₁.homeo ⟨x, h₁⟩ : Fin (n + 1) → ℝ) = χ₂'.homeo ⟨x, h₂⟩ := fun x h₁ h₂ =>
    (χ₁.adjust_apply_of_mem χ₂ x h₁ h₂ (hB ▸ ⟨h₁, h₂⟩)).symm
  have hYB : ∀ y (h₁ : y ∈ lowerHalf n), y ∈ upperHalf n →
      (χ₁.homeo.symm ⟨y, h₁⟩ : Fin (n + 1) → ℝ) ∈ B₂ := fun y h₁ h₂ => by
    refine hDB₂ ((hD₁ _).1 ?_)
    rw [Homeomorph.apply_symm_apply, ← lowerHalf_inter_upperHalf]
    exact ⟨h₁, h₂⟩
  let Φ₀ := χ₁.glue χ₂' hB₁ hB₂ hL hU hag hYB
  let Φ : PLHomeo (B₁ ∪ B₂ : Set (Fin (n + 1) → ℝ)) (closedDisk (n + 1)) :=
    Φ₀.trans ⟨Homeomorph.setCongr lowerHalf_union_upperHalf,
      ⟨⟨id, isPLOn_id _, fun _ => rfl⟩, ⟨id, isPLOn_id _, fun _ => rfl⟩⟩⟩
  have hΦ : ∀ x : (B₁ ∪ B₂ : Set (Fin (n + 1) → ℝ)),
      (Φ.homeo x : Fin (n + 1) → ℝ) = Φ₀.homeo x := fun _ => rfl
  -- the seam lies in the frontier of the lower half
  have hseam : ∀ y ∈ lowerHalf n, y 0 = 0 → y ∈ frontier (lowerHalf n) := fun y hy h0 =>
    (mem_frontier_prism_Icc (by norm_num)).2 ⟨hy, Or.inr (Or.inr h0)⟩
  -- `D` lies in the frontier of `B₁`
  have hDfr : ∀ x (hx : x ∈ B₁), x ∈ D → x ∈ frontier B₁ := fun x hx hxD => by
    rw [← χ₁.coe_apply_mem_frontier_iff ⟨x, hx⟩]
    exact hseam _ (χ₁.homeo ⟨x, hx⟩).2 (mem_singleton_iff.1 ((hD₁ ⟨x, hx⟩).2 hxD).1)
  refine isPLBallFilling_iff.2 ⟨fun x hx => ?_, Φ, fun x => ?_⟩
  · rcases hx.1 with h | h
    · exact Or.inl (hB₁c.frontier_subset h)
    · exact Or.inr (hB₂c.frontier_subset h)
  obtain ⟨x, hx⟩ := x
  rw [hΦ, ← frontier_closedDisk, mem_frontier_closedDisk_succ, mem_sdiff, mem_union,
    mem_sdiff]
  by_cases h₁ : x ∈ B₁
  · -- a point of the first ball
    have e : (Φ₀.homeo ⟨x, hx⟩ : Fin (n + 1) → ℝ) = χ₁.homeo ⟨x, h₁⟩ :=
      PLHomeo.glue_apply_left _ _ h₁
    rw [e]
    set y := (χ₁.homeo ⟨x, h₁⟩ : Fin (n + 1) → ℝ) with hy
    have hyL : y ∈ lowerHalf n := (χ₁.homeo ⟨x, h₁⟩).2
    have hfr := χ₁.coe_apply_mem_frontier_iff ⟨x, h₁⟩
    rw [← hy, lowerHalf, mem_frontier_prism_Icc (by norm_num)] at hfr
    have hD := hD₁ ⟨x, h₁⟩
    have hEx := hE ⟨x, h₁⟩
    rw [← hy, mem_prism, mem_singleton_iff] at hD hEx
    simp only at hD hEx hfr
    have hy0 : -1 ≤ y 0 ∧ y 0 ≤ 0 := hyL.1
    have hytail : Fin.tail y ∈ closedDisk n := hyL.2
    have hcube : y ∈ closedDisk (n + 1) := lowerHalf_union_upperHalf ▸ Or.inl hyL
    have h2 : x ∈ frontier B₂ → x ∈ frontier B₁ := fun h =>
      hDfr x h₁ (hB ▸ ⟨h₁, hB₂c.frontier_subset h⟩)
    constructor
    · rintro ⟨-, h | h | h⟩
      · refine ⟨Or.inl (hfr.1 ⟨hyL, Or.inl h⟩), fun hh => hh.2 ?_⟩
        exact hEx.1 ⟨(hD.2 hh.1).1, h⟩
      · refine ⟨Or.inl (hfr.1 ⟨hyL, Or.inr (Or.inl h)⟩), fun hh => ?_⟩
        have := (hD.2 hh.1).1
        linarith
      · linarith [hy0.2]
    · rintro ⟨hfr', hDE⟩
      have hfr'' : x ∈ frontier B₁ := hfr'.elim id h2
      obtain ⟨-, h | h | h⟩ := hfr.2 hfr''
      · exact ⟨hcube, Or.inl h⟩
      · exact ⟨hcube, Or.inr (Or.inl h)⟩
      · have hxD := hD.1 ⟨h, hytail⟩
        have hxE : x ∈ E := by
          by_contra hxE
          exact hDE ⟨hxD, hxE⟩
        exact ⟨hcube, Or.inl (hEx.2 hxE).2⟩
  · -- a point of the second ball only
    have h₂ : x ∈ B₂ := hx.resolve_left h₁
    have e : (Φ₀.homeo ⟨x, hx⟩ : Fin (n + 1) → ℝ) = χ₂'.homeo ⟨x, h₂⟩ := by
      rw [show (⟨x, hx⟩ : (B₁ ∪ B₂ : Set (Fin (n + 1) → ℝ))) = ⟨x, Or.inr h₂⟩ from rfl]
      exact PLHomeo.glue_apply_right _ _ h₂
    rw [e]
    set y := (χ₂'.homeo ⟨x, h₂⟩ : Fin (n + 1) → ℝ) with hy
    have hyU : y ∈ upperHalf n := (χ₂'.homeo ⟨x, h₂⟩).2
    have hxD : x ∉ D := fun h => h₁ (hDB₁ h)
    -- the adjusted chart keeps the level coordinate of `χ₂`
    have hy0' : y 0 = (χ₂.homeo ⟨x, h₂⟩ : Fin (n + 1) → ℝ) 0 := PLHomeo.prism_apply_zero _ _ _
    have hy0 : y 0 ≠ 0 := fun h0 => hxD ((hD₂ ⟨x, h₂⟩).1
      ⟨mem_singleton_iff.2 (hy0' ▸ h0), (χ₂.homeo ⟨x, h₂⟩).2.2⟩)
    have hfr := χ₂'.coe_apply_mem_frontier_iff ⟨x, h₂⟩
    rw [← hy, mem_frontier_prism_Icc (by norm_num)] at hfr
    simp only at hfr
    have hcube : y ∈ closedDisk (n + 1) := lowerHalf_union_upperHalf ▸ Or.inr hyU
    have hn1 : ¬ x ∈ frontier B₁ := fun h => h₁ (hB₁c.frontier_subset h)
    have hyU0 : 0 ≤ y 0 := hyU.1.1
    constructor
    · rintro ⟨-, h | h | h⟩
      · exact ⟨Or.inr (hfr.1 ⟨hyU, Or.inl h⟩), fun hh => hxD hh.1⟩
      · linarith
      · exact ⟨Or.inr (hfr.1 ⟨hyU, Or.inr (Or.inr h)⟩), fun hh => hxD hh.1⟩
    · rintro ⟨h | h, -⟩
      · exact absurd h hn1
      · obtain ⟨-, h | h | h⟩ := hfr.2 h
        · exact ⟨hcube, Or.inl h⟩
        · exact absurd h hy0
        · exact ⟨hcube, Or.inr (Or.inr h)⟩

end Glue

/-! ### Gluing along faces of two cubes -/

section Face

/-- The affine map `(t, y) ↦ (c t + d, y)` of `ℝⁿ⁺¹`, acting on the first coordinate. -/
noncomputable def firstAffine (c d : ℝ) : (Fin (n + 1) → ℝ) →ᴬ[ℝ] (Fin (n + 1) → ℝ) :=
  ((prismCLE n : ℝ × (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).comp
      (((c • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))).comp
        ((prismCLE n).symm : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ)))).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin (n + 1) → ℝ) (Fin.cons d 0 : Fin (n + 1) → ℝ)

theorem firstAffine_apply_zero (c d : ℝ) (x : Fin (n + 1) → ℝ) :
    firstAffine c d x 0 = c * x 0 + d := by
  simp [firstAffine]

theorem tail_firstAffine (c d : ℝ) (x : Fin (n + 1) → ℝ) :
    Fin.tail (firstAffine c d x) = Fin.tail x := by
  ext i
  simp [firstAffine, Fin.tail]

theorem firstAffine_firstAffine {c d c' d' : ℝ} (h : c' * c = 1) (h' : c' * d + d' = 0)
    (x : Fin (n + 1) → ℝ) : firstAffine c' d' (firstAffine c d x) = x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [firstAffine_apply_zero, firstAffine_apply_zero]
    linear_combination x 0 * h + h'
  · change Fin.tail (firstAffine c' d' (firstAffine c d x)) j = Fin.tail x j
    rw [tail_firstAffine, tail_firstAffine]

/-- `firstAffine c d` (`0 < c`) as a bi-PL homeomorphism `[a, b] × X ≅ [c a + d, c b + d] × X`. -/
noncomputable def PLHomeo.prismIcc {c : ℝ} (hc : 0 < c) (d a b : ℝ) (X : Set (Fin n → ℝ)) :
    PLHomeo (FCT.Geometry.prism (Icc a b) X) (FCT.Geometry.prism (Icc (c * a + d) (c * b + d)) X) :=
  PLHomeo.ofIsPLOn (firstAffine c d) (firstAffine c⁻¹ (-(c⁻¹ * d)))
    (isPLOn_continuousAffineMap _ _) (isPLOn_continuousAffineMap _ _)
    (fun x hx => by
      rw [FCT.Geometry.mem_prism, firstAffine_apply_zero, tail_firstAffine]
      exact ⟨⟨by nlinarith [hx.1.1], by nlinarith [hx.1.2]⟩, hx.2⟩)
    (fun x hx => by
      rw [FCT.Geometry.mem_prism, firstAffine_apply_zero, tail_firstAffine]
      refine ⟨⟨?_, ?_⟩, hx.2⟩
      · rw [show c⁻¹ * x 0 + -(c⁻¹ * d) = c⁻¹ * (x 0 - d) by ring, le_inv_mul_iff₀ hc]
        linarith [hx.1.1]
      · rw [show c⁻¹ * x 0 + -(c⁻¹ * d) = c⁻¹ * (x 0 - d) by ring, inv_mul_le_iff₀ hc]
        linarith [hx.1.2])
    (fun x _ => firstAffine_firstAffine (inv_mul_cancel₀ hc.ne') (by ring) x)
    (fun x _ => firstAffine_firstAffine (mul_inv_cancel₀ hc.ne') (by field_simp; ring) x)

theorem firstAffine_mem_prism_singleton_iff {c d t : ℝ} (hc : c ≠ 0) {Z : Set (Fin n → ℝ)}
    (x : Fin (n + 1) → ℝ) :
    firstAffine c d x ∈ FCT.Geometry.prism {c * t + d} Z ↔ x ∈ FCT.Geometry.prism {t} Z := by
  rw [mem_prism, mem_prism, firstAffine_apply_zero, tail_firstAffine, mem_singleton_iff,
    mem_singleton_iff, add_left_inj, mul_right_inj' hc]

/-- A bi-PL homeomorphism between equal sets. -/
def PLHomeo.ofEq {m : ℕ} {X Y : Set (Fin m → ℝ)} (h : X = Y) : PLHomeo X Y :=
  ⟨Homeomorph.setCongr h, ⟨⟨id, isPLOn_id _, fun _ => rfl⟩, ⟨id, isPLOn_id _, fun _ => rfl⟩⟩⟩

theorem PLHomeo.ofEq_apply {m : ℕ} {X Y : Set (Fin m → ℝ)} (h : X = Y) (x : X) :
    ((PLHomeo.ofEq h).homeo x : Fin m → ℝ) = x := rfl

/-- A chart onto the cube, squeezed onto the lower half cube by `t ↦ (t - 1) / 2`: the top face
goes to the middle level. -/
noncomputable def PLHomeo.toLowerHalf {B : Set (Fin (n + 1) → ℝ)} (Φ : PLHomeo B (closedDisk (n + 1))) :
    PLHomeo B (lowerHalf n) :=
  ((Φ.trans (PLHomeo.ofEq closedDisk_succ_eq_prism)).trans
    (PLHomeo.prismIcc (by norm_num : (0 : ℝ) < 1 / 2) (-1 / 2) (-1) 1 (closedDisk n))).trans
    (PLHomeo.ofEq (by rw [lowerHalf]; norm_num))

/-- A chart onto the cube, squeezed onto the upper half cube by `t ↦ (t + 1) / 2`: the bottom face
goes to the middle level. -/
noncomputable def PLHomeo.toUpperHalf {B : Set (Fin (n + 1) → ℝ)} (Φ : PLHomeo B (closedDisk (n + 1))) :
    PLHomeo B (upperHalf n) :=
  ((Φ.trans (PLHomeo.ofEq closedDisk_succ_eq_prism)).trans
    (PLHomeo.prismIcc (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) (-1) 1 (closedDisk n))).trans
    (PLHomeo.ofEq (by rw [upperHalf]; norm_num))

theorem PLHomeo.toLowerHalf_apply {B : Set (Fin (n + 1) → ℝ)} (Φ : PLHomeo B (closedDisk (n + 1)))
    (x : B) : (Φ.toLowerHalf.homeo x : Fin (n + 1) → ℝ) = firstAffine (1 / 2) (-1 / 2) (Φ.homeo x) :=
  rfl

theorem PLHomeo.toUpperHalf_apply {B : Set (Fin (n + 1) → ℝ)} (Φ : PLHomeo B (closedDisk (n + 1)))
    (x : B) : (Φ.toUpperHalf.homeo x : Fin (n + 1) → ℝ) = firstAffine (1 / 2) (1 / 2) (Φ.homeo x) :=
  rfl

/-- **Gluing two PL balls along a marked face.** Let `B₁ ∩ B₂ = D`, and let `Φ₁ : B₁ ≅ closedDisk (n + 1)`
carry `D` exactly onto the top face `{1} × closedDisk n` and `E` exactly onto its boundary
`{1} × diskBoundary n`, and `Φ₂ : B₂ ≅ closedDisk (n + 1)` carry `D` exactly onto the bottom face
`{-1} × closedDisk n`. Then `B₁ ∪ B₂` is a PL ball filling of
`(frontier B₁ ∪ frontier B₂) \ (D \ E)`. -/
theorem PLHomeo.isPLBallFilling_union_of_face {B₁ B₂ D E : Set (Fin (n + 1) → ℝ)}
    (Φ₁ : PLHomeo B₁ (closedDisk (n + 1))) (Φ₂ : PLHomeo B₂ (closedDisk (n + 1)))
    (hD₁ : ∀ x : B₁, (Φ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk n) ↔
      (x : Fin (n + 1) → ℝ) ∈ D)
    (hD₂ : ∀ x : B₂, (Φ₂.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {-1} (closedDisk n) ↔
      (x : Fin (n + 1) → ℝ) ∈ D)
    (hE : ∀ x : B₁, (Φ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {1} (diskBoundary n) ↔
      (x : Fin (n + 1) → ℝ) ∈ E)
    (hB : B₁ ∩ B₂ = D) :
    IsPLBallFilling (n + 1) ((frontier B₁ ∪ frontier B₂) \ (D \ E)) (B₁ ∪ B₂) := by
  have h₁ : (1 / 2 : ℝ) * 1 + -1 / 2 = 0 := by norm_num
  have h₂ : (1 / 2 : ℝ) * -1 + 1 / 2 = 0 := by norm_num
  refine Φ₁.toLowerHalf.isPLBallFilling_union Φ₂.toUpperHalf (fun x => ?_) (fun x => ?_)
    (fun x => ?_) hB
  · rw [PLHomeo.toLowerHalf_apply, ← h₁, firstAffine_mem_prism_singleton_iff (by norm_num)]
    exact hD₁ x
  · rw [PLHomeo.toUpperHalf_apply, ← h₂, firstAffine_mem_prism_singleton_iff (by norm_num)]
    exact hD₂ x
  · rw [PLHomeo.toLowerHalf_apply, ← h₁, firstAffine_mem_prism_singleton_iff (by norm_num)]
    exact hE x

end Face

end FCT.Geometry
