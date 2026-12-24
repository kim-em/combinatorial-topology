module

public import FCT.Alexander.BoxGap

/-!
# The top of the box: the level polygon outside the box is the union of the top caps

Part of the box-cut plan for the pinched thin fillings of the saddle case of the native Alexander
theorem (`StackPinchThinFillingNormal`, `FCT.Alexander.BoxPinch`). At the top `t = δ` of the box
`[-δ, δ]²`, the level polygon `P_δ` of the stack crosses the box boundary in the crossing points of
the loop walls (`IsLoopWall`, `FCT.Alexander.BoxGap`), and every loop has a top cap `E m`, the
filling of its walled polygon `W_m(δ)`.

* **Gap arcs are arcs**: `boxPath` is a continuous closed formula for `boxPoint` on `[0, 8δ)`, so a
  gap arc is the continuous image of an interval (`gapArc_eq_image`, `isPreconnected_gapArc`).
* **Planar complements**: the complement of a planar filling (`IsPLBallFilling.isPreconnected_compl`)
  and of the box (`isPreconnected_compl_closedBall`) are preconnected; Janiszewski's theorem
  (Tau Ceti `TauCeti.janiszewski`) moved to `Fin 2 → ℝ` (`isPreconnected_compl_union`) glues
  compact sets with preconnected complements along preconnected intersections; so the box with the
  top caps attached along their gap arcs does not separate the plane
  (`isPreconnected_compl_union_biUnion`, `isPreconnected_compl_box_union_top`).
* **The split of the level polygon** (`polygonSet_subset_loopOuter`,
  `pathSet_loopOuter_subset_polygonSet`): off the open box, the level polygon is the union of the
  outer paths of the loops.
* **The top caps** (`interior_top_notMem_polygonSet`): the open top cap of a loop misses the level
  polygon. **`top_subset_and_sdiff_ball_eq`**: every top cap lies in the filling `Dδ` of the level
  polygon, and `Dδ` minus the open box is the union of the top caps. The unbounded complement of
  the box with the caps misses the level polygon and so lies outside `Dδ`; a top cap on the
  outer side of its outer path would put interior points of `Dδ` next to an outer vertex in that
  complement.
* **The excision of the pinch** (§42a D): the walled spheres over `[0, δ]` and the capped stack
  over `[δ, b]`, with the open top caps removed, are the capped stack over `[0, b]` minus the open
  cube, closed up by the lid (`sdiff_union_eq_pinch`), and the walled balls glue onto the ball over
  `[δ, b]` (`IsPLBallFilling.biUnion_level`), so this excised set bounds a ball
  (`exists_filling_sdiff_union_pinch`).

This replaces the alternation of sides along the box boundary (W3 brief §40a item 4 (c), (d)) by
Janiszewski's theorem. Own proofs; the picture is that of Hatcher, *Notes on Basic 3-Manifold
Topology*, proof of Theorem 1.1. Only Mathlib and `TauCeti` are imported (with siblings in
`FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology TauCeti

namespace FCT.Geometry

/-! ### Gap arcs are arcs -/

section Arc

variable {δ θ : ℝ}

/-- A closed formula for the point of the box boundary at perimeter coordinate `θ ∈ [0, 8δ)`
(`boxPoint_eq_boxPath`), continuous in `θ`. -/
noncomputable def boxPath (δ θ : ℝ) : Fin 2 → ℝ :=
  ![max (-δ) (min δ (|θ - 4 * δ| - 2 * δ)),
    max (max (-δ) (min (min δ θ) (4 * δ - θ))) (θ - 8 * δ)]

theorem continuous_boxPath (δ : ℝ) : Continuous (boxPath δ) := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · simp only [boxPath, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [boxPath, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop

theorem boxPoint_eq_boxPath (hδ : 0 < δ) (h0 : 0 ≤ θ) (h8 : θ < 8 * δ) :
    boxPoint δ θ = boxPath δ θ := by
  unfold boxPoint
  split_ifs <;>
  · ext j
    fin_cases j <;>
    · simp only [boxPath, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_eq_max_neg, max_def, min_def]
      split_ifs <;> linarith

/-- The point of the box boundary at perimeter coordinate `θ ∈ [0, 8δ)` has that coordinate. -/
theorem boxPoint_mem_sphere_and_boxAngle (hδ : 0 < δ) (h0 : 0 ≤ θ) (h8 : θ < 8 * δ) :
    boxPoint δ θ ∈ sphere (0 : Fin 2 → ℝ) δ ∧ boxAngle δ (boxPoint δ θ) = θ := by
  unfold boxPoint
  split_ifs with h1 h2 h3 h4
  · refine ⟨(mem_sphere_zero_two hδ).2 ⟨⟨by simp [abs_of_pos hδ], ?_⟩, Or.inl (by simp
      [abs_of_pos hδ])⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [abs_le]; constructor <;> linarith
    · rw [boxAngle_right_up (by simp) (by simpa using h0)]; simp
  · refine ⟨(mem_sphere_zero_two hδ).2 ⟨⟨?_, by simp [abs_of_pos hδ]⟩, Or.inr (by simp
      [abs_of_pos hδ])⟩, ?_⟩
    · simp only [Matrix.cons_val_zero]; rw [abs_le]; constructor <;> linarith
    · rw [boxAngle_top (by simp)]; simp
  · refine ⟨(mem_sphere_zero_two hδ).2 ⟨⟨by simp [abs_of_pos hδ], ?_⟩, Or.inl (by simp
      [abs_of_pos hδ])⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [abs_le]; constructor <;> linarith
    · rw [boxAngle_left hδ (by simp)]; simp
  · refine ⟨(mem_sphere_zero_two hδ).2 ⟨⟨?_, by simp [abs_of_pos hδ]⟩, Or.inr (by simp
      [abs_of_pos hδ])⟩, ?_⟩
    · simp only [Matrix.cons_val_zero]; rw [abs_le]; constructor <;> linarith
    · rw [boxAngle_bottom hδ (by simp)]; simp
  · refine ⟨(mem_sphere_zero_two hδ).2 ⟨⟨by simp [abs_of_pos hδ], ?_⟩, Or.inl (by simp
      [abs_of_pos hδ])⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [abs_le]; constructor <;> linarith
    · rw [boxAngle_right_down hδ (by simp) (by simp; linarith)]; simp

/-- **A gap arc is the image of an interval** under the continuous `boxPath`. -/
theorem gapArc_eq_image (hδ : 0 < δ) {p q : Fin 2 → ℝ} (hp : p ∈ sphere (0 : Fin 2 → ℝ) δ)
    (hq : q ∈ sphere (0 : Fin 2 → ℝ) δ) :
    gapArc δ p q = boxPath δ '' uIcc (boxAngle δ p) (boxAngle δ q) := by
  have hI : uIcc (boxAngle δ p) (boxAngle δ q) ⊆ Ico 0 (8 * δ) :=
    (ordConnected_Ico).uIcc_subset (boxAngle_mem_Ico hδ hp) (boxAngle_mem_Ico hδ hq)
  ext y
  constructor
  · rintro ⟨hy, hyI⟩
    refine ⟨boxAngle δ y, hyI, ?_⟩
    have h := boxAngle_mem_Ico hδ hy
    rw [← boxPoint_eq_boxPath hδ h.1 h.2, boxPoint_boxAngle hδ hy]
  · rintro ⟨θ, hθ, rfl⟩
    have h := hI hθ
    rw [← boxPoint_eq_boxPath hδ h.1 h.2]
    obtain ⟨hs, ha⟩ := boxPoint_mem_sphere_and_boxAngle hδ h.1 h.2
    exact ⟨hs, by rw [ha]; exact hθ⟩

/-- **Gap arcs are preconnected.** -/
theorem isPreconnected_gapArc (hδ : 0 < δ) {p q : Fin 2 → ℝ}
    (hp : p ∈ sphere (0 : Fin 2 → ℝ) δ) (hq : q ∈ sphere (0 : Fin 2 → ℝ) δ) :
    IsPreconnected (gapArc δ p q) := by
  rw [gapArc_eq_image hδ hp hq]
  exact isPreconnected_uIcc.image _ (continuous_boxPath δ).continuousOn

end Arc

/-! ### Planar complements and Janiszewski's theorem -/

section Complement

/-- **The complement of a planar filling is preconnected**: the filling is the filled hull of its
circle (`IsPLBallFilling.filledHull_eq`). -/
theorem IsPLBallFilling.isPreconnected_compl {S B : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 S B) :
    IsPreconnected Bᶜ := by
  obtain ⟨φ⟩ := h.nonempty_plHomeo_diskBoundary
  let e := planeEquiv.toHomeomorph
  have hbd : Bornology.IsBounded (e '' S) :=
    (h.isCompact.image e.continuous).isBounded.subset (image_mono h.subset)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hc := (isConnected_compl_filledHull hrank hbd).isPreconnected
  rw [h.filledHull_eq φ, ← e.image_compl] at hc
  exact e.isPreconnected_image.1 hc

/-- **The complement of the box is preconnected.** -/
theorem isPreconnected_compl_closedBall {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (closedBall (0 : Fin 2 → ℝ) δ)ᶜ := by
  let e : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) := Homeomorph.smulOfNeZero δ hδ.ne'
  have hc := (isPLBallFilling_closedDisk 2).isPreconnected_compl
  have himg : e '' closedDisk 2 = closedBall (0 : Fin 2 → ℝ) δ := by
    change (fun y => δ • y) '' closedBall 0 1 = _
    rw [Set.image_smul, smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs,
      abs_of_pos hδ, mul_one]
  rw [← e.isPreconnected_image, e.image_compl, himg] at hc
  exact hc

/-- **Janiszewski's theorem in `ℝ²`.** Two compact sets with preconnected complements and
preconnected intersection have a union with preconnected complement (Tau Ceti
`TauCeti.janiszewski`, moved by `planeEquiv`). -/
theorem isPreconnected_compl_union {S T : Set (Fin 2 → ℝ)} (hS : IsCompact S) (hT : IsCompact T)
    (hST : IsPreconnected (S ∩ T)) (hSc : IsPreconnected Sᶜ) (hTc : IsPreconnected Tᶜ) :
    IsPreconnected (S ∪ T)ᶜ := by
  let e := planeEquiv.toHomeomorph
  rw [← e.isPreconnected_image, e.image_compl, image_union]
  rw [← e.isPreconnected_image, e.image_compl] at hSc hTc
  rw [← e.isPreconnected_image, image_inter e.injective] at hST
  have hS' := hS.image e.continuous
  have hT' := hT.image e.continuous
  rcases ((e '' S ∪ e '' T)ᶜ).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h]; exact isPreconnected_empty
  have ha' : a ∉ e '' S ∪ e '' T := ha
  have hcc : connectedComponentIn (e '' S ∪ e '' T)ᶜ a = (e '' S ∪ e '' T)ᶜ := by
    refine subset_antisymm (connectedComponentIn_subset _ _) fun b hb => ?_
    have hb' : b ∉ e '' S ∪ e '' T := hb
    exact janiszewski hS'.isClosed hT'.isClosed hS'.isBounded hT'.isBounded hST
      (hSc.subset_connectedComponentIn (fun h => ha' (Or.inl h)) subset_rfl
        (fun h => hb' (Or.inl h)))
      (hTc.subset_connectedComponentIn (fun h => ha' (Or.inr h)) subset_rfl
        (fun h => hb' (Or.inr h)))
  rw [← hcc]
  exact isPreconnected_connectedComponentIn

/-- **Attaching disjoint compact sets to a compact set along preconnected pieces**: if `S` and
the `E m` (`m < r`) are compact with preconnected complements, the `E m` are pairwise disjoint and
each meets `S` in a preconnected set, then `S ∪ ⋃ m < r, E m` has preconnected complement. -/
theorem isPreconnected_compl_union_biUnion {S : Set (Fin 2 → ℝ)} {E : ℕ → Set (Fin 2 → ℝ)}
    {r : ℕ} (hS : IsCompact S) (hSc : IsPreconnected Sᶜ) (hE : ∀ m < r, IsCompact (E m))
    (hEc : ∀ m < r, IsPreconnected (E m)ᶜ) (hSE : ∀ m < r, IsPreconnected (S ∩ E m))
    (hdisj : ∀ m < r, ∀ m' < r, m ≠ m' → Disjoint (E m) (E m')) :
    IsPreconnected (S ∪ ⋃ m < r, E m)ᶜ := by
  suffices h : ∀ j ≤ r, IsPreconnected (S ∪ ⋃ m < j, E m)ᶜ from h r le_rfl
  intro j
  induction j with
  | zero => intro _; simpa using hSc
  | succ j ih =>
    intro hj
    have hU : S ∪ ⋃ m < j + 1, E m = (S ∪ ⋃ m < j, E m) ∪ E j := by
      ext y
      simp only [mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro (h | ⟨m, hm, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
          · exact Or.inl (Or.inr ⟨m, hm, h⟩)
          · exact Or.inr h
      · rintro ((h | ⟨m, hm, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨m, by omega, h⟩
        · exact Or.inr ⟨j, by omega, h⟩
    have hI : (S ∪ ⋃ m < j, E m) ∩ E j = S ∩ E j := by
      rw [union_inter_distrib_right]
      refine union_eq_left.2 fun y ⟨hy, hyj⟩ => ?_
      obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
      exact absurd hyj (Set.disjoint_left.1 (hdisj m (by omega) j (by omega) (by omega)) hym)
    have hK : IsCompact (S ∪ ⋃ m < j, E m) :=
      hS.union ((Set.finite_lt_nat j).isCompact_biUnion fun m hm => hE m (by
        have : m < j := hm; omega))
    rw [hU]
    exact isPreconnected_compl_union hK (hE j (by omega)) (hI ▸ hSE j (by omega)) (ih (by omega))
      (hEc j (by omega))

end Complement

/-! ### The level polygon off the open box -/

section Split

/-- A point `z` of a segment splits it: every point lies on one of the two halves. -/
theorem mem_segment_or_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E] {a b z y : E}
    (hz : z ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) :
    y ∈ segment ℝ a z ∨ y ∈ segment ℝ z b := by
  rw [segment_eq_image_lineMap] at hz hy
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨u, hu, rfl⟩ := hy
  rcases le_total u s with h | h
  · left
    have e := image_segment ℝ (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E) 0 s
    rw [AffineMap.lineMap_apply_zero] at e
    rw [← e]
    exact ⟨u, by rw [segment_eq_uIcc, uIcc_of_le hs.1]; exact ⟨hu.1, h⟩, rfl⟩
  · right
    have e := image_segment ℝ (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E) s 1
    rw [AffineMap.lineMap_apply_one] at e
    rw [← e]
    exact ⟨u, by rw [segment_eq_uIcc, uIcc_of_le hs.2]; exact ⟨h, hu.2⟩, rfl⟩

/-- A segment from a point of a closed ball to a point of the open ball runs inside the open
ball, apart from its first end. -/
theorem norm_lt_of_mem_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z b y : F} {δ : ℝ} (hz : ‖z‖ ≤ δ) (hb : ‖b‖ < δ) (hy : y ∈ segment ℝ z b) (hyz : y ≠ z) :
    ‖y‖ < δ := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hy
  rcases hu.eq_or_lt with rfl | hu'
  · rw [add_zero] at hsu
    subst hsu
    simp at hyz
  · calc ‖s • z + u • b‖ ≤ s * ‖z‖ + u * ‖b‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hu]
      _ < δ := by
          have : s * δ + u * δ = δ := by rw [← add_mul, hsu, one_mul]
          linarith [mul_le_mul_of_nonneg_left hz hs, mul_lt_mul_of_pos_left hb hu']

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {a c : ℕ} {t : ℝ}

/-- The outer path of a loop as a mapped range. -/
theorem loopOuter_eq_map_range (P w : ℕ → Fin 2 → ℝ) (a c : ℕ) (t : ℝ) (z z' : Fin 2 → ℝ) :
    loopOuter P w a c t z z' = (List.range (c + 1 - a + 2)).map (fun j => if j = 0 then z' else
      if j ≤ c + 1 - a then stackVertex P w t (a + (j - 1)) else z) := by
  set k := c + 1 - a
  set g : ℕ → Fin 2 → ℝ := fun j =>
    if j = 0 then z' else if j ≤ k then stackVertex P w t (a + (j - 1)) else z
  rw [map_range_eq_cons_append g k, loopOuter, List.range'_eq_map_range, List.map_map]
  simp only [g, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega, show k + 1 ≠ 0 by omega]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  simp [show i + 1 ≤ k by omega]

theorem segment_subset_pathSet_map_range {E : Type*} [AddCommGroup E] [Module ℝ E] {g : ℕ → E}
    {k i : ℕ} (hi : i < k + 1) : segment ℝ (g i) (g (i + 1)) ⊆ pathSet ((List.range (k + 2)).map g) :=
  segment_subset_pathSet (e := (g i, g (i + 1)))
    (by rw [pathEdges_map_range g (k + 1)]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-- The first edge of the outer path: from the crossing point `z'` to vertex `a`. -/
theorem segment_subset_loopOuter_first (hac : a ≤ c) (z z' : Fin 2 → ℝ) :
    segment ℝ z' (stackVertex P w t a) ⊆ pathSet (loopOuter P w a c t z z') := by
  rw [loopOuter_eq_map_range]
  have := segment_subset_pathSet_map_range (g := fun j => if j = 0 then z' else
    if j ≤ c + 1 - a then stackVertex P w t (a + (j - 1)) else z) (k := c + 1 - a) (i := 0)
    (by omega)
  simpa [show 1 ≤ c + 1 - a by omega] using this

/-- A middle edge of the outer path: from vertex `i` to vertex `i + 1`, for `a ≤ i < c`. -/
theorem segment_subset_loopOuter_mid {i : ℕ} (hai : a ≤ i) (hic : i < c) (z z' : Fin 2 → ℝ) :
    segment ℝ (stackVertex P w t i) (stackVertex P w t (i + 1)) ⊆
      pathSet (loopOuter P w a c t z z') := by
  rw [loopOuter_eq_map_range]
  have := segment_subset_pathSet_map_range (g := fun j => if j = 0 then z' else
    if j ≤ c + 1 - a then stackVertex P w t (a + (j - 1)) else z) (k := c + 1 - a)
    (i := i - a + 1) (by omega)
  simp only [show i - a + 1 ≠ 0 by omega, show i - a + 1 ≤ c + 1 - a by omega,
    show i - a + 1 + 1 ≠ 0 by omega, show i - a + 1 + 1 ≤ c + 1 - a by omega, ↓reduceIte,
    show a + (i - a + 1 - 1) = i by omega, show a + (i - a + 1 + 1 - 1) = i + 1 by omega]
    at this
  exact this

/-- The last edge of the outer path: from vertex `c` to the crossing point `z`. -/
theorem segment_subset_loopOuter_last (hac : a ≤ c) (z z' : Fin 2 → ℝ) :
    segment ℝ (stackVertex P w t c) z ⊆ pathSet (loopOuter P w a c t z z') := by
  rw [loopOuter_eq_map_range]
  have := segment_subset_pathSet_map_range (g := fun j => if j = 0 then z' else
    if j ≤ c + 1 - a then stackVertex P w t (a + (j - 1)) else z) (k := c + 1 - a)
    (i := c + 1 - a) (by omega)
  simp only [show c + 1 - a ≠ 0 by omega, le_rfl, show c + 1 - a + 1 ≠ 0 by omega,
    show ¬ (c + 1 - a + 1 ≤ c + 1 - a) by omega, ↓reduceIte,
    show a + (c + 1 - a - 1) = c by omega] at this
  exact this

/-- **The outer path of a loop lies on the level polygon.** -/
theorem pathSet_loopOuter_subset_polygonSet {z z' : Fin 2 → ℝ} (hac : a ≤ c) (hcn : c + 1 < n)
    (hz : z ∈ segment ℝ (stackVertex P w t c) (stackVertex P w t (c + 1)))
    (hz' : z' ∈ segment ℝ (stackVertex P w t ((a + n - 1) % n)) (stackVertex P w t a)) :
    pathSet (loopOuter P w a c t z z') ⊆ polygonSet (stackPolygon n P w t) := by
  intro y hy
  obtain ⟨i, hi, hyi⟩ := mem_edge_of_mem_loopOuter hac hcn hz hz' hy
  have hin : i < n := by
    rcases hi with rfl | hi
    · exact Nat.mod_lt _ (by omega)
    · omega
  exact segment_subset_polygonSet ((mem_cycleEdges_map_range (by omega)).2 ⟨i, hin, rfl⟩) hyi

variable {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ} {Q R : ℕ → ℕ → Fin 2 → ℝ}
  {x x' : ℕ → ℝ → Fin 2 → ℝ}

/-- **Off the open box, the level polygon is the union of the outer paths of the loops** (§42a
C(b)). An edge with both ends at the pinch lies in the open box; an edge of a loop lies on its outer
path; the two edges leaving a loop are cut by the crossing points, and their parts beyond the
crossing points run inside the open box. -/
theorem polygonSet_subset_loopOuter
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδ : 0 < δ)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (ht : t ∈ Icc 0 δ) {y : Fin 2 → ℝ} (hy : y ∈ polygonSet (stackPolygon n P w t))
    (hyb : y ∉ ball (0 : Fin 2 → ℝ) δ) :
    ∃ m < r, y ∈ pathSet (loopOuter P w (α m) (β m) t (x m t) (x' m t)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stackPolygon, polygonSet] at hy
  have hl : stackPolygon n P w t ≠ [] := by simp [stackPolygon]; omega
  obtain ⟨e, he, hye⟩ := (mem_polygonSet_iff hl).1 hy
  obtain ⟨i, hi, rfl⟩ := (mem_cycleEdges_map_range (by omega)).1 he
  have hyb' : δ ≤ ‖y‖ := not_lt.1 fun h => hyb (mem_ball_zero_iff.2 h)
  have hsmall : ∀ j < n, P j = 0 → ‖stackVertex P w t j‖ < δ := fun j hj hPj =>
    norm_stackVertex_lt hδ ht hPj (hw j hj)
  have hcross : ∀ {z u : Fin 2 → ℝ}, ‖z‖ = δ → ‖u‖ < δ → y ∈ segment ℝ z u → y = z :=
    fun hz hu hyz => by
      by_contra hne
      exact absurd (norm_lt_of_mem_segment hz.le hu hyz hne) (not_lt.2 hyb')
  have hsn : cycSucc n i < n := cycSucc_lt (by omega)
  by_cases hPi : P i = 0
  · by_cases hPj : P (cycSucc n i) = 0
    · exact absurd ((convex_ball (0 : Fin 2 → ℝ) δ).segment_subset
        (mem_ball_zero_iff.2 (hsmall i hi hPi)) (mem_ball_zero_iff.2 (hsmall _ hsn hPj)) hye) hyb
    obtain ⟨m, hm, ham, hmb⟩ := (hoff _ hsn).1 hPj
    have hαβm := hαβ m hm
    -- the edge is the one into `α m`
    have hjα : cycSucc n i = α m := by
      by_contra hne
      have hsucc : cycSucc n i = i + 1 := by
        unfold cycSucc at ham hne ⊢
        split_ifs at ham hne ⊢ with h
        · rfl
        · omega
      exact (hoff i hi).2 ⟨m, hm, by omega, by omega⟩ hPi
    have hiα : i = (α m + n - 1) % n := by
      rw [prev_mod_eq (a := α m) (by omega)]
      unfold cycSucc at hjα
      split_ifs at hjα ⊢ with h1 h2 h2 <;> omega
    rw [hjα] at hye
    have hx' := (hW m hm).x'_seg t ht
    rw [← hiα] at hx'
    have hx'n := mem_sphere_zero_iff_norm.1 ((hW m hm).x'_mem_sphere ht)
    refine ⟨m, hm, ?_⟩
    rcases mem_segment_or_mem_segment hx' hye with h | h
    · rw [segment_symm] at h
      rw [hcross hx'n (hsmall i hi hPi) h]
      exact mem_pathSet_of_mem (by simp [loopOuter])
    · exact segment_subset_loopOuter_first hαβm.1 _ _ h
  · obtain ⟨m, hm, ham, hmb⟩ := (hoff i hi).1 hPi
    have hαβm := hαβ m hm
    refine ⟨m, hm, ?_⟩
    rcases hmb.lt_or_eq with hlt | rfl
    · have hsucc : cycSucc n i = i + 1 := by
        simp only [cycSucc, show i + 1 < n by omega, ↓reduceIte]
      rw [hsucc] at hye
      exact segment_subset_loopOuter_mid ham hlt _ _ hye
    · have hsucc : cycSucc n (β m) = β m + 1 := by
        simp only [cycSucc, hαβm.2, ↓reduceIte]
      rw [hsucc] at hye
      have hx := (hW m hm).x_seg t ht
      have hxn := mem_sphere_zero_iff_norm.1 ((hW m hm).x_mem_sphere ht)
      rcases mem_segment_or_mem_segment hx hye with h | h
      · exact segment_subset_loopOuter_last hαβm.1 _ _ h
      · rw [hcross hxn (hsmall _ hαβm.2 (loop_ends_zero hq hαβ hsep hoff hm).1) h]
        exact mem_pathSet_of_mem (by simp [loopOuter])

end Split

/-! ### The top caps inside the filling of the level polygon -/

section Top

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
  {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}

/-- A top cap misses the open box. -/
theorem IsLoopWall.notMem_ball_of_mem_top {n N : ℕ} {P w Q R : ℕ → Fin 2 → ℝ} {a c : ℕ} {δ : ℝ}
    {x x' : ℝ → Fin 2 → ℝ} (h : IsLoopWall n P w a c δ N Q R x x') {D E : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 a c)) D)
    (hE : IsPLBallFilling 2 (polygonSet (stackPolygon N Q R δ)) E) {y : Fin 2 → ℝ}
    (hy : y ∈ E) : y ∉ ball (0 : Fin 2 → ℝ) δ := fun hyb => by
  have : y ∈ E ∩ closedBall (0 : Fin 2 → ℝ) δ := ⟨hy, ball_subset_closedBall hyb⟩
  rw [h.top_inter_closedBall hD hE] at this
  have hyn := mem_ball_zero_iff.1 hyb
  rw [mem_sphere_zero_iff_norm.1 (gapArc_subset_sphere _ _ _ this)] at hyn
  exact lt_irrefl _ hyn

/-- **The open top cap of a loop misses the level polygon** (§42a C(b)). Off the open box, the
level polygon is the union of the outer paths (`polygonSet_subset_loopOuter`); the outer paths of
the other loops miss the top cap (`disjoint_polygonSet_top`), and the outer path of the loop lies on
the frontier of its top cap. The top cap misses the open box. -/
theorem interior_top_notMem_polygonSet
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) {m : ℕ} (hm : m < r)
    {E : Set (Fin 2 → ℝ)}
    (hE : IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) δ)) E) {y : Fin 2 → ℝ}
    (hy : y ∈ interior E) : y ∉ polygonSet (stackPolygon n P w δ) := by
  have h := hW m hm
  have hδ' : δ ∈ Icc 0 δ := ⟨h.pos.le, le_rfl⟩
  intro hyP
  obtain ⟨m', hm', hyO⟩ := polygonSet_subset_loopOuter hq hαβ hsep hoff hw h.pos hW hδ' hyP
    (h.notMem_ball_of_mem_top (hD m hm) hE (interior_subset hy))
  rcases eq_or_ne m' m with rfl | hmm
  · refine hE.notMem_interior ?_ hy
    rw [h.polygonSet_eq δ hδ']
    exact Or.inl hyO
  · refine Set.disjoint_left.1 (disjoint_polygonSet_top hsimple hq hαβ hsep hoff hw hδb hW D hD
      hDd hm hm' (Ne.symm hmm) hE) ?_ (interior_subset hy)
    rw [(hW m' hm').polygonSet_eq δ hδ']
    exact Or.inl hyO

/-- **The box with the top caps attached does not separate the plane.** Each top cap meets the
closed box in its gap arc (`IsLoopWall.top_inter_closedBall`), which is preconnected
(`isPreconnected_gapArc`); the top caps are pairwise disjoint (`disjoint_top`); so Janiszewski's
theorem applies (`isPreconnected_compl_union_biUnion`). -/
theorem isPreconnected_compl_box_union_top
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδ : 0 < δ) (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) (E : ℕ → Set (Fin 2 → ℝ))
    (hE : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) δ)) (E m)) :
    IsPreconnected (closedBall (0 : Fin 2 → ℝ) δ ∪ ⋃ m < r, E m)ᶜ := by
  refine isPreconnected_compl_union_biUnion (isCompact_closedBall _ _)
    (isPreconnected_compl_closedBall hδ) (fun m hm => (hE m hm).isCompact)
    (fun m hm => (hE m hm).isPreconnected_compl) (fun m hm => ?_) (fun m hm m' hm' hmm =>
      disjoint_top hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm hm' hmm (hE m hm) (hE m' hm'))
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  rw [inter_comm, (hW m hm).top_inter_closedBall (hD m hm) (hE m hm)]
  exact isPreconnected_gapArc hδ ((hW m hm).x_mem_sphere hδ') ((hW m hm).x'_mem_sphere hδ')

/-- **The level polygon at the top of the box contains the top caps, and off the open box its
filling is their union** (§42a C(d), (e)): for the filling `Dδ` of the level polygon `P_δ` and any
fillings `E m` of the top walled polygons, every `E m ⊆ Dδ`, and `Dδ \ ball 0 δ = ⋃ m < r, E m`.

The complement `V` of the box with the top caps is preconnected
(`isPreconnected_compl_box_union_top`), unbounded and misses `P_δ` (off the open box, `P_δ` is the
union of the outer paths, `polygonSet_subset_loopOuter`), so `V` lies outside `Dδ`. A connected
open top cap misses `P_δ` (`interior_top_notMem_polygonSet`), so it lies inside or outside `Dδ`.
If it were outside, interior points of `Dδ` near an outer vertex of the loop, off the box and the
other caps, would lie in the open top cap. Points of `Dδ` on the box boundary off `P_δ` are limits
of points of `Dδ` outside the closed box. -/
theorem top_subset_and_sdiff_ball_eq
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδ : 0 < δ) (hδb : δ ≤ b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) (E : ℕ → Set (Fin 2 → ℝ))
    (hE : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) δ)) (E m))
    {Dδ : Set (Fin 2 → ℝ)} (hDδ : IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ) :
    (∀ m < r, E m ⊆ Dδ) ∧ Dδ \ ball (0 : Fin 2 → ℝ) δ = ⋃ m < r, E m := by
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  set Pδ := polygonSet (stackPolygon n P w δ)
  set O : ℕ → Set (Fin 2 → ℝ) := fun m => pathSet (loopOuter P w (α m) (β m) δ (x m δ) (x' m δ))
  have hOE : ∀ m < r, O m ⊆ E m := fun m hm y hy => (hE m hm).subset (by
    rw [(hW m hm).polygonSet_eq δ hδ']; exact Or.inl hy)
  have hOP : ∀ m < r, O m ⊆ Pδ := fun m hm =>
    pathSet_loopOuter_subset_polygonSet (hαβ m hm).1 (hαβ m hm).2 ((hW m hm).x_seg δ hδ')
      ((hW m hm).x'_seg δ hδ')
  have hEb : ∀ m < r, ∀ y ∈ E m, y ∉ ball (0 : Fin 2 → ℝ) δ := fun m hm y hy =>
    (hW m hm).notMem_ball_of_mem_top (hD m hm) (hE m hm) hy
  -- the complement of the box with the top caps lies outside the filling
  set K := closedBall (0 : Fin 2 → ℝ) δ ∪ ⋃ m < r, E m
  have hKc : IsCompact K := (isCompact_closedBall _ _).union
    ((Set.finite_lt_nat r).isCompact_biUnion fun m hm => (hE m hm).isCompact)
  have hV := isPreconnected_compl_box_union_top hsimple hq hαβ hsep hoff hw hδ hδb hW D hD hDd E hE
  have hVP : ∀ y ∈ Kᶜ, y ∉ Pδ := fun y hyK hyP => by
    have hyb : y ∉ ball (0 : Fin 2 → ℝ) δ := fun h => hyK (Or.inl (ball_subset_closedBall h))
    obtain ⟨m, hm, hyO⟩ := polygonSet_subset_loopOuter hq hαβ hsep hoff hw hδ hW hδ' hyP hyb
    exact hyK (Or.inr (mem_iUnion₂.2 ⟨m, hm, hOE m hm hyO⟩))
  obtain ⟨z, hz⟩ : (K ∪ Dδ)ᶜ.Nonempty := nonempty_compl.2 (hKc.union hDδ.isCompact).ne_univ
  have hVD : Kᶜ ⊆ Dδᶜ := (hDδ.subset_or_subset hV hVP).resolve_left fun h =>
    hz (Or.inr (interior_subset (h fun hzK => hz (Or.inl hzK))))
  have hout : ∀ y ∈ Dδ, y ∉ closedBall (0 : Fin 2 → ℝ) δ → ∃ m < r, y ∈ E m := fun y hy hyb => by
    by_contra hne
    refine hVD (fun hyK => ?_) hy
    rcases hyK with h | h
    · exact hyb h
    · obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 h
      exact hne ⟨m, hm, hym⟩
  -- every top cap lies in the filling
  have hsub : ∀ m < r, E m ⊆ Dδ := by
    intro m hm
    rcases hDδ.subset_or_subset (hE m hm).isPreconnected_interior fun y hy =>
        interior_top_notMem_polygonSet hsimple hq hαβ hsep hoff hw hδb hW D hD hDd hm (hE m hm)
          hy with h | h
    · exact (hE m hm).subset_closure_interior.trans
        ((closure_mono (h.trans interior_subset)).trans hDδ.isClosed.closure_subset)
    · exfalso
      set v := stackVertex P w δ (α m)
      have hvO : v ∈ O m := mem_pathSet_of_mem (by
        have := hαβ m hm
        simp only [loopOuter, List.mem_cons, List.mem_append, List.mem_map, List.mem_range']
        exact Or.inr (Or.inl ⟨α m, ⟨0, by omega, by simp⟩, rfl⟩))
      have hvfar : δ < ‖v‖ := ((hW m hm).far δ hδ').1
      -- an open neighbourhood of `v` off the box and the other caps
      set U := (closedBall (0 : Fin 2 → ℝ) δ ∪ ⋃ m' ∈ {m' | m' < r ∧ m' ≠ m}, E m')ᶜ
      have hUo : IsOpen U := ((isCompact_closedBall _ _).isClosed.union
        (((Set.finite_lt_nat r).subset fun m' (hm' : m' ∈ {m' | m' < r ∧ m' ≠ m}) =>
          hm'.1).isClosed_biUnion
          fun m' (hm' : m' ∈ {m' | m' < r ∧ m' ≠ m}) => (hE m' hm'.1).isClosed)).isOpen_compl
      have hvU : v ∈ U := by
        rintro (hv | hv)
        · exact absurd (mem_closedBall_zero_iff.1 hv) (not_le.2 hvfar)
        · obtain ⟨m', ⟨hm', hmm⟩, hvm'⟩ := mem_iUnion₂.1 hv
          refine Set.disjoint_left.1 (disjoint_polygonSet_top hsimple hq hαβ hsep hoff hw hδb hW D
            hD hDd hm' hm hmm (hE m' hm')) ?_ hvm'
          rw [(hW m hm).polygonSet_eq δ hδ']
          exact Or.inl hvO
      obtain ⟨y, hyU, hyi⟩ := hDδ.exists_mem_interior hUo hvU (hDδ.subset (hOP m hm hvO))
      obtain ⟨m', hm', hyE⟩ := hout y (interior_subset hyi) fun h' => hyU (Or.inl h')
      rcases eq_or_ne m' m with rfl | hmm
      · have hyint : y ∈ interior (E m') := by
          rw [(hE m' hm').interior_eq]
          refine ⟨hyE, ?_⟩
          rw [(hW m' hm').polygonSet_eq δ hδ']
          rintro (hyO | hyA)
          · exact hDδ.notMem_interior (hOP m' hm' hyO) hyi
          · exact hyU (Or.inl (sphere_subset_closedBall (gapArc_subset_sphere _ _ _ hyA)))
        exact h hyint (interior_subset hyi)
      · exact hyU (Or.inr (mem_iUnion₂.2 ⟨m', ⟨hm', hmm⟩, hyE⟩))
  refine ⟨hsub, ?_⟩
  have hcl : IsClosed (⋃ m < r, E m) :=
    (Set.finite_lt_nat r).isClosed_biUnion fun m hm => (hE m hm).isClosed
  ext y
  constructor
  · rintro ⟨hyD, hyb⟩
    have hyn : δ ≤ ‖y‖ := not_lt.1 fun h => hyb (mem_ball_zero_iff.2 h)
    rcases hyn.lt_or_eq with hlt | heq
    · obtain ⟨m, hm, hym⟩ := hout y hyD (fun h => absurd (mem_closedBall_zero_iff.1 h)
        (not_le.2 hlt))
      exact mem_iUnion₂.2 ⟨m, hm, hym⟩
    · by_cases hyP : y ∈ Pδ
      · obtain ⟨m, hm, hyO⟩ := polygonSet_subset_loopOuter hq hαβ hsep hoff hw hδ hW hδ' hyP hyb
        exact mem_iUnion₂.2 ⟨m, hm, hOE m hm hyO⟩
      · -- a limit of points of the filling outside the closed box
        have hyi : y ∈ interior Dδ := by rw [hDδ.interior_eq]; exact ⟨hyD, hyP⟩
        obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hyi
        refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
        set s := min ε ε₀ / (2 * δ)
        have hs : 0 < s := div_pos (lt_min hε hε₀) (by positivity)
        have hsδ : s * δ = min ε ε₀ / 2 := by
          simp only [s]; field_simp
        have hdist : dist y ((1 + s) • y) = min ε ε₀ / 2 := by
          rw [dist_eq_norm, show y - (1 + s) • y = (-s) • y by module, norm_smul,
            Real.norm_eq_abs, abs_neg, abs_of_pos hs, ← heq, hsδ]
        have hmin := lt_min hε hε₀
        have hmem : (1 + s) • y ∈ Dδ := interior_subset (hball (by
          rw [mem_ball, dist_comm, hdist]
          linarith [min_le_right ε ε₀]))
        have hfar : δ < ‖(1 + s) • y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← heq]
          nlinarith
        obtain ⟨m, hm, hym⟩ := hout _ hmem (fun h => absurd (mem_closedBall_zero_iff.1 h)
          (not_le.2 hfar))
        exact ⟨_, mem_iUnion₂.2 ⟨m, hm, hym⟩, by rw [hdist]; linarith [min_le_left ε ε₀]⟩
  · intro hy
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
    exact ⟨hsub m hm hym, hEb m hm y hym⟩

end Top

/-! ### The excised set of the pinch bounds a ball -/

section Glue

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b δ : ℝ} {r : ℕ} {α β : ℕ → ℕ} {N : ℕ → ℕ}
  {Q R : ℕ → ℕ → Fin 2 → ℝ} {x x' : ℕ → ℝ → Fin 2 → ℝ}

/-- **The set identity of the excision of the pinch** (§42a D, the `r`-loop form of
`IsRunBox.sdiff_union_eq`). The walled spheres of the loops over `[0, δ]` and the capped stack over
`[δ, b]`, with the open top caps removed at level `δ`, form the capped stack over `[0, b]` (with
the union of the loop fillings at the bottom) minus the open cube, closed up by the lid: the walled
sides inside the closed box and the level-`δ` filling inside the closed box. The bottom caps of
the walls are the loop fillings minus the open box (`IsLoopWall.bottom`); the top caps lie in the
level-`δ` filling, which off the open box is their union (`top_subset_and_sdiff_ball_eq`); off the
open box the level polygons are the unions of the outer paths (`polygonSet_subset_loopOuter`). -/
theorem sdiff_union_eq_pinch
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδ : 0 < δ) (hδb : δ < b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) (F E : ℕ → Set (Fin 2 → ℝ))
    (hF : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) 0)) (F m))
    (hE : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackPolygon (N m) (Q m) (R m) δ)) (E m))
    {Dδ : Set (Fin 2 → ℝ)} (hDδ : IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ)
    (Ds : Set (Fin 2 → ℝ)) :
    (stackSphere n P w δ b Dδ Ds ∪ ⋃ m < r, stackSphere (N m) (Q m) (R m) 0 δ (F m) (E m)) \
        ⋃ m < r, FCT.Geometry.prism {δ} (E m \ polygonSet (stackPolygon (N m) (Q m) (R m) δ)) =
      (stackSphere n P w 0 b (⋃ m < r, D m) Ds \ ball 0 δ) ∪
        runLid δ Dδ (fun t => ⋃ m < r, polygonSet (stackPolygon (N m) (Q m) (R m) t)) := by
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  obtain ⟨-, hunion⟩ := top_subset_and_sdiff_ball_eq hsimple hq hαβ hsep hoff hw hδ hδb.le hW D
    hD hDd E hE hDδ
  -- the facts used level by level
  have hFeq : ∀ m < r, F m = D m \ ball 0 δ := fun m hm =>
    (((hW m hm).bottom _ (hD m hm)).2 _ (hF m hm)).symm
  have hWout : ∀ m < r, ∀ t ∈ Icc 0 δ, ∀ y ∈ polygonSet (stackPolygon (N m) (Q m) (R m) t),
      δ < ‖y‖ → y ∈ polygonSet (stackPolygon n P w t) := by
    intro m hm t ht y hy hyn
    rw [(hW m hm).polygonSet_eq t ht] at hy
    rcases hy with hyO | hyA
    · exact pathSet_loopOuter_subset_polygonSet (hαβ m hm).1 (hαβ m hm).2 ((hW m hm).x_seg t ht)
        ((hW m hm).x'_seg t ht) hyO
    · exact absurd (mem_sphere_zero_iff_norm.1 (gapArc_subset_sphere _ _ _ hyA)) hyn.ne'
  have hPW : ∀ t ∈ Icc 0 δ, ∀ y ∈ polygonSet (stackPolygon n P w t), δ ≤ ‖y‖ →
      ∃ m < r, y ∈ polygonSet (stackPolygon (N m) (Q m) (R m) t) := by
    intro t ht y hy hyn
    obtain ⟨m, hm, hyO⟩ := polygonSet_subset_loopOuter hq hαβ hsep hoff hw hδ hW ht hy
      (fun hb => absurd (mem_ball_zero_iff.1 hb) (not_lt.2 hyn))
    exact ⟨m, hm, by rw [(hW m hm).polygonSet_eq t ht]; exact Or.inl hyO⟩
  have hint : ∀ m < r, ∀ y ∈ E m, y ∉ polygonSet (stackPolygon (N m) (Q m) (R m) δ) →
      δ < ‖y‖ ∧ y ∉ polygonSet (stackPolygon n P w δ) := fun m hm y hy hyW => by
    refine ⟨not_le.1 fun hle => hyW ?_, interior_top_notMem_polygonSet hsimple hq hαβ hsep hoff hw
      hδb.le hW D hD hDd hm (hE m hm) (by rw [(hE m hm).interior_eq]; exact ⟨hy, hyW⟩)⟩
    have : y ∈ E m ∩ closedBall (0 : Fin 2 → ℝ) δ := ⟨hy, mem_closedBall_zero_iff.2 hle⟩
    rw [(hW m hm).top_inter_closedBall (hD m hm) (hE m hm)] at this
    rw [(hW m hm).polygonSet_eq δ hδ']
    exact Or.inr this
  have hWE : ∀ m < r, ∀ m' < r, m ≠ m' → ∀ y ∈ polygonSet (stackPolygon (N m) (Q m) (R m) δ),
      y ∉ E m' := fun m hm m' hm' hmm y hy hy' =>
    Set.disjoint_left.1 (disjoint_polygonSet_top hsimple hq hαβ hsep hoff hw hδb.le hW D hD hDd hm'
      hm (Ne.symm hmm) (hE m' hm')) hy hy'
  have hDE : ∀ y ∈ Dδ, δ < ‖y‖ → ∃ m < r, y ∈ E m := fun y hy hyn => by
    have : y ∈ Dδ \ ball (0 : Fin 2 → ℝ) δ := ⟨hy, fun hb => absurd (mem_ball_zero_iff.1 hb)
      (not_lt.2 hyn.le)⟩
    rw [hunion] at this
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 this
    exact ⟨m, hm, hym⟩
  ext p
  have hball : p ∈ ball (0 : Fin 3 → ℝ) δ ↔ |p 0| < δ ∧ ‖Fin.tail p‖ < δ := by
    rw [mem_ball_zero_iff, norm_lt_iff_three hδ]
  have hlid : p ∈ runLid δ Dδ (fun t => ⋃ m < r, polygonSet (stackPolygon (N m) (Q m) (R m) t)) ↔
      (p 0 ∈ Icc 0 δ ∧ (∃ m < r, Fin.tail p ∈ polygonSet (stackPolygon (N m) (Q m) (R m) (p 0))) ∧
        ‖Fin.tail p‖ ≤ δ) ∨ (p 0 = δ ∧ Fin.tail p ∈ Dδ ∧ ‖Fin.tail p‖ ≤ δ) := by
    simp only [runLid, mem_union, mem_ofPred_eq, mem_inter_iff, mem_prism, mem_singleton_iff,
      mem_closedBall_zero_iff, mem_iUnion₂, exists_prop]
  have hrm : p ∈ ⋃ m < r, FCT.Geometry.prism {δ} (E m \ polygonSet (stackPolygon (N m) (Q m)
      (R m) δ)) ↔ ∃ m < r, p 0 = δ ∧ Fin.tail p ∈ E m ∧
        Fin.tail p ∉ polygonSet (stackPolygon (N m) (Q m) (R m) δ) := by
    simp only [mem_iUnion₂, mem_prism, mem_singleton_iff, Set.mem_sdiff, exists_prop]
  have hSm : ∀ m, p ∈ stackSphere (N m) (Q m) (R m) 0 δ (F m) (E m) ↔
      (p 0 = 0 ∧ Fin.tail p ∈ F m) ∨
        (p 0 ∈ Icc 0 δ ∧ Fin.tail p ∈ polygonSet (stackPolygon (N m) (Q m) (R m) (p 0))) ∨
        (p 0 = δ ∧ Fin.tail p ∈ E m) := fun m => by
    rw [stackSphere_eq_slabSphere, mem_slabSphere]
  have hDU : Fin.tail p ∈ ⋃ m < r, D m ↔ ∃ m < r, Fin.tail p ∈ D m := by
    simp only [mem_iUnion₂, exists_prop]
  rw [Set.mem_sdiff, mem_union, mem_union, Set.mem_sdiff, hrm, hball, hlid, mem_iUnion₂,
    stackSphere_eq_slabSphere, mem_slabSphere, stackSphere_eq_slabSphere, mem_slabSphere, hDU]
  simp only [hSm, exists_prop]
  set t := p 0
  set y := Fin.tail p
  -- a point of a walled side
  have side : ∀ m < r, t ∈ Icc 0 δ → y ∈ polygonSet (stackPolygon (N m) (Q m) (R m) t) →
      (((t = 0 ∧ ∃ m < r, y ∈ D m) ∨ (t ∈ Icc 0 b ∧ y ∈ polygonSet (stackPolygon n P w t)) ∨
          (t = b ∧ y ∈ Ds)) ∧ ¬(|t| < δ ∧ ‖y‖ < δ)) ∨
        (t ∈ Icc 0 δ ∧ (∃ m < r, y ∈ polygonSet (stackPolygon (N m) (Q m) (R m) t)) ∧
          ‖y‖ ≤ δ) ∨ (t = δ ∧ y ∈ Dδ ∧ ‖y‖ ≤ δ) := fun m hm ht hy => by
    by_cases hyQ : ‖y‖ ≤ δ
    · exact Or.inr (Or.inl ⟨ht, ⟨m, hm, hy⟩, hyQ⟩)
    · push Not at hyQ
      refine Or.inl ⟨Or.inr (Or.inl ⟨⟨ht.1, ht.2.trans hδb.le⟩, hWout m hm t ht y hy hyQ⟩),
        fun hb => ?_⟩
      linarith [hb.2]
  constructor
  · rintro ⟨hS | ⟨m, hm, hS⟩, hnot⟩
    · rcases hS with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, hy⟩
      · by_cases hyQ : ‖y‖ ≤ δ
        · exact Or.inr (Or.inr ⟨ht, hy, hyQ⟩)
        · push Not at hyQ
          obtain ⟨m, hm, hym⟩ := hDE y hy hyQ
          have hyW : y ∈ polygonSet (stackPolygon (N m) (Q m) (R m) δ) := by
            by_contra hyW
            exact hnot ⟨m, hm, ht, hym, hyW⟩
          rw [← ht] at hyW
          exact side m hm (ht ▸ hδ') hyW
      · refine Or.inl ⟨Or.inr (Or.inl ⟨⟨hδ.le.trans ht.1, ht.2⟩, hy⟩), fun hb => ?_⟩
        have := hb.1
        rw [abs_of_nonneg (hδ.le.trans ht.1)] at this
        linarith [ht.1]
      · refine Or.inl ⟨Or.inr (Or.inr ⟨ht, hy⟩), fun hb => ?_⟩
        have := hb.1
        rw [ht, abs_of_pos (hδ.trans hδb)] at this
        linarith
    · rcases hS with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, hy⟩
      · rw [hFeq m hm] at hy
        refine Or.inl ⟨Or.inl ⟨ht, m, hm, hy.1⟩, fun hb => hy.2 (mem_ball_zero_iff.2 hb.2)⟩
      · exact side m hm ht hy
      · have hyW : y ∈ polygonSet (stackPolygon (N m) (Q m) (R m) δ) := by
          by_contra hyW
          exact hnot ⟨m, hm, ht, hy, hyW⟩
        rw [← ht] at hyW
        exact side m hm (ht ▸ hδ') hyW
  · rintro (⟨hS, hnb⟩ | ⟨ht, ⟨m, hm, hy⟩, hyQ⟩ | ⟨ht, hy, hyQ⟩)
    · rcases hS with ⟨ht, m, hm, hy⟩ | ⟨ht, hy⟩ | ⟨ht, hy⟩
      · have hyδ : δ ≤ ‖y‖ := not_lt.1 fun hlt => hnb ⟨by rw [ht, abs_zero]; exact hδ, hlt⟩
        refine ⟨Or.inr ⟨m, hm, Or.inl ⟨ht, ?_⟩⟩, fun ⟨_, _, ht', _⟩ => hδ.ne (ht.symm.trans ht')⟩
        rw [hFeq m hm]
        exact ⟨hy, fun hb => absurd (mem_ball_zero_iff.1 hb) (not_lt.2 hyδ)⟩
      · by_cases htδ : t < δ
        · have ht' : t ∈ Icc 0 δ := ⟨ht.1, htδ.le⟩
          have hyδ : δ ≤ ‖y‖ := not_lt.1 fun hlt =>
            hnb ⟨by rw [abs_of_nonneg ht.1]; exact htδ, hlt⟩
          obtain ⟨m, hm, hym⟩ := hPW t ht' y hy hyδ
          exact ⟨Or.inr ⟨m, hm, Or.inr (Or.inl ⟨ht', hym⟩)⟩,
            fun ⟨_, _, ht'', _⟩ => htδ.ne ht''⟩
        · push Not at htδ
          refine ⟨Or.inl (Or.inr (Or.inl ⟨⟨htδ, ht.2⟩, hy⟩)), ?_⟩
          rintro ⟨m, hm, ht', hyE, hyW⟩
          rw [ht'] at hy
          exact (hint m hm y hyE hyW).2 hy
      · exact ⟨Or.inl (Or.inr (Or.inr ⟨ht, hy⟩)),
          fun ⟨_, _, ht', _⟩ => hδb.ne (ht'.symm.trans ht)⟩
    · refine ⟨Or.inr ⟨m, hm, Or.inr (Or.inl ⟨ht, hy⟩)⟩, ?_⟩
      rintro ⟨m', hm', ht', hyE, hyW⟩
      rw [ht'] at hy
      rcases eq_or_ne m m' with rfl | hmm
      · exact hyW hy
      · exact hWE m hm m' hm' hmm y hy hyE
    · refine ⟨Or.inl (Or.inl ⟨ht, hy⟩), ?_⟩
      rintro ⟨m, hm, -, hyE, hyW⟩
      exact absurd hyQ (not_le.2 (hint m hm y hyE hyW).1)

/-- **The excised set of the pinch bounds a ball** (§42a D). For the loop walls at a small `δ < b`,
any fillings `D m` of the loops, `Dδ` of the level polygon at `δ` and `Ds` of the level polygon at
`b`, the capped stack over `[0, b]` minus the open cube, closed up by the lid, bounds a ball: the
walled balls of the loops (pairwise disjoint, `disjoint_walledBall`) are glued along their top caps
onto the ball of the capped stack over `[δ, b]` (`IsPLBallFilling.biUnion_level`), the top caps
lying in `Dδ` (`top_subset_and_sdiff_ball_eq`), and the glued sphere is the excised set
(`sdiff_union_eq_pinch`). -/
theorem exists_filling_sdiff_union_pinch (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    (hδ : 0 < δ) (hδb : δ < b)
    (hW : ∀ m < r, IsLoopWall n P w (α m) (β m) δ (N m) (Q m) (R m) (x m) (x' m))
    (D : ℕ → Set (Fin 2 → ℝ))
    (hD : ∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m))
    (hDd : ∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0})
    {Dδ Ds : Set (Fin 2 → ℝ)} (hDδ : IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ)
    (hDs : IsPLBallFilling 2 (polygonSet (stackPolygon n P w b)) Ds) :
    ∃ B, IsPLBallFilling 3 ((stackSphere n P w 0 b (⋃ m < r, D m) Ds \ ball 0 δ) ∪
      runLid δ Dδ (fun t => ⋃ m < r, polygonSet (stackPolygon (N m) (Q m) (R m) t))) B := by
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hδ' : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  choose! F hF using fun m (hm : m < r) => ((hW m hm).simple 0 h0).exists_isPLBallFilling
  choose! E hE using fun m (hm : m < r) => ((hW m hm).simple δ hδ').exists_isPLBallFilling
  choose! B hB using fun m (hm : m < r) => (hW m hm).filling (F m) (E m) (hF m hm) (hE m hm)
  obtain ⟨BU, hBU⟩ := exists_stack_filling hδb (fun t ht => hsimple t ⟨hδ.trans_le ht.1, ht.2⟩)
    hpl hDδ hDs
  have hsub := (top_subset_and_sdiff_ball_eq hsimple hq hαβ hsep hoff hw hδ hδb.le hW D hD hDd E
    hE hDδ).1
  have hglue := IsPLBallFilling.biUnion_level (c := δ) r hBU hB hE
    (fun p hp => (mem_Icc_of_mem_slabSphere hδb.le
      (by rw [stackSphere_eq_slabSphere] at hp; exact hp)).1)
    (fun m hm p hp => (mem_Icc_of_mem_slabSphere hδ.le
      (by rw [stackSphere_eq_slabSphere] at hp; exact hp)).2)
    (fun m hm p hp hpδ => by
      rw [stackSphere_eq_slabSphere, mem_slabSphere] at hp
      rcases hp with ⟨hp0, -⟩ | ⟨-, hpW⟩ | ⟨-, hpE⟩
      · exact absurd (hp0.symm.trans hpδ) hδ.ne
      · rw [hpδ] at hpW
        exact ⟨hpδ, (hE m hm).subset hpW⟩
      · exact ⟨hpδ, hpE⟩)
    (fun m hm p hp => Or.inl (Or.inl ⟨hp.1, hsub m hm hp.2⟩)) (fun m hm p hp => Or.inr hp)
    (fun m hm m' hm' hmm => disjoint_walledBall hsimple hq hαβ hsep hoff hw hδb.le hW D hD hDd F E
      hF hE B hB hm hm' hmm)
  rw [sdiff_union_eq_pinch hsimple hq hαβ hsep hoff hw hδ hδb hW D hD hDd F E hF hE hDδ Ds]
    at hglue
  exact ⟨_, hglue⟩

end Glue

end FCT.Geometry
