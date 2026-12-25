module

public import FCT.Alexander.WalledSheetFace

/-!
# Flat moves with complexes near the level only

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the inner
induction of the blocked walled pieces with the sheet wall (`FCT.Alexander.WalledSheetFace`; W3
brief §48b). The flat move (`exists_walled_flatMove`) asks for a finite complex `K` covering the
whole piece off its caps (`X ⊆ K.space ∪ ⋃₀ 𝓔`), although the tube argument behind it only looks at
`K` in a thin slab on the side where the piece leaves the cap. So the complex of a flat move had to
be a global triangulation of the wall which is free of vertices near the level, and gluing such a
complex is the hard part (W3 brief §48b). Here the cover is asked only in that slab:

* **Rim stacks and flat compressions with a cover in a slab** (**`exists_rimStack_of_slab`**,
  **`exists_flatCompression_of_slab`**): as `exists_rimStack_of_local` and
  `exists_flatCompression_of_local`, with `S ⊆ K.space ∪ C` replaced by the same inclusion for the
  points of `S` strictly between the level and the top of the slab. The cover is used only at
  points of the tube just above the level, and for invariance of domain there
  (`IsLocallyPlanarAt.exists_open_inter_subset` with the open set `Cᶜ ∩ slab`).
* **The flat move of a walled piece with a complex on one side**
  (**`exists_walled_flatMove_of_slab`**): as `exists_walled_flatMove`, with the cover and the
  local planarity asked only on the side `c < ℓ' < c + η` where the piece leaves the cap.
* **One-sided complexes near the levels** (`WalledLevelComplexAt`, named Prop, piece-independent
  and shaped like `WalledSlabComplexAt`): for each level `r ∈ R` and each side of it, a finite
  complex without vertices within `η` of `r`, locally planar on that side, containing the wall
  there. With the box `univ` every piece lies in the wall off its caps, so these complexes serve
  every isolated cap of every piece (`IsWalledLevelData.walledLexReduction_of_levelComplex`). Only
  one side is asked at a time: for the sheet wall a complex free of vertices near a face level,
  locally planar on both sides and containing the wall on both sides can fail to exist (where a
  sheet of `K₀` crosses the top edge of the box next to the cut disk, W3 brief §49b).
* **The steps and `WalledBlockedAt` with them**
  (`WalledInnermostPlanarAt.walledCurveStepAt_of_levelComplex`,
  `WalledNoCurvePlanarAt.walledNoCurveLexStepAt_of_levelComplex`,
  **`walledBlockedAt_of_levelComplex`**), and the entry: **`PetalWalledLevelStepsOffAt`** (named
  Prop) and **`petalWalledBlockedOffAt_of_levelSteps`**. This replaces
  `WalledIsolatedCapComplexAt` by the piece-independent `WalledLevelComplexAt`.
* **Transverse complexes** (`WalledLevelTransverseAt`, `WalledSlabTransverseAt`, named Props): a
  finite complex free of vertices near the level (or in the closed slab) whose space agrees with a
  locally planar set `X₀ ⊇ W` on the open side slab is locally planar there and contains the wall
  there (`isLocallyPlanarAt_and_subset_of_inter_eq`, `walledLevelComplexAt_of_transverse`,
  `walledSlabComplexAt_of_transverse`). For the sheet wall, `X₀` is the excised sphere, so the
  complexes of both kinds are now asked in the transverse form of W3 brief §42c:
  **`PetalWalledTransverseStepsOffAt`** (named Prop), **`petalNestFlatBoxAt_of_transverseSteps`**,
  `walledSlabBaseAt_sheetWallOff_of_transverse`, and the reductions
  `AlexanderSaddleWalledLevelReduction`, `AlexanderSaddleWalledTransverseReduction`.

Own proofs; the proofs of the slab versions follow those of `FCT.Alexander.WalledRimStack` and
`FCT.Alexander.WalledFlatMove` line by line. Only Mathlib and `TauCeti` are imported (with
siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Rim stacks and flat compressions with a cover in a slab -/

section RimStack

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- **The stack along the rim of a flat cap, with the cover asked only just above the level**
(first coordinate as height). As `exists_rimStack_of_local`, with `S ⊆ |K| ∪ C` asked only for the
points of `S` with heights in `(c₀, b)`: the proof uses the cover only at the points of the tube
above the level, and for invariance of domain at points of `S` off `C` there. -/
theorem exists_rimStack_of_slab (hKf : K.faces.Finite) {c₀ a b : ℝ} (hac : a < c₀)
    (hcb : c₀ < b) {S C R E : Set (Fin 3 → ℝ)} {H : Finset ℝ}
    (hv : ∀ v ∈ K.vertices, v 0 ∈ Icc a b → v 0 = c₀ ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, x 0 ∈ Ioo c₀ b → IsLocallyPlanarAt K.space x)
    (hSl : IsLocallyPlanar S) (hSc : IsClosed S) (hC : IsClosed C) (hCH : ∀ y ∈ C, y 0 ∈ H)
    (hcov : ∀ x ∈ S, x 0 ∈ Ioo c₀ b → x ∈ K.space ∪ C) (Ψ : PLHomeo E (closedDisk 2))
    (hES : E ⊆ S)
    (hEl : ∀ x ∈ E, x 0 = c₀)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ S → x ∉ E → c₀ < x 0) (hR : IsClosed R)
    (hER : Disjoint E R) (hSR : ∀ x ∈ S, x 0 = c₀ → x ∈ E ∨ x ∈ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (q w : ℕ → Fin 2 → ℝ) (x₁ : ℝ), c₀ < x₁ ∧ x₁ < c₀ + ε ∧ IsStackPlanar m q w ∧
      (∀ t ∈ Icc c₀ x₁, IsSimplePolygon (stackPolygon m q w t)) ∧
      stackSide m q w c₀ x₁ ⊆ S ∧ stackLevel m q w c₀ ⊆ E := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_crossStackDir_bound hKf
  set M := max M₀ 0 with hMdef
  have hM : ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, ‖Fin.tail (crossDir heightZero (u, v))‖ ≤ M :=
    fun u hu v hv' => (hM₀ u hu v hv').trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  -- no cap height just above the level
  obtain ⟨g, hg, hgH⟩ : ∃ g > 0, ∀ h ∈ H, h ∉ Ioo c₀ (c₀ + g) := by
    obtain ⟨δ, hδ, hH⟩ := exists_pos_forall_le (H.filter (c₀ < ·)) (fun h => h - c₀)
      fun h hh => sub_pos.2 (Finset.mem_filter.1 hh).2
    refine ⟨δ, hδ, fun h hh hI => ?_⟩
    have := hH h (Finset.mem_filter.2 ⟨hh, hI.1⟩)
    linarith [hI.2]
  -- a rim point and a nearby point of `S` off `E`
  obtain ⟨y, hyR⟩ := chartRim_nonempty Ψ
  have hyE : y ∈ E := chartRim_subset Ψ hyR
  have hyR' : y ∉ R := Set.disjoint_left.1 hER hyE
  obtain ⟨ρ, hρ, hρR⟩ := Metric.isOpen_iff.1 hR.isOpen_compl y hyR'
  obtain ⟨r₁, hr₁, hside'⟩ := Metric.eventually_nhds_iff.1 (hside y hyE)
  set r := min (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)) / 2 with hrdef
  have h2M : 0 < 2 + M := by linarith
  have hr : 0 < r := by
    rw [hrdef]
    have : 0 < ρ / (2 + M) := div_pos hρ h2M
    have : 0 < b - c₀ := by linarith
    positivity
  have hr₁' : r < r₁ := by
    rw [hrdef]; linarith [min_le_left (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
      min_le_left r₁ (ρ / (2 + M)), hr]
  have hrρ : r * (2 + M) < ρ := by
    have h1 : r < ρ / (2 + M) := by
      rw [hrdef]; linarith [min_le_left (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
        min_le_right r₁ (ρ / (2 + M)), hr]
    rwa [lt_div_iff₀ h2M] at h1
  have hrε : r < ε := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
      min_le_left (min ε g) (b - c₀), min_le_left ε g, hr]
  have hrg : r < g := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
      min_le_left (min ε g) (b - c₀), min_le_right ε g, hr]
  have hrb : r < b - c₀ := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
      min_le_right (min ε g) (b - c₀), hr]
  have hcl : y ∈ closure (S \ E) :=
    chartRim_subset_closure_sdiff (ℓ := heightZero) heightZero_ne_zero hSl Ψ hEl hES hyR
  obtain ⟨x, ⟨hxS, hxE⟩, hxy⟩ := Metric.mem_closure_iff.1 hcl r hr
  rw [dist_comm] at hxy
  have hx0 : c₀ < x 0 := hside' (hxy.trans hr₁') hxS hxE
  have hx0' : x 0 - c₀ < r := by
    have h1 : dist (x 0) (y 0) ≤ dist x y := dist_le_pi_dist x y 0
    rw [Real.dist_eq, hEl y hyE] at h1
    linarith [le_abs_self (x 0 - c₀)]
  have hxH : x 0 ∉ H := fun h => hgH _ h ⟨hx0, by linarith⟩
  have hxC : x ∉ C := fun h => hxH (hCH x h)
  have hxb : x 0 < b := by linarith
  have hxK : x ∈ K.space := (hcov x hxS ⟨hx0, hxb⟩).resolve_right hxC
  -- no vertex in the slabs above the level
  have hvs : ∀ s, c₀ < s → ∀ v ∈ K.vertices, heightZero v ∉ Icc s (x 0) := by
    intro s hs v hvK hvI
    rw [heightZero_apply] at hvI
    have := (hv v hvK ⟨by linarith [hvI.1], by linarith [hvI.2]⟩).1
    linarith [hvI.1]
  set s₀ := (c₀ + x 0) / 2 with hs₀def
  have hs₀ : c₀ < s₀ := by rw [hs₀def]; linarith
  have hs₀x : s₀ < x 0 := by rw [hs₀def]; linarith
  have hedge : ∀ t ∈ Icc s₀ (x 0), IsSurfaceEdgeAt K heightZero t := fun t ht =>
    isSurfaceEdgeAt_of_isLocallyPlanarAt (by norm_num) hKf fun z hz hzt => by
      have hz0 : z 0 = t := hzt
      exact hKl z hz ⟨by rw [hz0]; linarith [ht.1], by rw [hz0]; linarith [ht.2]⟩
  obtain ⟨m, Ec, hEc, hcomp⟩ := connectedComponentIn_slab_eq_crossSide_of_edge (ℓ := heightZero)
    hKf hedge (hvs s₀ hs₀) hs₀x.le hxK
    (show heightZero x ∈ Icc s₀ (x 0) from ⟨hs₀x.le, le_rfl⟩)
  have hxCs : x ∈ crossSide heightZero m Ec s₀ (x 0) := by
    rw [← hcomp]
    exact mem_connectedComponentIn ⟨hxK, ⟨hs₀x.le, le_rfl⟩⟩
  -- every crossing edge starts at the level or below the slab, and ends above it
  have hvert : ∀ i < m, (Ec i).1 ∈ K.vertices ∧ (Ec i).2 ∈ K.vertices := fun i hi =>
    ⟨K.down_closed (hEc.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (by simp),
     K.down_closed (hEc.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by simp)⟩
  have hlow : ∀ i < m, (Ec i).1 0 = c₀ ∨ (Ec i).1 0 < a := by
    intro i hi
    by_cases h : (Ec i).1 0 < a
    · exact Or.inr h
    refine Or.inl (hv _ (hvert i hi).1 ⟨le_of_not_gt h, ?_⟩).1
    have h1 := (hEc.isCrossEdge i hi).2.1
    rw [heightZero_apply] at h1
    linarith
  have hhigh : ∀ i < m, b < (Ec i).2 0 := by
    intro i hi
    have h1 := (hEc.isCrossEdge i hi).2.2
    rw [heightZero_apply] at h1
    by_contra h
    have := (hv _ (hvert i hi).2 ⟨by linarith, le_of_not_gt h⟩).1
    linarith
  have hcyc : ∀ s ∈ Ioc c₀ (x 0), IsCrossCycle K heightZero s (x 0) m Ec := fun s hs =>
    hEc.of_apply_lt (fun i hi => by
      rcases hlow i hi with h | h
      · rw [heightZero_apply, h]; exact hs.1
      · rw [heightZero_apply]; linarith [hs.1]) fun i hi => (hEc.isCrossEdge i hi).2.2
  set qq := crossStackBase Ec
  set ww := crossStackDir Ec
  have hm : m ≠ 0 := hEc.ne_zero
  have hxP : x ∈ stackLevel m qq ww (x 0) := by
    rw [hEc.crossSide_eq_stackSide (hvs s₀ hs₀)] at hxCs
    exact mem_stackLevel_of_mem_stackSide hxCs
  have hsideK : ∀ s ∈ Ioc c₀ (x 0), stackSide m qq ww s (x 0) ⊆ K.space := by
    intro s hs
    rw [← (hcyc s hs).crossSide_eq_stackSide (hvs s hs.1)]
    intro z hz
    exact ((hcyc s hs).polygonSet_subset (hvs s hs.1) hz.1 hz.2).1
  -- invariance of domain just above the level
  have hloc : ∀ s ∈ Ioc c₀ (x 0), ∀ z ∈ S, z ∉ C → z 0 ∈ Icc s (x 0) →
      ∃ O, IsOpen O ∧ z ∈ O ∧ K.space ∩ O ⊆ S := by
    intro s hs z hzS hzC hz
    have hz0 : z 0 ∈ Ioo c₀ b := ⟨by linarith [hs.1, hz.1], by linarith [hz.2]⟩
    have hzK : z ∈ K.space := (hcov z hzS hz0).resolve_right hzC
    exact (hSl.isLocallyPlanarAt hzS).exists_open_inter_subset (hKl z hzK hz0) hzS
      (hC.isOpen_compl.inter (isOpen_Ioo.preimage (continuous_apply 0))) ⟨hzC, hz0⟩
      fun w hw => (hcov w hw.1 hw.2.2).resolve_right hw.2.1
  -- the levels above the level lie in `S`: no cap height in between
  have hgood : ∀ s ∈ Ioc c₀ (x 0), stackLevel m qq ww s ⊆ S := by
    intro s hs
    have hP := (IsLevelFamily.stackLevel (u := s) (t := x 0) (p := qq) (w := ww) hm).mono_set
      (hsideK s hs)
    rcases hP.exists_good_below_of_loc hSc hCH (hloc s hs) hxS hxP hxH
        ⟨hs.2, le_rfl⟩ with hall | ⟨α, hα, -, hαC⟩
    · exact hall s ⟨le_rfl, hs.2⟩
    · exfalso
      obtain ⟨z, hz⟩ := stackLevel_nonempty hm (p := qq) (w := ww) α
      have h1 := hCH z (hαC hz)
      rw [apply_zero_of_mem_stackLevel hz] at h1
      exact hgH α h1 ⟨by linarith [hα.1, hs.1], by linarith [hα.2]⟩
  have hbot : stackLevel m qq ww c₀ ⊆ S :=
    (IsLevelFamily.stackLevel (u := c₀) (t := x 0) (p := qq) (w := ww) hm).subset_of_mem_closure
      hSc ⟨le_rfl, hx0.le⟩ (A := Ioc c₀ (x 0)) (fun s hs => ⟨hs.1.le, hs.2⟩)
      (by rw [closure_Ioc hx0.ne]; exact left_mem_Icc.2 hx0.le) hgood
  -- the bottom polygon comes close to `y`, so it lies in `E`
  have hww : ∀ i < m, ‖ww i‖ ≤ M := fun i hi => hM _ (hvert i hi).1 _ (hvert i hi).2
  obtain ⟨y', hy'P, hy'⟩ := exists_mem_stackLevel_norm_sub_le hm hww hxP (t := c₀)
  have hy'R : y' ∉ R := by
    refine hρR ?_
    rw [Metric.mem_ball]
    have h1 : dist y' y ≤ dist y' x + dist x y := dist_triangle _ _ _
    rw [dist_eq_norm y' x] at h1
    have h2 : |c₀ - x 0| = x 0 - c₀ := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    rw [h2] at hy'
    have h3 : (x 0 - c₀) * (1 + M) ≤ r * (1 + M) :=
      mul_le_mul_of_nonneg_right hx0'.le (by linarith)
    have h4 : r * (2 + M) = r * (1 + M) + r := by ring
    linarith
  have hy'E : y' ∈ E :=
    (hSR y' (hbot hy'P) (apply_zero_of_mem_stackLevel hy'P)).resolve_right hy'R
  have hEc' : IsClosed E := (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  have hbotE : stackLevel m qq ww c₀ ⊆ E := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_stackLevel (n := m) (p := qq) (w := ww) c₀) E R hEc' hR
        (fun z hz => hSR z (hbot hz) (apply_zero_of_mem_stackLevel hz))
        (by rw [hER.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h hy'P) hy'R
  -- so no crossing edge starts at the level
  have hnp : ∀ i < m, (Ec i).1 0 < a := by
    intro i hi
    rcases hlow i hi with hip | hip
    · exfalso
      apply (hv _ (hvert i hi).1 ⟨by linarith, by linarith⟩).2
      apply hbotE
      refine mem_prism.2 ⟨mem_singleton_iff.2 hip, ?_⟩
      have hvx : stackVertex qq ww c₀ i = Fin.tail (Ec i).1 := by
        rw [stackVertex_crossStack, crossPoint_eq]
        simp [hip]
      rw [← hvx]
      exact mem_polygonSet_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    · exact hip
  -- the cross cycle of the faces away from the level over a slab around the level
  set V : Set (Fin 3 → ℝ) := {v | v 0 = c₀} with hV
  set a₂ := (a + c₀) / 2 with ha₂
  have ha₂p : a₂ < c₀ := by rw [ha₂]; linarith
  have haa₂ : a < a₂ := by rw [ha₂]; linarith
  have hE' : IsCrossCycle (awaySetComplex K V) heightZero a₂ (x 0) m Ec :=
    (hEc.of_apply_lt (a' := a₂) (b' := x 0) (fun i hi => by
        rw [heightZero_apply]; linarith [hnp i hi])
      fun i hi => (hEc.isCrossEdge i hi).2.2).awaySetComplex (by linarith) fun i hi =>
        ⟨fun h => by
          have h' : (Ec i).1 0 = c₀ := h
          linarith [hnp i hi],
         fun h => by
          have h' : (Ec i).2 0 = c₀ := h
          linarith [hhigh i hi]⟩
  have hva : ∀ v ∈ (awaySetComplex K V).vertices, heightZero v ∉ Icc a₂ (x 0) := by
    intro v hv' hI
    obtain ⟨hvK, hvV⟩ := mem_vertices_of_mem_awaySetComplex hv'
    rw [heightZero_apply] at hI
    exact hvV (hv v hvK ⟨by linarith [hI.1], by linarith [hI.2]⟩).1
  refine ⟨m, qq, ww, x 0, hx0, by linarith, hE'.isStackPlanar (by linarith),
    fun t ht => hE'.isSimplePolygon_stack hva ⟨by linarith [ht.1], ht.2⟩, fun z hz => ?_, hbotE⟩
  have hzP : z ∈ stackLevel m qq ww (z 0) := mem_stackLevel_of_mem_stackSide hz
  rcases eq_or_lt_of_le hz.1.1 with h | h
  · rw [← h] at hzP
    exact hbot hzP
  · exact hgood (z 0) ⟨h, hz.1.2⟩ hzP

end RimStack

/-- **The flat compression at a flat cap, with the cover asked only just above the level**
(general height `ℓ'`). As `exists_flatCompression_of_local`, with `S ⊆ |K₀| ∪ C` asked only for
the points of `S` with heights in `(c, b')`; in coordinates this is `exists_rimStack_of_slab`
followed by `exists_flatCompression_zero`. -/
theorem exists_flatCompression_of_slab {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ' : ℓ' ≠ 0) {c a' b' : ℝ}
    (hac : a' < c) (hcb : c < b') {S C R E : Set (Fin 3 → ℝ)}
    (hv : ∀ v ∈ K₀.vertices, ℓ' v ∈ Icc a' b' → ℓ' v = c ∧ v ∉ E)
    (hKl : ∀ x ∈ K₀.space, ℓ' x ∈ Ioo c b' → IsLocallyPlanarAt K₀.space x)
    {H : Finset ℝ} (φ : PLHomeo S (diskBoundary 3)) (hC : IsClosed C)
    (hCH : ∀ y ∈ C, ℓ' y ∈ H) (hcov : ∀ x ∈ S, ℓ' x ∈ Ioo c b' → x ∈ K₀.space ∪ C)
    (Ψ : PLHomeo E (closedDisk 2))
    (hES : E ⊆ S) (hEl : E ⊆ {x | ℓ' x = c})
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ S → x ∉ E → c < ℓ' x) (hR : IsClosed R)
    (hER : Disjoint E R) (hSR : ∀ x ∈ S, ℓ' x = c → x ∈ E ∨ x ∈ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧ ∃ (E' : Set (Fin 3 → ℝ)) (Ψ' : PLHomeo E' (closedDisk 2)),
      E' ⊆ {x | ℓ' x = c + τ} ∧ E' ∩ S = chartRim Ψ' ∧
      ∀ D₁ D₂ : Set (Fin 3 → ℝ), D₁ ∪ D₂ = S → D₁ ∩ D₂ = chartRim Ψ' → IsClosed D₁ →
        IsClosed D₂ → E ⊆ D₁ → Nonempty (PLHomeo (D₁ ∪ E') (diskBoundary 3)) →
        (∀ x ∈ D₁, ℓ' x = c → x ∈ E) ∧ ∃ B, IsPLBallFilling 3 (D₁ ∪ E') B := by
  classical
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ' hℓ'
  set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) := A.toContinuousAffineEquiv
  have he : ∀ x, e x 0 = ℓ' x := fun x => hA x
  have hes : ∀ x, ℓ' (e.symm x) = x 0 := fun x => by rw [← he, e.apply_symm_apply]
  set K := K₀.map e e.injective.injOn fun _ _ => ⟨e.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hKs : K.space = e '' K₀.space := Geometry.SimplicialComplex.space_map
  have hKv : K.vertices = e '' K₀.vertices := Geometry.SimplicialComplex.vertices_map
  have hKl₀ : ∀ x ∈ K.space, x 0 ∈ Ioo c b' → IsLocallyPlanarAt K.space x := by
    rw [hKs]
    rintro _ ⟨x, hx, rfl⟩ hx0
    rw [he] at hx0
    exact (hKl x hx hx0).image_affineEquiv e
  obtain ⟨φ₀⟩ := (nonempty_plHomeo_image_iff e (S := S)).2 ⟨φ⟩
  have hSl : IsLocallyPlanar (e '' S) := isLocallyPlanar_of_homeomorph_diskBoundary φ₀.homeo
  have hSc : IsClosed (e '' S) := (φ.isPolyhedralSet_of_diskBoundary.2.image e.continuous).isClosed
  have hv₀ : ∀ v ∈ K.vertices, v 0 ∈ Icc a' b' → v 0 = c ∧ v ∉ e '' E := by
    rw [hKv]
    rintro _ ⟨v, hv', rfl⟩ hvI
    rw [he] at hvI ⊢
    exact ⟨(hv v hv' hvI).1, fun h => (hv v hv' hvI).2 (e.injective.mem_set_image.1 h)⟩
  have hC₀ : IsClosed (e '' C) := e.toHomeomorph.isClosedMap C hC
  have hCH₀ : ∀ y ∈ e '' C, y 0 ∈ H := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he]
    exact hCH y hy
  have hcov₀ : ∀ x ∈ e '' S, x 0 ∈ Ioo c b' → x ∈ K.space ∪ e '' C := by
    rintro _ ⟨y, hy, rfl⟩ hy0
    rw [he] at hy0
    rcases hcov y hy hy0 with h | h
    · exact Or.inl (hKs ▸ mem_image_of_mem e h)
    · exact Or.inr (mem_image_of_mem e h)
  set Ψ₀ := (PLHomeo.ofContinuousAffineEquiv e E).symm.trans Ψ
  have hE₀S : e '' E ⊆ e '' S := image_mono hES
  have hE₀l : ∀ x ∈ e '' E, x 0 = c := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he]
    exact hEl hy
  have hside₀ : ∀ y ∈ e '' E, ∀ᶠ x in 𝓝 y, x ∈ e '' S → x ∉ e '' E → c < x 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have := e.symm.continuous.tendsto (e y)
      rwa [e.symm_apply_apply] at this
    filter_upwards [ht.eventually (hside y hy)] with x hx hxS hxE
    have hxS' : e.symm x ∈ S := by
      obtain ⟨z, hz, rfl⟩ := hxS
      rwa [e.symm_apply_apply]
    have hxE' : e.symm x ∉ E := fun h => hxE ⟨e.symm x, h, e.apply_symm_apply x⟩
    have := hx hxS' hxE'
    rwa [hes] at this
  have hR₀ : IsClosed (e '' R) := e.toHomeomorph.isClosedMap R hR
  have hER₀ : Disjoint (e '' E) (e '' R) := (Set.disjoint_image_iff e.injective).2 hER
  have hSR₀ : ∀ x ∈ e '' S, x 0 = c → x ∈ e '' E ∨ x ∈ e '' R := by
    rintro _ ⟨y, hy, rfl⟩ hy0
    rw [he] at hy0
    rcases hSR y hy hy0 with h | h
    · exact Or.inl (mem_image_of_mem e h)
    · exact Or.inr (mem_image_of_mem e h)
  obtain ⟨m, q, w, x₁, hx₁, -, hpl, hsimple, hsideS, hbot⟩ := exists_rimStack_of_slab hKf hac hcb
    hv₀ hKl₀ hSl hSc hC₀ hCH₀ hcov₀ Ψ₀ hE₀S hE₀l hside₀ hR₀ hER₀ hSR₀ one_pos
  obtain ⟨τ, hτ, hτε, E₀', Ψ₀', hE₀'l, hE₀'S, hD⟩ :=
    exists_flatCompression_zero φ₀ Ψ₀ hE₀S hE₀l hx₁ hpl hsimple hsideS hbot hε
  -- back to the original coordinates
  set Ψ' := (PLHomeo.ofContinuousAffineEquiv e.symm E₀').symm.trans Ψ₀'
  have hrim : chartRim Ψ' = e.symm '' chartRim Ψ₀' := chartRim_ofContinuousAffineEquiv_trans _ _
  have hsymm : ∀ X : Set (Fin 3 → ℝ), e.symm '' (e '' X) = X := fun X => by
    rw [image_image]
    simp
  have hsymm' : ∀ X : Set (Fin 3 → ℝ), e '' (e.symm '' X) = X := fun X => by
    rw [image_image]
    simp
  refine ⟨τ, hτ, hτε, e.symm '' E₀', Ψ', ?_, ?_, fun D₁ D₂ hU hI hD₁ hD₂ hED₁ hsph => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    show ℓ' (e.symm y) = c + τ
    rw [hes, hE₀'l y hy]
  · rw [hrim, ← hE₀'S, image_inter e.symm.injective, hsymm]
  · have hU₀ : e '' D₁ ∪ e '' D₂ = e '' S := by rw [← image_union, hU]
    have hI₀ : e '' D₁ ∩ e '' D₂ = chartRim Ψ₀' := by
      rw [← image_inter e.injective, hI, hrim, hsymm']
    have hsph₀ : Nonempty (PLHomeo (e '' D₁ ∪ E₀') (diskBoundary 3)) := by
      have := (nonempty_plHomeo_image_iff e (S := D₁ ∪ e.symm '' E₀')).2 hsph
      rwa [image_union, hsymm'] at this
    obtain ⟨hlev, B₀, hB₀⟩ := hD (e '' D₁) (e '' D₂) hU₀ hI₀ (e.toHomeomorph.isClosedMap _ hD₁)
      (e.toHomeomorph.isClosedMap _ hD₂) (image_mono hED₁) hsph₀
    refine ⟨fun x hx hx0 => ?_, e.symm '' B₀, ?_⟩
    · have := hlev (e x) (mem_image_of_mem e hx) (by rw [he]; exact hx0)
      exact e.injective.mem_set_image.1 this
    · have := hB₀.image e.symm
      rwa [image_union, hsymm] at this


/-! ### The flat move of a walled piece with a complex on one side -/

section Move

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **The flat move of a walled piece, with a complex on one side of the level.** As
`exists_walled_flatMove`, with the cover `X ⊆ K.space ∪ ⋃₀ 𝓔` and the local planarity of `K` asked
only on the side where `X` leaves the cap: at the points with `c < ℓ' < c + η`, where `ℓ' = ±ℓ`
takes the value `c` on the level of the cap. The proof is that of `exists_walled_flatMove`, with
`exists_flatCompression_of_slab` for `exists_flatCompression_of_local`. -/
theorem exists_walled_flatMove_of_slab (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ}
    (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r})
    (hisoE : ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ ⊆ {x | ℓ x = r} → Disjoint E E₂)
    (hisoN : ∀ C ∈ N, Disjoint E C) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ'or : ℓ' = ℓ ∨ ℓ' = -ℓ)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x)
    {c : ℝ} (hc : ∀ x, ℓ x = r → ℓ' x = c) {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) {η : ℝ} (hη : 0 < η)
    (hXK : ∀ x ∈ X, ℓ' x ∈ Ioo c (c + η) → x ∈ K.space ∪ ⋃₀ 𝓔)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, ℓ' x ∈ Ioo c (c + η) → IsLocallyPlanarAt K.space x) :
    ∃ (r' : ℝ) (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ)))
      (N' : Finset (Set (Fin 3 → ℝ))),
      0 < |r' - r| ∧ |r' - r| < η ∧ r' ∉ H ∧ X' ⊆ X ∪ {x | ℓ x = r'} ∧
      IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
      IsWalledLevelData X' 𝓔' ℓ R N' ∧ N' ⊆ N ∧
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) := by
  classical
  -- the height `ℓ'` and the level `c` of `E` for it
  have hℓ' : ℓ' ≠ 0 := by
    rcases hℓ'or with h | h <;> rw [h]
    · exact hℓ
    · exact neg_ne_zero.2 hℓ
  obtain ⟨y₀, hy₀⟩ : E.Nonempty := by
    obtain ⟨Ψ₀⟩ := hI.caps.disk E hE𝓔
    obtain ⟨x, hx⟩ := chartRim_nonempty Ψ₀
    exact ⟨x, chartRim_subset Ψ₀ hx⟩
  have habs : ∀ x, |ℓ' x - c| = |ℓ x - r| := by
    intro x
    have hy₀r : ℓ y₀ = r := hEl hy₀
    rw [← hc y₀ hy₀r]
    rcases hℓ'or with h | h
    · rw [h, hy₀r]
    · rw [h, neg_apply, neg_apply, hy₀r, ← abs_neg]
      congr 1
      ring
  have hlev : ∀ x, ℓ' x = c ↔ ℓ x = r := fun x => by
    have h := habs x
    constructor <;> intro hx
    · rw [hx, sub_self, abs_zero] at h
      exact sub_eq_zero.1 (abs_eq_zero.1 h.symm)
    · rw [hx, sub_self, abs_zero] at h
      exact sub_eq_zero.1 (abs_eq_zero.1 h)
  obtain ⟨φS⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE𝓔
  have hES : E ⊆ X := hI.caps.subset E hE𝓔
  have hcapc : ∀ E₂ ∈ 𝓔, IsClosed E₂ := fun E₂ h => by
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ h
    exact (Ψ₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hcapne : ∀ E₂ ∈ 𝓔, E₂.Nonempty := fun E₂ h => by
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ h
    obtain ⟨x, hx⟩ := chartRim_nonempty Ψ₂
    exact ⟨x, chartRim_subset Ψ₂ hx⟩
  have hcircc : ∀ C ∈ N, IsClosed C := fun C h => by
    obtain ⟨φC⟩ := hN.circle C h
    exact (φC.isCompact (isCompact_diskBoundary 2)).isClosed
  have hcapH : ∀ y ∈ ⋃₀ 𝓔, ℓ y ∈ H := by
    intro y hy
    obtain ⟨E₂, hE₂, hy₂⟩ := mem_sUnion.1 hy
    obtain ⟨h, hh, hE₂h⟩ := hI.caps.level E₂ hE₂
    rw [show ℓ y = h from hE₂h hy₂]
    exact hh
  have hcircH : ∀ C ∈ N, ∀ y ∈ C, ℓ y ∈ H := by
    intro C hC y hy
    obtain ⟨r₁, hr₁, hCr₁⟩ := hN.level C hC
    rw [show ℓ y = r₁ from hCr₁ hy]
    exact hI.levels hr₁
  -- the radius: no other cap height, and no other vertex height of `K₀`, near `r`
  obtain ⟨εH, hεH, hHgap⟩ := exists_pos_forall_le (H.filter (· ≠ r)) (fun h => |h - r|)
    fun h hh => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hh).2)
  set V₀ : Finset ℝ := ((finite_vertices_of_finite hK₀f).toFinset.image ℓ).filter (· ≠ r)
  obtain ⟨εV, hεV, hVgap⟩ := exists_pos_forall_le V₀ (fun h => |h - r|)
    fun h hh => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hh).2)
  -- the hypotheses of the flat compression
  set H' : Finset ℝ := H ∪ H.image Neg.neg
  have hCH : ∀ y ∈ ⋃₀ 𝓔, ℓ' y ∈ H' := by
    intro y hy
    have h := hcapH y hy
    rcases hℓ'or with h' | h' <;> rw [h']
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ℓ y, h, (neg_apply ℓ y).symm⟩)
  set Rs : Set (Fin 3 → ℝ) := (⋃ E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ≠ E ∧ E₂ ⊆ {x | ℓ x = r}}, E₂) ∪
    ⋃ C ∈ N, C with hRsdef
  have hRc : IsClosed Rs :=
    ((hI.caps.finite.subset fun E₂ (h : E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ≠ E ∧ E₂ ⊆ {x | ℓ x = r}}) =>
      h.1).isClosed_biUnion fun E₂ h => hcapc E₂ h.1).union
        (isClosed_biUnion_finset fun C hC => hcircc C hC)
  have hER : Disjoint E Rs := by
    refine Set.disjoint_left.2 fun x hxE hxR => ?_
    rcases hxR with h | h
    · obtain ⟨E₂, ⟨hE₂, hne, hE₂l⟩, hx₂⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hisoE E₂ hE₂ hne hE₂l) hxE hx₂
    · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hisoN C hC) hxE hxC
  have hSR : ∀ x ∈ X, ℓ' x = c → x ∈ E ∨ x ∈ Rs := by
    intro x hxX hx
    rcases hN.slice r hr ⟨hxX, (hlev x).1 hx⟩ with h | h
    · obtain ⟨E₂, ⟨hE₂, hE₂l⟩, hx₂⟩ := mem_sUnion.1 h
      by_cases he : E₂ = E
      · exact Or.inl (he ▸ hx₂)
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨E₂, ⟨hE₂, he, hE₂l⟩, hx₂⟩))
    · obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
      exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨C, hC, hxC⟩))
  have hEl' : E ⊆ {x | ℓ' x = c} := fun x hx => (hlev x).2 (hEl hx)
  have hv : ∀ v ∈ K.vertices, ℓ' v ∈ Icc (c - η) (c + η) → ℓ' v = c ∧ v ∉ E := by
    intro v hvK hvI
    have h1 : |ℓ v - r| ≤ η := by
      rw [← habs]
      exact abs_le.2 ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
    obtain ⟨h2, h3⟩ := hKv v hvK h1
    exact ⟨(hlev v).2 h2, h3⟩
  have hside' : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → c < ℓ' x := fun y hy => by
    have := hside y hy
    rwa [show ℓ' y = c from hEl' hy] at this
  -- the flat compression
  obtain ⟨τ, hτ, hτε, E', Ψ', hE'l, hE'S, hDstmt⟩ := exists_flatCompression_of_slab hKf hℓ'
    (by linarith : c - η < c) (by linarith : c < c + η) hv hKl φS
    (hI.caps.finite.isClosed_sUnion hcapc) hCH hXK Ψ hES hEl' hside' hRc hER hSR
    (lt_min hη (lt_min hεH hεV))
  have hτη : τ < η := hτε.trans_le (min_le_left _ _)
  have hτH : τ < εH := hτε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτV : τ < εV := hτε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the new level for `ℓ`
  obtain ⟨r', hr'x, hr'τ⟩ : ∃ r', (∀ x, ℓ' x = c + τ → ℓ x = r') ∧ |r' - r| = τ := by
    rcases hℓ'or with h | h
    · have hcr : c = r := by
        obtain ⟨y, hy⟩ := hcapne E hE𝓔
        have h1 := hEl' hy
        have h2 := hEl hy
        simp only [mem_ofPred_eq, h] at h1 h2
        rw [← h1, h2]
      refine ⟨r + τ, fun x hx => ?_, by rw [add_sub_cancel_left, abs_of_pos hτ]⟩
      rw [h, hcr] at hx
      exact hx
    · have hcr : c = -r := by
        obtain ⟨y, hy⟩ := hcapne E hE𝓔
        have h1 := hEl' hy
        have h2 := hEl hy
        simp only [mem_ofPred_eq, h, neg_apply] at h1 h2
        rw [← h1, h2]
      refine ⟨r - τ, fun x hx => ?_, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]⟩
      rw [h, hcr, neg_apply] at hx
      linarith
  have hE'r : E' ⊆ {x | ℓ x = r'} := fun x hx => hr'x x (hE'l hx)
  have hr'r : r' ≠ r := fun h => by rw [h, sub_self, abs_zero] at hr'τ; exact hτ.ne' hr'τ.symm
  have hr'H : r' ∉ H := fun h => by
    have := hHgap r' (Finset.mem_filter.2 ⟨h, hr'r⟩)
    rw [hr'τ] at this
    linarith
  have hr'R : r' ∉ R := fun h => hr'H (hI.levels h)
  have hr'V : ∀ v ∈ K₀.vertices, ℓ v ≠ r' := by
    intro v hvK hvr
    by_cases hv' : ℓ v = r
    · exact hr'r (hvr.symm.trans hv')
    have := hVgap (ℓ v) (Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨v, (Set.Finite.mem_toFinset _).2 hvK, rfl⟩, hv'⟩)
    rw [hvr, hr'τ] at this
    linarith
  have hrimr' : ∀ x ∈ chartRim Ψ', ℓ x = r' := fun x hx => hE'r (chartRim_subset Ψ' hx)
  have hE'ne : E'.Nonempty := by
    obtain ⟨e', he'⟩ := chartRim_nonempty Ψ'
    exact ⟨e', chartRim_subset Ψ' he'⟩
  have hr'ab : r' ∈ Ioo a b := by
    obtain ⟨e', he'⟩ := chartRim_nonempty Ψ'
    have h1 : a < ℓ e' ∧ ℓ e' < b := hI.slab (hE'S.symm.subset he').2
    rw [hrimr' e' he'] at h1
    exact h1
  -- the caps and the curves of `X` miss the rim
  have hcaprim : ∀ E₂ ∈ 𝓔, Disjoint E₂ (chartRim Ψ') := fun E₂ hE₂ =>
    Set.disjoint_left.2 fun x hx₂ hxr => hr'H (hrimr' x hxr ▸ hcapH x (mem_sUnion.2 ⟨E₂, hE₂, hx₂⟩))
  have hcircrim : ∀ C ∈ N, Disjoint C (chartRim Ψ') := fun C hC =>
    Set.disjoint_left.2 fun x hxC hxr => hr'H (hrimr' x hxr ▸ hcircH C hC x hxC)
  obtain ⟨q₀, hq₀⟩ := hcapne E hE𝓔
  have hq₀C : q₀ ∉ chartRim Ψ' := fun h => Set.disjoint_left.1 (hcaprim E hE𝓔) hq₀ h
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, hs₁, hs₂⟩ := φS.exists_split Ψ' hE'S (hES hq₀) hq₀C
  -- the move, for the piece `D` containing `E`
  suffices key : ∀ (D D' : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2))
      (d' : PLHomeo D' (closedDisk 2)), chartRim d = chartRim Ψ' → chartRim d' = chartRim Ψ' →
      D ∪ D' = X → D ∩ D' = chartRim Ψ' → Nonempty (PLHomeo (D ∪ E') (diskBoundary 3)) →
      Nonempty (PLHomeo (D' ∪ E') (diskBoundary 3)) → E ⊆ D →
      ∃ (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ))) (N' : Finset (Set (Fin 3 → ℝ))),
        X' ⊆ X ∪ {x | ℓ x = r'} ∧
        IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
        IsWalledLevelData X' 𝓔' ℓ R N' ∧ N' ⊆ N ∧
        (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
        ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) by
    have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
    have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
    have hτ' : 0 < |r' - r| := by rw [hr'τ]; exact hτ
    have hτ'' : |r' - r| < η := by rw [hr'τ]; exact hτη
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 Ψ.isPreconnected_of_closedDisk D₁ D₂
        hD₁c hD₂c (hU ▸ hES) (by rw [hII]; exact (hcaprim E hE𝓔).inter_eq) with h | h
    · obtain ⟨X', 𝓔', N', h⟩ := key D₁ D₂ d₁ d₂ h₁ h₂ hU hII hs₁ hs₂ h
      exact ⟨r', X', 𝓔', N', hτ', hτ'', hr'H, h⟩
    · obtain ⟨X', 𝓔', N', h⟩ := key D₂ D₁ d₂ d₁ h₂ h₁ (by rw [union_comm]; exact hU)
        (by rw [inter_comm]; exact hII) hs₂ hs₁ h
      exact ⟨r', X', 𝓔', N', hτ', hτ'', hr'H, h⟩
  intro D D' dd dd' hd hd' hDD' hDI hsph hsph' hED
  have hDc : IsClosed D := (dd.isCompact (isCompact_closedDisk 2)).isClosed
  have hD'c : IsClosed D' := (dd'.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨-, hballD⟩ := hDstmt D D' hDD' hDI hDc hD'c hED hsph
  have hD'X : D' ⊆ X := hDD' ▸ subset_union_right
  have hrimE' : chartRim Ψ' ⊆ E' := chartRim_subset Ψ'
  have hDD'r : ∀ x ∈ D, x ∈ D' → ℓ x = r' := fun x hx hx' => hrimr' x (hDI ▸ ⟨hx, hx'⟩)
  -- caps and curves go to one side
  have hcapside : ∀ E₂ ∈ 𝓔, E₂ ⊆ D ∨ E₂ ⊆ D' := by
    intro E₂ hE₂
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ hE₂
    exact isPreconnected_iff_subset_of_disjoint_closed.1 Ψ₂.isPreconnected_of_closedDisk D D'
      hDc hD'c (hDD' ▸ hI.caps.subset E₂ hE₂)
      (by rw [hDI]; exact (hcaprim E₂ hE₂).inter_eq)
  have hcircside : ∀ C ∈ N, C ⊆ D ∨ C ⊆ D' := by
    intro C hC
    obtain ⟨φC⟩ := hN.circle C hC
    exact subset_or_subset_of_plCircle φC hDc hD'c (hDD' ▸ hN.subset C hC)
      (by rw [hDI]; exact (hcircrim C hC).inter_eq)
  have hD'E : ∀ x ∈ D', x ∈ E → False := fun x hx hxE =>
    hr'r ((hDD'r x (hED hxE) hx).symm.trans (hEl hxE))
  have hED' : ¬ E ⊆ D' := fun h => hD'E q₀ (h hq₀) hq₀
  have hE'cap : ∀ E₂ ∈ 𝓔, Disjoint E' E₂ := fun E₂ hE₂ =>
    Set.disjoint_left.2 fun x hx hx₂ =>
      hr'H (hE'r hx ▸ hcapH x (mem_sUnion.2 ⟨E₂, hE₂, hx₂⟩))
  have hE'circ : ∀ C ∈ N, Disjoint C E' := fun C hC =>
    Set.disjoint_left.2 fun x hxC hx => hr'H (hE'r hx ▸ hcircH C hC x hxC)
  -- the new piece
  set 𝓔' : Set (Set (Fin 3 → ℝ)) := insert E' {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'} with h𝓔'
  set N' := N.filter fun C => C ⊆ D' with hN'
  have hN'mem : ∀ C ∈ N', C ∈ N ∧ C ⊆ D' := fun C hC => Finset.mem_filter.1 hC
  have hcaps' : IsWalledCapFamily ℓ (insert r' H) (D' ∪ E') 𝓔' := by
    refine ⟨(hI.caps.finite.subset fun E₂ (h : E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'}) => h.1).insert E',
      ?_, ?_, ?_, ?_⟩
    · rintro E₂ (rfl | hE₂)
      · exact subset_union_right
      · exact hE₂.2.trans subset_union_left
    · rintro E₂ (rfl | hE₂)
      · exact ⟨r', Finset.mem_insert_self _ _, hE'r⟩
      · obtain ⟨h, hh, hE₂h⟩ := hI.caps.level E₂ hE₂.1
        exact ⟨h, Finset.mem_insert_of_mem hh, hE₂h⟩
    · rintro E₂ (rfl | hE₂)
      · exact ⟨Ψ'⟩
      · exact hI.caps.disk E₂ hE₂.1
    · intro E₁ hE₁ E₂ hE₂ hne
      rcases hE₁ with rfl | ⟨hE₁, -⟩ <;> rcases hE₂ with rfl | ⟨hE₂, -⟩
      · exact absurd rfl hne
      · intro _ _ x hx
        exact (Set.disjoint_left.1 (hE'cap E₂ hE₂) hx.1 hx.2).elim
      · intro _ _ x hx
        exact (Set.disjoint_left.1 (hE'cap E₁ hE₁) hx.2 hx.1).elim
      · exact hI.caps.touch hE₁ hE₂ hne
  refine ⟨D' ∪ E', 𝓔', N', ?_, ⟨fun h hh hhp v hvK hvh => ?_, ?_, hI.le_a, hI.b_le, hI.a_lt,
    hI.lt_b, hI.unique, hsph', ?_, hcaps', ?_⟩, ⟨fun C hC => hN.circle C (hN'mem C hC).1,
    fun C hC => hN.level C (hN'mem C hC).1,
    hN.pairwiseDisjoint.mono fun C hC => (hN'mem C hC).1,
    fun C hC => (hN'mem C hC).2.trans subset_union_left, ?_, ?_⟩,
    Finset.filter_subset _ _, ?_, fun hB' =>
    IsCompression.exists_isPLBallFilling
      (⟨hℓ, hE'r, hE'S, hd, hd', hDD', hDI⟩ : IsCompression ℓ r' X E' D D' Ψ' dd dd')
      φS hballD hB'⟩
  · -- the new piece lies in `X` and the new level
    rintro x (hx | hx)
    · exact Or.inl (hD'X hx)
    · exact Or.inr (hE'r hx)
  · -- no vertex at the new height
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact hr'V v hvK hvh
    · exact hI.heights h hh hhp v hvK hvh
  · exact hI.levels.trans (Finset.subset_insert _ _)
  · -- the slab
    rintro x (hx | hx)
    · exact hI.slab (hD'X hx)
    · rw [mem_ofPred_eq, hE'r hx]
      exact hr'ab
  · -- the cover
    rintro x (hx | hx)
    · rcases hI.cover (hD'X hx) with h | h
      · exact Or.inl h
      · obtain ⟨E₂, hE₂, hx₂⟩ := mem_sUnion.1 h
        rcases hcapside E₂ hE₂ with h' | h'
        · exact Or.inr (mem_sUnion.2 ⟨E', Or.inl rfl, hrimE' (hDI ▸ ⟨h' hx₂, hx⟩)⟩)
        · exact Or.inr (mem_sUnion.2 ⟨E₂, Or.inr ⟨hE₂, h'⟩, hx₂⟩)
    · exact Or.inr (mem_sUnion.2 ⟨E', Or.inl rfl, hx⟩)
  · -- the curves meet the caps only in their rims
    intro C hC E₂ hE₂ Ψ₂ x hx
    obtain ⟨hCN, -⟩ := hN'mem C hC
    rcases hE₂ with rfl | ⟨hE₂, -⟩
    · exact (Set.disjoint_left.1 (hE'circ C hCN) hx.1 hx.2).elim
    · exact hN.rim C hCN E₂ hE₂ Ψ₂ hx
  · -- the slices
    intro r₁ hr₁ x ⟨hx, hxl⟩
    rcases hx with hxD' | hxE'
    · rcases hN.slice r₁ hr₁ ⟨hD'X hxD', hxl⟩ with h | h
      · obtain ⟨E₂, ⟨hE₂, hE₂l⟩, hx₂⟩ := mem_sUnion.1 h
        rcases hcapside E₂ hE₂ with h' | h'
        · exact absurd ((hDD'r x (h' hx₂) hxD').symm.trans hxl ▸ hr₁) hr'R
        · exact Or.inl (mem_sUnion.2 ⟨E₂, ⟨Or.inr ⟨hE₂, h'⟩, hE₂l⟩, hx₂⟩)
      · obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
        rcases hcircside C hC with h' | h'
        · exact absurd ((hDD'r x (h' hxC) hxD').symm.trans hxl ▸ hr₁) hr'R
        · exact Or.inr (mem_sUnion.2 ⟨C, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hC, h'⟩), hxC⟩)
    · exact absurd ((hE'r hxE').symm.trans hxl ▸ hr₁) hr'R
  · -- fewer caps at the levels of `R`
    have hE'R : ∀ r₁ ∈ R, ¬ E' ⊆ {x | ℓ x = r₁} := fun r₁ hr₁ h =>
      hr'R ((hE'r hE'ne.some_mem).symm.trans (h hE'ne.some_mem) ▸ hr₁)
    refine Set.ncard_lt_ncard ?_ (hI.caps.finite.subset fun E₂ h => h.1)
    refine ⟨fun E₂ ⟨hE₂, r₁, hr₁, hE₂l⟩ => ?_, fun hsub => ?_⟩
    · rcases hE₂ with rfl | hE₂
      · exact absurd hE₂l (hE'R r₁ hr₁)
      · exact ⟨hE₂.1, r₁, hr₁, hE₂l⟩
    · obtain ⟨hE, -⟩ := hsub ⟨hE𝓔, r, hr, hEl⟩
      rcases hE with he | hE
      · exact hr'r ((hE'r (he ▸ hq₀)).symm.trans (hEl hq₀))
      · exact hED' hE.2

end Move

/-! ### One-sided complexes near the levels and the steps with them -/

section Steps

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}

/-- **One-sided complexes near the levels** (from the entry; named Prop). For every level `r ∈ R`
and each side of it, some `η > 0` and a finite complex without vertices with heights in
`[r - η, r + η]`, locally planar at its points with heights strictly between `r` and `r ± η`, whose
space contains the wall there. Like `WalledSlabComplexAt`, it does not depend on the piece. -/
def WalledLevelComplexAt (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (W : Set (Fin 3 → ℝ)) (R : Finset ℝ) : Prop :=
  ∀ r ∈ R,
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (r - η) (r + η)) ∧
      (∀ x ∈ K.space, ℓ x ∈ Ioo r (r + η) → IsLocallyPlanarAt K.space x) ∧
      W ∩ {x | ℓ x ∈ Ioo r (r + η)} ⊆ K.space) ∧
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (r - η) (r + η)) ∧
      (∀ x ∈ K.space, ℓ x ∈ Ioo (r - η) r → IsLocallyPlanarAt K.space x) ∧
      W ∩ {x | ℓ x ∈ Ioo (r - η) r} ⊆ K.space)

/-- The one-sided complexes for a wall serve every smaller wall. -/
theorem WalledLevelComplexAt.mono_wall {W' : Set (Fin 3 → ℝ)} (h : WalledLevelComplexAt ℓ W' R)
    (hW : W ⊆ W') : WalledLevelComplexAt ℓ W R := fun r hr => by
  obtain ⟨⟨η₁, hη₁, K₁, hK₁f, hK₁v, hK₁l, hK₁W⟩, ⟨η₂, hη₂, K₂, hK₂f, hK₂v, hK₂l, hK₂W⟩⟩ := h r hr
  exact ⟨⟨η₁, hη₁, K₁, hK₁f, hK₁v, hK₁l, (inter_subset_inter_left _ hW).trans hK₁W⟩,
    ⟨η₂, hη₂, K₂, hK₂f, hK₂v, hK₂l, (inter_subset_inter_left _ hW).trans hK₂W⟩⟩

/-- **The complex on the side of a one-sided cap.** For a walled piece with box `univ` and a cap
`E` at a level `r ∈ R` that `X` leaves on the side of `ℓ' = ±ℓ`, the one-sided complex of that side
gives the hypotheses of `exists_walled_flatMove_of_slab`: the piece lies in the wall off its caps
(`IsWalledPieceInput.subset_wall_of_univ`), and the complex has no vertex near the level. -/
theorem IsWalledPieceInput.exists_levelComplex_side
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔) (hK : WalledLevelComplexAt ℓ W R)
    {E : Set (Fin 3 → ℝ)} {r : ℝ} (hr : r ∈ R) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ' : ℓ' = ℓ ∨ ℓ' = -ℓ) :
    ∃ c : ℝ, (∀ x, ℓ x = r → ℓ' x = c) ∧ ∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ),
      K.faces.Finite ∧ (∀ x ∈ X, ℓ' x ∈ Ioo c (c + η) → x ∈ K.space ∪ ⋃₀ 𝓔) ∧
      (∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E) ∧
      ∀ x ∈ K.space, ℓ' x ∈ Ioo c (c + η) → IsLocallyPlanarAt K.space x := by
  obtain ⟨⟨η₁, hη₁, K₁, hK₁f, hK₁v, hK₁l, hK₁W⟩, ⟨η₂, hη₂, K₂, hK₂f, hK₂v, hK₂l, hK₂W⟩⟩ := hK r hr
  have hfree : ∀ (η : ℝ) (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (r - η) (r + η)) →
      ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E := fun η K h v hv hle => by
    have h' := abs_le.1 hle
    exact (h v hv ⟨by linarith [h'.1], by linarith [h'.2]⟩).elim
  have hcov : ∀ (s : Set ℝ) (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
      W ∩ {x | ℓ x ∈ s} ⊆ K.space → ∀ x ∈ X, ℓ x ∈ s → x ∈ K.space ∪ ⋃₀ 𝓔 :=
    fun s K h x hx hxs => (hI.subset_wall_of_univ hx).imp_left fun hxW => h ⟨hxW, hxs⟩
  rcases hℓ' with rfl | rfl
  · exact ⟨r, fun x hx => hx, η₁, hη₁, K₁, hK₁f, hcov _ K₁ hK₁W, hfree η₁ K₁ hK₁v, hK₁l⟩
  · have hside : ∀ x, (-ℓ) x ∈ Ioo (-r) (-r + η₂) → ℓ x ∈ Ioo (r - η₂) r := fun x hx => by
      rw [neg_apply] at hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact ⟨-r, fun x hx => by rw [neg_apply, hx], η₂, hη₂, K₂, hK₂f,
      fun x hx hxs => hcov _ K₂ hK₂W x hx (hside x hxs), hfree η₂ K₂ hK₂v,
      fun x hx hxs => hK₂l x hx (hside x hxs)⟩

/-- **An isolated cap gives a lexicographic reduction**, given the one-sided complexes near the
levels. The cap is one-sided (`IsWalledLevelData.exists_side_of_isolated`), the complex of that side
covers the piece there (`IsWalledPieceInput.exists_levelComplex_side`), and the flat move
(`exists_walled_flatMove_of_slab`) gives a piece with no more curves and fewer caps at the levels of
`R`. -/
theorem IsWalledLevelData.walledLexReduction_of_levelComplex (hℓ : ℓ ≠ 0)
    (hK₀f : K₀.faces.Finite) (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔) {r : ℝ} (hr : r ∈ R)
    (hEl : E ⊆ {x | ℓ x = r}) (hiso : ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E')
    (hisoN : ∀ C ∈ N, Disjoint C E) (hK : WalledLevelComplexAt ℓ W R) :
    WalledLexReduction K₀ ℓ p δ a b univ W R X 𝓔 N := by
  intro ih
  obtain ⟨ℓ', hℓ', hside⟩ := hN.exists_side_of_isolated hI hE hr hEl hiso hisoN
  obtain ⟨c, hc, η, hη, K, hKf, hXK, hKv, hKl⟩ := hI.exists_levelComplex_side hK (E := E) hr hℓ'
  obtain ⟨r', X', 𝓔', N', -, -, -, -, hI', hN', hsub, hlt, hglue⟩ :=
    exists_walled_flatMove_of_slab hℓ hK₀f hI hN hE hr hEl hiso (fun C hC => (hisoN C hC).symm)
      hℓ' hside hc hKf hη hXK hKv hKl
  refine hglue (ih _ _ _ _ hI' hN' ?_)
  rcases (Finset.card_le_card hsub).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hlt⟩

/-- **The planar cases at an innermost disk give the steps of `WalledCurveStepAt`**, given the
one-sided complexes near the levels: case (b) gives a lexicographic reduction by the flat move
with a complex on one side (`IsWalledLevelData.walledLexReduction_of_levelComplex`), cases (c) and
(d) as in `WalledInnermostPlanarAt.walledInnermostStepAt`. -/
theorem WalledInnermostPlanarAt.walledCurveStepAt_of_levelComplex (hℓ : ℓ ≠ 0)
    (hK₀f : K₀.faces.Finite) (hK : WalledLevelComplexAt ℓ W R)
    (h : WalledInnermostPlanarAt K₀ ℓ p δ univ W R) : WalledCurveStepAt K₀ ℓ p δ univ W R := by
  intro H a b X 𝓔 N hI hN hne hblk
  rcases h H a b X 𝓔 N hI hN hne hblk with hreg | ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, hcase⟩
  · exact Or.inl hreg
  rcases hcase with ⟨E, hE, hED, hC₀E, hiso⟩ | hmerge |
    ⟨D, Ψ, hDD, hC₀D, hCX, hDX, E₀, hE₀, E₁, hE₁, hne', hl, hE₁D, h₀, h₁, h₀₁, hC₀₁⟩
  · have hNE : ∀ C ∈ N, Disjoint C E := fun C hC => by
      by_cases hCC : C = C₀
      · exact hCC ▸ hC₀E
      · exact (hND C hC hCC).mono_right hED
    exact Or.inr (Or.inr (Or.inr (hN.walledLexReduction_of_levelComplex hℓ hK₀f hI hE hr
      (hED.trans hD₀) hiso hNE hK)))
  · exact Or.inr (WalledInnermostCaseData.steps hℓ hI hN
      ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, Or.inr (Or.inl hmerge)⟩)
  · obtain ⟨hcap, hrim⟩ := hI.caps.hole_of_inter_subset hℓ Ψ (hDD.trans hD₀) hDX
    have hC : Disjoint C₀ ((D ∪ E₀) ∩ E₁) := by
      rw [union_inter_distrib_right]
      exact (hC₀D.mono_right inter_subset_left).union_right hC₀₁
    exact Or.inr (WalledInnermostCaseData.steps hℓ hI hN
      ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, Or.inr (Or.inr ⟨D, Ψ, hDD, hC₀D, hCX, hcap, hrim,
        E₀, hE₀, E₁, hE₁, hne', hl, hE₁D, h₀, h₁, h₀₁, hC⟩)⟩)

/-- **The planar cases for pieces without curves give their general steps**, given the one-sided
complexes near the levels (`IsWalledLevelData.walledLexReduction_of_levelComplex` for an isolated
cap, `walledHoleStepData_of_inter_subset` for a hole). -/
theorem WalledNoCurvePlanarAt.walledNoCurveLexStepAt_of_levelComplex (hℓ : ℓ ≠ 0)
    (hK₀f : K₀.faces.Finite) (hK : WalledLevelComplexAt ℓ W R)
    (h : WalledNoCurvePlanarAt K₀ ℓ p δ univ W R) : WalledNoCurveLexStepAt K₀ ℓ p δ univ W R := by
  intro H a b X 𝓔 hI hN hc
  have hN0 : ∀ C ∈ (∅ : Finset (Set (Fin 3 → ℝ))), ∀ T : Set (Fin 3 → ℝ), Disjoint C T :=
    fun C hC => absurd hC (Finset.notMem_empty C)
  rcases h H a b X 𝓔 hI hN hc with ⟨E, hE, r, hr, hEl, hiso⟩ | hmerge |
    ⟨r, hr, D, Ψ, hD, hCX, hDX, E₀, hE₀, E₁, hE₁, hne, hl, h₀, h₁, h₀₁⟩
  · exact Or.inr (Or.inr (hN.walledLexReduction_of_levelComplex hℓ hK₀f hI hE hr hEl hiso
      (fun C hC => hN0 C hC E) hK))
  · exact Or.inr (Or.inl hmerge)
  · exact Or.inr (Or.inr (WalledHoleStepData.walledLexReduction hℓ hI hN
      (walledHoleStepData_of_inter_subset hℓ hI.caps hr Ψ hD hCX hDX (fun C hC => hN0 C hC D)
        hE₀ hE₁ hne hl h₀ h₁ h₀₁ fun C hC => hN0 C hC _)))

/-- **`WalledBlockedAt` from the planar cases and the one-sided complexes near the levels**, with
the localized base pieces (`walledBlockedAt_of_lex_steps`). Unlike `walledBlockedAt_of_planar`, no
complex covering whole pieces is asked for. -/
theorem walledBlockedAt_of_levelComplex (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK : WalledLevelComplexAt ℓ W R) (hstep : WalledInnermostPlanarAt K₀ ℓ p δ univ W R)
    (hnc : WalledNoCurvePlanarAt K₀ ℓ p δ univ W R) (hbase : WalledSlabBaseAt K₀ ℓ p δ univ W R) :
    WalledBlockedAt K₀ ℓ p δ univ W R :=
  walledBlockedAt_of_lex_steps hℓ hK₀f (hstep.walledCurveStepAt_of_levelComplex hℓ hK₀f hK)
    (hnc.walledNoCurveLexStepAt_of_levelComplex hℓ hK₀f hK) hbase

/-! ### Transverse complexes -/

/-- **A complex agreeing with a surface on an open set is a surface there and contains every
subset of the surface there** (`IsLocallyPlanarAt.congr`). -/
theorem isLocallyPlanarAt_and_subset_of_inter_eq {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {X₀ V : Set (Fin 3 → ℝ)} (hX₀ : IsLocallyPlanar X₀) (hV : IsOpen V)
    (hK : K.space ∩ V = X₀ ∩ V) (hW : W ⊆ X₀) :
    (∀ x ∈ K.space, x ∈ V → IsLocallyPlanarAt K.space x) ∧ W ∩ V ⊆ K.space := by
  refine ⟨fun x hx hxV => ?_, fun x hx => ?_⟩
  · have hxX : x ∈ X₀ := (hK.subset ⟨hx, hxV⟩).1
    exact (hX₀.isLocallyPlanarAt hxX).congr hV hxV hK.symm
  · exact (hK.symm.subset ⟨hW hx.1, hx.2⟩).1

/-- **Transverse complexes near the levels** (named Prop). For every level `r ∈ R` and each side of
it, some `η > 0` and a finite complex without vertices with heights in `[r - η, r + η]` whose space
agrees with `X₀` strictly between `r` and `r ± η`. For the sheet wall, `X₀` is the excised sphere;
this is the form of W3 brief §42c, item 2, with one side at a time. -/
def WalledLevelTransverseAt (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (X₀ : Set (Fin 3 → ℝ)) (R : Finset ℝ) :
    Prop :=
  ∀ r ∈ R,
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (r - η) (r + η)) ∧
      K.space ∩ {x | ℓ x ∈ Ioo r (r + η)} = X₀ ∩ {x | ℓ x ∈ Ioo r (r + η)}) ∧
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (r - η) (r + η)) ∧
      K.space ∩ {x | ℓ x ∈ Ioo (r - η) r} = X₀ ∩ {x | ℓ x ∈ Ioo (r - η) r})

/-- **Transverse complexes of the inner slabs** (named Prop). For two consecutive levels `r₁ < r₂`
of `R`, a finite complex without vertices with heights in `[r₁, r₂]` whose space agrees with `X₀`
in the open slab (the interface of `IsWalledPieceInput.exists_isPLBallFilling_of_transverse`). -/
def WalledSlabTransverseAt (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (X₀ : Set (Fin 3 → ℝ)) (R : Finset ℝ) :
    Prop :=
  ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ < r₂ → (∀ r ∈ R, r ≤ r₁ ∨ r₂ ≤ r) →
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc r₁ r₂) ∧
      K.space ∩ {x | ℓ x ∈ Ioo r₁ r₂} = X₀ ∩ {x | ℓ x ∈ Ioo r₁ r₂}

/-- **One-sided complexes from transverse ones**: if the wall lies in a locally planar set `X₀`, a
complex agreeing with `X₀` on one side of a level is locally planar there and contains the wall
there (`isLocallyPlanarAt_and_subset_of_inter_eq`). -/
theorem walledLevelComplexAt_of_transverse {X₀ : Set (Fin 3 → ℝ)} (hX₀ : IsLocallyPlanar X₀)
    (hW : W ⊆ X₀) (h : WalledLevelTransverseAt ℓ X₀ R) :
    WalledLevelComplexAt ℓ W R := fun r hr => by
  obtain ⟨⟨η₁, hη₁, K₁, hK₁f, hK₁v, hK₁⟩, ⟨η₂, hη₂, K₂, hK₂f, hK₂v, hK₂⟩⟩ := h r hr
  obtain ⟨hl₁, hc₁⟩ := isLocallyPlanarAt_and_subset_of_inter_eq hX₀
    (isOpen_Ioo.preimage ℓ.continuous) hK₁ hW
  obtain ⟨hl₂, hc₂⟩ := isLocallyPlanarAt_and_subset_of_inter_eq hX₀
    (isOpen_Ioo.preimage ℓ.continuous) hK₂ hW
  exact ⟨⟨η₁, hη₁, K₁, hK₁f, hK₁v, hl₁, hc₁⟩, ⟨η₂, hη₂, K₂, hK₂f, hK₂v, hl₂, hc₂⟩⟩

/-- **The complexes of the inner slabs from transverse ones**: if the wall lies in a locally planar
set `X₀`, a complex agreeing with `X₀` in an open slab is locally planar there and contains the
wall there (`isLocallyPlanarAt_and_subset_of_inter_eq`). -/
theorem walledSlabComplexAt_of_transverse {X₀ : Set (Fin 3 → ℝ)} (hX₀ : IsLocallyPlanar X₀)
    (hW : W ⊆ X₀) (h : WalledSlabTransverseAt ℓ X₀ R) : WalledSlabComplexAt ℓ W R :=
  fun r₁ hr₁ r₂ hr₂ hr hR => by
    obtain ⟨K, hKf, hKv, hK⟩ := h r₁ hr₁ r₂ hr₂ hr hR
    obtain ⟨hl, hc⟩ := isLocallyPlanarAt_and_subset_of_inter_eq hX₀
      (isOpen_Ioo.preimage ℓ.continuous) hK hW
    exact ⟨K, hKf, hKv, hl, hc⟩

end Steps

/-! ### The entry with the one-sided complexes -/

section Entry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The walled steps of the nested petals with one-sided complexes near the levels** (named
Prop). As `PetalWalledPlanarStepsOffAt`, with the complexes of the flat moves
(`WalledIsolatedCapComplexAt`, a complex covering every piece) replaced by the piece-independent
one-sided complexes near the three levels (`WalledLevelComplexAt`), for the sheet wall off the
faces. -/
def PetalWalledLevelStepsOffAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ e, IsGenericFlatBoxChart K₀ ℓ p e → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) →
      ∀ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
        (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        WalledLevelComplexAt ℓ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledInnermostPlanarAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurvePlanarAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabBaseAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- **`PetalWalledBlockedOffAt` from the walled steps with one-sided complexes**
(`walledBlockedAt_of_levelComplex`). -/
theorem petalWalledBlockedOffAt_of_levelSteps (hK₀f : K₀.faces.Finite) (hℓ : ℓ ≠ 0)
    (h : PetalWalledLevelStepsOffAt K₀ ℓ p δ) : PetalWalledBlockedOffAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 L P hI hD e he =>
    (h H a b c d S 𝓔 L P hI hD e he).mono fun _ hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII => by
      obtain ⟨hK, hs, hnc, hbase⟩ := hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII
      exact walledBlockedAt_of_levelComplex hℓ hK₀f hK hs hnc hbase

/-- **The walled saddle reduction with one-sided complexes** (named Prop): the rim-disk case, the
touching rim case and, at every saddle vertex `p`, for one radius `δ`,
`PetalWalledLevelStepsOffAt`. -/
def AlexanderSaddleWalledLevelReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalWalledLevelStepsOffAt K₀ ℓ p δ

/-- **Alexander's theorem from the walled saddle reduction with one-sided complexes**
(`ballFilling_three_of_saddleWalledOffReduction`). -/
theorem ballFilling_three_of_saddleWalledLevelReduction (h : AlexanderSaddleWalledLevelReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleWalledOffReduction ⟨h.1, h.2.1,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
      obtain ⟨δ, hδ, hs⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
      exact ⟨δ, hδ, petalWalledBlockedOffAt_of_levelSteps hKf hℓ hs⟩⟩

/-- The sheet wall off the faces lies in the excised sphere. -/
theorem sheetWallOff_subset_excised {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {ρ : ℝ}
    {S D₁ : Set (Fin 3 → ℝ)} :
    ((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}) ⊆
      (S \ e ⁻¹' ball (e p) ρ) ∪ D₁ :=
  union_subset_union (sdiff_subset_sdiff_left inter_subset_left) sdiff_subset

/-- **The localized base pieces for the sheet wall off the faces from transverse slab complexes**
of the excised sphere (`walledSlabBaseAt_sheetWallOff`, `walledSlabComplexAt_of_transverse`), given
merge chains of the caps of the localized pieces at each height. -/
theorem walledSlabBaseAt_sheetWallOff_of_transverse (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) {S D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ)
    (hX₀ : Nonempty (PLHomeo ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) (diskBoundary 3)))
    (hch : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ
        (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} ∅ →
      (∀ r ∈ ({ℓ p - ρ, ℓ p, ℓ p + ρ} : Finset ℝ),
        IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ h ∈ H, IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = h}})
    (hT : WalledSlabTransverseAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ}) :
    WalledSlabBaseAt K₀ ℓ p δ univ
      (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
      {ℓ p - ρ, ℓ p, ℓ p + ρ} :=
  walledSlabBaseAt_sheetWallOff hℓ hK₀f hK₀ he hρ hD₁ hch
    (walledSlabComplexAt_of_transverse (isLocallyPlanar_of_homeomorph_diskBoundary hX₀.some.homeo)
      (union_subset_union_left _ (sdiff_subset_sdiff_left inter_subset_left)) hT)

/-- **The walled steps of the nested petals with transverse complexes of the excised sphere**
(named Prop). As `PetalWalledLevelStepsOffAt`, with the one-sided complexes asked in the transverse
form (`WalledLevelTransverseAt`) for the excised sphere `(S \ e⁻¹' ball (e p) ρ) ∪ D₁`, which may be
assumed to be a PL sphere. -/
def PetalWalledTransverseStepsOffAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ e, IsGenericFlatBoxChart K₀ ℓ p e → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) →
      ∀ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
        (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        Nonempty (PLHomeo ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) (diskBoundary 3)) →
        WalledLevelTransverseAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledInnermostPlanarAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurvePlanarAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabBaseAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- **The flat-box nested petals from the walled steps with transverse complexes.** As
`petalNestFlatBoxAt_of_petalWalledBlockedOffAt`: the entry piece is a PL sphere
(`IsPetalThinInput.eventually_walledPiece_faceCaps`), so the transverse complexes are one-sided
complexes for the sheet wall off the faces (`walledLevelComplexAt_of_transverse`), and
`walledBlockedAt_of_levelComplex` applies. -/
theorem petalNestFlatBoxAt_of_transverseSteps
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hpK : p ∈ K₀.vertices)
    (h : PetalWalledTransverseStepsOffAt K₀ ℓ p δ) : PetalNestFlatBoxAt K₀ ℓ p δ := by
  intro hKf hℓ H a b c d S 𝓔 L P hI hD hcap _ _ hinn _
  obtain ⟨l₀, hl₀, -⟩ := hinn
  obtain ⟨e, he⟩ := exists_isGenericFlatBoxChart_of_plHomeo hKf hK₀.some hℓ hI.apply_ne
  obtain ⟨ρ, ⟨⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, 𝓔', N, hW, hN, hface⟩, hb⟩, hρ⟩ :=
    (((hI.eventually_walledPiece_faceCaps hKf hK₀ hℓ hD he hpK hcap hl₀).and
      (h H a b c d S 𝓔 L P hI hD e he)).and self_mem_nhdsWithin).exists
  obtain ⟨hT, hs, hnc, hbase⟩ := hb hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII hW.sphere
  have hK := walledLevelComplexAt_of_transverse
    (isLocallyPlanar_of_homeomorph_diskBoundary hW.sphere.some.homeo)
    (sheetWallOff_subset_excised (K₀ := K₀) (ℓ := ℓ)) hT
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_walled hℓ
    (walledBlockedAt_of_levelComplex hℓ hKf hK hs hnc hbase) (hW.sheetWallOff hρ hface) hN
  exact ⟨e, he.toIsFlatBoxChart, ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, B, hB⟩

/-- **The walled saddle reduction with transverse complexes** (named Prop): the rim-disk case, the
touching rim case and, at every saddle vertex `p`, for one radius `δ`,
`PetalWalledTransverseStepsOffAt`. -/
def AlexanderSaddleWalledTransverseReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalWalledTransverseStepsOffAt K₀ ℓ p δ

/-- **Alexander's theorem from the walled saddle reduction with transverse complexes**
(`petalNestFlatBoxAt_of_transverseSteps`). -/
theorem ballFilling_three_of_saddleWalledTransverseReduction
    (h : AlexanderSaddleWalledTransverseReduction) : BallFilling 3 :=
  ballFilling_three_of_saddlePetalFlatBoxReduction ⟨h.1, h.2.1,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
      obtain ⟨δ, hδ, hs⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
      exact ⟨δ, hδ, petalNestFlatBoxAt_of_transverseSteps hK₀ hp hs⟩⟩

end Entry

end FCT.Geometry
