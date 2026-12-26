module

public import FCT.Alexander.RimDisk

/-!
# One run of edges at the vertex, and the rim-disk case from a stack statement

Part of the core of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10;
Hatcher, *Notes on Basic 3-Manifold Topology*, proof of Theorem 1.1, the saddle picture). The
rim-cap case was reduced to the rim-disk case (`RimDiskFillingZero`, `FCT.Alexander.RimDisk`): a
petal-free thin piece `S` containing a rim stack over `[p₀, β]` whose bottom polygon lies in the
cap `E₀` through the vertex `p`. This file shows that the edges at `p` form one run and that the
bottom polygon with the run merged into `p` is simple, and reduces the rim-disk case to a statement
about planar stacks alone (`StackRunThinFilling`).

Work with the first coordinate as height, `p` the only vertex of `K` with height in `[a, b]`.

* **Three arcs at a point of a circle** (`false_of_three_arcs`, `false_of_three_arcs_chartRim`).
  Three disjoint unions of growing compact arcs (`IsArcUnion`) on a PL circle cannot all
  accumulate at one point: in the square-boundary parametrization based there, the middle one of
  three disjoint base arcs is trapped between the other two (`exists_eq_image_squareLoop_Icc`).
* **Segments of the bottom polygon** (`IsRimStack.mem_segment_inter`): two of them meet only in
  common ends. The triangles of two consecutive edges are different for different indices (a
  triangle has only two edges crossing a level), their intersection is a proper face, and a point
  of a proper face at the level of `p` is a bottom crossing point (heights only). The bottom
  crossing points of the edges not at `p` are distinct (`IsRimStack.crossPoint_bottom_inj`).
* **One run** (`IsRimStack.exit_unique`). Two exits from `p` and an entry give three segments of the
  bottom polygon from `p`, meeting only in `p`, inside the rim of `E₀`.
* **Rotation** (`IsRimStack.rotate`, `stackSide_rotate`): a cyclic shift of the indices gives the
  same stack. After it the edges at `p` are those of index `≥ k`, `2 ≤ k < n`
  (`IsRimStack.exists_rotate_run`), and the merged polygon of the crossing points `0, …, k` is
  simple (`IsRimStack.isSimplePolygon_merged`).
* **The reduction** (`rimDiskFillingZero_of_stackRunThinFilling`). Given the thin filling of a stack
  with one run at the bottom (`StackRunThinFilling`), the capped stack over `[p₀, β]` with the
  filling of the merged polygon at the bottom (inside `E₀`, `prism_subset_of_subset_disk`) bounds a
  ball (`exists_stack_filling_of_run`); it lies in `S`, so it is `S`.

Main results:
* **`false_of_three_arcs_chartRim`**, **`IsRimStack.mem_segment_inter`**,
  **`IsRimStack.exit_unique`**, **`IsRimStack.exists_rotate_run`**,
  **`IsRimStack.isSimplePolygon_merged`**;
* **`StackRunThinFilling`**, `exists_stack_filling_of_run`, `stackRunThinFilling_of_succ_eq`,
  **`rimDiskFillingZero_of_stackRunThinFilling`**, **`ballFilling_three_of_saddleStackRunReduction`**.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology Metric

namespace FCT.Geometry

/-! ### Three arcs at a point of a circle -/

section ThreeArcs

/-- A set that is the union of compact preconnected sets containing a fixed nontrivial compact
preconnected one (an "arc" accumulating somewhere). -/
def IsArcUnion {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ C₀ ⊆ A, C₀.Nontrivial ∧ IsCompact C₀ ∧ IsPreconnected C₀ ∧
    ∀ y ∈ A, ∃ C ⊆ A, IsCompact C ∧ IsPreconnected C ∧ C₀ ⊆ C ∧ y ∈ C

theorem IsArcUnion.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A J : Set X}
    (hA : IsArcUnion A) (hAJ : A ⊆ J) {f : X → Y} (hf : ContinuousOn f J) (hinj : InjOn f J) :
    IsArcUnion (f '' A) := by
  obtain ⟨C₀, hC₀A, hn, hc, hp, hC⟩ := hA
  refine ⟨f '' C₀, image_mono hC₀A, hn.image (hinj.mono (hC₀A.trans hAJ)),
    hc.image_of_continuousOn (hf.mono (hC₀A.trans hAJ)),
    hp.image _ (hf.mono (hC₀A.trans hAJ)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨C, hCA, hCc, hCp, hC₀C, hyC⟩ := hC y hy
  exact ⟨f '' C, image_mono hCA, hCc.image_of_continuousOn (hf.mono (hCA.trans hAJ)),
    hCp.image _ (hf.mono (hCA.trans hAJ)), image_mono hC₀C, mem_image_of_mem f hyC⟩

/-- The parameter of a point of `squareLoop '' [a, b]` inside `(0, 8)` lies in `[a, b]`. -/
theorem mem_Icc_of_squareLoop_mem {a b t : ℝ} (ha : 0 < a) (hb : b < 8) (ht : t ∈ Ico (0 : ℝ) 8)
    (h : squareLoop t ∈ squareLoop '' Icc a b) : t ∈ Icc a b := by
  obtain ⟨s, hs, e⟩ := h
  have : s = t := injOn_squareLoop ⟨by linarith [hs.1], by linarith [hs.2]⟩ ht e
  exact this ▸ hs

/-- **Three disjoint arcs of the square boundary cannot all accumulate at the base point.** The
middle one of the three base arcs is trapped between the other two, so the whole arc union stays
in a compact arc missing the base point. -/
theorem false_of_three_arcs {B : Fin 3 → Set (Fin 2 → ℝ)} (hB : ∀ k, B k ⊆ diskBoundary 2)
    (h0 : ∀ k, squareLoop 0 ∉ B k) (hcl : ∀ k, squareLoop 0 ∈ closure (B k))
    (hdisj : ∀ k k', k ≠ k' → Disjoint (B k) (B k')) (hA : ∀ k, IsArcUnion (B k)) : False := by
  choose C₀ hC₀B hn hc hp hC using hA
  have harc : ∀ {C : Set (Fin 2 → ℝ)} (k : Fin 3), C ⊆ B k → IsCompact C → IsPreconnected C →
      C.Nontrivial → ∃ a b, 0 < a ∧ a < b ∧ b < 8 ∧ C = squareLoop '' Icc a b :=
    fun k hCB hCc hCp hCn => exists_eq_image_squareLoop_Icc (hCB.trans (hB k)) hCc hCp hCn
      fun h => h0 k (hCB h)
  choose a b ha hab hb hC₀ using fun k => harc k (hC₀B k) (hc k) (hp k) (hn k)
  -- the base arcs are disjoint intervals
  have hdisjI : ∀ k k', k ≠ k' → ∀ t ∈ Icc (a k) (b k), t ∉ Icc (a k') (b k') := by
    intro k k' hkk' t ht ht'
    have h1 : squareLoop t ∈ B k := hC₀B k (hC₀ k ▸ mem_image_of_mem _ ht)
    have h2 : squareLoop t ∈ B k' := hC₀B k' (hC₀ k' ▸ mem_image_of_mem _ ht')
    exact Set.disjoint_left.1 (hdisj k k' hkk') h1 h2
  have hlt : ∀ k k', k ≠ k' → a k < a k' → b k < a k' := fun k k' hkk' h => by
    by_contra hle
    push Not at hle
    exact hdisjI k k' hkk' (a k') ⟨h.le, hle⟩ ⟨le_rfl, (hab k').le⟩
  have hne : ∀ k k', k ≠ k' → a k ≠ a k' := fun k k' hkk' e =>
    hdisjI k k' hkk' (a k) ⟨le_rfl, (hab k).le⟩ ⟨e.ge, e ▸ (hab k').le⟩
  -- the middle arc is trapped
  have key : ∀ l m u : Fin 3, l ≠ m → m ≠ u → a l < a m → a m < a u → False := by
    intro l m u hlm hmu hl hu
    have hbl := hlt l m hlm hl
    have hbm := hlt m u hmu hu
    have hlu : l ≠ u := fun e => by subst e; exact lt_asymm hl hu
    have htrap : B m ⊆ squareLoop '' Icc (b l) (a u) := by
      intro y hy
      obtain ⟨C, hCB, hCc, hCp, hC₀C, hyC⟩ := hC m y hy
      obtain ⟨a', b', ha', hab', hb', hCeq⟩ := harc m hCB hCc hCp ((hn m).mono hC₀C)
      have hmem : ∀ t ∈ Icc (a m) (b m), t ∈ Icc a' b' := fun t ht =>
        mem_Icc_of_squareLoop_mem ha' hb' ⟨(ha m).le.trans ht.1, ht.2.trans_lt (hb m)⟩
          (hCeq ▸ hC₀C (hC₀ m ▸ mem_image_of_mem _ ht))
      have h1 := hmem (a m) ⟨le_rfl, (hab m).le⟩
      have h2 := hmem (b m) ⟨(hab m).le, le_rfl⟩
      have hsep : ∀ k, k ≠ m → ∀ t ∈ Icc (a k) (b k), t ∉ Icc a' b' := by
        intro k hk t ht ht'
        have e1 : squareLoop t ∈ B m := hCB (hCeq ▸ mem_image_of_mem _ ht')
        have e2 : squareLoop t ∈ B k := hC₀B k (hC₀ k ▸ mem_image_of_mem _ ht)
        exact Set.disjoint_left.1 (hdisj m k (Ne.symm hk)) e1 e2
      have ha'' : b l < a' := by
        by_contra hle
        push Not at hle
        exact hsep l hlm (b l) ⟨(hab l).le, le_rfl⟩ ⟨hle, by linarith [h1.2, hab m]⟩
      have hb'' : b' < a u := by
        by_contra hle
        push Not at hle
        exact hsep u (Ne.symm hmu) (a u) ⟨le_rfl, (hab u).le⟩ ⟨by linarith [h2.1, hab m], hle⟩
      rw [hCeq] at hyC
      obtain ⟨t, ht, rfl⟩ := hyC
      exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    have hQc : IsCompact (squareLoop '' Icc (b l) (a u)) :=
      isCompact_Icc.image_of_continuousOn
        (isPiecewiseAffineOn_squareLoop.isPLOn.continuousOn.mono fun t ht =>
          ⟨by linarith [ht.1, ha l, hab l], by linarith [ht.2, hb u, hab u]⟩)
    have := closure_minimal htrap hQc.isClosed (hcl m)
    obtain ⟨t, ht, e⟩ := this
    have : t = 0 := injOn_squareLoop ⟨by linarith [ht.1, ha l, hab l],
        by linarith [ht.2, hb u, hab u]⟩
      ⟨le_rfl, by norm_num⟩ e
    linarith [ht.1, ha l, hab l]
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have h12 := hne 1 2 (by decide)
  rcases lt_or_gt_of_ne h01 with c01 | c01 <;> rcases lt_or_gt_of_ne h02 with c02 | c02 <;>
    rcases lt_or_gt_of_ne h12 with c12 | c12
  · exact key 0 1 2 (by decide) (by decide) c01 c12
  · exact key 0 2 1 (by decide) (by decide) c02 c12
  · linarith
  · exact key 2 0 1 (by decide) (by decide) c02 c01
  · exact key 1 0 2 (by decide) (by decide) c01 c02
  · linarith
  · exact key 1 2 0 (by decide) (by decide) c12 c02
  · exact key 2 1 0 (by decide) (by decide) c12 c01

/-- **Three disjoint arcs on the rim of a disk cannot all accumulate at one rim point.** -/
theorem false_of_three_arcs_chartRim {D : Set (Fin 3 → ℝ)} (Ψ : PLHomeo D (closedDisk 2))
    {p : Fin 3 → ℝ} (hp : p ∈ chartRim Ψ) {A : Fin 3 → Set (Fin 3 → ℝ)}
    (hA : ∀ k, A k ⊆ chartRim Ψ) (hpA : ∀ k, p ∉ A k) (hcl : ∀ k, p ∈ closure (A k))
    (hdisj : ∀ k k', k ≠ k' → Disjoint (A k) (A k')) (harc : ∀ k, IsArcUnion (A k)) : False := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_plHomeo_diskBoundary_two_eq_squareLoop_zero
    ⟨(Ψ.homeo ⟨p, hp.1⟩ : Fin 2 → ℝ), hp.2⟩
  let G : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun x =>
    if h : x ∈ chartRim Ψ then (ρ.homeo ⟨(Ψ.homeo ⟨x, h.1⟩ : Fin 2 → ℝ), h.2⟩ : Fin 2 → ℝ) else 0
  have hG : ∀ x (h : x ∈ chartRim Ψ),
      G x = (ρ.homeo ⟨(Ψ.homeo ⟨x, h.1⟩ : Fin 2 → ℝ), h.2⟩ : Fin 2 → ℝ) := fun x h => by
    simp only [G, h, ↓reduceDIte]
  have hGc : ContinuousOn G (chartRim Ψ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (chartRim Ψ).domRestrict G = fun x : chartRim Ψ =>
        (ρ.homeo ⟨(Ψ.homeo ⟨x, x.2.1⟩ : Fin 2 → ℝ), x.2.2⟩ : Fin 2 → ℝ) := by
      funext x
      exact hG x x.2
    rw [this]
    refine continuous_subtypeVal.comp (ρ.homeo.continuous.comp ?_)
    exact (continuous_subtypeVal.comp (Ψ.homeo.continuous.comp
      (continuous_subtypeVal.subtype_mk _))).subtype_mk _
  have hGi : InjOn G (chartRim Ψ) := by
    intro x hx y hy e
    rw [hG x hx, hG y hy] at e
    have h1 := congrArg Subtype.val (ρ.homeo.injective (Subtype.ext e))
    have h2 := Ψ.homeo.injective (Subtype.ext h1)
    exact congrArg Subtype.val h2
  have hGp : G p = squareLoop 0 := by rw [hG p hp]; exact hρ
  refine false_of_three_arcs (B := fun k => G '' A k) ?_ ?_ ?_ ?_ fun k =>
    (harc k).image (hA k) hGc hGi
  · rintro k _ ⟨x, hx, rfl⟩
    rw [hG x (hA k hx)]
    exact Subtype.mem _
  · rintro k ⟨x, hx, e⟩
    exact hpA k (hGi (hA k hx) hp (e.trans hGp.symm) ▸ hx)
  · intro k
    rw [← hGp]
    exact ((hGc p hp).mono (hA k)).mem_closure_image (hcl k)
  · intro k k' hkk'
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact Set.disjoint_left.1 (hdisj k k' hkk') hx (hGi (hA k' hy) (hA k hx) e ▸ hy)

/-- A segment without one end is an arc union accumulating at that end. -/
theorem isArcUnion_segment_sdiff {m : ℕ} {p c : Fin m → ℝ} (hpc : p ≠ c) :
    IsArcUnion (segment ℝ p c \ {p}) ∧ p ∈ closure (segment ℝ p c \ {p}) := by
  have hcont : Continuous (AffineMap.lineMap p c : ℝ → Fin m → ℝ) := AffineMap.lineMap_continuous
  have hpiece : ∀ s : ℝ, 0 < s → AffineMap.lineMap p c '' Icc s 1 ⊆ segment ℝ p c \ {p} := by
    rintro s hs _ ⟨t, ht, rfl⟩
    refine ⟨by rw [segment_eq_image_lineMap]; exact ⟨t, ⟨hs.le.trans ht.1, ht.2⟩, rfl⟩, ?_⟩
    intro e
    have := (AffineMap.lineMap_eq_left_iff (k := ℝ)).1 e
    rcases this with h | h
    · exact hpc h
    · linarith [ht.1]
  refine ⟨⟨AffineMap.lineMap p c '' Icc (1 / 2) 1, hpiece _ (by norm_num), ?_,
    isCompact_Icc.image hcont, isPreconnected_Icc.image _ hcont.continuousOn, ?_⟩, ?_⟩
  · refine Set.Nontrivial.image (AffineMap.lineMap_injective ℝ hpc).injOn
      ⟨1 / 2, ⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  · rintro y ⟨hy, hyp⟩
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht.1 with e | e
      · exact absurd (show AffineMap.lineMap p c t ∈ ({p} : Set (Fin m → ℝ)) by
          rw [← e, AffineMap.lineMap_apply_zero]; exact mem_singleton _) hyp
      · exact e
    refine ⟨AffineMap.lineMap p c '' Icc (min t (1 / 2)) 1, hpiece _ (lt_min ht0 (by norm_num)),
      isCompact_Icc.image hcont, isPreconnected_Icc.image _ hcont.continuousOn,
      image_mono (Icc_subset_Icc (min_le_right _ _) le_rfl),
      mem_image_of_mem _ ⟨min_le_left _ _, ht.2⟩⟩
  · have h1 : openSegment ℝ p c ⊆ segment ℝ p c \ {p} := fun y hy =>
      ⟨openSegment_subset_segment ℝ p c hy, fun e => hpc ((left_mem_openSegment_iff).1 (e ▸ hy))⟩
    have h2 := closure_mono h1
    rw [closure_openSegment] at h2
    exact h2 (left_mem_segment ℝ p c)

end ThreeArcs

/-! ### Rotating a stack -/

section Rotate

theorem cycSucc_eq_mod {n i : ℕ} (hi : i < n) : cycSucc n i = (i + 1) % n := by
  unfold cycSucc
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [show i + 1 = n by omega, Nat.mod_self]

theorem cycSucc_add_mod {n i : ℕ} (hi : i < n) (r : ℕ) :
    (cycSucc n i + r) % n = cycSucc n ((i + r) % n) := by
  have hn : 0 < n := by omega
  rw [cycSucc_eq_mod hi, cycSucc_eq_mod (Nat.mod_lt _ hn), Nat.mod_add_mod, Nat.mod_add_mod,
    Nat.add_right_comm]

theorem eq_of_add_mod_eq {n i j r : ℕ} (hi : i < n) (hj : j < n) (h : (i + r) % n = (j + r) % n) :
    i = j := by
  have := Nat.ModEq.add_right_cancel' r h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- Rotating the indices of a stack rotates its polygons. -/
theorem stackPolygon_rotate (n r : ℕ) (P w : ℕ → Fin 2 → ℝ) (t : ℝ) :
    stackPolygon n (fun i => P ((i + r) % n)) (fun i => w ((i + r) % n)) t =
      (stackPolygon n P w t).rotate r := by
  apply List.ext_getElem
  · simp [stackPolygon]
  · intro i h1 h2
    simp [stackPolygon, List.getElem_rotate, stackVertex]

theorem polygonSet_stackPolygon_rotate (n r : ℕ) (P w : ℕ → Fin 2 → ℝ) (t : ℝ) :
    polygonSet (stackPolygon n (fun i => P ((i + r) % n)) (fun i => w ((i + r) % n)) t) =
      polygonSet (stackPolygon n P w t) := by
  rw [stackPolygon_rotate]
  exact (polygonSet_eq_of_isRotated ⟨r, rfl⟩).symm

theorem stackSide_rotate (n r : ℕ) (P w : ℕ → Fin 2 → ℝ) (a b : ℝ) :
    stackSide n (fun i => P ((i + r) % n)) (fun i => w ((i + r) % n)) a b = stackSide n P w a b := by
  ext x
  simp only [stackSide, mem_ofPred_eq, polygonSet_stackPolygon_rotate]

theorem stackLevel_rotate (n r : ℕ) (P w : ℕ → Fin 2 → ℝ) (t : ℝ) :
    stackLevel n (fun i => P ((i + r) % n)) (fun i => w ((i + r) % n)) t = stackLevel n P w t := by
  simp only [stackLevel, polygonSet_stackPolygon_rotate]

theorem IsCrossCycle.rotate {m : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}
    {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {a b : ℝ} {n : ℕ} {E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)}
    (hE : IsCrossCycle K ℓ a b n E) (r : ℕ) :
    IsCrossCycle K ℓ a b n (fun i => E ((i + r) % n)) where
  three_le := hE.three_le
  isCrossEdge i _ := hE.isCrossEdge _ (Nat.mod_lt _ (by have := hE.three_le; omega))
  injOn i hi j hj h := eq_of_add_mod_eq hi hj
    (hE.injOn _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h)
  adj i hi := by
    have := hE.adj _ (Nat.mod_lt (i + r) (by omega))
    simp only [cycSucc_add_mod hi r]
    exact this

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- **Rotating a rim stack**: the same stack, with the indices shifted cyclically. -/
theorem IsRimStack.rotate (h : IsRimStack K p b S 𝓔 n E β) (r : ℕ)
    (hrim : ∃ i < n, (E ((i + r) % n)).1 = p) :
    IsRimStack K p b S 𝓔 n (fun i => E ((i + r) % n)) β where
  cycle s hs := (h.cycle s hs).rotate r
  rim := hrim
  lt_top := h.lt_top
  top_lt := h.top_lt
  side := by
    change stackSide n (fun i => crossStackBase E ((i + r) % n))
      (fun i => crossStackDir E ((i + r) % n)) _ _ ⊆ S
    rw [stackSide_rotate]
    exact h.side
  top := by
    change stackLevel n (fun i => crossStackBase E ((i + r) % n))
      (fun i => crossStackDir E ((i + r) % n)) _ ⊆ _
    rw [stackLevel_rotate]
    exact h.top

end Rotate

/-! ### The segments of the bottom polygon -/

section BottomSegments

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- A point of a segment between two points on or below a level, lying on the level, is an end on
the level (when both ends are on the level they agree). -/
theorem eq_of_mem_segment_of_le {y z x : Fin 3 → ℝ} {r : ℝ} (hy : y 0 ≤ r) (hz : z 0 ≤ r)
    (hyz : y 0 = r → z 0 = r → y = z) (hx : x ∈ segment ℝ y z) (hx0 : x 0 = r) :
    (x = y ∧ y 0 = r) ∨ (x = z ∧ z 0 = r) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  have e : s * y 0 + t * z 0 = r := by simpa using hx0
  rcases eq_or_lt_of_le hs with hs0 | hs0
  · subst hs0
    have ht1 : t = 1 := by linarith
    subst ht1
    right
    refine ⟨by simp, by linarith⟩
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · subst ht0
    have hs1 : s = 1 := by linarith
    subst hs1
    left
    refine ⟨by simp, by linarith⟩
  have hy' : y 0 = r := by
    by_contra hne
    have h1 : 0 < s * (r - y 0) := mul_pos hs0 (by contrapose! hne; linarith)
    have h2 : 0 ≤ t * (r - z 0) := mul_nonneg ht (by linarith)
    have h3 : s * (r - y 0) + t * (r - z 0) = 0 := by linear_combination r * hst - e
    linarith
  have hz' : z 0 = r := by
    by_contra hne
    have h1 : 0 < t * (r - z 0) := mul_pos ht0 (by contrapose! hne; linarith)
    have h2 : 0 ≤ s * (r - y 0) := mul_nonneg hs (by linarith)
    have h3 : s * (r - y 0) + t * (r - z 0) = 0 := by linear_combination r * hst - e
    linarith
  have := hyz hy' hz'
  subst this
  left
  refine ⟨?_, hy'⟩
  rw [← add_smul, hst, one_smul]

/-- The vertices of the triangle of two consecutive edges of a rim stack are the ends of the two
edges. -/
theorem IsRimStack.mem_triangle (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ} (hi : i < n)
    {T : Finset (Fin 3 → ℝ)} (hT3 : T.card = 3) (h1 : (E i).1 ∈ T) (h2 : (E i).2 ∈ T)
    (h3 : (E (cycSucc n i)).1 ∈ T) (h4 : (E (cycSucc n i)).2 ∈ T) {y : Fin 3 → ℝ} (hy : y ∈ T) :
    y = (E i).1 ∨ y = (E i).2 ∨ y = (E (cycSucc n i)).1 ∨ y = (E (cycSucc n i)).2 := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hi' : cycSucc n i < n := cycSucc_lt hE.ne_zero
  have l1 := h.fst_le hi
  have l2 := h.snd_gt hi
  have l3 := h.fst_le hi'
  have l4 := h.snd_gt hi'
  have hpb : p 0 < b := h.lt_top.trans h.top_lt
  have hd : ∀ x y : Fin 3 → ℝ, x 0 < y 0 → x ≠ y := fun x y hxy e => by
    rw [e] at hxy; exact lt_irrefl _ hxy
  have hne := (hE.adj i hi).1
  rcases (hE.adj i hi).fst_eq_or_snd_eq h.top_lt.le (h.isCrossEdge hi) (h.isCrossEdge hi')
    with e | e
  · have e2 : (E i).2 ≠ (E (cycSucc n i)).2 := fun e2 => hne (Prod.ext e e2)
    have hsub : ({(E i).1, (E i).2, (E (cycSucc n i)).2} : Finset (Fin 3 → ℝ)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({(E i).1, (E i).2, (E (cycSucc n i)).2} : Finset (Fin 3 → ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hd _ _ (by linarith), hd _ _ (by linarith)⟩), Finset.card_pair e2]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hT3])
    rw [← heq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have e1 : (E i).1 ≠ (E (cycSucc n i)).1 := fun e1 => hne (Prod.ext e1 e)
    have hsub : ({(E i).1, (E (cycSucc n i)).1, (E i).2} : Finset (Fin 3 → ℝ)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({(E i).1, (E (cycSucc n i)).1, (E i).2} : Finset (Fin 3 → ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨e1, hd _ _ (by linarith)⟩), Finset.card_pair (hd _ _ (by linarith))]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hT3])
    rw [← heq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)

/-- **A point of a proper face of the triangle of two consecutive edges, at the level of `p`, is
one of the two bottom crossing points.** The face has at most two vertices among the ends of the
two edges; two lower ends meet the level only in `p`, two upper ends not at all, and a lower and an
upper end span one of the two edges (consecutive edges share an end). -/
theorem IsRimStack.eq_crossPoint_of_mem_convexHull (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) {i : ℕ} (hi : i < n)
    {F : Finset (Fin 3 → ℝ)} (hFK : F ∈ K.faces)
    (hF : ∀ y ∈ F, y = (E i).1 ∨ y = (E i).2 ∨ y = (E (cycSucc n i)).1 ∨ y = (E (cycSucc n i)).2)
    (hF2 : F.card ≤ 2) {x : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (F : Set (Fin 3 → ℝ)))
    (hx0 : x 0 = p 0) :
    x = crossPoint heightZero (p 0) (E i).1 (E i).2 ∨
      x = crossPoint heightZero (p 0) (E (cycSucc n i)).1 (E (cycSucc n i)).2 := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hi' : cycSucc n i < n := cycSucc_lt hE.ne_zero
  have hpb : p 0 < b := h.lt_top.trans h.top_lt
  set u := (E i).1
  set v := (E i).2
  set u' := (E (cycSucc n i)).1
  set v' := (E (cycSucc n i)).2
  have l1 : u 0 ≤ p 0 := h.fst_le hi
  have l2 : b < v 0 := h.snd_gt hi
  have l3 : u' 0 ≤ p 0 := h.fst_le hi'
  have l4 : b < v' 0 := h.snd_gt hi'
  have hlow : ∀ y, (y = u ∨ y = u') → y 0 = p 0 → y = p := by
    rintro y (rfl | rfl) hy0
    · rcases h.fst_eq_or_lt hv hi with e | e
      · exact e
      · linarith
    · rcases h.fst_eq_or_lt hv hi' with e | e
      · exact e
      · linarith
  have hcpu : ∀ {y z : Fin 3 → ℝ}, y 0 < p 0 → p 0 < z 0 → ∀ x ∈ segment ℝ y z, x 0 = p 0 →
      x = crossPoint heightZero (p 0) y z := fun hy hz x hx hx0 =>
    eq_crossPoint_of_mem_segment (ℓ := heightZero) hx hx0 (by
      simp only [heightZero_apply]; intro e; linarith)
  have hcp0 : ∀ {y z : Fin 3 → ℝ}, y 0 ≤ p 0 → p 0 < z 0 → ∀ x ∈ segment ℝ y z, x 0 = p 0 →
      x = crossPoint heightZero (p 0) y z := fun hy hz x hx hx0 =>
    eq_crossPoint_of_mem_segment (ℓ := heightZero) hx hx0 (by
      simp only [heightZero_apply]; intro e; linarith)
  -- the face lies in a segment
  obtain ⟨y, z, hyF, hzF, hFyz⟩ : ∃ y z, y ∈ F ∧ z ∈ F ∧ F ⊆ {y, z} := by
    have hFne : F.Nonempty := by
      by_contra hF0
      rw [Finset.not_nonempty_iff_eq_empty.1 hF0] at hx
      simp at hx
    obtain ⟨y, hy⟩ := hFne
    by_cases hF1 : F.card ≤ 1
    · refine ⟨y, y, hy, hy, fun w hw => ?_⟩
      have := Finset.card_le_one.1 hF1 w hw y hy
      simp [this]
    · obtain ⟨y', z', hyz, rfl⟩ := Finset.card_eq_two.1 (show F.card = 2 by omega)
      exact ⟨y', z', by simp, by simp, subset_rfl⟩
  have hxs : x ∈ segment ℝ y z := by
    have : convexHull ℝ (F : Set (Fin 3 → ℝ)) ⊆ segment ℝ y z := by
      rw [← convexHull_pair, ← Finset.coe_pair]
      exact convexHull_mono (Finset.coe_subset.2 hFyz)
    exact this hx
  have hyc := hF y hyF
  have hzc := hF z hzF
  -- the lower-upper case
  have hmixed : ∀ {y z : Fin 3 → ℝ}, (y = u ∨ y = u') → (z = v ∨ z = v') → x ∈ segment ℝ y z →
      x = crossPoint heightZero (p 0) u v ∨ x = crossPoint heightZero (p 0) u' v' := by
    rintro y z hy hz hx
    have hc := (hE.adj i hi).fst_eq_or_snd_eq h.top_lt.le (h.isCrossEdge hi) (h.isCrossEdge hi')
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact Or.inl (hcp0 l1 (by linarith) x hx hx0)
    · rcases hc with e | e
      · rw [show u = u' from e] at hx ⊢
        exact Or.inr (hcp0 l3 (by linarith) x hx hx0)
      · rw [← show v = v' from e] at hx
        exact Or.inl (hcp0 l1 (by linarith) x hx hx0)
    · rcases hc with e | e
      · rw [← show u = u' from e] at hx
        exact Or.inl (hcp0 l1 (by linarith) x hx hx0)
      · rw [show v = v' from e] at hx
        exact Or.inr (hcp0 l3 (by linarith) x hx hx0)
    · exact Or.inr (hcp0 l3 (by linarith) x hx hx0)
  have hlowlow : (y = u ∨ y = u') → (z = u ∨ z = u') →
      x = crossPoint heightZero (p 0) u v ∨ x = crossPoint heightZero (p 0) u' v' := by
    intro hy hz
    have hy0 : y 0 ≤ p 0 := by rcases hy with rfl | rfl <;> assumption
    have hz0 : z 0 ≤ p 0 := by rcases hz with rfl | rfl <;> assumption
    have hcases := eq_of_mem_segment_of_le hy0 hz0
      (fun e1 e2 => (hlow y hy e1).trans (hlow z hz e2).symm) hxs hx0
    have key : ∀ w, (w = u ∨ w = u') → x = w → w 0 = p 0 →
        x = crossPoint heightZero (p 0) u v ∨ x = crossPoint heightZero (p 0) u' v' := by
      rintro w (rfl | rfl) hxw hw0
      · left
        rw [crossPoint_bottom_of_fst_eq (hlow _ (Or.inl rfl) hw0), hxw, hlow _ (Or.inl rfl) hw0]
      · right
        rw [crossPoint_bottom_of_fst_eq (hlow _ (Or.inr rfl) hw0), hxw, hlow _ (Or.inr rfl) hw0]
    rcases hcases with ⟨hxy, hy0'⟩ | ⟨hxz, hz0'⟩
    · exact key y hy hxy hy0'
    · exact key z hz hxz hz0'
  have hhigh : ∀ w, (w = v ∨ w = v') → p 0 < w 0 := by
    rintro w (rfl | rfl) <;> linarith
  have hcl : ∀ w, (w = u ∨ w = v ∨ w = u' ∨ w = v') → (w = u ∨ w = u') ∨ (w = v ∨ w = v') := by
    rintro w (hw | hw | hw | hw)
    · exact Or.inl (Or.inl hw)
    · exact Or.inr (Or.inl hw)
    · exact Or.inl (Or.inr hw)
    · exact Or.inr (Or.inr hw)
  rcases hcl y hyc with hy | hy <;> rcases hcl z hzc with hz | hz
  · exact hlowlow hy hz
  · exact hmixed hy hz hxs
  · exact hmixed hz hy (segment_symm ℝ y z ▸ hxs)
  · exfalso
    have h1 := hhigh y hy
    have h2 := hhigh z hz
    have := (convex_halfSpace_gt heightZero.isLinear (p 0)).segment_subset
      (show heightZero y > p 0 from h1) (show heightZero z > p 0 from h2) hxs
    have e : heightZero x = x 0 := rfl
    change p 0 < heightZero x at this
    linarith

/-- A crossing edge with both ends on the triangle of two consecutive edges of a rim stack is one
of the two edges. -/
theorem IsRimStack.eq_or_eq_of_mem_triangle (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ}
    (hi : i < n) {T : Finset (Fin 3 → ℝ)} (hT3 : T.card = 3) (h1 : (E i).1 ∈ T) (h2 : (E i).2 ∈ T)
    (h3 : (E (cycSucc n i)).1 ∈ T) (h4 : (E (cycSucc n i)).2 ∈ T)
    {e : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (he : IsCrossEdge K heightZero β b e) (he1 : e.1 ∈ T)
    (he2 : e.2 ∈ T) : e = E i ∨ e = E (cycSucc n i) := by
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hi' : cycSucc n i < n := cycSucc_lt hE.ne_zero
  have l1 := h.fst_le hi
  have l2 := h.snd_gt hi
  have l3 := h.fst_le hi'
  have l4 := h.snd_gt hi'
  have hpb : p 0 < b := h.lt_top.trans h.top_lt
  have k1 : e.1 0 < β := he.2.1
  have k2 : b < e.2 0 := he.2.2
  have hβ := h.top_lt
  have hu : e.1 = (E i).1 ∨ e.1 = (E (cycSucc n i)).1 := by
    rcases h.mem_triangle hi hT3 h1 h2 h3 h4 he1 with e' | e' | e' | e'
    · exact Or.inl e'
    · rw [e'] at k1; linarith
    · exact Or.inr e'
    · rw [e'] at k1; linarith
  have hw : e.2 = (E i).2 ∨ e.2 = (E (cycSucc n i)).2 := by
    rcases h.mem_triangle hi hT3 h1 h2 h3 h4 he2 with e' | e' | e' | e'
    · rw [e'] at k2; linarith
    · exact Or.inl e'
    · rw [e'] at k2; linarith
    · exact Or.inr e'
  have hc := (hE.adj i hi).fst_eq_or_snd_eq h.top_lt.le (h.isCrossEdge hi) (h.isCrossEdge hi')
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact Or.inl (Prod.ext hu hw)
  · rcases hc with c | c
    · exact Or.inr (Prod.ext (hu.trans c) hw)
    · exact Or.inl (Prod.ext hu (hw.trans c.symm))
  · rcases hc with c | c
    · exact Or.inl (Prod.ext (hu.trans c.symm) hw)
    · exact Or.inr (Prod.ext hu (hw.trans c))
  · exact Or.inr (Prod.ext hu hw)

/-- **Two segments of the bottom polygon of a rim stack meet only in common ends.** The triangles of
the two segments are different (a triangle has only two edges crossing a level), so they meet in a
proper face, whose points at the level of `p` are bottom crossing points of both segments. -/
theorem IsRimStack.mem_segment_inter (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) {i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {x : Fin 3 → ℝ}
    (hxi : x ∈ segment ℝ (crossPoint heightZero (p 0) (E i).1 (E i).2)
      (crossPoint heightZero (p 0) (E (cycSucc n i)).1 (E (cycSucc n i)).2))
    (hxj : x ∈ segment ℝ (crossPoint heightZero (p 0) (E j).1 (E j).2)
      (crossPoint heightZero (p 0) (E (cycSucc n j)).1 (E (cycSucc n j)).2)) :
    (x = crossPoint heightZero (p 0) (E i).1 (E i).2 ∨
      x = crossPoint heightZero (p 0) (E (cycSucc n i)).1 (E (cycSucc n i)).2) ∧
    (x = crossPoint heightZero (p 0) (E j).1 (E j).2 ∨
      x = crossPoint heightZero (p 0) (E (cycSucc n j)).1 (E (cycSucc n j)).2) := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn := hE.ne_zero
  have hsucc : ∀ i < n, cycSucc n i < n := fun i _ => cycSucc_lt hn
  choose! T hTK hT3 h1 h2 h3 h4 using fun i (hi : i < n) => (hE.adj i hi).2
  have hσT : ∀ i < n, segment ℝ (crossPoint heightZero (p 0) (E i).1 (E i).2)
      (crossPoint heightZero (p 0) (E (cycSucc n i)).1 (E (cycSucc n i)).2) ⊆
        convexHull ℝ (T i : Set (Fin 3 → ℝ)) := fun i hi =>
    (convex_convexHull ℝ _).segment_subset
      (segment_subset_convexHull (h1 i hi) (h2 i hi) (h.crossPoint_mem_segment hi))
      (segment_subset_convexHull (h3 i hi) (h4 i hi) (h.crossPoint_mem_segment (hsucc i hi)))
  have hx0 : x 0 = p 0 := (convex_hyperplane heightZero.isLinear (p 0)).segment_subset
    (h.crossPoint_bottom_apply hi) (h.crossPoint_bottom_apply (hsucc i hi)) hxi
  -- the two triangles are different
  have hTne : T i ≠ T j := by
    intro hT
    have hj1 := h.eq_or_eq_of_mem_triangle hi (hT3 i hi) (h1 i hi) (h2 i hi) (h3 i hi) (h4 i hi)
      (h.isCrossEdge hj) (hT ▸ h1 j hj) (hT ▸ h2 j hj)
    have hj2 := h.eq_or_eq_of_mem_triangle hi (hT3 i hi) (h1 i hi) (h2 i hi) (h3 i hi) (h4 i hi)
      (h.isCrossEdge (hsucc j hj)) (hT ▸ h3 j hj) (hT ▸ h4 j hj)
    rcases hj1 with e | e
    · exact hij (hE.injOn _ hj _ hi e).symm
    have hji : j = cycSucc n i := hE.injOn _ hj _ (hsucc i hi) e
    rcases hj2 with e' | e'
    · exact not_cycSucc_cycSucc_eq hE.three_le hi hj hji.symm
        (hE.injOn _ (hsucc j hj) _ hi e')
    · exact (hE.adj j hj).1 (e'.trans e.symm).symm
  have hxF : x ∈ convexHull ℝ ((T i ∩ T j : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [Finset.coe_inter, ← Geometry.SimplicialComplex.convexHull_inter_convexHull
      (hTK i hi) (hTK j hj)]
    exact ⟨hσT i hi hxi, hσT j hj hxj⟩
  have hFne : (T i ∩ T j).Nonempty := by
    by_contra hF0
    rw [Finset.not_nonempty_iff_eq_empty.1 hF0] at hxF
    simp at hxF
  have hFK : T i ∩ T j ∈ K.faces := K.down_closed (hTK i hi) Finset.inter_subset_left hFne
  have hcard : ∀ {A B : Finset (Fin 3 → ℝ)}, A.card = 3 → B.card = 3 → A ≠ B → (A ∩ B).card ≤ 2 :=
    fun {A B} hA hB hAB => by
      by_contra hc
      have hle : A.card ≤ (A ∩ B).card := by omega
      have hAB' : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
      have hBA : B ∩ A = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [Finset.inter_comm]; omega)
      exact hAB (hAB'.symm.trans (Finset.inter_comm A B ▸ hBA))
  have hF2 := hcard (hT3 i hi) (hT3 j hj) hTne
  refine ⟨h.eq_crossPoint_of_mem_convexHull hv hap hi hFK (fun y hy =>
      h.mem_triangle hi (hT3 i hi) (h1 i hi) (h2 i hi) (h3 i hi) (h4 i hi)
        (Finset.mem_inter.1 hy).1) hF2 hxF hx0,
    h.eq_crossPoint_of_mem_convexHull hv hap hj hFK (fun y hy =>
      h.mem_triangle hj (hT3 j hj) (h1 j hj) (h2 j hj) (h3 j hj) (h4 j hj)
        (Finset.mem_inter.1 hy).2) hF2 hxF hx0⟩

/-- **The bottom crossing points of the edges not at `p` are distinct**: two different edges meet in
at most a vertex, and no vertex but `p` is on the level of `p`. -/
theorem IsRimStack.crossPoint_bottom_inj (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) {i j : ℕ} (hi : i < n)
    (hj : j < n) (hPi : (E i).1 ≠ p)
    (he : crossPoint heightZero (p 0) (E i).1 (E i).2 = crossPoint heightZero (p 0) (E j).1 (E j).2) :
    i = j := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hpb : p 0 < b := h.lt_top.trans h.top_lt
  have hFi := (h.isCrossEdge hi).1
  have hFj := (h.isCrossEdge hj).1
  set x := crossPoint heightZero (p 0) (E i).1 (E i).2
  have hx0 : x 0 = p 0 := h.crossPoint_bottom_apply hi
  have hxi : x ∈ convexHull ℝ (({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [Finset.coe_pair, convexHull_pair]; exact h.crossPoint_mem_segment hi
  have hxj : x ∈ convexHull ℝ (({(E j).1, (E j).2} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [Finset.coe_pair, convexHull_pair, he]; exact h.crossPoint_mem_segment hj
  have hx := (Geometry.SimplicialComplex.convexHull_inter_convexHull hFi hFj).subset ⟨hxi, hxj⟩
  rw [← Finset.coe_inter] at hx
  have l1 := h.fst_le hi
  have l2 := h.snd_gt hi
  have l3 := h.fst_le hj
  have l4 := h.snd_gt hj
  by_cases hF : ({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) = {(E j).1, (E j).2}
  · refine hE.injOn _ hi _ hj (Prod.ext ?_ ?_)
    · have : (E i).1 ∈ ({(E j).1, (E j).2} : Finset (Fin 3 → ℝ)) := hF ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e
      · exact e
      · rw [e] at l1; linarith
    · have : (E i).2 ∈ ({(E j).1, (E j).2} : Finset (Fin 3 → ℝ)) := hF ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e
      · rw [e] at l2; linarith
      · exact e
  · exfalso
    have hne : (E i).1 ≠ (E i).2 := fun e => by rw [e] at l1; linarith
    have hcard : (({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) ∩ {(E j).1, (E j).2}).card ≤ 1 := by
      by_contra hc
      have h2 : ({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)).card ≤
          (({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) ∩ {(E j).1, (E j).2}).card := by
        rw [Finset.card_pair hne]; omega
      have h3 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h2
      have hsub : ({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) ⊆ {(E j).1, (E j).2} :=
        h3 ▸ Finset.inter_subset_right
      have hne' : (E j).1 ≠ (E j).2 := fun e => by rw [e] at l3; linarith
      exact hF (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne,
        Finset.card_pair hne']))
    obtain ⟨w, hw⟩ : ∃ w, (({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) ∩ {(E j).1, (E j).2}) ⊆ {w} := by
      rcases Finset.card_le_one_iff_subset_singleton.1 hcard with ⟨w, hw⟩
      exact ⟨w, hw⟩
    have hxw : x = w := by
      have := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hw) hx
      rw [Finset.coe_singleton, convexHull_singleton] at this
      exact this
    have hwF : w ∈ ({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) := by
      have hne0 : (({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) ∩ {(E j).1, (E j).2}).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty.1 h0] at hx
        simp at hx
      obtain ⟨y, hy⟩ := hne0
      have := Finset.mem_singleton.1 (hw hy)
      exact this ▸ (Finset.mem_inter.1 hy).1
    have hwK : w ∈ K.vertices := K.down_closed hFi (Finset.singleton_subset_iff.2 hwF) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
    have hwp : w ≠ p := by
      rcases hwF with e | e
      · rw [e]; exact hPi
      · intro e'; rw [← e', e] at hpb; linarith
    exact hv w hwK hwp ⟨by rw [← hxw, hx0]; exact hap.le, by rw [← hxw, hx0]; exact hpb.le⟩

theorem cycSucc_injOn {n i j : ℕ} (hi : i < n) (hj : j < n) (h : cycSucc n i = cycSucc n j) :
    i = j := by
  unfold cycSucc at h; split_ifs at h <;> omega

/-- The segments of the bottom polygon of a rim stack lie in the bottom polygon. -/
theorem IsRimStack.segment_subset_stackLevel (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ}
    (hi : i < n) :
    segment ℝ (crossPoint heightZero (p 0) (E i).1 (E i).2)
      (crossPoint heightZero (p 0) (E (cycSucc n i)).1 (E (cycSucc n i)).2) ⊆
      stackLevel n (crossStackBase E) (crossStackDir E) (p 0) := by
  rw [h.stackLevel_bottom_eq]
  exact subset_biUnion_of_mem (u := fun i => segment ℝ (crossPoint heightZero (p 0) (E i).1 (E i).2)
    (crossPoint heightZero (p 0) (E (cycSucc n i)).1 (E (cycSucc n i)).2)) (Finset.mem_range.2 hi)

/-- **The edges at `p` form one run** (step (c) of the rim-stack case): there is only one index
where the cycle leaves `p`. Two exits and an entry would give three segments of the bottom polygon
from `p`, meeting only in `p`, on the rim of the cap, a PL circle (`false_of_three_arcs_chartRim`).
-/
theorem IsRimStack.exit_unique (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) (hpK : p ∈ K.vertices)
    {E₀ : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E₀ (closedDisk 2))
    (hR : stackLevel n (crossStackBase E) (crossStackDir E) (p 0) ⊆ chartRim Ψ) {i i' : ℕ}
    (hi : i < n) (hi' : i' < n) (hPi : (E i).1 = p) (hPi1 : (E (cycSucc n i)).1 ≠ p)
    (hPi' : (E i').1 = p) (hPi'1 : (E (cycSucc n i')).1 ≠ p) : i = i' := by
  by_contra hii'
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn := hE.ne_zero
  have hsucc : ∀ i < n, cycSucc n i < n := fun i _ => cycSucc_lt hn
  set cp : ℕ → Fin 3 → ℝ := fun i => crossPoint heightZero (p 0) (E i).1 (E i).2 with hcp
  -- an entry
  obtain ⟨j, hj, hPj, hPj1⟩ := exists_cycSucc_of_exists (P := fun j => (E j).1 ≠ p)
    ⟨_, hsucc i hi, hPi1⟩ ⟨i, hi, not_not.2 hPi⟩
  simp only [not_not] at hPj1
  have hij : i ≠ j := fun e => hPj (e ▸ hPi)
  have hi'j : i' ≠ j := fun e => hPj (e ▸ hPi')
  have hcpi : cp i = p := crossPoint_bottom_of_fst_eq hPi
  have hcpi' : cp i' = p := crossPoint_bottom_of_fst_eq hPi'
  have hcpj1 : cp (cycSucc n j) = p := crossPoint_bottom_of_fst_eq hPj1
  have hc0 : cp (cycSucc n i) ≠ p := h.crossPoint_bottom_ne hpK (hsucc i hi) hPi1
  have hc1 : cp (cycSucc n i') ≠ p := h.crossPoint_bottom_ne hpK (hsucc i' hi') hPi'1
  have hc2 : cp j ≠ p := h.crossPoint_bottom_ne hpK hj hPj
  have hp : p ∈ chartRim Ψ := hR h.mem_stackLevel
  -- the three segments from `p`
  have hs0 : segment ℝ p (cp (cycSucc n i)) ⊆ chartRim Ψ := by
    rw [← hcpi]; exact (h.segment_subset_stackLevel hi).trans hR
  have hs1 : segment ℝ p (cp (cycSucc n i')) ⊆ chartRim Ψ := by
    rw [← hcpi']; exact (h.segment_subset_stackLevel hi').trans hR
  have hs2 : segment ℝ p (cp j) ⊆ chartRim Ψ := by
    rw [segment_symm, ← hcpj1]; exact (h.segment_subset_stackLevel hj).trans hR
  let c : Fin 3 → Fin 3 → ℝ := ![cp (cycSucc n i), cp (cycSucc n i'), cp j]
  have hc : ∀ k, p ≠ c k := by
    intro k; fin_cases k
    · exact hc0.symm
    · exact hc1.symm
    · exact hc2.symm
  have hsub : ∀ k, segment ℝ p (c k) ⊆ chartRim Ψ := by
    intro k; fin_cases k
    · exact hs0
    · exact hs1
    · exact hs2
  -- disjointness off `p`
  have hmem : ∀ {k l : ℕ}, k < n → l < n → k ≠ l → ∀ {x}, x ∈ segment ℝ (cp k) (cp (cycSucc n k)) →
      x ∈ segment ℝ (cp l) (cp (cycSucc n l)) →
      (x = cp k ∨ x = cp (cycSucc n k)) ∧ (x = cp l ∨ x = cp (cycSucc n l)) :=
    fun hk hl hkl _ hx hx' => h.mem_segment_inter hv hap hk hl hkl hx hx'
  have hd01 : Disjoint (segment ℝ p (c 0) \ {p}) (segment ℝ p (c 1) \ {p}) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx, hxp⟩ ⟨hx', -⟩
    have hxp' : x ≠ p := hxp
    obtain ⟨h1, h2⟩ := hmem hi hi' hii' (by rw [hcpi]; exact hx) (by rw [hcpi']; exact hx')
    rw [hcpi] at h1; rw [hcpi'] at h2
    have e1 := h1.resolve_left hxp'
    have e2 := h2.resolve_left hxp'
    exact hii' (cycSucc_injOn hi hi' (h.crossPoint_bottom_inj hv hap (hsucc i hi) (hsucc i' hi')
      hPi1 (e1.symm.trans e2)))
  have hdj : ∀ {k : ℕ}, k < n → (E k).1 = p → (E (cycSucc n k)).1 ≠ p → k ≠ j →
      Disjoint (segment ℝ p (cp (cycSucc n k)) \ {p}) (segment ℝ p (cp j) \ {p}) := by
    intro k hk hPk hPk1 hkj
    rw [Set.disjoint_left]
    rintro x ⟨hx, hxp⟩ ⟨hx', -⟩
    have hxp' : x ≠ p := hxp
    have hcpk : cp k = p := crossPoint_bottom_of_fst_eq hPk
    obtain ⟨h1, h2⟩ := hmem hk hj hkj (by rw [hcpk]; exact hx)
      (by rw [hcpj1, segment_symm]; exact hx')
    rw [hcpk] at h1; rw [hcpj1] at h2
    have e1 := h1.resolve_left hxp'
    have e2 := h2.resolve_right hxp'
    have hkj' : cycSucc n k = j := h.crossPoint_bottom_inj hv hap (hsucc k hk) hj hPk1
      (e1.symm.trans e2)
    exact h.fst_ne_of_fst_eq_of_fst_ne hk hPk hPk1 (hkj' ▸ hPj1)
  have hd02 := hdj hi hPi hPi1 hij
  have hd12 := hdj hi' hPi' hPi'1 hi'j
  refine false_of_three_arcs_chartRim Ψ hp (A := fun k => segment ℝ p (c k) \ {p})
    (fun k => sdiff_subset.trans (hsub k)) (fun k hk => hk.2 rfl)
    (fun k => (isArcUnion_segment_sdiff (hc k)).2) ?_ (fun k => (isArcUnion_segment_sdiff (hc k)).1)
  intro k l hkl
  fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hkl
    | exact hd01
    | exact hd01.symm
    | exact hd02
    | exact hd02.symm
    | exact hd12
    | exact hd12.symm

end BottomSegments

/-! ### The run at the end, and the merged bottom polygon -/

section Run

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- **The run of edges at `p` can be moved to the end**: after a cyclic rotation of the indices,
the edges at `p` are exactly those with index `≥ k`, for some `2 ≤ k < n`. -/
theorem IsRimStack.exists_rotate_run (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) (hpK : p ∈ K.vertices)
    {E₀ : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E₀ (closedDisk 2))
    (hR : stackLevel n (crossStackBase E) (crossStackDir E) (p 0) ⊆ chartRim Ψ)
    (hII : ∃ j < n, (E j).1 ≠ p) :
    ∃ r k, 2 ≤ k ∧ k < n ∧ IsRimStack K p b S 𝓔 n (fun i => E ((i + r) % n)) β ∧
      ∀ i < n, ((E ((i + r) % n)).1 = p ↔ k ≤ i) := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn3 := hE.three_le
  have hn : 0 < n := by omega
  obtain ⟨i₀, hi₀, hPi₀⟩ := h.rim
  obtain ⟨e, he, hPe, hPe1⟩ := exists_cycSucc_of_exists (P := fun j => (E j).1 = p)
    ⟨i₀, hi₀, hPi₀⟩ hII
  set r := cycSucc n e with hr
  have hrn : r < n := cycSucc_lt (by omega)
  have hlast : (n - 1 + r) % n = e := by
    rw [hr, cycSucc_eq_mod he, Nat.add_mod_mod, show n - 1 + (e + 1) = e + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt he]
  have hfirst : (0 + r) % n = cycSucc n e := by rw [zero_add, Nat.mod_eq_of_lt hrn]
  have h' := h.rotate r ⟨n - 1, by omega, by rw [hlast]; exact hPe⟩
  set P : ℕ → Prop := fun i => (E ((i + r) % n)).1 = p with hP
  -- the only exit of the rotated cycle is `n - 1`
  have hexit : ∀ i < n, P i → ¬ P (cycSucc n i) → i = n - 1 := by
    intro i hi hPi hPi1
    have hPi1' : (E (cycSucc n ((i + r) % n))).1 ≠ p := by
      rw [← cycSucc_add_mod hi]; exact hPi1
    have := h.exit_unique hv hap hpK Ψ hR (Nat.mod_lt _ hn) he hPi hPi1' hPe hPe1
    exact eq_of_add_mod_eq hi (by omega) (this.trans hlast.symm)
  have hPlast : P (n - 1) := by simp only [hP, hlast]; exact hPe
  have hP0 : ¬ P 0 := by simp only [hP, hfirst]; exact hPe1
  have hex : ∃ i, P i := ⟨n - 1, hPlast⟩
  set k := Nat.find hex with hk
  have hPk : P k := Nat.find_spec hex
  have hkmin : ∀ i < k, ¬ P i := fun i hi => Nat.find_min hex hi
  have hkn : k ≤ n - 1 := Nat.find_min' hex hPlast
  have hup : ∀ d, k + d < n → P (k + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hPk
    | succ d ih =>
      intro hd
      by_contra hc
      have hsucc : cycSucc n (k + d) = k + (d + 1) := by
        simp [cycSucc, add_assoc, hd]
      have := hexit (k + d) (by omega) (ih (by omega)) (by rw [hsucc]; exact hc)
      omega
  have hiff : ∀ i < n, (P i ↔ k ≤ i) := by
    intro i hi
    constructor
    · intro hPi
      by_contra hlt
      exact hkmin i (by omega) hPi
    · intro hki
      have := hup (i - k) (by omega)
      rwa [show k + (i - k) = i by omega] at this
  have hk0 : k ≠ 0 := fun e => hP0 (e ▸ hPk)
  have hk1 : k ≠ 1 := by
    intro e1
    have hc0 : cycSucc n (n - 1) = 0 := by simp [cycSucc, show ¬ (n - 1 + 1 < n) by omega]
    have hc1 : cycSucc n 0 = 1 := by simp [cycSucc, show 0 + 1 < n by omega]
    have := h'.fst_ne_of_fst_eq_of_fst_ne (i := n - 1) (by omega) hPlast
      (by rw [hc0]; exact hP0)
    rw [hc0, hc1] at this
    exact this ((hiff 1 (by omega)).2 (by omega))
  exact ⟨r, k, by omega, by omega, h', hiff⟩

/-- **The merged bottom polygon is simple.** With the edges at `p` exactly those of index `≥ k`, the
bottom crossing points of the edges `0, …, k` (the last one is `p`) form a simple polygon: its
points are distinct, and its segments are segments of the bottom polygon with different indices,
which meet only in common ends (`IsRimStack.mem_segment_inter`). -/
theorem IsRimStack.isSimplePolygon_merged (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) (hpK : p ∈ K.vertices)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) (hrun : ∀ i < n, ((E i).1 = p ↔ k ≤ i)) :
    IsSimplePolygon (stackPolygon (k + 1) (crossStackBase E) (crossStackDir E) (p 0)) := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn0 := hE.ne_zero
  set cp : ℕ → Fin 3 → ℝ := fun i => crossPoint heightZero (p 0) (E i).1 (E i).2 with hcp
  have hcpk : ∀ i, k ≤ i → i < n → cp i = p := fun i hki hi =>
    crossPoint_bottom_of_fst_eq ((hrun i hi).2 hki)
  have hcpne : ∀ i < k, cp i ≠ p := fun i hi =>
    h.crossPoint_bottom_ne hpK (by omega) fun e => by have := (hrun i (by omega)).1 e; omega
  set ι : ℕ → ℕ := fun i => if i < k then i else n - 1 with hι
  have hιn : ∀ i < k + 1, ι i < n := fun i hi => by simp only [hι]; split_ifs <;> omega
  have hι1 : ∀ i < k + 1, cp i = cp (ι i) := by
    intro i hi
    simp only [hι]
    split_ifs with h1
    · rfl
    · rw [hcpk i (by omega) (by omega), hcpk (n - 1) (by omega) (by omega)]
  have hι2 : ∀ i < k + 1, cp (cycSucc (k + 1) i) = cp (cycSucc n (ι i)) := by
    intro i hi
    simp only [hι]
    split_ifs with h1
    · simp [cycSucc, show i + 1 < k + 1 by omega, show i + 1 < n by omega]
    · simp [cycSucc, show ¬ (i + 1 < k + 1) by omega, show ¬ (n - 1 + 1 < n) by omega]
  have hιinj : ∀ i < k + 1, ∀ j < k + 1, ι i = ι j → i = j := by
    intro i hi j hj e
    simp only [hι] at e
    split_ifs at e <;> omega
  have hlevel : ∀ x ∈ polygonSet (crossPolygon heightZero (k + 1) E (p 0)), x 0 = p 0 := by
    intro x hx
    rw [crossPolygon, polygonSet_map_range _ (by omega)] at hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    have hi' := Finset.mem_range.1 hi
    have hci : (crossPoint heightZero (p 0) (E i).1 (E i).2) 0 = p 0 :=
      h.crossPoint_bottom_apply (by omega)
    have hci' : (crossPoint heightZero (p 0) (E (cycSucc (k + 1) i)).1
        (E (cycSucc (k + 1) i)).2) 0 = p 0 :=
      h.crossPoint_bottom_apply (by have := cycSucc_lt (n := k + 1) (i := i) (by omega); omega)
    exact (convex_hyperplane heightZero.isLinear (p 0)).segment_subset hci hci' hx
  have hsimple : IsSimplePolygon (crossPolygon heightZero (k + 1) E (p 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [crossPolygon]; omega
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj e
      have hi' := List.mem_range.1 hi
      have hj' := List.mem_range.1 hj
      change cp i = cp j at e
      by_cases hik : i < k <;> by_cases hjk : j < k
      · exact h.crossPoint_bottom_inj hv hap (by omega) (by omega)
          (fun e' => by have := (hrun i (by omega)).1 e'; omega) e
      · exact absurd (e.trans (hcpk j (by omega) (by omega))) (hcpne i hik)
      · exact absurd (e.symm.trans (hcpk i (by omega) (by omega))) (hcpne j hjk)
      · omega
    · rintro e he f hf hef x ⟨hxe, hxf⟩
      obtain ⟨i, hi, rfl⟩ := (mem_cycleEdges_map_range (by omega)).1 he
      obtain ⟨j, hj, rfl⟩ := (mem_cycleEdges_map_range (by omega)).1 hf
      have hij : i ≠ j := fun e => hef (by rw [e])
      change x ∈ segment ℝ (cp i) (cp (cycSucc (k + 1) i)) at hxe
      change x ∈ segment ℝ (cp j) (cp (cycSucc (k + 1) j)) at hxf
      rw [hι1 i hi, hι2 i hi] at hxe
      rw [hι1 j hj, hι2 j hj] at hxf
      obtain ⟨h1, h2⟩ := h.mem_segment_inter hv hap (hιn i hi) (hιn j hj)
        (fun e => hij (hιinj i hi j hj e)) hxe hxf
      change x ∈ ({cp i, cp (cycSucc (k + 1) i)} : Set _) ∩ {cp j, cp (cycSucc (k + 1) j)}
      rw [hι1 i hi, hι2 i hi, hι1 j hj, hι2 j hj]
      exact ⟨h1, h2⟩
  rw [stackPolygon_crossStack]
  exact hsimple.map_of_injOn _ fun x hx y hy hxy =>
    eq_of_tail_eq (hlevel x hx) (hlevel y hy) hxy

/-- The merged bottom polygon lies in the bottom polygon. -/
theorem IsRimStack.polygonSet_merged_subset (h : IsRimStack K p b S 𝓔 n E β) {k : ℕ}
    (hkn : k < n) (hrun : ∀ i < n, ((E i).1 = p ↔ k ≤ i)) :
    polygonSet (stackPolygon (k + 1) (crossStackBase E) (crossStackDir E) (p 0)) ⊆
      polygonSet (stackPolygon n (crossStackBase E) (crossStackDir E) (p 0)) := by
  have hn0 := (h.cycle β ⟨h.lt_top, h.top_lt.le⟩).ne_zero
  rw [stackPolygon, stackPolygon, polygonSet_map_range _ (by omega),
    polygonSet_map_range _ hn0]
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
  have hi' := Finset.mem_range.1 hi
  by_cases hik : i < k
  · refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩
    simpa [cycSucc, show i + 1 < k + 1 by omega, show i + 1 < n by omega] using hx
  · refine mem_iUnion₂.2 ⟨n - 1, Finset.mem_range.2 (by omega), ?_⟩
    have e1 : stackVertex (crossStackBase E) (crossStackDir E) (p 0) i =
        stackVertex (crossStackBase E) (crossStackDir E) (p 0) (n - 1) := by
      rw [stackVertex_crossStack, stackVertex_crossStack,
        crossPoint_bottom_of_fst_eq ((hrun i (by omega)).2 (by omega)),
        crossPoint_bottom_of_fst_eq ((hrun (n - 1) (by omega)).2 (by omega))]
    have e2 : cycSucc (k + 1) i = 0 := by simp [cycSucc, show ¬ (i + 1 < k + 1) by omega]
    have e3 : cycSucc n (n - 1) = 0 := by simp [cycSucc, show ¬ (n - 1 + 1 < n) by omega]
    rw [e2, e1] at hx
    rw [e3]
    exact hx

end Run

/-! ### The thin stack over a run, and the rim-disk case -/

section Reduction

/-- **The thin filling of a stack with one run at the bottom** (named Prop). A planar stack whose
polygons are simple at all heights in `(a, b]`, and whose bottom vertices `k, …, n - 1` all
coincide, with the merged bottom polygon (vertices `0, …, k`) simple, bounds a ball over some thin
slab `[a, s]`, capped below by the filling of the merged polygon and above by the filling of the
level-`s` polygon. The bottom vertices of the run are one point `q`; near `q` the side of the stack
is the fan of the run, a cone from `q`.

This is what remains of the rim-disk case (`rimDiskFillingZero_of_stackRunThinFilling`). It is
a statement about planar stacks only, with no triangulation or caps. -/
def StackRunThinFilling : Prop :=
  ∀ (n k : ℕ) (P w : ℕ → Fin 2 → ℝ) (a b : ℝ), k < n → a < b → IsStackPlanar n P w →
    (∀ t ∈ Ioc a b, IsSimplePolygon (stackPolygon n P w t)) →
    (∀ i, k ≤ i → i < n → stackVertex P w a i = stackVertex P w a k) →
    IsSimplePolygon (stackPolygon (k + 1) P w a) →
    ∃ s ∈ Ioc a b, ∀ D Ds : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w a)) D →
      IsPLBallFilling 2 (polygonSet (stackPolygon n P w s)) Ds →
      ∃ B, IsPLBallFilling 3 (stackSphere n P w a s D Ds) B

/-- **The thin filling for a run of one vertex**: then the merged bottom polygon is the bottom
polygon, and the thin stack lemma applies (`exists_stack_filling_thin`). -/
theorem stackRunThinFilling_of_succ_eq {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {a b : ℝ}
    (hkn : k + 1 = n) (hab : a < b) (hpl : IsStackPlanar n P w)
    (hmerged : IsSimplePolygon (stackPolygon (k + 1) P w a)) :
    ∃ s ∈ Ioc a b, ∀ D Ds : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w a)) D →
      IsPLBallFilling 2 (polygonSet (stackPolygon n P w s)) Ds →
      ∃ B, IsPLBallFilling 3 (stackSphere n P w a s D Ds) B := by
  subst hkn
  obtain ⟨δ, hδ, hthin⟩ := exists_stack_filling_thin hmerged hpl
  exact ⟨min b (a + δ), ⟨lt_min hab (by linarith), min_le_left _ _⟩, fun D Ds hD hDs =>
    hthin _ (lt_min hab (by linarith)) (min_le_right _ _) D Ds hD hDs⟩

/-- **Stacks with one run at the bottom bound balls**, over the whole slab, given the thin filling:
glue the thin piece and the stack over `[s, b]` (`exists_stack_filling`) along the level-`s` disk. -/
theorem exists_stack_filling_of_run (hT : StackRunThinFilling) {n k : ℕ} {P w : ℕ → Fin 2 → ℝ}
    {a b : ℝ} (hkn : k < n) (hab : a < b) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc a b, IsSimplePolygon (stackPolygon n P w t))
    (hrun : ∀ i, k ≤ i → i < n → stackVertex P w a i = stackVertex P w a k)
    (hmerged : IsSimplePolygon (stackPolygon (k + 1) P w a)) {D Db : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w a)) D)
    (hDb : IsPLBallFilling 2 (polygonSet (stackPolygon n P w b)) Db) :
    ∃ B, IsPLBallFilling 3 (stackSphere n P w a b D Db) B := by
  obtain ⟨s, hs, hfill⟩ := hT n k P w a b hkn hab hpl hsimple hrun hmerged
  rcases eq_or_lt_of_le hs.2 with hsb | hsb
  · subst hsb
    exact hfill D Db hD hDb
  obtain ⟨Ds, hDs⟩ := (hsimple s hs).exists_isPLBallFilling
  obtain ⟨B₁, hB₁⟩ := hfill D Ds hD hDs
  obtain ⟨B₂, hB₂⟩ := exists_stack_filling hsb
    (fun t ht => hsimple t ⟨hs.1.trans_le ht.1, ht.2⟩) hpl hDs hDb
  exact ⟨_, IsPLBallFilling.stack_union hs.1 hsb hDs hB₁ hB₂⟩

/-- **The rim-disk case from the thin filling of a stack with one run.** The edges at `p` form one
run (`IsRimStack.exit_unique`); rotate it to the end (`IsRimStack.exists_rotate_run`). The merged
bottom polygon is simple (`IsRimStack.isSimplePolygon_merged`), and its filling lies in `E₀`
(`prism_subset_of_subset_disk`). The capped stack bounds a ball (`exists_stack_filling_of_run`),
so it is a PL sphere inside `S`, hence equal to `S` (`IsLocallyPlanar.eq_of_subset`). -/
theorem rimDiskFillingZero_of_stackRunThinFilling (hT : StackRunThinFilling) :
    RimDiskFillingZero := by
  intro K p a b c d H S 𝓔 n E β E₀ hKf hK hpK hv hap hpb hheights hcp hpd hoffH hS hSab h𝓔 hcov
    hpet hN hR hII hE₀ hE₀l hpE₀ hrim hsub
  obtain ⟨φ⟩ := id hS
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSp := φ.isPreconnected_of_diskBoundary_three
  obtain ⟨Ψ⟩ := h𝓔.disk E₀ hE₀
  have hR' := hR.stackLevel_subset_chartRim hSl (h𝓔.subset E₀ hE₀) hE₀l hsub Ψ
  obtain ⟨r, k, hk2, hkn, h', hrun⟩ := hR.exists_rotate_run hv hap hpK Ψ hR' hII
  set E' : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun i => E ((i + r) % n) with hE'
  set P := crossStackBase E'
  set w := crossStackDir E'
  have hEβ := h'.cycle β ⟨h'.lt_top, h'.top_lt.le⟩
  have hn := hEβ.ne_zero
  have hpl : IsStackPlanar n P w := hEβ.isStackPlanar h'.top_lt.le
  have hsimple : ∀ t ∈ Ioc (p 0) β, IsSimplePolygon (stackPolygon n P w t) := by
    intro t ht
    have hEt := h'.cycle t ⟨ht.1, ht.2.trans h'.top_lt.le⟩
    refine hEt.isSimplePolygon_stack (fun v hvK hvI => ?_) ⟨le_rfl, ht.2.trans h'.top_lt.le⟩
    by_cases hvp : v = p
    · rw [hvp] at hvI; linarith [hvI.1, ht.1]
    · exact hv v hvK hvp ⟨by linarith [hvI.1, ht.1], hvI.2⟩
  have hrun' : ∀ i, k ≤ i → i < n → stackVertex P w (p 0) i = stackVertex P w (p 0) k := by
    intro i hki hi
    rw [stackVertex_crossStack, stackVertex_crossStack,
      crossPoint_bottom_of_fst_eq ((hrun i hi).2 hki),
      crossPoint_bottom_of_fst_eq ((hrun k hkn).2 le_rfl)]
  have hmerged := h'.isSimplePolygon_merged hv hap hpK hk2 hkn hrun
  obtain ⟨D, hD⟩ := hmerged.exists_isPLBallFilling
  obtain ⟨Db, hDb⟩ := (hsimple β ⟨h'.lt_top, le_rfl⟩).exists_isPLBallFilling
  obtain ⟨B, hB⟩ := exists_stack_filling_of_run hT hkn h'.lt_top hpl hsimple hrun' hmerged hD hDb
  -- the capped stack lies in `S`
  have hlev : stackLevel n P w (p 0) = stackLevel n (crossStackBase E) (crossStackDir E) (p 0) :=
    stackLevel_rotate n r (crossStackBase E) (crossStackDir E) (p 0)
  have hbot : FCT.Geometry.prism {p 0} D ⊆ E₀ :=
    prism_subset_of_subset_disk Ψ (fun x hx => hE₀l hx) hD fun x hx =>
      hsub (hlev ▸ ⟨hx.1, h'.polygonSet_merged_subset hkn hrun hx.2⟩)
  obtain ⟨Et, hEt, hPEt⟩ := IsPreconnected.exists_subset_of_subset_sUnion
    (isPreconnected_stackLevel (n := n) (p := P) (w := w) β) (stackLevel_nonempty hn β)
    h𝓔.finite (fun E hE => h𝓔.isClosed hE) h𝓔.disjoint h'.top
  have hEt0 : ∀ y ∈ Et, y 0 = β := by
    obtain ⟨r', -, hEr⟩ := h𝓔.level Et hEt
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := P) (w := w) β
    intro y hy
    have h1 : z 0 = r' := hEr (hPEt hz)
    have h2 : y 0 = r' := hEr hy
    rw [h2, ← h1, apply_zero_of_mem_stackLevel hz]
  obtain ⟨Ψt⟩ := h𝓔.disk Et hEt
  have htop : FCT.Geometry.prism {β} Db ⊆ Et := prism_subset_of_subset_disk Ψt hEt0 hDb hPEt
  have hYS : stackSphere n P w (p 0) β D Db ⊆ S :=
    union_subset (union_subset (hbot.trans (h𝓔.subset E₀ hE₀)) h'.side)
      (htop.trans (h𝓔.subset Et hEt))
  obtain ⟨ψ⟩ := hB.nonempty_plHomeo_diskBoundary
  obtain ⟨y, hy⟩ := stackLevel_nonempty hn (p := P) (w := w) β
  have hYeq := (isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo).eq_of_subset hSl hYS
    (hB.frontier_eq ▸ isClosed_frontier) hSp
    ⟨y, Or.inl (Or.inr (stackLevel_subset_stackSide ⟨h'.lt_top.le, le_rfl⟩ hy))⟩
  exact ⟨B, hYeq ▸ hB⟩

/-- **The rim-cap case from the thin filling of a stack with one run.** -/
theorem rimCapFillingZero_of_stackRunThinFilling (hT : StackRunThinFilling) :
    RimCapFillingZero :=
  rimCapFillingZero_of_rimDiskFilling (rimDiskFillingZero_of_stackRunThinFilling hT)

/-- **The stack reduction at the saddle vertices** (the line of the relaxed caps): the thin filling
of a stack with one run, and at every saddle vertex the relaxed petal-free pieces with touching
caps and the blocked pieces, each for some radius. -/
def AlexanderSaddleStackRunReduction : Prop :=
  StackRunThinFilling ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        (∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ) ∧ ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ

theorem alexanderSaddleRimDiskReduction_of_stackRunReduction
    (h : AlexanderSaddleStackRunReduction) : AlexanderSaddleRimDiskReduction :=
  ⟨rimDiskFillingZero_of_stackRunThinFilling h.1, h.2⟩

/-- **Alexander's theorem from the stack reduction.** -/
theorem ballFilling_three_of_saddleStackRunReduction (h : AlexanderSaddleStackRunReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleRimDiskReduction (alexanderSaddleRimDiskReduction_of_stackRunReduction h)

end Reduction

end FCT.Geometry
