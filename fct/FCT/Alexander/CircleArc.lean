module

public import FCT.Alexander.MarkedArc

/-!
# Arcs of PL circles carried onto a side of the square

The relative form of the planar PL Schoenflies theorem with an *arbitrary* marked arc
(PLAN §5.2 W3, step 5, relative form). `PLHomeo.exists_isPLBallFilling_arc` marks the arcs
`φ⁻¹ (squareLoop '' [0, q])` starting at the base point of a given chart `φ`; here the arc is any
subset of the circle with the topology of an arc.

* **Quarter turn** (`squareTurn`): the linear map `(x₀, x₁) ↦ (x₁, -x₀)` moves the square loop
  back by one side (`squareTurn_squareLoop_of_two_le`, `squareTurn_squareLoop_of_le_two`), and
  restricts to a bi-PL self-map of the square boundary (`squareTurnHomeo`).
* **Rotations of the square boundary** (`squareShift`): for `0 < a < 8`, the composite of
  `squareArcMove` (sending the parameter `a` to `2`) and the quarter turn, a bi-PL self-map of the
  square boundary carrying `squareLoop a` to the base point and the arc `squareLoop '' [a, b]`
  exactly onto an arc `squareLoop '' [0, q]` from the base point (`squareShift_mem_iff`).
* **Sub-arcs of the square boundary** (`exists_eq_image_squareLoop_Icc`): a compact, preconnected
  subset of the square boundary with two points, missing the base point, is `squareLoop '' [a, b]`
  for some `0 < a < b < 8`.
* **Arcs of PL circles** (`PLHomeo.exists_isPLBallFilling_of_arc`): if `P ⊆ ℝ²` is a PL circle
  and `α ⊆ P` is compact, preconnected, has two points and is not all of `P`, then `P` bounds a PL
  disk whose chart carries `P` onto the square boundary and `α` exactly onto the right side
  `squareLoop '' [0, 2]`. No PL hypothesis on `α` is needed: the chart of `P` identifies `α` with
  a parameter interval.

Only Mathlib and `TauCeti` are imported (with the sibling `FCT.Alexander.MarkedArc`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

/-! ### The quarter turn of the square -/

section Turn

/-- The quarter turn `(x₀, x₁) ↦ (x₁, -x₀)`. -/
noncomputable def squareTurn : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 0]

/-- The inverse quarter turn `(x₀, x₁) ↦ (-x₁, x₀)`. -/
noncomputable def squareTurnInv : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![-ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0]

theorem squareTurn_apply (x : Fin 2 → ℝ) : squareTurn x = ![x 1, -x 0] := by
  ext i
  fin_cases i <;> simp [squareTurn]

theorem squareTurnInv_apply (x : Fin 2 → ℝ) : squareTurnInv x = ![-x 1, x 0] := by
  ext i
  fin_cases i <;> simp [squareTurnInv]

theorem squareTurnInv_squareTurn (x : Fin 2 → ℝ) : squareTurnInv (squareTurn x) = x := by
  ext i
  fin_cases i <;> simp [squareTurn_apply, squareTurnInv_apply]

theorem squareTurn_squareTurnInv (x : Fin 2 → ℝ) : squareTurn (squareTurnInv x) = x := by
  ext i
  fin_cases i <;> simp [squareTurn_apply, squareTurnInv_apply]

theorem squareTurn_mem_diskBoundary {x : Fin 2 → ℝ} (hx : x ∈ diskBoundary 2) :
    squareTurn x ∈ diskBoundary 2 := by
  rw [mem_diskBoundary_two_iff] at hx ⊢
  simp only [squareTurn_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
  tauto

theorem squareTurnInv_mem_diskBoundary {x : Fin 2 → ℝ} (hx : x ∈ diskBoundary 2) :
    squareTurnInv x ∈ diskBoundary 2 := by
  rw [mem_diskBoundary_two_iff] at hx ⊢
  simp only [squareTurnInv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
  tauto

/-- The quarter turn moves the square loop back by one side. -/
theorem squareTurn_squareLoop_of_two_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 8) (h2 : 2 ≤ s) :
    squareTurn (squareLoop s) = squareLoop (s - 2) := by
  rw [squareTurn_apply]
  rcases squareLoop_cases hs with ⟨h, e⟩ | ⟨-, h4, e⟩ | ⟨h4, h6, e⟩ | ⟨h6, e⟩
  · have hs2 : s = 2 := le_antisymm h h2
    subst hs2
    rw [e, squareLoop_of_mem_Icc_zero_two ⟨by norm_num, by norm_num⟩]
    ext i
    fin_cases i <;> simp
    norm_num
  · rw [e, squareLoop_of_mem_Icc_zero_two ⟨by linarith, by linarith⟩]
    ext i
    fin_cases i <;> simp
    ring
  · rw [e, squareLoop_of_mem_Icc_two_four ⟨by linarith, by linarith⟩]
    ext i
    fin_cases i <;> simp
    ring
  · rw [e, squareLoop_of_mem_Icc_four_six ⟨by linarith, by linarith [hs.2]⟩]
    ext i
    fin_cases i <;> simp
    ring

/-- On the first side the quarter turn moves the loop forward by three sides. -/
theorem squareTurn_squareLoop_of_le_two {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    squareTurn (squareLoop s) = squareLoop (s + 6) := by
  rw [squareTurn_apply, squareLoop_of_mem_Icc_zero_two hs,
    squareLoop_of_mem_Icc_six_eight ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ext i
  fin_cases i <;> simp
  ring

/-- The quarter turn as a bi-PL self-map of the square boundary. -/
noncomputable def squareTurnHomeo : PLHomeo (diskBoundary 2) (diskBoundary 2) :=
  PLHomeo.ofIsPLOn squareTurn squareTurnInv
    (isPLOn_continuousAffineMap squareTurn.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap squareTurnInv.toContinuousAffineMap _)
    (fun _ hx => squareTurn_mem_diskBoundary hx) (fun _ hx => squareTurnInv_mem_diskBoundary hx)
    (fun x _ => squareTurnInv_squareTurn x) (fun x _ => squareTurn_squareTurnInv x)

theorem squareTurnHomeo_apply (x : diskBoundary 2) :
    (squareTurnHomeo.homeo x : Fin 2 → ℝ) = squareTurn x := rfl

end Turn

/-! ### Rotations of the square boundary -/

section Shift

variable {a b : ℝ}

theorem two_mem_Ioo_zero_eight : (2 : ℝ) ∈ Ioo (0 : ℝ) 8 := ⟨by norm_num, by norm_num⟩

theorem breakMap_lt_breakMap_iff (ha : a ∈ Ioo (0 : ℝ) 8) {s t : ℝ} (hs : a ≤ s) (ht : a ≤ t) :
    breakMap a 2 s ≤ breakMap a 2 t ↔ s ≤ t := by
  rw [breakMap_of_ge ha hs, breakMap_of_ge ha ht, add_le_add_iff_left]
  have : 0 < (8 - 2) / (8 - a) := div_pos (by norm_num) (sub_pos.2 ha.2)
  constructor
  · intro h
    have := le_of_mul_le_mul_left h this
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (by linarith) this.le

theorem two_le_breakMap (ha : a ∈ Ioo (0 : ℝ) 8) {t : ℝ} (ht : a ≤ t) : 2 ≤ breakMap a 2 t := by
  rw [breakMap_of_ge ha ht]
  exact le_add_of_nonneg_right (mul_nonneg (div_pos (by norm_num) (sub_pos.2 ha.2)).le
    (sub_nonneg.2 ht))

theorem two_lt_breakMap (ha : a ∈ Ioo (0 : ℝ) 8) {t : ℝ} (ht : a < t) : 2 < breakMap a 2 t := by
  rw [breakMap_of_ge ha ht.le]
  exact lt_add_of_pos_right _ (mul_pos (div_pos (by norm_num) (sub_pos.2 ha.2)) (sub_pos.2 ht))

theorem breakMap_lt_eight (ha : a ∈ Ioo (0 : ℝ) 8) {t : ℝ} (ht : t < 8) : breakMap a 2 t < 8 := by
  rcases le_total t a with h | h
  · exact ((breakMap_le_iff ha two_mem_Ioo_zero_eight).2 h).trans_lt (by norm_num)
  · rw [breakMap_of_ge ha h]
    have h8a : 0 < 8 - a := sub_pos.2 ha.2
    have hc : (8 - 2) / (8 - a) * (t - a) < (8 - 2) / (8 - a) * (8 - a) :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num) h8a)
    rw [div_mul_cancel₀ _ h8a.ne'] at hc
    linarith

/-- **A rotation of the square boundary.** For `0 < a < 8`, `squareArcMove` sending the parameter
`a` to `2`, followed by the quarter turn: it carries `squareLoop a` to the base point. -/
noncomputable def squareShift (ha : a ∈ Ioo (0 : ℝ) 8) : PLHomeo (diskBoundary 2) (diskBoundary 2) :=
  (squareArcMove ha two_mem_Ioo_zero_eight).trans squareTurnHomeo

theorem squareShift_squareLoop (ha : a ∈ Ioo (0 : ℝ) 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) :
    ((squareShift ha).homeo ⟨squareLoop t, mapsTo_squareLoop ht⟩ : Fin 2 → ℝ) =
      squareTurn (squareLoop (breakMap a 2 t)) := by
  change squareTurn (squareReparam (breakMap a 2) (squareLoop t)) = _
  rw [squareReparam_squareLoop (by rw [breakMap_zero ha, breakMap_eight ha, squareLoop_zero,
    squareLoop_eight]) ht]

theorem squareShift_squareLoop_self (ha : a ∈ Ioo (0 : ℝ) 8) :
    ((squareShift ha).homeo ⟨squareLoop a, mapsTo_squareLoop (Ioo_subset_Icc_self ha)⟩ :
      Fin 2 → ℝ) = squareLoop 0 := by
  rw [squareShift_squareLoop ha (Ioo_subset_Icc_self ha), breakMap_of_le le_rfl,
    div_mul_cancel₀ _ ha.1.ne', squareTurn_squareLoop_of_two_le ⟨by norm_num, by norm_num⟩ le_rfl,
    sub_self]

/-- A point of the loop lies on the arc `squareLoop '' [a, b]` (`0 < a ≤ b < 8`) exactly when its
parameter does. -/
theorem squareLoop_mem_image_Icc_iff' {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 8) (ha : 0 < a) (hb : b < 8) :
    squareLoop u ∈ squareLoop '' Icc a b ↔ u ∈ Icc a b := by
  constructor
  · rintro ⟨w, hw, he⟩
    rcases eq_or_of_loop (by norm_num) injOn_squareLoop
      (squareLoop_zero.trans squareLoop_eight.symm) ⟨ha.le.trans hw.1, hw.2.trans hb.le⟩ hu he with
      h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h ▸ hw
    · exact absurd (h ▸ hw.1) (not_le.2 ha)
    · exact absurd (h ▸ hw.2) (not_le.2 hb)
  · exact fun h => mem_image_of_mem _ h

/-- **Rotating an arc to the base point.** For `0 < a < b < 8`, `squareShift` carries the arc
`squareLoop '' [a, b]` exactly onto the arc `squareLoop '' [0, breakMap a 2 b - 2]`. -/
theorem squareShift_mem_iff (ha : a ∈ Ioo (0 : ℝ) 8) (hab : a < b) (hb : b < 8)
    (x : diskBoundary 2) :
    ((squareShift ha).homeo x : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 (breakMap a 2 b - 2) ↔
      (x : Fin 2 → ℝ) ∈ squareLoop '' Icc a b := by
  obtain ⟨_, hx⟩ := x
  rw [← image_squareLoop] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have hq : breakMap a 2 b - 2 < 6 := by linarith [breakMap_lt_eight ha hb]
  have hq0 : 0 ≤ breakMap a 2 b - 2 := by linarith [two_le_breakMap ha hab.le]
  rw [squareShift_squareLoop ha ht, squareLoop_mem_image_Icc_iff' ht ha.1 hb]
  have hbt := mapsTo_breakMap ha two_mem_Ioo_zero_eight ht
  rcases le_total a t with h | h
  · -- after the marked point: the parameter moves back by one side
    have h2 := two_le_breakMap ha h
    rw [squareTurn_squareLoop_of_two_le hbt h2]
    have hu : breakMap a 2 t - 2 ∈ Icc (0 : ℝ) 8 := ⟨by linarith, by linarith [hbt.2]⟩
    have hq0' : 0 < breakMap a 2 b - 2 := by linarith [two_lt_breakMap ha hab]
    rw [squareLoop_mem_image_Icc_iff hu ⟨hq0', by linarith⟩, mem_Icc, mem_Icc]
    constructor
    · rintro (⟨-, h3⟩ | h8)
      · exact ⟨h, (breakMap_lt_breakMap_iff ha h hab.le).1 (by linarith)⟩
      · linarith [hbt.2]
    · rintro ⟨-, h3⟩
      exact Or.inl ⟨by linarith, by linarith [(breakMap_lt_breakMap_iff ha h hab.le).2 h3]⟩
  · -- before the marked point: the parameter moves forward by three sides
    have h2 : breakMap a 2 t ≤ 2 := (breakMap_le_iff ha two_mem_Ioo_zero_eight).2 h
    rw [squareTurn_squareLoop_of_le_two ⟨hbt.1, h2⟩]
    rcases eq_or_lt_of_le h with hta | hta
    · subst hta
      rw [breakMap_of_le le_rfl, div_mul_cancel₀ _ ha.1.ne', show (2 : ℝ) + 6 = 8 by norm_num,
        squareLoop_eight, ← squareLoop_zero]
      exact iff_of_true (mem_image_of_mem _ ⟨le_rfl, hq0⟩) ⟨le_rfl, hab.le⟩
    · have hne : breakMap a 2 t ≠ 2 := fun e => by
        have := breakMap_breakMap ha two_mem_Ioo_zero_eight t
        rw [e, breakMap_of_le le_rfl, div_mul_cancel₀ _ two_mem_Ioo_zero_eight.1.ne'] at this
        linarith
      refine iff_of_false ?_ fun h' => absurd h'.1 (not_le.2 hta)
      rintro ⟨w, hw, he⟩
      rcases eq_or_of_loop (by norm_num) injOn_squareLoop
        (squareLoop_zero.trans squareLoop_eight.symm) ⟨hw.1, by linarith [hw.2]⟩
        ⟨by linarith [hbt.1], by linarith⟩ he with e | ⟨-, e⟩ | ⟨e, -⟩
      · linarith [hw.2, hbt.1]
      · exact hne (by linarith)
      · linarith [hw.2]

/-- Every point of the square boundary is carried to the base point by a bi-PL self-map. -/
theorem exists_plHomeo_diskBoundary_two_eq_squareLoop_zero (p : diskBoundary 2) :
    ∃ ρ : PLHomeo (diskBoundary 2) (diskBoundary 2), (ρ.homeo p : Fin 2 → ℝ) = squareLoop 0 := by
  obtain ⟨_, hp⟩ := p
  rw [← image_squareLoop] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · exact ⟨PLHomeo.refl _, by change squareLoop s = _; rw [← h0]⟩
  rcases eq_or_lt_of_le hs.2 with h8 | h8
  · exact ⟨PLHomeo.refl _, by change squareLoop s = _; rw [h8, squareLoop_zero, squareLoop_eight]⟩
  exact ⟨squareShift ⟨h0, h8⟩, squareShift_squareLoop_self ⟨h0, h8⟩⟩

end Shift

/-! ### Sub-arcs of the square boundary -/

/-- **Sub-arcs of the square boundary.** A compact preconnected subset of the square boundary with
two points, missing the base point `squareLoop 0`, is an arc `squareLoop '' [a, b]` with
`0 < a < b < 8`. -/
theorem exists_eq_image_squareLoop_Icc {β : Set (Fin 2 → ℝ)} (hβ : β ⊆ diskBoundary 2)
    (hc : IsCompact β) (hp : IsPreconnected β) (hn : β.Nontrivial) (h0 : squareLoop 0 ∉ β) :
    ∃ a b, 0 < a ∧ a < b ∧ b < 8 ∧ β = squareLoop '' Icc a b := by
  set T := Icc (0 : ℝ) 8 ∩ squareLoop ⁻¹' β with hT
  have hcont : ContinuousOn squareLoop (Icc 0 8) :=
    isPiecewiseAffineOn_squareLoop.isPLOn.continuousOn
  have hTc : IsClosed T := hcont.preimage_isClosed_of_isClosed isClosed_Icc hc.isClosed
  have hTsub : T ⊆ Ioo 0 8 := by
    rintro t ⟨ht, htβ⟩
    refine ⟨lt_of_le_of_ne ht.1 fun e => h0 ?_, lt_of_le_of_ne ht.2 fun e => h0 ?_⟩
    · rw [e]; exact htβ
    · rw [← squareLoop_eight.trans squareLoop_zero.symm, ← e]; exact htβ
  have himage : squareLoop '' T = β := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.2
    · intro y hy
      have := hβ hy
      rw [← image_squareLoop] at this
      obtain ⟨t, ht, rfl⟩ := this
      exact ⟨t, ⟨ht, hy⟩, rfl⟩
  have hTcpt : IsCompact T := isCompact_Icc.of_isClosed_subset hTc inter_subset_left
  have hTconn : IsPreconnected T := by
    have : CompactSpace T := isCompact_iff_compactSpace.1 hTcpt
    let g : T → Fin 2 → ℝ := fun t => squareLoop t
    have hg : Continuous g :=
      hcont.comp_continuous continuous_subtypeVal fun t => t.2.1
    have hginj : Function.Injective g := fun s t hst =>
      Subtype.ext (injOn_squareLoop (Ioo_subset_Ico_self (hTsub s.2))
        (Ioo_subset_Ico_self (hTsub t.2)) hst)
    have hemb := hg.isClosedEmbedding hginj
    have hrange : g '' univ = β := by
      rw [← himage, image_univ]
      ext y
      simp [g]
    rw [isPreconnected_iff_preconnectedSpace]
    exact ⟨hemb.isInducing.isPreconnected_image.1 (hrange ▸ hp)⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hn.nonempty
    rw [← himage] at hy
    obtain ⟨t, ht, -⟩ := hy
    exact ⟨t, ht⟩
  have hbdd : BddBelow T ∧ BddAbove T := ⟨⟨0, fun t ht => ht.1.1⟩, ⟨8, fun t ht => ht.1.2⟩⟩
  have hTeq := eq_Icc_csInf_csSup_of_connected_bdd_closed ⟨hTne, hTconn⟩ hbdd.1 hbdd.2 hTc
  have hle : sInf T ≤ sSup T := csInf_le_csSup hTne hbdd.1 hbdd.2
  have ha : sInf T ∈ T := hTc.csInf_mem hTne hbdd.1
  have hb : sSup T ∈ T := hTc.csSup_mem hTne hbdd.2
  refine ⟨sInf T, sSup T, (hTsub ha).1, lt_of_le_of_ne hle fun e => ?_, (hTsub hb).2, ?_⟩
  · obtain ⟨y, hy, z, hz, hyz⟩ := hn
    rw [← himage, hTeq, ← e, Icc_self, image_singleton] at hy hz
    exact hyz (hy.trans hz.symm)
  · rw [← himage, ← hTeq]

/-! ### Arcs of PL circles -/

/-- **The planar PL Schoenflies theorem with an arbitrary marked arc.** Let `P ⊆ ℝ²` be a PL circle
and `α ⊆ P` a compact preconnected subset with two points, not all of `P` (an arc of `P`). Then `P`
bounds a PL disk `B` with a bi-PL chart onto the closed square carrying exactly `P` onto the
square boundary and exactly `α` onto the right side `squareLoop '' [0, 2]`. -/
theorem PLHomeo.exists_isPLBallFilling_of_arc {P α : Set (Fin 2 → ℝ)}
    (φ : PLHomeo P (diskBoundary 2)) (hαP : α ⊆ P) (hc : IsCompact α) (hp : IsPreconnected α)
    (hn : α.Nontrivial) (hne : α ≠ P) :
    ∃ B, frontier B = P ∧ ∃ Φ : PLHomeo B (closedDisk 2),
      (∀ x : B, (Φ.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (x : Fin 2 → ℝ) ∈ P) ∧
      ∀ x : B, (Φ.homeo x : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 2 ↔ (x : Fin 2 → ℝ) ∈ α := by
  -- `α` as a subset of `P`
  set K : Set P := Subtype.val ⁻¹' α with hK
  have hKα : Subtype.val '' K = α := by
    rw [hK, Subtype.image_preimage_coe, inter_eq_right.2 hαP]
  have hKc : IsCompact K := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hKα]; exact hc
  have hKp : IsPreconnected K := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hKα]; exact hp
  -- images of `K` under charts of `P`
  let im : PLHomeo P (diskBoundary 2) → Set (Fin 2 → ℝ) := fun ψ =>
    (fun x : P => (ψ.homeo x : Fin 2 → ℝ)) '' K
  have him_mem : ∀ ψ : PLHomeo P (diskBoundary 2), ∀ x : P,
      (ψ.homeo x : Fin 2 → ℝ) ∈ im ψ ↔ (x : Fin 2 → ℝ) ∈ α := fun ψ x => by
    constructor
    · rintro ⟨y, hy, e⟩
      rw [← ψ.homeo.injective (Subtype.ext e)]
      exact hy
    · exact fun h => ⟨x, h, rfl⟩
  have him_sub : ∀ ψ : PLHomeo P (diskBoundary 2), im ψ ⊆ diskBoundary 2 := by
    rintro ψ _ ⟨x, -, rfl⟩
    exact (ψ.homeo x).2
  have him_c : ∀ ψ : PLHomeo P (diskBoundary 2), IsCompact (im ψ) := fun ψ =>
    hKc.image (continuous_subtypeVal.comp ψ.homeo.continuous)
  have him_p : ∀ ψ : PLHomeo P (diskBoundary 2), IsPreconnected (im ψ) := fun ψ =>
    hKp.image _ (continuous_subtypeVal.comp ψ.homeo.continuous).continuousOn
  have him_n : ∀ ψ : PLHomeo P (diskBoundary 2), (im ψ).Nontrivial := by
    intro ψ
    obtain ⟨y, hy, z, hz, hyz⟩ := hn
    refine ⟨ψ.homeo ⟨y, hαP hy⟩, (him_mem ψ _).2 hy, ψ.homeo ⟨z, hαP hz⟩, (him_mem ψ _).2 hz,
      fun e => hyz ?_⟩
    exact congrArg Subtype.val (ψ.homeo.injective (Subtype.ext e))
  -- a point of the square boundary off the image of `α`
  obtain ⟨p, hp⟩ : ∃ p : diskBoundary 2, (p : Fin 2 → ℝ) ∉ im φ := by
    by_contra! h
    refine hne (Subset.antisymm hαP fun x hx => ?_)
    have := (him_mem φ ⟨x, hx⟩).1 (h (φ.homeo ⟨x, hx⟩))
    exact this
  obtain ⟨ρ, hρ⟩ := exists_plHomeo_diskBoundary_two_eq_squareLoop_zero p
  have h0 : squareLoop 0 ∉ im (φ.trans ρ) := by
    rintro ⟨x, hx, e⟩
    rw [← hρ] at e
    have : φ.homeo x = p := ρ.homeo.injective (Subtype.ext e)
    exact hp (this ▸ ⟨x, hx, rfl⟩)
  obtain ⟨a, b, ha, hab, hb, hβ⟩ :=
    exists_eq_image_squareLoop_Icc (him_sub _) (him_c _) (him_p _) (him_n _) h0
  have ha' : a ∈ Ioo (0 : ℝ) 8 := ⟨ha, hab.trans hb⟩
  set q := breakMap a 2 b - 2
  have hq : q ∈ Ioo (0 : ℝ) 8 :=
    ⟨by simp only [q]; linarith [two_lt_breakMap ha' hab],
      by simp only [q]; linarith [breakMap_lt_eight ha' hb]⟩
  set ψ := (φ.trans ρ).trans (squareShift ha')
  obtain ⟨B, hB, Φ, hΦ, hΦα⟩ := ψ.exists_isPLBallFilling_arc hq
  refine ⟨B, hB, Φ, hΦ, fun x => (hΦα x).trans ?_⟩
  constructor
  · rintro ⟨hx, h⟩
    change ((squareShift ha').homeo ((φ.trans ρ).homeo ⟨x, hx⟩) : Fin 2 → ℝ) ∈ _ at h
    rw [squareShift_mem_iff ha' hab hb, ← hβ, him_mem] at h
    exact h
  · intro h
    refine ⟨hαP h, ?_⟩
    change ((squareShift ha').homeo ((φ.trans ρ).homeo ⟨x, hαP h⟩) : Fin 2 → ℝ) ∈ _
    rw [squareShift_mem_iff ha' hab hb, ← hβ, him_mem]
    exact h

end FCT.Geometry
