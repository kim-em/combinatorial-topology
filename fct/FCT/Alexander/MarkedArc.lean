module

public import FCT.Alexander.PLCircle
public import FCT.Alexander.Pasting

/-!
# Boundary charts of fillings, and PL disks with a marked boundary arc

The gluing steps of the native Alexander theorem (PLAN §5.2 W3, steps 6–7) consume fillings whose
chart carries a prescribed part of the boundary onto a prescribed face. This file provides the
two ingredients in the plane.

* **Every boundary chart extends** (`IsPLBallFilling.exists_extend`, any dimension): if `B` fills
  `S`, then every bi-PL chart `φ : S ≅ diskBoundary n` is the restriction of a filling chart
  `B ≅ closedDisk n`. The discrepancy between `φ` and the given chart is a bi-PL self-map of the
  cube boundary, extended radially over the cube (`IsPLConvexBody.exists_plHomeo`).
* **Moving arcs of the square boundary** (`squareArcMove`): for `0 < q, r < 8`, a bi-PL self-map
  of `diskBoundary 2` carrying the arc `squareLoop '' [0, q]` exactly onto `squareLoop '' [0, r]`.
  It is `squareLoop ∘ σ ∘ squareParam`, for the PL map `σ = breakMap q r` of `[0, 8]` fixing the
  ends and sending `q` to `r`, and the side-by-side parameter `squareParam`.
* **Marked arcs** (`PLHomeo.exists_isPLBallFilling_arc`): for a PL circle `P ⊆ ℝ²` with chart
  `φ`, and an arc of `P` given as `φ⁻¹ (squareLoop '' [0, q])`, there is a filling of `P` whose
  chart carries `P` onto the square boundary and the arc exactly onto the right side
  `squareLoop '' [0, 2] = {1} × [-1, 1]`.

Only Mathlib and `TauCeti` are imported (with the siblings `FCT.Alexander.PLCircle` and
`FCT.Alexander.Pasting`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

/-! ### Every boundary chart of a filling extends -/

section Extend

variable {n : ℕ}

/-- **Every boundary chart extends over a filling.** If `B` fills `S`, every bi-PL chart of `S`
onto the cube boundary is the restriction of a filling chart of `B`. -/
theorem IsPLBallFilling.exists_extend {S B : Set (Fin n → ℝ)} (h : IsPLBallFilling n S B)
    (φ : PLHomeo S (diskBoundary n)) :
    ∃ Φ : PLHomeo B (closedDisk n),
      (∀ x : B, (Φ.homeo x : Fin n → ℝ) ∈ diskBoundary n ↔ (x : Fin n → ℝ) ∈ S) ∧
      ∀ x : S, (Φ.homeo ⟨x, h.subset x.2⟩ : Fin n → ℝ) = φ.homeo x := by
  have hSB := h.subset
  obtain ⟨-, F, hF⟩ := h
  obtain ⟨⟨p, hp, hpφ⟩, ⟨p', hp', hp'φ⟩⟩ := φ.isPLEquiv
  obtain ⟨⟨f, hf, hfF⟩, ⟨g, hg, hgF⟩⟩ := F.isPLEquiv
  have hfr := frontier_closedDisk n
  have hbd : diskBoundary n ⊆ closedDisk n := by
    rw [← hfr]
    exact (isPLConvexBody_closedDisk n).isCompact.isClosed.frontier_subset
  have hp'S : ∀ y ∈ diskBoundary n, p' y ∈ S := fun y hy => by
    rw [hp'φ ⟨y, hy⟩]
    exact Subtype.prop _
  have hpb : ∀ x ∈ S, p x ∈ diskBoundary n := fun x hx => by
    rw [hpφ ⟨x, hx⟩]
    exact Subtype.prop _
  have hpp' : ∀ y ∈ diskBoundary n, p (p' y) = y := fun y hy => by
    rw [hp'φ ⟨y, hy⟩, hpφ, Homeomorph.apply_symm_apply]
  have hp'p : ∀ x ∈ S, p' (p x) = x := fun x hx => by
    rw [hpφ ⟨x, hx⟩, hp'φ, Homeomorph.symm_apply_apply]
  have hfb : ∀ x ∈ S, f x ∈ diskBoundary n := fun x hx => by
    rw [hfF ⟨x, hSB hx⟩]
    exact (hF ⟨x, hSB hx⟩).2 hx
  have hgB : ∀ z ∈ closedDisk n, g z ∈ B := fun z hz => by
    rw [hgF ⟨z, hz⟩]
    exact Subtype.prop _
  have hfg : ∀ z ∈ closedDisk n, f (g z) = z := fun z hz => by
    rw [hgF ⟨z, hz⟩, hfF, Homeomorph.apply_symm_apply]
  have hgf : ∀ x ∈ B, g (f x) = x := fun x hx => by
    rw [hfF ⟨x, hx⟩, hgF, Homeomorph.symm_apply_apply]
  have hgS : ∀ z ∈ diskBoundary n, g z ∈ S := fun z hz => by
    have := (hF ⟨g z, hgB z (hbd hz)⟩).1
    simp only at this
    refine this ?_
    rw [← hfF ⟨g z, hgB z (hbd hz)⟩, hfg z (hbd hz)]
    exact hz
  -- the discrepancy between the two charts on the cube boundary
  let G : PLHomeo (frontier (closedDisk n)) (frontier (closedDisk n)) :=
    PLHomeo.ofIsPLOn (f ∘ p') (p ∘ g)
      (hf.comp (hp'.mono hfr.subset) fun y hy => hSB (hp'S y (hfr ▸ hy)))
      (hp.comp (hg.mono (hfr ▸ hbd)) fun z hz => hgS z (hfr ▸ hz))
      (fun y hy => hfr ▸ hfb _ (hp'S y (hfr ▸ hy)))
      (fun z hz => hfr ▸ hpb _ (hgS z (hfr ▸ hz)))
      (fun y hy => by
        simp only [Function.comp_apply]
        rw [hgf _ (hSB (hp'S y (hfr ▸ hy))), hpp' y (hfr ▸ hy)])
      (fun z hz => by
        simp only [Function.comp_apply]
        rw [hp'p _ (hgS z (hfr ▸ hz)), hfg z (hbd (hfr ▸ hz))])
  obtain ⟨Ĝ, hĜ, hĜG, -⟩ :=
    (isPLConvexBody_closedDisk n).exists_plHomeo (isPLConvexBody_closedDisk n) G
  refine ⟨F.trans Ĝ.symm, fun x => ?_, fun x => ?_⟩
  · change (Ĝ.homeo.symm (F.homeo x) : Fin n → ℝ) ∈ diskBoundary n ↔ _
    rw [← hF x, ← hfr]
    have := hĜ (Ĝ.homeo.symm (F.homeo x))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  · change (Ĝ.homeo.symm (F.homeo ⟨x, hSB x.2⟩) : Fin n → ℝ) = _
    have hx : p x ∈ frontier (closedDisk n) := hfr ▸ hpb x x.2
    have h1 : (Ĝ.homeo ⟨p x, (isPLConvexBody_closedDisk n).frontier_subset hx⟩ : Fin n → ℝ) =
        F.homeo ⟨x, hSB x.2⟩ := by
      rw [hĜG ⟨p x, hx⟩]
      change f (p' (p x)) = _
      rw [hp'p x x.2]
      exact hfF ⟨x, hSB x.2⟩
    have h2 : F.homeo ⟨x, hSB x.2⟩ =
        Ĝ.homeo ⟨p x, (isPLConvexBody_closedDisk n).frontier_subset hx⟩ := Subtype.ext h1.symm
    rw [h2, Homeomorph.symm_apply_apply]
    exact hpφ x

end Extend

/-! ### A PL map of the parameter interval -/

section BreakMap

/-- `Iic q` is a convex polyhedron of `ℝ`. -/
theorem isConvexPolyhedron_Iic (q : ℝ) : IsConvexPolyhedron (Iic q) := by
  convert isConvexPolyhedron_setOf_le
    (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ q) using 1
  ext x
  simp

/-- `Ici q` is a convex polyhedron of `ℝ`. -/
theorem isConvexPolyhedron_Ici (q : ℝ) : IsConvexPolyhedron (Ici q) := by
  convert isConvexPolyhedron_setOf_le
    (ContinuousAffineMap.const ℝ ℝ q - ContinuousAffineMap.id ℝ ℝ) using 1
  ext x
  simp

/-- The PL map of `[0, 8]` fixing the ends and sending `q` to `r`: affine on `(-∞, q]` and on
`[q, ∞)`. -/
noncomputable def breakMap (q r t : ℝ) : ℝ :=
  if t ≤ q then r / q * t else r + (8 - r) / (8 - q) * (t - q)

variable {q r : ℝ}

theorem breakMap_of_le {t : ℝ} (ht : t ≤ q) : breakMap q r t = r / q * t := by
  simp only [breakMap, ht, ↓reduceIte]

theorem breakMap_of_ge (hq : q ∈ Ioo (0 : ℝ) 8) {t : ℝ} (ht : q ≤ t) :
    breakMap q r t = r + (8 - r) / (8 - q) * (t - q) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [breakMap_of_le le_rfl, div_mul_cancel₀ _ hq.1.ne', sub_self, mul_zero, add_zero]
  · simp only [breakMap, not_le.2 ht, ↓reduceIte]

theorem breakMap_zero (hq : q ∈ Ioo (0 : ℝ) 8) : breakMap q r 0 = 0 := by
  rw [breakMap_of_le hq.1.le, mul_zero]

theorem breakMap_eight (hq : q ∈ Ioo (0 : ℝ) 8) : breakMap q r 8 = 8 := by
  rw [breakMap_of_ge hq hq.2.le, div_mul_cancel₀ _ (sub_ne_zero.2 hq.2.ne'), add_sub_cancel]

theorem breakMap_le_iff (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8) {t : ℝ} :
    breakMap q r t ≤ r ↔ t ≤ q := by
  have h8q : 0 < 8 - q := sub_pos.2 hq.2
  have h8r : 0 < 8 - r := sub_pos.2 hr.2
  rcases le_total t q with ht | ht
  · rw [breakMap_of_le ht]
    refine ⟨fun _ => ht, fun _ => ?_⟩
    calc r / q * t ≤ r / q * q := mul_le_mul_of_nonneg_left ht (div_pos hr.1 hq.1).le
      _ = r := div_mul_cancel₀ _ hq.1.ne'
  · rw [breakMap_of_ge hq ht]
    constructor
    · intro h
      have : (8 - r) / (8 - q) * (t - q) ≤ 0 := by linarith
      have := nonpos_of_mul_nonpos_right this (div_pos h8r h8q)
      linarith
    · intro h
      have : t = q := le_antisymm h ht
      subst this
      simp

theorem breakMap_nonneg (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ breakMap q r t := by
  rcases le_total t q with h | h
  · rw [breakMap_of_le h]
    exact mul_nonneg (div_pos hr.1 hq.1).le ht
  · rw [breakMap_of_ge hq h]
    exact add_nonneg hr.1.le (mul_nonneg (div_pos (sub_pos.2 hr.2) (sub_pos.2 hq.2)).le
      (sub_nonneg.2 h))

theorem breakMap_le_eight (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8) {t : ℝ}
    (ht : t ≤ 8) : breakMap q r t ≤ 8 := by
  rcases le_total t q with h | h
  · exact ((breakMap_le_iff hq hr).2 h).trans hr.2.le
  · rw [breakMap_of_ge hq h]
    have h8q : 0 < 8 - q := sub_pos.2 hq.2
    calc r + (8 - r) / (8 - q) * (t - q) ≤ r + (8 - r) / (8 - q) * (8 - q) := by
          gcongr
          exact (div_pos (sub_pos.2 hr.2) h8q).le
      _ = 8 := by rw [div_mul_cancel₀ _ h8q.ne']; ring

theorem mapsTo_breakMap (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8) :
    MapsTo (breakMap q r) (Icc 0 8) (Icc 0 8) := fun _ ht =>
  ⟨breakMap_nonneg hq hr ht.1, breakMap_le_eight hq hr ht.2⟩

theorem breakMap_breakMap (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8) (t : ℝ) :
    breakMap r q (breakMap q r t) = t := by
  have h8q : 8 - q ≠ 0 := (sub_pos.2 hq.2).ne'
  have h8r : 8 - r ≠ 0 := (sub_pos.2 hr.2).ne'
  rcases le_total t q with h | h
  · rw [breakMap_of_le ((breakMap_le_iff hq hr).2 h), breakMap_of_le h]
    field_simp [hq.1.ne', hr.1.ne']
  · have hb : r ≤ breakMap q r t := by
      rw [breakMap_of_ge hq h]
      exact le_add_of_nonneg_right (mul_nonneg (div_pos (sub_pos.2 hr.2) (sub_pos.2 hq.2)).le
        (sub_nonneg.2 h))
    rw [breakMap_of_ge hr hb, breakMap_of_ge hq h]
    field_simp
    ring

theorem breakMap_eq_eight_iff (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8) {t : ℝ} :
    breakMap q r t = 8 ↔ t = 8 := by
  constructor
  · intro h
    have := breakMap_breakMap hq hr t
    rw [h, breakMap_eight hr] at this
    exact this.symm
  · rintro rfl
    exact breakMap_eight hq

theorem isPLOn_breakMap (hq : q ∈ Ioo (0 : ℝ) 8) (s : Set ℝ) : IsPLOn (breakMap q r) s := by
  refine (isPiecewiseAffineOn_of_finite (ι := Bool) (V := univ)
    (C := fun b => cond b (Iic q) (Ici q))
    (A := fun b => cond b (ContinuousAffineMap.lineMap 0 (r / q))
      (ContinuousAffineMap.lineMap (r - (8 - r) / (8 - q) * q) (r - (8 - r) / (8 - q) * q +
        (8 - r) / (8 - q)))) ?_ ?_ ?_).isPLOn.mono (subset_univ s)
  · rintro (_ | _)
    · exact isConvexPolyhedron_Ici q
    · exact isConvexPolyhedron_Iic q
  · intro t _
    rcases le_total t q with h | h
    · exact mem_iUnion.2 ⟨true, h⟩
    · exact mem_iUnion.2 ⟨false, h⟩
  · rintro (_ | _) t ⟨-, ht⟩
    · simp only [Bool.cond_false, ContinuousAffineMap.coe_lineMap_eq,
        AffineMap.lineMap_apply_module, smul_eq_mul]
      rw [breakMap_of_ge hq ht]
      ring
    · simp only [Bool.cond_true, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module,
        smul_eq_mul]
      rw [breakMap_of_le ht]
      ring

end BreakMap


/-! ### Reparametrising the square boundary -/

section Reparam

/-- **Pasting PL maps on finitely many pieces.** A map PL on each of finitely many polyhedral sets
in `ι → ℝ` is PL on their union. -/
theorem IsPLOn.iUnion {ι κ F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [Fintype κ] {f : (ι → ℝ) → F} {V : κ → Set (ι → ℝ)} (hV : ∀ k, IsPolyhedralSet (V k))
    (hf : ∀ k, IsPLOn f (V k)) : IsPLOn f (⋃ k, V k) := by
  classical
  have key : ∀ s : Finset κ, IsPolyhedralSet (⋃ k ∈ s, V k) ∧ IsPLOn f (⋃ k ∈ s, V k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨isPolyhedralSet_empty, isPLOn_iff.2 fun _ h => absurd h (notMem_empty _)⟩
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(hV a).union ih.1, IsPLOn.union (hV a) ih.1 (hf a) ih.2⟩
  simpa using (key Finset.univ).2

/-- The parameter of a point of the square boundary along `squareLoop`, read off side by side. -/
noncomputable def squareParam (x : Fin 2 → ℝ) : ℝ :=
  if x 0 = 1 then x 1 + 1 else if x 1 = 1 then 3 - x 0 else if x 0 = -1 then 5 - x 1 else x 0 + 7

/-- `squareParam` inverts the square loop, except that the end `8` is read as `0`. -/
theorem squareParam_squareLoop {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 8) :
    squareParam (squareLoop s) = s ∨ (s = 8 ∧ squareParam (squareLoop s) = 0) := by
  have := hs.1
  have := hs.2
  rcases squareLoop_cases hs with ⟨h2, e⟩ | ⟨h2, h4, e⟩ | ⟨h4, h6, e⟩ | ⟨h6, e⟩ <;>
    rw [e] <;> simp only [squareParam, Matrix.cons_val_zero, Matrix.cons_val_one]
  · left
    simp
  · left
    by_cases h : 3 - s = 1
    · simp only [h, ↓reduceIte]
      linarith
    · simp [h]
  · left
    have hn : ¬(-1 : ℝ) = 1 := by norm_num
    by_cases h : 5 - s = 1
    · simp only [hn, h, ↓reduceIte]
      linarith
    · simp [hn, h]
  · have hn : ¬(-1 : ℝ) = 1 := by norm_num
    by_cases h1 : s - 7 = 1
    · right
      simp only [h1, ↓reduceIte]
      constructor <;> linarith
    left
    by_cases h2 : s - 7 = -1
    · simp only [hn, h2, ↓reduceIte]
      linarith
    · simp [h1, hn, h2]

/-- The self-map of the square boundary induced by a map `σ` of the parameter interval. -/
noncomputable def squareReparam (σ : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  squareLoop (σ (squareParam x))

theorem squareReparam_squareLoop {σ : ℝ → ℝ} (hσ : squareLoop (σ 0) = squareLoop (σ 8)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 8) : squareReparam σ (squareLoop s) = squareLoop (σ s) := by
  rcases squareParam_squareLoop hs with h | ⟨rfl, h⟩
  · rw [squareReparam, h]
  · rw [squareReparam, h, hσ]

/-- Affine coordinates reading off the parameter on each side of the square. -/
noncomputable def squareCoord : Fin 4 → (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  ![(ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ 1,
    ContinuousAffineMap.const ℝ _ 3 -
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).toContinuousAffineMap,
    ContinuousAffineMap.const ℝ _ 5 -
      (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).toContinuousAffineMap,
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ 7]

theorem squareCoord_squareLoop (k : Fin 4) {s : ℝ} (hs : s ∈ squareInterval k) :
    squareCoord k (squareLoop s) = s := by
  fin_cases k <;> simp only [squareInterval, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs
  · rw [squareLoop_of_mem_Icc_zero_two hs]
    simp [squareCoord]
  · rw [squareLoop_of_mem_Icc_two_four hs]
    simp [squareCoord]
  · rw [squareLoop_of_mem_Icc_four_six hs]
    simp [squareCoord]
  · rw [squareLoop_of_mem_Icc_six_eight hs]
    simp [squareCoord]

theorem isConvexPolyhedron_image_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] (A : ℝ →ᴬ[ℝ] E) {a b : ℝ} (hab : a ≤ b) :
    IsConvexPolyhedron (A '' Icc a b) := by
  rw [← segment_eq_Icc hab]
  change IsConvexPolyhedron (A.toAffineMap '' segment ℝ a b)
  rw [image_segment, ← convexHull_pair]
  exact (toFinite _).isConvexPolyhedron_convexHull

/-- The sides of the square are convex polyhedra. -/
theorem isConvexPolyhedron_image_squareInterval (k : Fin 4) :
    IsConvexPolyhedron (squareLoop '' squareInterval k) := by
  rw [(eqOn_squarePiece k).image_eq]
  fin_cases k <;> exact isConvexPolyhedron_image_Icc _ (by norm_num)

/-- `squareReparam σ` is PL on the square boundary when `σ` is PL on `[0, 8]`, maps it into itself
and its values at the ends give the same point. -/
theorem isPLOn_squareReparam {σ : ℝ → ℝ} (hσ : IsPLOn σ (Icc 0 8))
    (hσm : MapsTo σ (Icc 0 8) (Icc 0 8)) (hσ08 : squareLoop (σ 0) = squareLoop (σ 8)) :
    IsPLOn (squareReparam σ) (diskBoundary 2) := by
  rw [← image_squareLoop, Icc_zero_eight_eq_iUnion, image_iUnion]
  refine IsPLOn.iUnion (fun k => (isConvexPolyhedron_image_squareInterval k).isPolyhedralSet)
    fun k => ?_
  have hk : squareInterval k ⊆ Icc 0 8 := Icc_zero_eight_eq_iUnion ▸ subset_iUnion _ k
  have hmaps : MapsTo (squareCoord k) (squareLoop '' squareInterval k) (Icc 0 8) := by
    rintro _ ⟨s, hs, rfl⟩
    rw [squareCoord_squareLoop k hs]
    exact hk hs
  refine (((isPiecewiseAffineOn_squareLoop.isPLOn.comp hσ hσm).comp
    (isPLOn_continuousAffineMap (squareCoord k) _) hmaps)).congr ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, squareCoord_squareLoop k hs,
    squareReparam_squareLoop hσ08 (hk hs)]

/-- A point of the loop lies on the arc `squareLoop '' [0, r]` (`r < 8`) exactly when its
parameter does, or is the end `8`. -/
theorem squareLoop_mem_image_Icc_iff {u r : ℝ} (hu : u ∈ Icc (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8) :
    squareLoop u ∈ squareLoop '' Icc 0 r ↔ u ∈ Icc 0 r ∨ u = 8 := by
  constructor
  · rintro ⟨w, hw, he⟩
    rcases eq_or_of_loop (by norm_num) injOn_squareLoop
      (squareLoop_zero.trans squareLoop_eight.symm) ⟨hw.1, hw.2.trans hr.2.le⟩ hu he with
      h | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl (h ▸ hw)
    · exact Or.inr h
    · exact absurd (h ▸ hw.2) (not_le.2 hr.2)
  · rintro (h | rfl)
    · exact mem_image_of_mem _ h
    · exact ⟨0, ⟨le_rfl, hr.1.le⟩, squareLoop_zero.trans squareLoop_eight.symm⟩

end Reparam

/-! ### Moving arcs of the square boundary -/

section ArcMove

variable {q r : ℝ}

/-- **Moving an arc of the square boundary.** For `0 < q, r < 8`, a bi-PL self-map of the square
boundary carrying the arc `squareLoop '' [0, q]` onto `squareLoop '' [0, r]`
(`squareArcMove_mem_iff`). -/
noncomputable def squareArcMove (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8) :
    PLHomeo (diskBoundary 2) (diskBoundary 2) :=
  have h08 {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 8) (hb : b ∈ Ioo (0 : ℝ) 8) :
      squareLoop (breakMap a b 0) = squareLoop (breakMap a b 8) := by
    rw [breakMap_zero ha, breakMap_eight ha, squareLoop_zero, squareLoop_eight]
  have hmaps {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 8) (hb : b ∈ Ioo (0 : ℝ) 8) :
      MapsTo (squareReparam (breakMap a b)) (diskBoundary 2) (diskBoundary 2) := by
    rw [← image_squareLoop]
    rintro _ ⟨s, hs, rfl⟩
    rw [squareReparam_squareLoop (h08 ha hb) hs]
    exact mem_image_of_mem _ (mapsTo_breakMap ha hb hs)
  have hinv {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 8) (hb : b ∈ Ioo (0 : ℝ) 8) :
      ∀ x ∈ diskBoundary 2, squareReparam (breakMap b a) (squareReparam (breakMap a b) x) = x := by
    rw [← image_squareLoop]
    rintro _ ⟨s, hs, rfl⟩
    rw [squareReparam_squareLoop (h08 ha hb) hs,
      squareReparam_squareLoop (h08 hb ha) (mapsTo_breakMap ha hb hs), breakMap_breakMap ha hb]
  PLHomeo.ofIsPLOn (squareReparam (breakMap q r)) (squareReparam (breakMap r q))
    (isPLOn_squareReparam (isPLOn_breakMap hq _) (mapsTo_breakMap hq hr) (h08 hq hr))
    (isPLOn_squareReparam (isPLOn_breakMap hr _) (mapsTo_breakMap hr hq) (h08 hr hq))
    (hmaps hq hr) (hmaps hr hq) (hinv hq hr) (hinv hr hq)

theorem squareArcMove_apply (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8)
    (x : diskBoundary 2) :
    ((squareArcMove hq hr).homeo x : Fin 2 → ℝ) = squareReparam (breakMap q r) x := rfl

/-- `squareArcMove` carries the arc `squareLoop '' [0, q]` exactly onto `squareLoop '' [0, r]`. -/
theorem squareArcMove_mem_iff (hq : q ∈ Ioo (0 : ℝ) 8) (hr : r ∈ Ioo (0 : ℝ) 8)
    (x : diskBoundary 2) :
    ((squareArcMove hq hr).homeo x : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 r ↔
      (x : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 q := by
  obtain ⟨_, hx⟩ := x
  rw [← image_squareLoop] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  rw [squareArcMove_apply, squareReparam_squareLoop
      (by rw [breakMap_zero hq, breakMap_eight hq, squareLoop_zero, squareLoop_eight]) hs,
    squareLoop_mem_image_Icc_iff (mapsTo_breakMap hq hr hs) hr, squareLoop_mem_image_Icc_iff hs hq,
    breakMap_eq_eight_iff hq hr]
  simp only [mem_Icc, breakMap_le_iff hq hr, breakMap_nonneg hq hr hs.1, hs.1, true_and]

/-- The right side of the square: `squareLoop '' [0, 2] = {1} × [-1, 1]`. -/
theorem image_squareLoop_Icc_zero_two :
    squareLoop '' Icc 0 2 = {x | x 0 = 1 ∧ |x 1| ≤ 1} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [squareLoop_of_mem_Icc_zero_two ht]
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, true_and, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨h0, h1⟩
    rw [abs_le] at h1
    refine ⟨x 1 + 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [squareLoop_of_mem_Icc_zero_two ⟨by linarith, by linarith⟩]
    ext i
    fin_cases i
    · simp [h0]
    · simp

end ArcMove

/-! ### PL disks with a marked boundary arc -/

/-- **The planar PL Schoenflies theorem with a marked arc.** Let `φ` be a bi-PL chart of a PL circle
`P ⊆ ℝ²` onto the square boundary and `0 < q < 8`. Then `P` bounds a PL disk `B` with a bi-PL
chart onto the closed square carrying exactly `P` onto the square boundary and exactly the arc
`φ⁻¹ (squareLoop '' [0, q])` onto the right side `squareLoop '' [0, 2]`. -/
theorem PLHomeo.exists_isPLBallFilling_arc {P : Set (Fin 2 → ℝ)} (φ : PLHomeo P (diskBoundary 2))
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 8) :
    ∃ B, frontier B = P ∧ ∃ Φ : PLHomeo B (closedDisk 2),
      (∀ x : B, (Φ.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (x : Fin 2 → ℝ) ∈ P) ∧
      ∀ x : B, (Φ.homeo x : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 2 ↔
        ∃ hx : (x : Fin 2 → ℝ) ∈ P, (φ.homeo ⟨x, hx⟩ : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 q := by
  have h2 : (2 : ℝ) ∈ Ioo (0 : ℝ) 8 := ⟨by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := ballFilling_two ⟨φ⟩
  obtain ⟨Φ, hΦ, hΦφ⟩ := hB.exists_extend (φ.trans (squareArcMove hq h2))
  have hside : squareLoop '' Icc 0 2 ⊆ diskBoundary 2 := by
    rw [← image_squareLoop]
    exact image_mono (Icc_subset_Icc le_rfl (by norm_num))
  refine ⟨B, hB.frontier_eq, Φ, hΦ, fun x => ?_⟩
  have key : ∀ hx : (x : Fin 2 → ℝ) ∈ P, (Φ.homeo x : Fin 2 → ℝ) =
      (squareArcMove hq h2).homeo (φ.homeo ⟨x, hx⟩) := fun hx => hΦφ ⟨x, hx⟩
  constructor
  · intro h
    have hx := (hΦ x).1 (hside h)
    refine ⟨hx, ?_⟩
    rw [key hx, squareArcMove_mem_iff] at h
    exact h
  · rintro ⟨hx, h⟩
    rw [key hx, squareArcMove_mem_iff]
    exact h

end FCT.Geometry
