module

public import FCT.Alexander.SphereDisk

/-!
# Moving disks around the cube boundary

Bi-PL self-maps of the boundary of the cube of `ℝ³`, used to bring a PL disk into the position of
`exists_plHomeo_diskBoundary_of_upper_subset` (step 7 of the native Alexander theorem, PLAN §5.2
W3).

* **Knot maps** (`knotMap l h l' h'`): the PL bijection of the line through `(-3, -3)`, `(l, l')`,
  `(h, h')`, `(3, 3)`, linear in between and beyond, with inverse `knotMap l' h' l h`; it is an
  order isomorphism (`knotMap_le_knotMap_iff`).
* **Square knot maps** (`knotChart p δ`): the coordinatewise knot map of the square `[-3, 3]²`
  onto itself carrying the small square `closedBall p δ` exactly onto `closedBall 0 2`
  (`knotChart_mem_closedBall_two_iff`) and the boundary onto the boundary.
* **Lifting planar maps to the cube boundary** (`PLHomeo.capLift`): a bi-PL self-map `h` of the
  square `[-3, 3]²` preserving its boundary is conjugated by the cap chart to a self-map of the cube
  boundary without the open top face, and extended over the top face by `y ↦ h (3y) / 3`.
* **The flip** `(t, y) ↦ (-t, y)` (`flipChart`), exchanging the top and bottom faces.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric TauCeti

namespace FCT.Geometry

/-! ### Knot maps of the line -/

section Knot

variable {l h l' h' u v : ℝ}

/-- The PL map of the line through `(-3, -3)`, `(l, l')`, `(h, h')` and `(3, 3)`. -/
noncomputable def knotMap (l h l' h' u : ℝ) : ℝ :=
  l' + (h' - l') / (h - l) * (max l (min u h) - l) + (l' + 3) / (l + 3) * min (u - l) 0 +
    (3 - h') / (3 - h) * max (u - h) 0

/-- The hypotheses on the knots: `-3 < l < h < 3`. -/
def KnotOK (l h : ℝ) : Prop := -3 < l ∧ l < h ∧ h < 3

theorem knotMap_of_le (hk : KnotOK l h) (hu : u ≤ l) :
    knotMap l h l' h' u = l' + (l' + 3) / (l + 3) * (u - l) := by
  have h1 : max l (min u h) = l := max_eq_left ((min_le_left _ _).trans hu)
  rw [knotMap, h1, min_eq_left (by linarith), max_eq_right (by linarith [hk.2.1])]
  ring

theorem knotMap_of_mem (hl : l ≤ u) (hh : u ≤ h) :
    knotMap l h l' h' u = l' + (h' - l') / (h - l) * (u - l) := by
  rw [knotMap, min_eq_left hh, max_eq_right hl, min_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

theorem knotMap_of_ge (hk : KnotOK l h) (hu : h ≤ u) :
    knotMap l h l' h' u = h' + (3 - h') / (3 - h) * (u - h) := by
  have hlh : h - l ≠ 0 := by linarith [hk.2.1]
  rw [knotMap, min_eq_right hu, max_eq_right hk.2.1.le, min_eq_right (by linarith [hk.2.1]),
    max_eq_left (by linarith)]
  field_simp
  ring

theorem knotMap_monotone (hk : KnotOK l h) (hk' : KnotOK l' h') : Monotone (knotMap l h l' h') :=
  fun u v huv => by
    have c1 : 0 ≤ (h' - l') / (h - l) := div_nonneg (by linarith [hk'.2.1]) (by linarith [hk.2.1])
    have c2 : 0 ≤ (l' + 3) / (l + 3) := div_nonneg (by linarith [hk'.1]) (by linarith [hk.1])
    have c3 : 0 ≤ (3 - h') / (3 - h) := div_nonneg (by linarith [hk'.2.2]) (by linarith [hk.2.2])
    have m1 : max l (min u h) ≤ max l (min v h) := max_le_max le_rfl (min_le_min huv le_rfl)
    have m2 : min (u - l) 0 ≤ min (v - l) 0 := min_le_min (by linarith) le_rfl
    have m3 : max (u - h) 0 ≤ max (v - h) 0 := max_le_max (by linarith) le_rfl
    unfold knotMap
    have := mul_le_mul_of_nonneg_left m1 c1
    have := mul_le_mul_of_nonneg_left m2 c2
    have := mul_le_mul_of_nonneg_left m3 c3
    linarith

theorem knotMap_knotMap (hk : KnotOK l h) (hk' : KnotOK l' h') (u : ℝ) :
    knotMap l' h' l h (knotMap l h l' h' u) = u := by
  have hl3 : l + 3 ≠ 0 := by linarith [hk.1]
  have hl3' : l' + 3 ≠ 0 := by linarith [hk'.1]
  have hh3 : 3 - h ≠ 0 := by linarith [hk.2.2]
  have hh3' : 3 - h' ≠ 0 := by linarith [hk'.2.2]
  have hlh : h - l ≠ 0 := by linarith [hk.2.1]
  have hlh' : h' - l' ≠ 0 := by linarith [hk'.2.1]
  rcases le_total u l with hu | hu
  · have e := knotMap_of_le (l' := l') (h' := h') hk hu
    have hv : knotMap l h l' h' u ≤ l' := by
      rw [e]
      have : (l' + 3) / (l + 3) * (u - l) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith [hk'.1]) (by linarith [hk.1]))
          (by linarith)
      linarith
    rw [knotMap_of_le hk' hv, e]
    field_simp
    ring
  · rcases le_total u h with hu' | hu'
    · have e := knotMap_of_mem (l' := l') (h' := h') hu hu'
      have hv1 : l' ≤ knotMap l h l' h' u := by
        rw [e]
        have : 0 ≤ (h' - l') / (h - l) * (u - l) :=
          mul_nonneg (div_nonneg (by linarith [hk'.2.1]) (by linarith [hk.2.1])) (by linarith)
        linarith
      have hv2 : knotMap l h l' h' u ≤ h' := by
        have := knotMap_monotone (l' := l') (h' := h') hk hk' hu'
        rwa [knotMap_of_mem (le_of_lt hk.2.1) le_rfl, div_mul_cancel₀ _ hlh,
          add_sub_cancel] at this
      rw [knotMap_of_mem hv1 hv2, e]
      field_simp
      ring
    · have e := knotMap_of_ge (l' := l') (h' := h') hk hu'
      have hv : h' ≤ knotMap l h l' h' u := by
        rw [e]
        have : 0 ≤ (3 - h') / (3 - h) * (u - h) :=
          mul_nonneg (div_nonneg (by linarith [hk'.2.2]) (by linarith [hk.2.2])) (by linarith)
        linarith
      rw [knotMap_of_ge hk' hv, e]
      field_simp
      ring

theorem knotMap_le_knotMap_iff (hk : KnotOK l h) (hk' : KnotOK l' h') :
    knotMap l h l' h' u ≤ knotMap l h l' h' v ↔ u ≤ v := by
  refine ⟨fun huv => ?_, fun huv => knotMap_monotone hk hk' huv⟩
  have := knotMap_monotone hk' hk huv
  rwa [knotMap_knotMap hk hk', knotMap_knotMap hk hk'] at this

theorem knotMap_neg_three (hk : KnotOK l h) : knotMap l h l' h' (-3) = -3 := by
  rw [knotMap_of_le hk hk.1.le]
  have : l + 3 ≠ 0 := by linarith [hk.1]
  field_simp
  ring

theorem knotMap_three (hk : KnotOK l h) : knotMap l h l' h' 3 = 3 := by
  rw [knotMap_of_ge hk hk.2.2.le]
  have : 3 - h ≠ 0 := by linarith [hk.2.2]
  field_simp
  ring

theorem knotMap_left (hk : KnotOK l h) : knotMap l h l' h' l = l' := by
  rw [knotMap_of_mem le_rfl hk.2.1.le]; ring

theorem knotMap_right (hk : KnotOK l h) : knotMap l h l' h' h = h' := by
  have : h - l ≠ 0 := by linarith [hk.2.1]
  rw [knotMap_of_mem hk.2.1.le le_rfl]; field_simp; ring

theorem abs_knotMap_le_three_iff (hk : KnotOK l h) (hk' : KnotOK l' h') :
    |knotMap l h l' h' u| ≤ 3 ↔ |u| ≤ 3 := by
  have e1 := knotMap_le_knotMap_iff hk hk' (u := -3) (v := u)
  have e2 := knotMap_le_knotMap_iff hk hk' (u := u) (v := 3)
  rw [knotMap_neg_three hk] at e1
  rw [knotMap_three hk] at e2
  rw [abs_le, abs_le, e1, e2]

theorem knotMap_inj (hk : KnotOK l h) (hk' : KnotOK l' h') {a b : ℝ} :
    knotMap l h l' h' a = knotMap l h l' h' b ↔ a = b :=
  ⟨fun e => le_antisymm ((knotMap_le_knotMap_iff hk hk').1 e.le)
    ((knotMap_le_knotMap_iff hk hk').1 e.ge), fun e => e ▸ rfl⟩

theorem abs_knotMap_eq_three_iff (hk : KnotOK l h) (hk' : KnotOK l' h') :
    |knotMap l h l' h' u| = 3 ↔ |u| = 3 := by
  have e1 := knotMap_inj hk hk' (a := u) (b := 3)
  have e2 := knotMap_inj hk hk' (a := u) (b := -3)
  rw [knotMap_three hk] at e1
  rw [knotMap_neg_three hk] at e2
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 3), abs_eq (by norm_num : (0 : ℝ) ≤ 3), e1, e2]

theorem knotMap_mem_Icc_iff (hk : KnotOK l h) (hk' : KnotOK l' h') :
    knotMap l h l' h' u ∈ Icc l' h' ↔ u ∈ Icc l h := by
  have e1 := knotMap_le_knotMap_iff hk hk' (u := l) (v := u)
  have e2 := knotMap_le_knotMap_iff hk hk' (u := u) (v := h)
  rw [knotMap_left hk] at e1
  rw [knotMap_right hk] at e2
  rw [mem_Icc, mem_Icc, e1, e2]

theorem isPLOn_knotMap_comp {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {s : Set E} {φ : E → ℝ} (hφ : TauCeti.IsPLOn φ s) (l h l' h' : ℝ) :
    TauCeti.IsPLOn (fun x => knotMap l h l' h' (φ x)) s := by
  unfold knotMap
  have hc := fun c : ℝ => isPLOn_const (s := s) c
  exact ((((hc l').add (((hc l).max (hφ.min (hc h))).add_const (-l) |>.const_mul
    ((h' - l') / (h - l)))).add ((hφ.add_const (-l)).min (hc 0) |>.const_mul
    ((l' + 3) / (l + 3)))).add ((hφ.add_const (-h)).max (hc 0) |>.const_mul
    ((3 - h') / (3 - h)))).congr fun x _ => by
      simp only [sub_eq_add_neg]

end Knot

/-! ### Knot maps of the square -/

section KnotChart

/-- In the square of radius `3`, a point is on the boundary exactly when a coordinate is `±3`. -/
theorem norm_eq_three_iff {w : Fin 2 → ℝ} (hw : ‖w‖ ≤ 3) : ‖w‖ = 3 ↔ ∃ i, |w i| = 3 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_abs_apply_eq_norm w
    exact ⟨i, hi.trans h⟩
  · rintro ⟨i, hi⟩
    refine le_antisymm hw ?_
    rw [← hi, ← Real.norm_eq_abs]
    exact norm_le_pi_norm w i

/-- The admissibility of a small square `closedBall p δ` inside the square of radius `3`. -/
theorem knotOK_of_norm_add_lt {p : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hp : ‖p‖ + δ < 3)
    (i : Fin 2) : KnotOK (p i - δ) (p i + δ) := by
  have := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm p i)
  rw [abs_le] at this
  -- `|p i| ≤ ‖p‖`
  have h1 := (abs_le.1 ((Real.norm_eq_abs (p i)).symm ▸ norm_le_pi_norm p i))
  exact ⟨by linarith [h1.1], by linarith, by linarith [h1.2]⟩

theorem knotOK_two : KnotOK (-2) 2 := ⟨by norm_num, by norm_num, by norm_num⟩

variable {p : Fin 2 → ℝ} {δ : ℝ}

/-- The coordinatewise knot map carrying `closedBall p δ` onto `closedBall 0 2`. -/
noncomputable def knotSq (p : Fin 2 → ℝ) (δ : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => knotMap (p i - δ) (p i + δ) (-2) 2 (z i)

/-- Its inverse. -/
noncomputable def knotSqInv (p : Fin 2 → ℝ) (δ : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => knotMap (-2) 2 (p i - δ) (p i + δ) (z i)

theorem isPLOn_knotSq (p : Fin 2 → ℝ) (δ : ℝ) (s : Set (Fin 2 → ℝ)) :
    TauCeti.IsPLOn (knotSq p δ) s :=
  isPLOn_pi_fin fun i => isPLOn_knotMap_comp (isPLOn_apply i s) _ _ _ _

theorem isPLOn_knotSqInv (p : Fin 2 → ℝ) (δ : ℝ) (s : Set (Fin 2 → ℝ)) :
    TauCeti.IsPLOn (knotSqInv p δ) s :=
  isPLOn_pi_fin fun i => isPLOn_knotMap_comp (isPLOn_apply i s) _ _ _ _

theorem norm_le_three_iff {w : Fin 2 → ℝ} : ‖w‖ ≤ 3 ↔ ∀ i, |w i| ≤ 3 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  simp only [Real.norm_eq_abs]

theorem knotSq_mem_iff {l h l' h' : Fin 2 → ℝ} (hk : ∀ i, KnotOK (l i) (h i))
    (hk' : ∀ i, KnotOK (l' i) (h' i)) {z : Fin 2 → ℝ} :
    ‖fun i => knotMap (l i) (h i) (l' i) (h' i) (z i)‖ ≤ 3 ↔ ‖z‖ ≤ 3 := by
  rw [norm_le_three_iff, norm_le_three_iff]
  exact forall_congr' fun i => abs_knotMap_le_three_iff (hk i) (hk' i)

theorem knotSq_boundary_iff {l h l' h' : Fin 2 → ℝ} (hk : ∀ i, KnotOK (l i) (h i))
    (hk' : ∀ i, KnotOK (l' i) (h' i)) {z : Fin 2 → ℝ} (hz : ‖z‖ ≤ 3) :
    ‖fun i => knotMap (l i) (h i) (l' i) (h' i) (z i)‖ = 3 ↔ ‖z‖ = 3 := by
  rw [norm_eq_three_iff ((knotSq_mem_iff hk hk').2 hz), norm_eq_three_iff hz]
  exact exists_congr fun i => abs_knotMap_eq_three_iff (hk i) (hk' i)

/-- **The square knot map**: a bi-PL self-map of the square of radius `3` keeping its boundary,
carrying `closedBall p δ` onto `closedBall 0 2`. -/
noncomputable def knotChart (hδ : 0 < δ) (hp : ‖p‖ + δ < 3) :
    PLHomeo (closedBall (0 : Fin 2 → ℝ) 3) (closedBall (0 : Fin 2 → ℝ) 3) :=
  PLHomeo.ofIsPLOn (knotSq p δ) (knotSqInv p δ) (isPLOn_knotSq p δ _) (isPLOn_knotSqInv p δ _)
    (fun _ hz => mem_closedBall_zero_iff.2 ((knotSq_mem_iff (knotOK_of_norm_add_lt hδ hp)
      fun _ => knotOK_two).2 (mem_closedBall_zero_iff.1 hz)))
    (fun _ hz => mem_closedBall_zero_iff.2 ((knotSq_mem_iff (fun _ => knotOK_two)
      (knotOK_of_norm_add_lt hδ hp)).2 (mem_closedBall_zero_iff.1 hz)))
    (fun _ _ => funext fun i => knotMap_knotMap (knotOK_of_norm_add_lt hδ hp i) knotOK_two _)
    (fun _ _ => funext fun i => knotMap_knotMap knotOK_two (knotOK_of_norm_add_lt hδ hp i) _)

theorem knotChart_apply (hδ : 0 < δ) (hp : ‖p‖ + δ < 3) (z : closedBall (0 : Fin 2 → ℝ) 3) :
    ((knotChart hδ hp).homeo z : Fin 2 → ℝ) = knotSq p δ z := rfl

theorem knotChart_symm_apply (hδ : 0 < δ) (hp : ‖p‖ + δ < 3) (z : closedBall (0 : Fin 2 → ℝ) 3) :
    ((knotChart hδ hp).homeo.symm z : Fin 2 → ℝ) = knotSqInv p δ z := rfl

theorem knotChart_sphere_iff (hδ : 0 < δ) (hp : ‖p‖ + δ < 3) (z : closedBall (0 : Fin 2 → ℝ) 3) :
    ((knotChart hδ hp).homeo z : Fin 2 → ℝ) ∈ sphere 0 3 ↔ (z : Fin 2 → ℝ) ∈ sphere 0 3 := by
  rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, knotChart_apply]
  exact knotSq_boundary_iff (knotOK_of_norm_add_lt hδ hp) (fun _ => knotOK_two)
    (mem_closedBall_zero_iff.1 z.2)

/-- The small square goes exactly onto the square of radius `2`. -/
theorem knotSq_mem_closedBall_two_iff (hδ : 0 < δ) (hp : ‖p‖ + δ < 3) (z : Fin 2 → ℝ) :
    knotSq p δ z ∈ closedBall (0 : Fin 2 → ℝ) 2 ↔ z ∈ closedBall p δ := by
  rw [mem_closedBall_zero_iff, mem_closedBall, dist_pi_le_iff hδ.le,
    pi_norm_le_iff_of_nonneg (by norm_num)]
  refine forall_congr' fun i => ?_
  rw [Real.norm_eq_abs, Real.dist_eq, abs_le, abs_le, ← mem_Icc,
    show (-δ ≤ z i - p i ∧ z i - p i ≤ δ) ↔ z i ∈ Icc (p i - δ) (p i + δ) by
      rw [mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith]
  exact knotMap_mem_Icc_iff (knotOK_of_norm_add_lt hδ hp i) knotOK_two

end KnotChart

/-! ### Lifting to the cube boundary -/

section Lift

/-- The square of radius `3` is a polyhedral set. -/
theorem isPolyhedralSet_closedBall_three :
    IsPolyhedralSet (closedBall (0 : Fin 2 → ℝ) 3) ∧ IsCompact (closedBall (0 : Fin 2 → ℝ) 3) :=
  PLHomeo.scaleThree.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
    (isCompact_closedDisk 2)

theorem isPolyhedralSet_capDomain : IsPolyhedralSet capDomain :=
  (capChart.symm.isPolyhedralSet isPolyhedralSet_closedBall_three.1
    isPolyhedralSet_closedBall_three.2).1

theorem isPolyhedralSet_topFace : IsPolyhedralSet (prism {1} (closedDisk 2)) :=
  ((PLHomeo.levelPrism 1 (closedDisk 2)).symm.isPolyhedralSet
    (isConvexPolyhedron_closedDisk 2).isPolyhedralSet (isCompact_closedDisk 2)).1

theorem capInv_mem_top {z : Fin 2 → ℝ} (hz : ‖z‖ = 3) :
    capInv z = Fin.cons 1 ((1 / 3 : ℝ) • z) := by
  have hy : (1 / 3 : ℝ) • z ∈ diskBoundary 2 := by
    rw [diskBoundary, mem_sphere_zero_iff_norm, norm_smul, hz, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    norm_num
  rw [← capInv_smul_three hy, smul_smul]
  norm_num

variable (Ψ : PLHomeo (closedBall (0 : Fin 2 → ℝ) 3) (closedBall (0 : Fin 2 → ℝ) 3))
  (hΨ : ∀ z, (Ψ.homeo z : Fin 2 → ℝ) ∈ sphere 0 3 ↔ (z : Fin 2 → ℝ) ∈ sphere 0 3)

/-- The lower piece of the lift: `Ψ` conjugated by the cap chart. -/
noncomputable def PLHomeo.capLower : PLHomeo capDomain capDomain :=
  capChart.trans (Ψ.trans capChart.symm)

/-- The upper piece of the lift: `y ↦ Ψ (3y) / 3` on the top face. -/
noncomputable def PLHomeo.capUpper : PLHomeo (FCT.Geometry.prism {1} (closedDisk 2)) (FCT.Geometry.prism {1} (closedDisk 2)) :=
  (PLHomeo.levelPrism 1 (closedDisk 2)).trans ((PLHomeo.scaleThree.trans
    (Ψ.trans PLHomeo.scaleThree.symm)).trans (PLHomeo.levelPrism 1 (closedDisk 2)).symm)

theorem PLHomeo.capLower_apply (x : capDomain) :
    (Ψ.capLower.homeo x : Fin 3 → ℝ) =
      capInv (Ψ.homeo ⟨capMap x, capMap_mem x.2⟩ : Fin 2 → ℝ) := rfl

theorem PLHomeo.capUpper_apply (x : FCT.Geometry.prism {1} (closedDisk 2)) :
    (Ψ.capUpper.homeo x : Fin 3 → ℝ) = Fin.cons 1 ((1 / 3 : ℝ) •
      (Ψ.homeo ⟨(3 : ℝ) • Fin.tail (x : Fin 3 → ℝ),
        (PLHomeo.scaleThree.homeo ⟨_, x.2.2⟩).2⟩ : Fin 2 → ℝ)) := rfl

include hΨ in
theorem PLHomeo.capLift_hag : ∀ x (h₁ : x ∈ FCT.Geometry.prism {1} (closedDisk 2)) (h₂ : x ∈ capDomain),
    (Ψ.capUpper.homeo ⟨x, h₁⟩ : Fin 3 → ℝ) = Ψ.capLower.homeo ⟨x, h₂⟩ := by
  intro x h₁ h₂
  have hx0 : x 0 = 1 := mem_singleton_iff.1 h₁.1
  rw [Ψ.capUpper_apply, Ψ.capLower_apply]
  have e : (⟨capMap x, capMap_mem h₂⟩ : closedBall (0 : Fin 2 → ℝ) 3) =
      ⟨(3 : ℝ) • Fin.tail x, (PLHomeo.scaleThree.homeo ⟨_, h₁.2⟩).2⟩ :=
    Subtype.ext (capMap_of_top hx0 (mem_closedBall_zero_iff.1 h₁.2))
  rw [e]
  have hs : ‖(Ψ.homeo ⟨(3 : ℝ) • Fin.tail x, (PLHomeo.scaleThree.homeo ⟨_, h₁.2⟩).2⟩ :
      Fin 2 → ℝ)‖ = 3 := by
    rw [← mem_sphere_zero_iff_norm, hΨ, mem_sphere_zero_iff_norm]
    change ‖(3 : ℝ) • Fin.tail x‖ = 3
    rcases mem_capDomain_iff.1 h₂ with ⟨h0, -⟩ | ⟨-, ht⟩
    · rw [hx0] at h0; norm_num at h0
    · rw [norm_smul, ht, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  rw [capInv_mem_top hs]

include hΨ in
theorem PLHomeo.capLift_hYB : ∀ y (h₁ : y ∈ FCT.Geometry.prism {1} (closedDisk 2)), y ∈ capDomain →
    (Ψ.capUpper.homeo.symm ⟨y, h₁⟩ : Fin 3 → ℝ) ∈ capDomain := by
  intro y h₁ h₂
  have hy0 : y 0 = 1 := mem_singleton_iff.1 h₁.1
  have ht : ‖Fin.tail y‖ = 1 := by
    rcases mem_capDomain_iff.1 h₂ with ⟨h0, -⟩ | ⟨-, ht⟩
    · rw [hy0] at h0; norm_num at h0
    · exact ht
  set x := Ψ.capUpper.homeo.symm ⟨y, h₁⟩
  have hx := Ψ.capUpper.homeo.apply_symm_apply ⟨y, h₁⟩
  have hx1 : (x : Fin 3 → ℝ) 0 = 1 := mem_singleton_iff.1 x.2.1
  refine mem_capDomain_iff.2 (Or.inr ⟨by rw [hx1, abs_one], ?_⟩)
  -- the tail of `x` is on the square boundary, since `Ψ` keeps the boundary
  have hxt := congrArg (fun q : FCT.Geometry.prism {1} (closedDisk 2) => Fin.tail (q : Fin 3 → ℝ)) hx
  simp only [Ψ.capUpper_apply, Fin.tail_cons] at hxt
  have h3 : ‖(Ψ.homeo ⟨(3 : ℝ) • Fin.tail (x : Fin 3 → ℝ),
      (PLHomeo.scaleThree.homeo ⟨_, x.2.2⟩).2⟩ : Fin 2 → ℝ)‖ = 3 := by
    have := congrArg norm hxt
    rw [norm_smul, ht, Real.norm_eq_abs, abs_of_pos (by norm_num)] at this
    linarith
  rw [← mem_sphere_zero_iff_norm, hΨ, mem_sphere_zero_iff_norm] at h3
  change ‖(3 : ℝ) • Fin.tail (x : Fin 3 → ℝ)‖ = 3 at h3
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h3
  linarith

/-- **Lifting a planar map to the cube boundary.** A bi-PL self-map `Ψ` of the square of
radius `3` keeping its boundary lifts to a bi-PL self-map of the cube boundary: `Ψ` in the cap
chart below the top face, `y ↦ Ψ (3y) / 3` on the top face. -/
noncomputable def PLHomeo.capLift : PLHomeo (diskBoundary 3) (diskBoundary 3) :=
  ((PLHomeo.ofEq diskBoundary_three_eq_union.symm).trans
    (Ψ.capUpper.glue Ψ.capLower isPolyhedralSet_topFace isPolyhedralSet_capDomain
      isPolyhedralSet_topFace isPolyhedralSet_capDomain (Ψ.capLift_hag hΨ) (Ψ.capLift_hYB hΨ))).trans
    (PLHomeo.ofEq diskBoundary_three_eq_union)

theorem PLHomeo.capLift_apply_of_mem {x : diskBoundary 3} (hx : (x : Fin 3 → ℝ) ∈ capDomain) :
    ((Ψ.capLift hΨ).homeo x : Fin 3 → ℝ) =
      capInv (Ψ.homeo ⟨capMap x, capMap_mem hx⟩ : Fin 2 → ℝ) :=
  PLHomeo.glue_apply_right Ψ.capUpper Ψ.capLower (hB₁ := isPolyhedralSet_topFace)
    (hB₂ := isPolyhedralSet_capDomain) (hY₁ := isPolyhedralSet_topFace)
    (hY₂ := isPolyhedralSet_capDomain) (hag := Ψ.capLift_hag hΨ) (hYB := Ψ.capLift_hYB hΨ) hx

theorem PLHomeo.capLift_apply_of_top {x : diskBoundary 3}
    (hx : (x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2)) :
    ((Ψ.capLift hΨ).homeo x : Fin 3 → ℝ) = Ψ.capUpper.homeo ⟨x, hx⟩ :=
  PLHomeo.glue_apply_left Ψ.capUpper Ψ.capLower (hB₁ := isPolyhedralSet_topFace)
    (hB₂ := isPolyhedralSet_capDomain) (hY₁ := isPolyhedralSet_topFace)
    (hY₂ := isPolyhedralSet_capDomain) (hag := Ψ.capLift_hag hΨ) (hYB := Ψ.capLift_hYB hΨ) hx

end Lift

/-! ### The flip -/

section Flip

/-- The flip `(t, y) ↦ (-t, y)`. -/
noncomputable def flipMap : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ((prismCLE 2 : ℝ × (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)).comp
    (((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))).comp
    ((prismCLE 2).symm : (Fin 3 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ))

theorem flipMap_apply_zero (x : Fin 3 → ℝ) : flipMap x 0 = -x 0 := by simp [flipMap]

theorem tail_flipMap (x : Fin 3 → ℝ) : Fin.tail (flipMap x) = Fin.tail x := by
  ext i; simp [flipMap, Fin.tail]

theorem flipMap_flipMap (x : Fin 3 → ℝ) : flipMap (flipMap x) = x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [flipMap_apply_zero, flipMap_apply_zero, neg_neg]
  · change Fin.tail (flipMap (flipMap x)) j = Fin.tail x j
    rw [tail_flipMap, tail_flipMap]

theorem norm_flipMap (x : Fin 3 → ℝ) : ‖flipMap x‖ = ‖x‖ := by
  rw [norm_eq_max_abs_tail, norm_eq_max_abs_tail x, flipMap_apply_zero, abs_neg, tail_flipMap]

/-- The flip as a bi-PL self-map of the cube boundary. -/
noncomputable def flipChart : PLHomeo (diskBoundary 3) (diskBoundary 3) :=
  PLHomeo.ofIsPLOn flipMap flipMap (TauCeti.isPLOn_continuousAffineMap flipMap.toContinuousAffineMap _)
    (TauCeti.isPLOn_continuousAffineMap flipMap.toContinuousAffineMap _)
    (fun x hx => by
      rw [diskBoundary, mem_sphere_zero_iff_norm, norm_flipMap]; exact mem_sphere_zero_iff_norm.1 hx)
    (fun x hx => by
      rw [diskBoundary, mem_sphere_zero_iff_norm, norm_flipMap]; exact mem_sphere_zero_iff_norm.1 hx)
    (fun x _ => flipMap_flipMap x) (fun x _ => flipMap_flipMap x)

theorem flipChart_apply (x : diskBoundary 3) : (flipChart.homeo x : Fin 3 → ℝ) = flipMap x := rfl

end Flip

end FCT.Geometry
