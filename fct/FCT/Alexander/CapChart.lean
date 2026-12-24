module

public import FCT.Alexander.Gluing
public import FCT.Alexander.PLArith
public import FCT.Alexander.StarMove

/-!
# The cube boundary without its open top face is a square

The boundary of the cube of `ℝ³` with the open top face removed,

  `capDomain = diskBoundary 3 \ ({1} × openDisk)`,

is bi-PL homeomorphic to the square `[-3, 3]²` (`capChart`). The chart is an explicit formula,
with no triangulation: write a point as `(t, y)` with height `t = x 0` and `y = Fin.tail x`. The
bottom face (`t = -1`) is kept fixed (`capMap_of_bottom`), and the wall at height `t` is the square
boundary `‖y‖ = 1`, which is spread onto the square of radius `t + 2` by the coordinatewise map

  `u ↦ capStretch (t + 1) u = u + max (-(t + 1)) (min (2u) (t + 1))`,

a PL bijection of `ℝ` (inverse `capShrink`, `v ↦ v - max (-s) (min (2v/3) s)`) that is odd,
increasing and carries `[-1, 1]` onto `[-(t + 2), t + 2]`. Since it acts coordinatewise and
commutes with absolute values, it carries the sup norm `1` to `t + 2`: the chart sends the point to
norm `‖y‖ + t + 1` (`norm_capMap`), the rim of the removed face to the boundary of the square
(`capMap_of_top`: there it is `y ↦ 3y`). A radial projection from a point above the face would
be projective, not PL; spreading the walls coordinatewise is the PL substitute.

This chart turns subsets of the cube boundary missing the open top face into planar sets. It is the
planar picture of step 7 of the native Alexander theorem (PLAN §5.2 W3): a disk of the cube
boundary containing a neighbourhood of the top face has planar complement, a disk by the planar
Schoenflies theorem (`FCT.Alexander.SphereDisk`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Clamped stretches of the line -/

section Stretch

variable {s a u v : ℝ}

/-- The symmetric clamp of `a` to `[-s, s]`. -/
def symClamp (s a : ℝ) : ℝ := max (-s) (min a s)

/-- The PL stretch `u ↦ u + symClamp s (2 u)`: slope `3` on `[-s/2, s/2]`, slope `1` outside. -/
def capStretch (s u : ℝ) : ℝ := u + symClamp s (2 * u)

/-- The inverse of `capStretch s` (`capShrink_capStretch`, `capStretch_capShrink`). -/
noncomputable def capShrink (s v : ℝ) : ℝ := v - symClamp s (2 / 3 * v)

theorem capShrink_capStretch (hs : 0 ≤ s) (u : ℝ) : capShrink s (capStretch s u) = u := by
  simp only [capShrink, capStretch, symClamp, max_def, min_def]
  split_ifs <;> linarith

theorem capStretch_capShrink (hs : 0 ≤ s) (v : ℝ) : capStretch s (capShrink s v) = v := by
  simp only [capShrink, capStretch, symClamp, max_def, min_def]
  split_ifs <;> linarith

@[simp]
theorem capStretch_zero (u : ℝ) : capStretch 0 u = u := by
  simp only [capStretch, symClamp, max_def, min_def]
  split_ifs <;> linarith

@[simp]
theorem capShrink_zero (v : ℝ) : capShrink 0 v = v := by
  simp only [capShrink, symClamp, max_def, min_def]
  split_ifs <;> linarith

theorem capStretch_one (hs : 0 ≤ s) (hs' : s ≤ 2) : capStretch s 1 = 1 + s := by
  simp only [capStretch, symClamp, max_def, min_def]
  split_ifs <;> linarith

theorem capShrink_one_add (hs : 0 ≤ s) (hs' : s ≤ 2) : capShrink s (1 + s) = 1 := by
  rw [← capStretch_one hs hs', capShrink_capStretch hs]

theorem capStretch_two_of_abs_le (hu : |u| ≤ 1) : capStretch 2 u = 3 * u := by
  rw [abs_le] at hu
  simp only [capStretch, symClamp, max_def, min_def]
  split_ifs <;> linarith

theorem abs_capStretch (hs : 0 ≤ s) (u : ℝ) : |capStretch s u| = capStretch s |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    simp only [capStretch, symClamp, max_def, min_def]
    split_ifs <;> linarith
  · rw [abs_of_nonpos h, abs_of_nonpos]
    · simp only [capStretch, symClamp, max_def, min_def]
      split_ifs <;> linarith
    · simp only [capStretch, symClamp, max_def, min_def]
      split_ifs <;> linarith

theorem abs_capShrink (hs : 0 ≤ s) (v : ℝ) : |capShrink s v| = capShrink s |v| := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    simp only [capShrink, symClamp, max_def, min_def]
    split_ifs <;> linarith
  · rw [abs_of_nonpos h, abs_of_nonpos]
    · simp only [capShrink, symClamp, max_def, min_def]
      split_ifs <;> linarith
    · simp only [capShrink, symClamp, max_def, min_def]
      split_ifs <;> linarith

theorem capStretch_mono (hs : 0 ≤ s) : Monotone (capStretch s) := fun u v huv => by
  simp only [capStretch, symClamp, max_def, min_def]
  split_ifs <;> linarith

theorem capShrink_mono (hs : 0 ≤ s) : Monotone (capShrink s) := fun u v huv => by
  simp only [capShrink, symClamp, max_def, min_def]
  split_ifs <;> linarith

end Stretch

/-! ### Sup norms of coordinatewise maps -/

section Norm

variable {n : ℕ}

/-- Some coordinate of a vector of `ℝⁿ⁺¹` realises its sup norm. -/
theorem exists_abs_apply_eq_norm (y : Fin (n + 1) → ℝ) : ∃ i, |y i| = ‖y‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (n + 1)))
    Finset.univ_nonempty fun b => ‖y b‖₊
  refine ⟨i, ?_⟩
  rw [Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs]

/-- A coordinatewise map by a monotone function commuting with absolute values multiplies sup
norms accordingly: `‖F ∘ y‖ = F ‖y‖`. -/
theorem norm_comp_eq {F : ℝ → ℝ} (hF : ∀ u, |F u| = F |u|) (hm : Monotone F)
    (y : Fin (n + 1) → ℝ) : ‖fun i => F (y i)‖ = F ‖y‖ := by
  obtain ⟨i, hi⟩ := exists_abs_apply_eq_norm y
  have h0 : 0 ≤ F ‖y‖ := by
    rw [← hi, ← hF]
    exact abs_nonneg _
  refine le_antisymm ((pi_norm_le_iff_of_nonneg h0).2 fun j => ?_) ?_
  · rw [Real.norm_eq_abs, hF]
    exact hm (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y j)
  · rw [← hi, ← hF]
    exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (fun i => F (y i)) i)

/-- The sup norm of `ℝⁿ⁺¹` is the larger of `|x 0|` and the norm of the tail. -/
theorem norm_eq_max_abs_tail (x : Fin (n + 1) → ℝ) : ‖x‖ = max |x 0| ‖Fin.tail x‖ := by
  have hle : ∀ r : ℝ, 0 ≤ r → (‖x‖ ≤ r ↔ |x 0| ≤ r ∧ ‖Fin.tail x‖ ≤ r) := fun r hr => by
    rw [pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr, Fin.forall_fin_succ,
      Real.norm_eq_abs]
    rfl
  refine le_antisymm ((hle _ ((abs_nonneg _).trans (le_max_left _ _))).2
    ⟨le_max_left _ _, le_max_right _ _⟩) (max_le ?_ ?_)
  · exact ((hle _ (norm_nonneg x)).1 le_rfl).1
  · exact ((hle _ (norm_nonneg x)).1 le_rfl).2

end Norm

/-! ### The chart -/

section Chart

/-- The cube boundary of `ℝ³` with the open top face removed. -/
def capDomain : Set (Fin 3 → ℝ) := diskBoundary 3 \ prism {1} (ball 0 1)

/-- The chart of `capDomain` onto the square of radius `3`: the wall at height `t` is spread
coordinatewise by `capStretch (t + 1)`. -/
def capMap (x : Fin 3 → ℝ) : Fin 2 → ℝ := fun i => capStretch (x 0 + 1) (Fin.tail x i)

/-- The level `max 0 (min (‖z‖ - 1) 2)` of a point of the square: `capMap` sends the wall at height
`t` to norm `t + 2`. -/
noncomputable def capLevel (z : Fin 2 → ℝ) : ℝ := max 0 (min (‖z‖ - 1) 2)

/-- The inverse of the chart. -/
noncomputable def capInv (z : Fin 2 → ℝ) : Fin 3 → ℝ :=
  Fin.cons (capLevel z - 1) fun i => capShrink (capLevel z) (z i)

theorem capLevel_nonneg (z : Fin 2 → ℝ) : 0 ≤ capLevel z := le_max_left _ _

theorem mem_capDomain_iff {x : Fin 3 → ℝ} :
    x ∈ capDomain ↔
      (x 0 = -1 ∧ ‖Fin.tail x‖ ≤ 1) ∨ (|x 0| ≤ 1 ∧ ‖Fin.tail x‖ = 1) := by
  simp only [capDomain, diskBoundary, mem_sdiff, mem_sphere_zero_iff_norm, mem_prism,
    mem_singleton_iff, mem_ball_zero_iff, norm_eq_max_abs_tail x, not_and, not_lt]
  constructor
  · rintro ⟨h, htop⟩
    rcases lt_or_eq_of_le (le_max_right _ _ |>.trans h.le) with ht | ht
    · have h0 : |x 0| = 1 := by
        rcases le_total |x 0| ‖Fin.tail x‖ with h' | h'
        · rw [max_eq_right h'] at h; linarith
        · rwa [max_eq_left h'] at h
      rcases abs_eq (zero_le_one) |>.1 h0 with h1 | h1
      · exact absurd (htop h1) (not_le.2 ht)
      · exact Or.inl ⟨h1, ht.le⟩
    · exact Or.inr ⟨h ▸ le_max_left _ _, ht⟩
  · rintro (⟨h0, ht⟩ | ⟨h0, ht⟩)
    · refine ⟨?_, fun h => by linarith⟩
      rw [h0, abs_neg, abs_one, max_eq_left ht]
    · exact ⟨by rw [ht, max_eq_right h0], fun _ => ht.ge⟩

theorem capMap_of_bottom {x : Fin 3 → ℝ} (h : x 0 = -1) : capMap x = Fin.tail x := by
  ext i
  simp [capMap, h]

/-- On the top face the chart is `y ↦ 3y`. -/
theorem capMap_of_top {x : Fin 3 → ℝ} (h : x 0 = 1) (ht : ‖Fin.tail x‖ ≤ 1) :
    capMap x = (3 : ℝ) • Fin.tail x := by
  ext i
  simp only [capMap, h, Pi.smul_apply, smul_eq_mul]
  norm_num
  rw [capStretch_two_of_abs_le]
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans ht

/-- **The norm of the chart**: a point of height `t` and tail `y` goes to norm `‖y‖ + t + 1`. -/
theorem norm_capMap {x : Fin 3 → ℝ} (hx : x ∈ capDomain) :
    ‖capMap x‖ = ‖Fin.tail x‖ + x 0 + 1 := by
  rcases mem_capDomain_iff.1 hx with ⟨h0, -⟩ | ⟨h0, ht⟩
  · rw [capMap_of_bottom h0, h0]; ring
  · rw [abs_le] at h0
    have hs : 0 ≤ x 0 + 1 := by linarith
    change ‖fun i => capStretch (x 0 + 1) (Fin.tail x i)‖ = _
    rw [norm_comp_eq (abs_capStretch hs) (capStretch_mono hs), ht,
      capStretch_one hs (by linarith)]
    ring

theorem capLevel_capMap {x : Fin 3 → ℝ} (hx : x ∈ capDomain) : capLevel (capMap x) = x 0 + 1 := by
  rw [capLevel, norm_capMap hx]
  rcases mem_capDomain_iff.1 hx with ⟨h0, ht⟩ | ⟨h0, ht⟩
  · rw [h0]
    rw [max_eq_left (min_le_of_left_le (by linarith))]
    ring
  · rw [abs_le] at h0
    rw [ht, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring

theorem capInv_capMap {x : Fin 3 → ℝ} (hx : x ∈ capDomain) : capInv (capMap x) = x := by
  have hs : 0 ≤ x 0 + 1 := capLevel_capMap hx ▸ capLevel_nonneg _
  rw [capInv, capLevel_capMap hx, add_sub_cancel_right]
  conv_rhs => rw [← Fin.cons_self_tail x]
  congr 1
  ext i
  exact capShrink_capStretch hs _

theorem capMap_capInv (z : Fin 2 → ℝ) : capMap (capInv z) = z := by
  ext i
  simp only [capMap, capInv, Fin.cons_zero, sub_add_cancel, Fin.tail_cons]
  exact capStretch_capShrink (capLevel_nonneg z) _

theorem capMap_mem {x : Fin 3 → ℝ} (hx : x ∈ capDomain) : capMap x ∈ closedBall 0 3 := by
  rw [mem_closedBall_zero_iff, norm_capMap hx]
  rcases mem_capDomain_iff.1 hx with ⟨h0, ht⟩ | ⟨h0, ht⟩
  · linarith
  · rw [abs_le] at h0; linarith

theorem capInv_mem {z : Fin 2 → ℝ} (hz : z ∈ closedBall 0 3) : capInv z ∈ capDomain := by
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_capDomain_iff]
  have h0 : capInv z 0 = capLevel z - 1 := rfl
  have ht : Fin.tail (capInv z) = fun i => capShrink (capLevel z) (z i) := rfl
  rcases le_total ‖z‖ 1 with h | h
  · have hl : capLevel z = 0 := by
      rw [capLevel, min_eq_left (by linarith), max_eq_left (by linarith)]
    left
    rw [h0, ht, hl]
    simp only [capShrink_zero, zero_sub, true_and]
    exact h
  · have hl : capLevel z = ‖z‖ - 1 := by
      rw [capLevel, min_eq_left (by linarith), max_eq_right (by linarith)]
    have hs := capLevel_nonneg z
    right
    rw [h0, ht, norm_comp_eq (abs_capShrink hs) (capShrink_mono hs), hl]
    refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
    have := capShrink_one_add (s := ‖z‖ - 1) (by linarith) (by linarith)
    rwa [add_sub_cancel] at this

theorem isPLOn_capMap (s : Set (Fin 3 → ℝ)) : TauCeti.IsPLOn capMap s := by
  refine isPLOn_pi_fin fun i => ?_
  have h0 : TauCeti.IsPLOn (fun x : Fin 3 → ℝ => x 0 + 1) s := (isPLOn_apply 0 s).add_const 1
  have hi : TauCeti.IsPLOn (fun x : Fin 3 → ℝ => x i.succ) s := isPLOn_apply i.succ s
  exact hi.add (h0.neg.max ((hi.const_mul 2).min h0))

theorem isPLOn_norm_fin {n : ℕ} (s : Set (Fin n → ℝ)) :
    TauCeti.IsPLOn (fun z : Fin n → ℝ => ‖z‖) s :=
  (isPLOn_polyGauge (cubeForm n) s).congr fun z _ => (polyGauge_cubeForm z).symm

theorem isPLOn_capLevel (s : Set (Fin 2 → ℝ)) : TauCeti.IsPLOn capLevel s :=
  (isPLOn_const 0 s).max (((isPLOn_norm_fin s).add_const (-1)).min (isPLOn_const 2 s)) |>.congr
    fun z _ => by simp [capLevel, sub_eq_add_neg]

theorem isPLOn_capInv (s : Set (Fin 2 → ℝ)) : TauCeti.IsPLOn capInv s := by
  refine isPLOn_pi_fin fun i => ?_
  have hl := isPLOn_capLevel s
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (hl.add_const (-1)).congr fun z _ => by simp [capInv, sub_eq_add_neg]
  · have hz : TauCeti.IsPLOn (fun z : Fin 2 → ℝ => z i) s := isPLOn_apply i s
    exact (hz.sub (hl.neg.max ((hz.const_mul (2 / 3)).min hl))).congr fun z _ => by
      simp [capInv, capShrink, symClamp]

/-- **The cube boundary without its open top face is a square**: a bi-PL homeomorphism of
`capDomain` onto the square `[-3, 3]²`. -/
noncomputable def capChart : PLHomeo capDomain (closedBall (0 : Fin 2 → ℝ) 3) :=
  PLHomeo.ofIsPLOn capMap capInv (isPLOn_capMap _) (isPLOn_capInv _) (fun _ hx => capMap_mem hx)
    (fun _ hz => capInv_mem hz) (fun _ hx => capInv_capMap hx) (fun z _ => capMap_capInv z)

@[simp]
theorem capChart_apply (x : capDomain) : (capChart.homeo x : Fin 2 → ℝ) = capMap x := rfl

@[simp]
theorem capChart_symm_apply (z : closedBall (0 : Fin 2 → ℝ) 3) :
    (capChart.homeo.symm z : Fin 3 → ℝ) = capInv z := rfl

/-- The chart reaches the boundary of the square exactly on the rim of the removed face. -/
theorem norm_capMap_lt_three_iff {x : Fin 3 → ℝ} (hx : x ∈ capDomain) :
    ‖capMap x‖ < 3 ↔ x 0 < 1 := by
  rw [norm_capMap hx]
  rcases mem_capDomain_iff.1 hx with ⟨h0, ht⟩ | ⟨h0, ht⟩
  · rw [h0]; constructor <;> intro <;> linarith
  · rw [ht]; constructor <;> intro <;> linarith

/-- The lower half `{t < 0}` of the cube boundary goes to the open square of radius `2`. -/
theorem norm_capMap_lt_two_iff {x : Fin 3 → ℝ} (hx : x ∈ capDomain) :
    ‖capMap x‖ < 2 ↔ x 0 < 0 := by
  rw [norm_capMap hx]
  rcases mem_capDomain_iff.1 hx with ⟨h0, ht⟩ | ⟨h0, ht⟩
  · rw [h0]; constructor <;> intro <;> linarith
  · rw [ht]; constructor <;> intro <;> linarith

/-- Points of the cube boundary below the top face lie in `capDomain`. -/
theorem mem_capDomain_of_lt {x : Fin 3 → ℝ} (hx : x ∈ diskBoundary 3) (h : x 0 < 1) :
    x ∈ capDomain :=
  ⟨hx, fun h' => h.ne (mem_singleton_iff.1 h'.1)⟩

end Chart

end FCT.Geometry
