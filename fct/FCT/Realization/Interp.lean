module

public import FCT.Realization.Catchment

/-!
# Radial interpolation of cut systems over `|Δ P|`

The analytic core of the bundle isomorphism for essential injectivity (Dorn–Douglas, *Framed
combinatorial topology*, Constr 4.2.35 and Prop 4.2.26, AMS numbering).

A **cut pair** `D : CutPair P` is two systems of cuts `f` and `g` over the dual cells of `|Δ P|`:
over the dual cell of `z` there are `n z` strictly increasing cuts, each extending continuously to
the closed dual cell `spanned (Ici z)`, where it lands on a cut of the boundary cell, **with the
same index for `f` and for `g`** (`CutPair.land`).  This is what the fundamental trusses of two
closed 1-mesh bundles over a cellular base see.

`CutPair.K z x` is a fibre map over a point `x` of the dual cell of `z` taking the `f`-cuts to the
`g`-cuts.  It is defined by recursion from the vertices (the maximal cells) downwards, using the
cone structure of closed dual cells (FCT/Realization/Catchment.lean): on the `j`-th interval it is,
in relative coordinates `s`,
`(s · x_z + (1 - x_z) · (K_w(relative s) - g_j(w))) / ((1 - x_z) · Δg_j(w) + x_z)`,
where `w` is the radial projection of `x` to the link and `Δg_j(w)` the length of the limit of
the interval over `w`.  Near the link (`x_z → 0`) this is the map over `w` read in relative
coordinates, when the limit interval is nondegenerate; it degenerates to the linear map exactly
when the limit interval collapses.  This replaces the catchment areas and regular contours of the
book: the weight `Δg_j(w)` vanishes precisely off the regular contour.

* `CutPair.G x = K (leastVertex x) x`, **`CutPair.G_cut`** (cuts go to cuts),
  **`CutPair.monotone_G`**, **`CutPair.strictMonoOn_G`**, `G_of_le`, `G_of_ge`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TauCeti.AbstractSimplicialComplex FCT.Geometry FCT.Geometry.OrdReal

namespace FCT.Mesh.Interp

variable {P : Type*} [PartialOrder P]

/-- Clamping to `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma monotone_clamp01 : Monotone clamp01 := fun _ _ h ↦ max_le_max le_rfl (min_le_min h le_rfl)

lemma continuous_clamp01 : Continuous clamp01 := by unfold clamp01; fun_prop

lemma clamp01_of_le_zero {t : ℝ} (h : t ≤ 0) : clamp01 t = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

lemma clamp01_of_one_le {t : ℝ} (h : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01; rw [min_eq_right h, max_eq_right zero_le_one]

lemma clamp01_of_mem {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_left h₁, max_eq_right h₀]

/-- **Cut pairs** over the dual cells of `|Δ P|`. -/
structure CutPair (P : Type*) [PartialOrder P] where
  /-- The number of cuts over the dual cell of `z`. -/
  n : P → ℕ
  /-- The first system of cuts. -/
  f : P → ℕ → OrdReal P → ℝ
  /-- The second system of cuts. -/
  g : P → ℕ → OrdReal P → ℝ
  n_pos : ∀ z, 0 < n z
  continuousOn_f : ∀ z j, j < n z → ContinuousOn (f z j) (spanned (Ici z))
  continuousOn_g : ∀ z j, j < n z → ContinuousOn (g z j) (spanned (Ici z))
  f_lt : ∀ z {i j}, i < j → j < n z → ∀ x ∈ dualCell z, f z i x < f z j x
  g_lt : ∀ z {i j}, i < j → j < n z → ∀ x ∈ dualCell z, g z i x < g z j x
  /-- The cuts land on cuts of the boundary cells, with the same index for both systems. -/
  land : ∀ z j, j < n z → ∀ x ∈ spanned (Ici z), ∃ m < n (leastVertex x),
    f z j x = f (leastVertex x) m x ∧ g z j x = g (leastVertex x) m x
  land_zero : ∀ z, ∀ x ∈ spanned (Ici z),
    f z 0 x = f (leastVertex x) 0 x ∧ g z 0 x = g (leastVertex x) 0 x
  land_last : ∀ z, ∀ x ∈ spanned (Ici z),
    f z (n z - 1) x = f (leastVertex x) (n (leastVertex x) - 1) x ∧
      g z (n z - 1) x = g (leastVertex x) (n (leastVertex x) - 1) x

namespace CutPair

variable (D : CutPair P)

/-- The relative coordinate of `y` on the `j`-th interval over `x`, clamped. -/
def sfun (z : P) (j : ℕ) (x : OrdReal P) (y : ℝ) : ℝ :=
  clamp01 ((y - D.f z j x) / (D.f z (j + 1) x - D.f z j x))

/-- The weighted mix of the linear relative map and of the relative map `k` over `w`. -/
def mix (z : P) (j : ℕ) (x w : OrdReal P) (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s * coords x z + (1 - coords x z) *
      (k (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) - D.g z j w)) /
    ((1 - coords x z) * (D.g z (j + 1) w - D.g z j w) + coords x z)

/-! ### Elementary facts -/

lemma f_lt_succ {z : P} {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P} (hx : x ∈ dualCell z) :
    D.f z j x < D.f z (j + 1) x := D.f_lt z (Nat.lt_succ_self j) hj x hx

lemma g_lt_succ {z : P} {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P} (hx : x ∈ dualCell z) :
    D.g z j x < D.g z (j + 1) x := D.g_lt z (Nat.lt_succ_self j) hj x hx

lemma f_le_on {z : P} {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.f z i x ≤ D.f z j x := by
  rcases hij.lt_or_eq with h | rfl
  · exact (D.f_lt z h hj x hx).le
  · exact le_rfl

lemma g_le_on {z : P} {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.g z i x ≤ D.g z j x := by
  rcases hij.lt_or_eq with h | rfl
  · exact (D.g_lt z h hj x hx).le
  · exact le_rfl

/-- A strict inequality on the dual cell becomes weak on the closed dual cell. -/
lemma le_of_continuousOn {z : P} {a b : OrdReal P → ℝ} (ha : ContinuousOn a (spanned (Ici z)))
    (hb : ContinuousOn b (spanned (Ici z))) (h : ∀ x ∈ dualCell z, a x ≤ b x) {x : OrdReal P}
    (hx : x ∈ spanned (Ici z)) : a x ≤ b x := by
  have hcl : IsClosed {x | x ∈ spanned (Ici z) ∧ x ∈ (b - a) ⁻¹' Ici 0} :=
    (hb.sub ha).preimage_isClosed_of_isClosed (isClosed_spanned _) isClosed_Ici
  have hsub : dualCell z ⊆ {x | x ∈ spanned (Ici z) ∧ x ∈ (b - a) ⁻¹' Ici 0} := fun y hy ↦
    ⟨closure_dualCell z ▸ subset_closure hy, sub_nonneg.2 (h y hy)⟩
  rw [← closure_dualCell] at hx
  have := (hcl.closure_subset_iff.2 hsub hx).2
  exact sub_nonneg.1 this

lemma f_le {z : P} {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ spanned (Ici z)) : D.f z i x ≤ D.f z j x :=
  le_of_continuousOn (D.continuousOn_f z i (hij.trans_lt hj)) (D.continuousOn_f z j hj)
    (fun _ hy ↦ D.f_le_on hij hj hy) hx

lemma g_le {z : P} {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ spanned (Ici z)) : D.g z i x ≤ D.g z j x :=
  le_of_continuousOn (D.continuousOn_g z i (hij.trans_lt hj)) (D.continuousOn_g z j hj)
    (fun _ hy ↦ D.g_le_on hij hj hy) hx

lemma mem_spanned_of_dualCell {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) :
    x ∈ spanned (Ici z) := closure_dualCell z ▸ subset_closure hx

lemma coords_pos_of_dualCell {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) : 0 < coords x z := by
  have hz : z ∈ x.val.support := hx ▸ leastVertex_mem x
  exact lt_of_le_of_ne (coords_nonneg x z) (Ne.symm (Finsupp.mem_support_iff.1 hz))

lemma coords_le_one (x : OrdReal P) (z : P) : coords x z ≤ 1 := by
  have hs := AbstractSimplicialComplex.Realization.sum_eq_one _ x
  have : x.val z ≤ x.val.sum (fun _ r ↦ r) := by
    by_cases hz : z ∈ x.val.support
    · exact Finset.single_le_sum (f := fun p ↦ x.val p) (fun p _ ↦ coords_nonneg x p) hz
    · rw [Finsupp.notMem_support_iff.1 hz]
      exact Finset.sum_nonneg fun p _ ↦ coords_nonneg x p
  exact this.trans hs.le

variable [DecidableEq P] in
/-- The radial projection of a point of the dual cell other than the vertex lies in the link. -/
lemma catchProj'_mem {z : P} {x : OrdReal P} (hx : x ∈ spanned (Ici z)) (h1 : coords x z < 1) :
    catchProj' z x ∈ spanned (Ioi z) := by
  unfold catchProj'
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  exact catchProj_mem h1 hx

variable [DecidableEq P] in
lemma lt_leastVertex_catchProj' {z : P} {x : OrdReal P} (hx : x ∈ spanned (Ici z))
    (h1 : coords x z < 1) : z < leastVertex (catchProj' z x) :=
  catchProj'_mem hx h1 (leastVertex_mem _)

variable [DecidableEq P] in
lemma not_lt_leastVertex_catchProj' {z : P} {x : OrdReal P} (hx : x ∈ dualCell z)
    (h1 : ¬ coords x z < 1) : ¬ z < leastVertex (catchProj' z x) := by
  unfold catchProj'
  rw [dite_eq_right_of_eq_false (eq_false h1), hx]
  exact lt_irrefl z

lemma mem_spanned_Ici_of_lt {z : P} {w : OrdReal P} (h : z < leastVertex w) :
    w ∈ spanned (Ici z) := fun _ hc ↦ (h.trans_le (leastVertex_le w hc)).le

lemma mem_spanned_Ioi_of_lt {z : P} {w : OrdReal P} (h : z < leastVertex w) :
    w ∈ spanned (Ioi z) := fun _ hc ↦ h.trans_le (leastVertex_le w hc)

/-! ### The relative coordinate -/

lemma sfun_cut {z : P} {i j : ℕ} (hi : i < D.n z) (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.sfun z j x (D.f z i x) = if j < i then 1 else 0 := by
  have hΔ := sub_pos.2 (D.f_lt_succ hj hx)
  unfold sfun
  split_ifs with hji
  · refine clamp01_of_one_le ?_
    rw [le_div_iff₀ hΔ, one_mul]
    linarith [D.f_le_on (show j + 1 ≤ i by omega) hi hx]
  · refine clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg ?_ hΔ.le)
    linarith [D.f_le_on (show i ≤ j by omega) (by omega) hx]

lemma sfun_of_le {z : P} {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P} (hx : x ∈ dualCell z)
    {y : ℝ} (hy : y ≤ D.f z 0 x) : D.sfun z j x y = 0 := by
  have hΔ := sub_pos.2 (D.f_lt_succ hj hx)
  refine clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg ?_ hΔ.le)
  linarith [D.f_le_on (Nat.zero_le j) (by omega) hx]

lemma sfun_of_ge {z : P} {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P} (hx : x ∈ dualCell z)
    {y : ℝ} (hy : D.f z (D.n z - 1) x ≤ y) : D.sfun z j x y = 1 := by
  have hΔ := sub_pos.2 (D.f_lt_succ hj hx)
  refine clamp01_of_one_le ?_
  rw [le_div_iff₀ hΔ, one_mul]
  linarith [D.f_le_on (show j + 1 ≤ D.n z - 1 by omega) (by omega) hx]

lemma monotone_sfun {z : P} {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P} (hx : x ∈ dualCell z) :
    Monotone (D.sfun z j x) := fun y y' h ↦ by
  have hΔ := sub_pos.2 (D.f_lt_succ hj hx)
  exact monotone_clamp01 (div_le_div_of_nonneg_right (by linarith) hΔ.le)

/-! ### The mix -/

lemma mix_zero {z : P} {j : ℕ} {x w : OrdReal P} {k : ℝ → ℝ} (hk : k (D.f z j w) = D.g z j w) :
    D.mix z j x w k 0 = 0 := by
  simp [mix, hk]

lemma mix_one {z : P} {j : ℕ} {x w : OrdReal P} {k : ℝ → ℝ}
    (hk : k (D.f z (j + 1) w) = D.g z (j + 1) w)
    (hd : (1 - coords x z) * (D.g z (j + 1) w - D.g z j w) + coords x z ≠ 0) :
    D.mix z j x w k 1 = 1 := by
  unfold mix
  rw [div_eq_one_iff_eq hd, one_mul, one_mul, add_sub_cancel, hk]
  ring

lemma strictMono_mix {z : P} {j : ℕ} {x w : OrdReal P} {k : ℝ → ℝ} (hk : Monotone k)
    (ha : 0 < coords x z) (hf : D.f z j w ≤ D.f z (j + 1) w) (hg : D.g z j w ≤ D.g z (j + 1) w) :
    StrictMono (D.mix z j x w k) := by
  intro s s' hss'
  have ha1 := coords_le_one x z
  have hden : 0 < (1 - coords x z) * (D.g z (j + 1) w - D.g z j w) + coords x z := by
    have := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hg); linarith
  unfold mix
  refine div_lt_div_of_pos_right ?_ hden
  have hkm : k (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) ≤
      k (D.f z j w + s' * (D.f z (j + 1) w - D.f z j w)) :=
    hk (by nlinarith [sub_nonneg.2 hf])
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hkm (D.g z j w)) (sub_nonneg.2 ha1)]

variable [DecidableEq P]

open Classical in
omit [DecidableEq P] in
lemma card_lt_of_lt [Fintype P] {z c : P} (h : z < c) :
    (Finset.univ.filter (c < ·)).card < (Finset.univ.filter (z < ·)).card :=
  Finset.card_lt_card ⟨fun d hd ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact h.trans hd,
    fun hsub ↦ by
      have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp at this⟩

open Classical in
/-- **The interpolated fibre map** over a point `x` of the dual cell of `z`, by recursion from the
vertices downwards. -/
def K [Fintype P] (z : P) (x : OrdReal P) : ℝ → ℝ := fun y ↦
  D.g z 0 x + ∑ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
    if _h : z < leastVertex (catchProj' z x) then
      D.mix z j x (catchProj' z x) (K (leastVertex (catchProj' z x)) (catchProj' z x))
        (D.sfun z j x y)
    else D.sfun z j x y
termination_by (Finset.univ.filter (z < ·)).card
decreasing_by exact card_lt_of_lt (by assumption)

/-- The fibre map over `x`. -/
def G [Fintype P] (x : OrdReal P) : ℝ → ℝ := D.K (leastVertex x) x

open Classical in
/-- The relative map on the `j`-th interval over `x`. -/
def lev [Fintype P] (z : P) (j : ℕ) (x : OrdReal P) (s : ℝ) : ℝ :=
  if z < leastVertex (catchProj' z x) then D.mix z j x (catchProj' z x) (D.G (catchProj' z x)) s
  else s

variable [Fintype P]

lemma K_eq (z : P) (x : OrdReal P) (y : ℝ) :
    D.K z x y = D.g z 0 x + ∑ j ∈ Finset.range (D.n z - 1),
      (D.g z (j + 1) x - D.g z j x) * D.lev z j x (D.sfun z j x y) := by
  rw [K.eq_1]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)
  unfold lev G
  split_ifs <;> rfl

/-! ### Fibre properties, by induction -/

/-- The inductive fibre properties over a point: cuts go to cuts, and monotonicity. -/
def FibOK (x : OrdReal P) : Prop :=
  (∀ i < D.n (leastVertex x), D.G x (D.f (leastVertex x) i x) = D.g (leastVertex x) i x) ∧
    Monotone (D.G x)

variable {D} in
lemma FibOK.cut_of_mem {w : OrdReal P} (hw : D.FibOK w) {z : P} (hz : w ∈ spanned (Ici z))
    {j : ℕ} (hj : j < D.n z) : D.G w (D.f z j w) = D.g z j w := by
  obtain ⟨m, hm, hf, hg⟩ := D.land z j hj w hz
  rw [hf, hg, hw.1 m hm]

/-- The relative map over `x` fixes `0` and `1` and is strictly monotone, given the inductive
properties over the radial projection. -/
lemma lev_props {z : P} {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P} (hx : x ∈ dualCell z)
    (hw : z < leastVertex (catchProj' z x) → D.FibOK (catchProj' z x)) :
    D.lev z j x 0 = 0 ∧ D.lev z j x 1 = 1 ∧ StrictMono (D.lev z j x) := by
  unfold lev
  split_ifs with h
  · have hw := hw h
    set w := catchProj' z x
    have hwz := mem_spanned_Ici_of_lt h
    have hf := D.f_le (Nat.le_succ j) hj hwz
    have hg := D.g_le (Nat.le_succ j) hj hwz
    have ha := coords_pos_of_dualCell hx
    refine ⟨D.mix_zero (hw.cut_of_mem hwz (by omega)), D.mix_one (hw.cut_of_mem hwz hj) ?_,
      D.strictMono_mix hw.2 ha hf hg⟩
    have := mul_nonneg (sub_nonneg.2 (coords_le_one x z)) (sub_nonneg.2 hg); linarith
  · exact ⟨rfl, rfl, strictMono_id⟩

lemma lev_mem {z : P} {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P} (hx : x ∈ dualCell z)
    (hw : z < leastVertex (catchProj' z x) → D.FibOK (catchProj' z x)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : D.lev z j x s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, hm⟩ := D.lev_props hj hx hw
  exact ⟨h0 ▸ hm.monotone hs.1, h1 ▸ hm.monotone hs.2⟩

omit [DecidableEq P] [Fintype P] in
lemma sum_ite_lt (g : ℕ → ℝ) {k i : ℕ} (hi : i ≤ k) :
    ∑ j ∈ Finset.range k, (g (j + 1) - g j) * (if j < i then 1 else 0) = g i - g 0 := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have : (Finset.range k).filter (· < i) = Finset.range i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_range_sub]

lemma K_cut {z : P} {x : OrdReal P} (hx : x ∈ dualCell z)
    (hw : z < leastVertex (catchProj' z x) → D.FibOK (catchProj' z x)) {i : ℕ} (hi : i < D.n z) :
    D.K z x (D.f z i x) = D.g z i x := by
  rw [K_eq]
  have : ∀ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
      D.lev z j x (D.sfun z j x (D.f z i x)) =
      (D.g z (j + 1) x - D.g z j x) * (if j < i then 1 else 0) := fun j hj ↦ by
    have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
    obtain ⟨h0, h1, -⟩ := D.lev_props hj hx hw
    rw [D.sfun_cut hi hj hx]
    split_ifs
    · rw [h1]
    · rw [h0]
  rw [Finset.sum_congr rfl this, sum_ite_lt (fun j ↦ D.g z j x) (by omega)]
  ring

lemma monotone_K {z : P} {x : OrdReal P} (hx : x ∈ dualCell z)
    (hw : z < leastVertex (catchProj' z x) → D.FibOK (catchProj' z x)) : Monotone (D.K z x) := by
  intro y y' hy
  rw [K_eq, K_eq]
  refine (add_le_add_iff_left _).2 (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
  exact mul_le_mul_of_nonneg_left ((D.lev_props hj hx hw).2.2.monotone (D.monotone_sfun hj hx hy))
    (sub_nonneg.2 (D.g_lt_succ hj hx).le)

/-- **The inductive fibre properties hold everywhere.** -/
theorem fibOK (x : OrdReal P) : D.FibOK x := by
  suffices h : ∀ z, ∀ x : OrdReal P, leastVertex x = z → D.FibOK x from h _ x rfl
  intro z
  induction z using WellFoundedGT.induction with
  | _ z ih =>
    intro x hx
    have hw : z < leastVertex (catchProj' z x) → D.FibOK (catchProj' z x) :=
      fun h ↦ ih _ h _ rfl
    unfold FibOK G
    rw [hx]
    exact ⟨fun i hi ↦ D.K_cut hx hw hi, D.monotone_K hx hw⟩

lemma hw_of (z : P) (x : OrdReal P) :
    z < leastVertex (catchProj' z x) → D.FibOK (catchProj' z x) := fun _ ↦ D.fibOK _

lemma G_eq {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) : D.G x = D.K z x := by
  unfold G; rw [show leastVertex x = z from hx]

/-- **Cuts go to cuts.** -/
theorem G_cut {z : P} {x : OrdReal P} (hx : x ∈ spanned (Ici z)) {j : ℕ} (hj : j < D.n z) :
    D.G x (D.f z j x) = D.g z j x := (D.fibOK x).cut_of_mem hx hj

theorem monotone_G (x : OrdReal P) : Monotone (D.G x) := (D.fibOK x).2

lemma G_of_le {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) {y : ℝ} (hy : y ≤ D.f z 0 x) :
    D.G x y = D.g z 0 x := by
  rw [G_eq D hx, K_eq]
  have : ∀ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
      D.lev z j x (D.sfun z j x y) = 0 := fun j hj ↦ by
    have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
    rw [D.sfun_of_le hj hx hy, (D.lev_props hj hx (D.hw_of z x)).1, mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_const_zero, add_zero]

lemma G_of_ge {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) {y : ℝ}
    (hy : D.f z (D.n z - 1) x ≤ y) : D.G x y = D.g z (D.n z - 1) x := by
  rw [G_eq D hx, K_eq]
  have : ∀ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
      D.lev z j x (D.sfun z j x y) = (D.g z (j + 1) x - D.g z j x) := fun j hj ↦ by
    have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
    rw [D.sfun_of_ge hj hx hy, (D.lev_props hj hx (D.hw_of z x)).2.1, mul_one]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun j ↦ D.g z j x)]
  ring

/-- **The fibre map is strictly monotone on the fibre.** -/
theorem strictMonoOn_G {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) :
    StrictMonoOn (D.G x) (Icc (D.f z 0 x) (D.f z (D.n z - 1) x)) := by
  intro y hy y' hy' hlt
  rw [G_eq D hx, K_eq, K_eq]
  -- a piece where `y` is strictly below the top
  obtain ⟨j, hj, hj₁, hj₂⟩ : ∃ j, j + 1 < D.n z ∧ D.f z j x ≤ y ∧ y < D.f z (j + 1) x := by
    by_contra hne
    push Not at hne
    have : ∀ j, j < D.n z → D.f z j x ≤ y := by
      intro j hj
      induction j with
      | zero => exact hy.1
      | succ j ih => exact hne j hj (ih (by omega))
    have := this (D.n z - 1) (by have := D.n_pos z; omega)
    linarith [hy'.2]
  refine (add_lt_add_iff_left _).2 ?_
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨j, Finset.mem_range.2 (by omega), ?_⟩
  · have hi : i + 1 < D.n z := by have := Finset.mem_range.1 hi; omega
    exact mul_le_mul_of_nonneg_left ((D.lev_props hi hx (D.hw_of z x)).2.2.monotone
      (D.monotone_sfun hi hx hlt.le)) (sub_nonneg.2 (D.g_lt_succ hi hx).le)
  · refine mul_lt_mul_of_pos_left ((D.lev_props hj hx (D.hw_of z x)).2.2 ?_)
      (sub_pos.2 (D.g_lt_succ hj hx))
    have hΔ := sub_pos.2 (D.f_lt_succ hj hx)
    unfold sfun
    have h1 : (y - D.f z j x) / (D.f z (j + 1) x - D.f z j x) < 1 := by
      rw [div_lt_one hΔ]; linarith
    have h0 : 0 ≤ (y - D.f z j x) / (D.f z (j + 1) x - D.f z j x) :=
      div_nonneg (by linarith) hΔ.le
    rw [clamp01_of_mem h0 h1.le]
    have h2 : (y - D.f z j x) / (D.f z (j + 1) x - D.f z j x) <
        (y' - D.f z j x) / (D.f z (j + 1) x - D.f z j x) :=
      div_lt_div_of_pos_right (by linarith) hΔ
    unfold clamp01
    exact lt_max_of_lt_right (lt_min h2 h1)

/-! ### Continuity -/

omit [DecidableEq P] [Fintype P] in
lemma continuous_coords_apply (z : P) : Continuous fun x : OrdReal P ↦ coords x z :=
  (continuous_apply z).comp continuous_coords

omit [DecidableEq P] [Fintype P] in
lemma isOpen_coords_lt (z : P) : IsOpen {x : OrdReal P | coords x z < 1} :=
  isOpen_lt (continuous_coords_apply z) continuous_const

omit [DecidableEq P] [Fintype P] in
/-- The dual cell is relatively open in the closed dual cell. -/
lemma dualCell_mem_nhdsWithin {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) :
    dualCell z ∈ 𝓝[spanned (Ici z)] x := by
  refine mem_nhdsWithin.2 ⟨cellsOf (Iic z), isOpen_cellsOf (IsLowerSet.Iic z),
    (show leastVertex x ∈ Iic z from hx.le), ?_⟩
  rintro y ⟨hy₁, hy₂⟩
  exact le_antisymm hy₁ (hy₂ (leastVertex_mem y))

omit [DecidableEq P] [Fintype P] in
lemma spanned_Ici_eq (z : P) : spanned (Ici z) = dualCell z ∪ spanned (Ioi z) := by
  ext x
  constructor
  · intro hx
    by_cases h : leastVertex x = z
    · exact Or.inl h
    · refine Or.inr fun c hc ↦ lt_of_le_of_ne (hx hc) fun e ↦ h ?_
      subst e
      exact le_antisymm (leastVertex_le x hc) (hx (leastVertex_mem x))
  · rintro (h | h)
    · exact mem_spanned_of_dualCell h
    · exact spanned_mono (fun _ h ↦ le_of_lt h) h

omit [DecidableEq P] [Fintype P] in
lemma spanned_Ioi_eq_iUnion (z : P) :
    spanned (Ioi z) = ⋃ c : {c // z < c}, spanned (Ici c.1) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    exact ⟨⟨leastVertex x, hx (leastVertex_mem x)⟩, fun c hc ↦ leastVertex_le x hc⟩
  · rintro ⟨c, hc⟩
    exact fun d hd ↦ c.2.trans_le (hc hd)

omit [DecidableEq P] [Fintype P] in
lemma clamp_affine {a b y : ℝ} (hab : a < b) :
    a + clamp01 ((y - a) / (b - a)) * (b - a) = max a (min y b) := by
  have hΔ := sub_pos.2 hab
  rcases le_or_gt y a with h | h
  · rw [clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le),
      min_eq_left (h.trans hab.le), max_eq_left h]; ring
  rcases le_or_gt b y with h' | h'
  · rw [clamp01_of_one_le (by rw [le_div_iff₀ hΔ]; linarith), min_eq_right h',
      max_eq_right hab.le]; ring
  · rw [clamp01_of_mem (div_nonneg (by linarith) hΔ.le) (by rw [div_le_one hΔ]; linarith),
      min_eq_left h'.le, max_eq_right h.le]
    field_simp; ring

omit [DecidableEq P] [Fintype P] in
/-- Telescoping of clamped increments. -/
lemma sum_clamp_telescope (a : ℕ → ℝ) (φ : ℝ → ℝ) (y : ℝ) :
    ∀ k, (∀ i j, i ≤ j → j ≤ k → a i ≤ a j) →
      ∑ j ∈ Finset.range k, (φ (max (a j) (min y (a (j + 1)))) - φ (a j)) =
        φ (max (a 0) (min y (a k))) - φ (a 0)
  | 0, _ => by simp
  | k + 1, h => by
    rw [Finset.sum_range_succ, sum_clamp_telescope a φ y k fun i j hij hj ↦ h i j hij (by omega)]
    have hk := h k (k + 1) (by omega) le_rfl
    have h0k := h 0 k (by omega) (by omega)
    rcases le_or_gt y (a k) with hy | hy
    · rw [min_eq_left hy, min_eq_left (hy.trans hk), max_eq_left hy]
      ring
    · rw [min_eq_right hy.le, max_eq_right h0k,
        max_eq_right (le_min hy.le hk : a k ≤ min y (a (k + 1))),
        max_eq_right ((h0k.trans (le_min hy.le hk)) : a 0 ≤ min y (a (k + 1)))]
      ring

/-- The fibre maps as one function. -/
def Gp (q : OrdReal P × ℝ) : ℝ := D.G q.1 q.2

/-- The `j`-th term of the fibre map. -/
def termF (z : P) (j : ℕ) (q : OrdReal P × ℝ) : ℝ :=
  (D.g z (j + 1) q.1 - D.g z j q.1) * D.lev z j q.1 (D.sfun z j q.1 q.2)

/-- The mix along the radial projection, as a function of the point and the height. -/
def mixF (z : P) (j : ℕ) (q : OrdReal P × ℝ) : ℝ :=
  D.mix z j q.1 (catchProj' z q.1) (D.G (catchProj' z q.1)) (D.sfun z j q.1 q.2)

lemma lev_eq_mixF {z : P} {j : ℕ} {x : OrdReal P} (hx : x ∈ spanned (Ici z))
    (h1 : coords x z < 1) (y : ℝ) : D.lev z j x (D.sfun z j x y) = D.mixF z j (x, y) := by
  unfold lev mixF
  simp only [lt_leastVertex_catchProj' hx h1, ite_true]

omit [DecidableEq P] in
lemma exists_bound (z : P) {j : ℕ} (hj : j + 1 < D.n z) :
    ∃ B, 0 ≤ B ∧ ∀ w ∈ spanned (Ici z), D.g z (j + 1) w - D.g z j w ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_spanned (Ici z)).exists_bound_of_continuousOn
    ((D.continuousOn_g z (j + 1) hj).sub (D.continuousOn_g z j (by omega)))
  refine ⟨max C 0, le_max_right _ _, fun w hw ↦ ?_⟩
  have := hC w hw
  simp only [Pi.sub_apply, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

lemma G_mem_bracket {z : P} {j : ℕ} (hj : j + 1 < D.n z) {w : OrdReal P}
    (hw : w ∈ spanned (Ici z)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.g z j w ≤ D.G w (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) ∧
      D.G w (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) ≤ D.g z (j + 1) w := by
  have hΔ := sub_nonneg.2 (D.f_le (Nat.le_succ j) hj hw)
  constructor
  · rw [← D.G_cut hw (by omega : j < D.n z)]
    exact D.monotone_G w (by nlinarith [hs.1])
  · rw [← D.G_cut hw hj]
    exact D.monotone_G w (by nlinarith [hs.2])

/-- Near the vertex, the relative map is close to the identity. -/
lemma abs_lev_sub_le {z : P} {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P} (hx : x ∈ dualCell z)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ w ∈ spanned (Ici z), D.g z (j + 1) w - D.g z j w ≤ B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |D.lev z j x s - s| ≤ (1 - coords x z) * B / coords x z := by
  have ha := coords_pos_of_dualCell hx
  have ha1 := coords_le_one x z
  unfold lev
  split_ifs with h
  · set w := catchProj' z x
    have hwz := mem_spanned_Ici_of_lt h
    obtain ⟨hN₁, hN₂⟩ := D.G_mem_bracket hj hwz hs
    have hg := D.g_le (Nat.le_succ j) hj hwz
    set N := D.G w (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) - D.g z j w with hN
    set Δ := D.g z (j + 1) w - D.g z j w with hΔ
    have hden : coords x z ≤ (1 - coords x z) * Δ + coords x z := by nlinarith
    have hden0 : 0 < (1 - coords x z) * Δ + coords x z := by linarith
    have key : D.mix z j x w (D.G w) s - s =
        (1 - coords x z) * (N - s * Δ) / ((1 - coords x z) * Δ + coords x z) := by
      unfold mix
      rw [← hN, ← hΔ]
      field_simp
      ring
    rw [key, abs_div, abs_of_pos hden0, abs_mul, abs_of_nonneg (sub_nonneg.2 ha1)]
    have hNs : |N - s * Δ| ≤ Δ := by
      rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
    have h1 : (1 - coords x z) * |N - s * Δ| ≤ (1 - coords x z) * B :=
      mul_le_mul_of_nonneg_left (hNs.trans (hB w hwz)) (sub_nonneg.2 ha1)
    rw [div_le_div_iff₀ hden0 ha]
    exact mul_le_mul h1 hden ha.le (mul_nonneg (sub_nonneg.2 ha1) hB0)
  · simp only [sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (sub_nonneg.2 ha1) hB0) ha.le

omit [DecidableEq P] [Fintype P] in
lemma f_eq_iff_g_eq {z : P} {j : ℕ} (hj : j + 1 < D.n z) {w : OrdReal P}
    (hw : w ∈ spanned (Ici z)) :
    D.f z j w = D.f z (j + 1) w ↔ D.g z j w = D.g z (j + 1) w := by
  obtain ⟨m, hm, hf, hg⟩ := D.land z j (by omega) w hw
  obtain ⟨m', hm', hf', hg'⟩ := D.land z (j + 1) hj w hw
  rw [hf, hg, hf', hg']
  have key : ∀ h : P → ℕ → OrdReal P → ℝ, (∀ {i k}, i < k → k < D.n (leastVertex w) →
      h (leastVertex w) i w < h (leastVertex w) k w) →
      (h (leastVertex w) m w = h (leastVertex w) m' w ↔ m = m') := by
    intro h hlt
    constructor
    · intro he
      rcases lt_trichotomy m m' with hl | rfl | hl
      · exact absurd he (hlt hl hm').ne
      · rfl
      · exact absurd he (hlt hl hm).ne'
    · rintro rfl; rfl
  rw [key D.f (fun hik hk ↦ D.f_lt _ hik hk w rfl), key D.g (fun hik hk ↦ D.g_lt _ hik hk w rfl)]

omit [Fintype P] in
lemma catchProj'_of_mem_Ioi {z : P} {w : OrdReal P} (hw : w ∈ spanned (Ioi z)) :
    catchProj' z w = w := by
  have h0 := coords_apply_eq_zero_of_mem_spanned_Ioi hw
  unfold catchProj'
  rw [dite_eq_left_of_eq_true (eq_true (by rw [h0]; exact zero_lt_one))]
  exact catchProj_of_coords_eq_zero h0

/-- **The mix is continuous** away from the vertex, where the interval and the mixing denominator
do not degenerate. -/
lemma continuousWithinAt_mixF {z : P} {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp (spanned (Ioi z) ×ˢ univ)) {q₀ : OrdReal P × ℝ}
    (hq₀ : q₀.1 ∈ spanned (Ici z)) (h1 : coords q₀.1 z < 1)
    (hf : D.f z (j + 1) q₀.1 - D.f z j q₀.1 ≠ 0)
    (hd : (1 - coords q₀.1 z) * (D.g z (j + 1) (catchProj' z q₀.1) -
      D.g z j (catchProj' z q₀.1)) + coords q₀.1 z ≠ 0) :
    ContinuousWithinAt (D.mixF z j) (spanned (Ici z) ×ˢ univ) q₀ := by
  set S' := {x | x ∈ spanned (Ici z) ∧ coords x z < 1} ×ˢ (univ : Set ℝ)
  have hS' : S' ∈ 𝓝[spanned (Ici z) ×ˢ univ] q₀ := by
    refine mem_nhdsWithin.2 ⟨{x | coords x z < 1} ×ˢ univ, (isOpen_coords_lt z).prod isOpen_univ,
      ⟨h1, trivial⟩, ?_⟩
    rintro q ⟨⟨hq1, -⟩, hq2, -⟩
    exact ⟨⟨hq2, hq1⟩, trivial⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hS'
  have hw : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ catchProj' z q.1) S' q₀ :=
    (((continuousOn_catchProj' z).continuousAt ((isOpen_coords_lt z).mem_nhds h1)).comp
      continuousAt_fst).continuousWithinAt
  have hmaps : MapsTo (fun q : OrdReal P × ℝ ↦ catchProj' z q.1) S' (spanned (Ioi z)) :=
    fun q hq ↦ catchProj'_mem hq.1.1 hq.1.2
  have hmaps' : MapsTo (fun q : OrdReal P × ℝ ↦ catchProj' z q.1) S' (spanned (Ici z)) :=
    fun q hq ↦ spanned_mono (fun _ h ↦ le_of_lt h) (hmaps hq)
  have hq₀S : q₀ ∈ S' := ⟨⟨hq₀, h1⟩, trivial⟩
  have hfw : ∀ i, i < D.n z → ContinuousWithinAt
      (fun q : OrdReal P × ℝ ↦ D.f z i (catchProj' z q.1)) S' q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ catchProj' z q.1)
      ((D.continuousOn_f z i hi) _ (hmaps' hq₀S)) hw hmaps'
  have hgw : ∀ i, i < D.n z → ContinuousWithinAt
      (fun q : OrdReal P × ℝ ↦ D.g z i (catchProj' z q.1)) S' q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ catchProj' z q.1)
      ((D.continuousOn_g z i hi) _ (hmaps' hq₀S)) hw hmaps'
  have hfx : ∀ i, i < D.n z → ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.f z i q.1) S' q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
      ((D.continuousOn_f z i hi) _ hq₀) continuousWithinAt_fst fun q hq ↦ hq.1.1
  have ha : Continuous (fun q : OrdReal P × ℝ ↦ coords q.1 z) :=
    (continuous_coords_apply z).comp continuous_fst
  have hs : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.sfun z j q.1 q.2) S' q₀ :=
    continuous_clamp01.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_snd.sub (hfx j (by omega))).div
        ((hfx (j + 1) hj).sub (hfx j (by omega))) hf)
  have harg : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ (catchProj' z q.1,
      D.f z j (catchProj' z q.1) + D.sfun z j q.1 q.2 *
        (D.f z (j + 1) (catchProj' z q.1) - D.f z j (catchProj' z q.1)))) S' q₀ :=
    hw.prodMk ((hfw j (by omega)).add (hs.mul ((hfw (j + 1) hj).sub (hfw j (by omega)))))
  have hGw : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.G (catchProj' z q.1)
      (D.f z j (catchProj' z q.1) + D.sfun z j q.1 q.2 *
        (D.f z (j + 1) (catchProj' z q.1) - D.f z j (catchProj' z q.1)))) S' q₀ :=
    (hL _ ⟨hmaps hq₀S, trivial⟩).comp harg fun q hq ↦ ⟨hmaps hq, trivial⟩
  exact ((hs.mul ha.continuousWithinAt).add ((continuousWithinAt_const.sub
    ha.continuousWithinAt).mul (hGw.sub (hgw j (by omega))))).div
    (((continuousWithinAt_const.sub ha.continuousWithinAt).mul
      ((hgw (j + 1) hj).sub (hgw j (by omega)))).add ha.continuousWithinAt) hd

lemma Gp_eq_sum {z : P} {q : OrdReal P × ℝ} (hq : q.1 ∈ dualCell z) :
    D.Gp q = D.g z 0 q.1 + ∑ j ∈ Finset.range (D.n z - 1), D.termF z j q := by
  unfold Gp termF
  rw [D.G_eq hq, K_eq]

omit [DecidableEq P] [Fintype P] in
lemma continuousWithinAt_sfun {z : P} {j : ℕ} (hj : j + 1 < D.n z) {T : Set (OrdReal P × ℝ)}
    (hT : T ⊆ spanned (Ici z) ×ˢ univ) {q₀ : OrdReal P × ℝ} (hq₀ : q₀.1 ∈ spanned (Ici z))
    (hf : D.f z (j + 1) q₀.1 - D.f z j q₀.1 ≠ 0) :
    ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.sfun z j q.1 q.2) T q₀ := by
  have hfx : ∀ i, i < D.n z → ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.f z i q.1) T q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
      ((D.continuousOn_f z i hi) _ hq₀) continuousWithinAt_fst fun q hq ↦ (hT hq).1
  exact continuous_clamp01.continuousAt.comp_continuousWithinAt
    ((continuousWithinAt_snd.sub (hfx j (by omega))).div
      ((hfx (j + 1) hj).sub (hfx j (by omega))) hf)

omit [DecidableEq P] [Fintype P] in
lemma continuousWithinAt_Δg {z : P} {j : ℕ} (hj : j + 1 < D.n z) {T : Set (OrdReal P × ℝ)}
    (hT : T ⊆ spanned (Ici z) ×ˢ univ) {q₀ : OrdReal P × ℝ} (hq₀ : q₀.1 ∈ spanned (Ici z)) :
    ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.g z (j + 1) q.1 - D.g z j q.1) T q₀ :=
  ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
    (((D.continuousOn_g z (j + 1) hj).sub (D.continuousOn_g z j (by omega))) _ hq₀)
    continuousWithinAt_fst fun q hq ↦ (hT hq).1

omit [DecidableEq P] [Fintype P] in
lemma dualCell_prod_subset (z : P) :
    dualCell z ×ˢ (univ : Set ℝ) ⊆ spanned (Ici z) ×ˢ univ :=
  prod_mono (fun _ ↦ mem_spanned_of_dualCell) subset_rfl

/-- Continuity of each term over the open dual cell. -/
lemma continuousWithinAt_termF_interior {z : P} {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp (spanned (Ioi z) ×ˢ univ)) {q₀ : OrdReal P × ℝ}
    (h : q₀.1 ∈ dualCell z) : ContinuousWithinAt (D.termF z j) (dualCell z ×ˢ univ) q₀ := by
  have hq₀ := mem_spanned_of_dualCell h
  have hsub := dualCell_prod_subset (P := P) z
  have hf : D.f z (j + 1) q₀.1 - D.f z j q₀.1 ≠ 0 := (sub_pos.2 (D.f_lt_succ hj h)).ne'
  refine (D.continuousWithinAt_Δg hj hsub hq₀).mul ?_
  have hs := D.continuousWithinAt_sfun hj hsub hq₀ hf
  have ha := coords_pos_of_dualCell h
  by_cases h1 : coords q₀.1 z < 1
  · have hwz := lt_leastVertex_catchProj' hq₀ h1
    have hg := D.g_le (Nat.le_succ j) hj (mem_spanned_Ici_of_lt hwz)
    have hd : (1 - coords q₀.1 z) * (D.g z (j + 1) (catchProj' z q₀.1) -
        D.g z j (catchProj' z q₀.1)) + coords q₀.1 z ≠ 0 := by
      have := mul_nonneg (sub_nonneg.2 (coords_le_one q₀.1 z)) (sub_nonneg.2 hg)
      linarith
    have hev : (fun q : OrdReal P × ℝ ↦ D.lev z j q.1 (D.sfun z j q.1 q.2))
        =ᶠ[𝓝[dualCell z ×ˢ univ] q₀] D.mixF z j := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (((isOpen_coords_lt z).preimage continuous_fst).mem_nhds h1), self_mem_nhdsWithin]
        with q hq1 hq2
      exact D.lev_eq_mixF (mem_spanned_of_dualCell hq2.1) hq1 q.2
    exact ((D.continuousWithinAt_mixF hj hL hq₀ h1 hf hd).mono hsub).congr_of_eventuallyEq hev
      (D.lev_eq_mixF hq₀ h1 q₀.2)
  · -- at the vertex
    have h1' : coords q₀.1 z = 1 := le_antisymm (coords_le_one _ _) (not_lt.1 h1)
    have hval : D.lev z j q₀.1 (D.sfun z j q₀.1 q₀.2) = D.sfun z j q₀.1 q₀.2 := by
      unfold lev
      simp only [not_lt_leastVertex_catchProj' h h1, ite_false]
    obtain ⟨B, hB0, hB⟩ := D.exists_bound z hj
    have hbd : Tendsto (fun q : OrdReal P × ℝ ↦ (1 - coords q.1 z) * B / coords q.1 z)
        (𝓝[dualCell z ×ˢ univ] q₀) (𝓝 0) := by
      have hc : Continuous fun q : OrdReal P × ℝ ↦ coords q.1 z :=
        (continuous_coords_apply z).comp continuous_fst
      have hn : Continuous fun q : OrdReal P × ℝ ↦ (1 - coords q.1 z) * B :=
        (continuous_const.sub hc).mul continuous_const
      have := (hn.continuousAt (x := q₀)).div hc.continuousAt (by rw [h1']; exact one_ne_zero)
      have h0 : (1 - coords q₀.1 z) * B / coords q₀.1 z = 0 := by rw [h1']; ring
      rw [← h0]
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    have hdiff : Tendsto (fun q : OrdReal P × ℝ ↦
        D.lev z j q.1 (D.sfun z j q.1 q.2) - D.sfun z j q.1 q.2) (𝓝[dualCell z ×ˢ univ] q₀)
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbd
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [Real.norm_eq_abs]
      exact D.abs_lev_sub_le hj hq.1 hB0 hB (clamp01_mem _)
    have := hs.tendsto.add hdiff
    simp only [add_sub_cancel, add_zero] at this
    show Tendsto _ _ (𝓝 (D.lev z j q₀.1 (D.sfun z j q₀.1 q₀.2)))
    rw [hval]
    exact this

lemma continuousWithinAt_interior {z : P} (hL : ContinuousOn D.Gp (spanned (Ioi z) ×ˢ univ))
    {q₀ : OrdReal P × ℝ} (h : q₀.1 ∈ dualCell z) :
    ContinuousWithinAt D.Gp (dualCell z ×ˢ univ) q₀ := by
  have hsum : ContinuousWithinAt
      (fun q : OrdReal P × ℝ ↦ D.g z 0 q.1 + ∑ j ∈ Finset.range (D.n z - 1), D.termF z j q)
      (dualCell z ×ˢ univ) q₀ := by
    refine ContinuousWithinAt.add ?_ ?_
    · exact ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
        ((D.continuousOn_g z 0 (D.n_pos z)) _ (mem_spanned_of_dualCell h))
        continuousWithinAt_fst fun q hq ↦ mem_spanned_of_dualCell hq.1
    · exact tendsto_finsetSum _ fun j hj ↦
        D.continuousWithinAt_termF_interior (by have := Finset.mem_range.1 hj; omega) hL h
  exact hsum.congr (fun q hq ↦ D.Gp_eq_sum hq.1) (D.Gp_eq_sum h)

/-- The limit of each term at a point of the link. -/
lemma tendsto_termF_boundary {z : P} {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp (spanned (Ioi z) ×ˢ univ)) {q₀ : OrdReal P × ℝ}
    (h : q₀.1 ∈ spanned (Ioi z)) :
    Tendsto (D.termF z j) (𝓝[dualCell z ×ˢ univ] q₀)
      (𝓝 (D.G q₀.1 (max (D.f z j q₀.1) (min q₀.2 (D.f z (j + 1) q₀.1))) - D.g z j q₀.1)) := by
  have hq₀ : q₀.1 ∈ spanned (Ici z) := spanned_mono (fun _ h ↦ le_of_lt h) h
  have hsub := dualCell_prod_subset (P := P) z
  have hfle := D.f_le (Nat.le_succ j) hj hq₀
  have hgle := D.g_le (Nat.le_succ j) hj hq₀
  have h0 := coords_apply_eq_zero_of_mem_spanned_Ioi h
  by_cases hdeg : D.g z j q₀.1 = D.g z (j + 1) q₀.1
  · -- a collapsing interval: the term tends to `0`
    have hfdeg := (D.f_eq_iff_g_eq hj hq₀).2 hdeg
    have htgt : D.G q₀.1 (max (D.f z j q₀.1) (min q₀.2 (D.f z (j + 1) q₀.1))) -
        D.g z j q₀.1 = 0 := by
      rw [← hfdeg, max_eq_left (min_le_right _ _), D.G_cut hq₀ (by omega), sub_self]
    rw [htgt]
    have hΔ := D.continuousWithinAt_Δg hj hsub hq₀
    rw [ContinuousWithinAt, ← hdeg, sub_self] at hΔ
    refine squeeze_zero_norm' ?_ (hΔ.norm.trans (by rw [norm_zero]))
    filter_upwards [self_mem_nhdsWithin] with q hq
    unfold termF
    rw [norm_mul]
    have hl : D.lev z j q.1 (D.sfun z j q.1 q.2) ∈ Icc (0 : ℝ) 1 :=
      D.lev_mem hj hq.1 (D.hw_of z q.1) (clamp01_mem _)
    have : ‖D.lev z j q.1 (D.sfun z j q.1 q.2)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hl.1]; exact hl.2
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  · have hgpos : D.g z j q₀.1 < D.g z (j + 1) q₀.1 := lt_of_le_of_ne hgle hdeg
    have hfpos : D.f z j q₀.1 < D.f z (j + 1) q₀.1 :=
      lt_of_le_of_ne hfle fun he ↦ hdeg ((D.f_eq_iff_g_eq hj hq₀).1 he)
    have hw₀ := catchProj'_of_mem_Ioi h
    have h1 : coords q₀.1 z < 1 := by rw [h0]; exact zero_lt_one
    have hd : (1 - coords q₀.1 z) * (D.g z (j + 1) (catchProj' z q₀.1) -
        D.g z j (catchProj' z q₀.1)) + coords q₀.1 z ≠ 0 := by
      rw [hw₀, h0]; simp only [sub_zero, one_mul, add_zero]; exact (sub_pos.2 hgpos).ne'
    have hmix := (D.continuousWithinAt_mixF hj hL hq₀ h1 (sub_pos.2 hfpos).ne' hd).mono hsub
    have hev : D.termF z j =ᶠ[𝓝[dualCell z ×ˢ univ] q₀]
        fun q ↦ (D.g z (j + 1) q.1 - D.g z j q.1) * D.mixF z j q := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (((isOpen_coords_lt z).preimage continuous_fst).mem_nhds h1), self_mem_nhdsWithin]
        with q hq1 hq2
      unfold termF
      rw [D.lev_eq_mixF (mem_spanned_of_dualCell hq2.1) hq1 q.2]
    refine Tendsto.congr' hev.symm ?_
    have hval : (D.g z (j + 1) q₀.1 - D.g z j q₀.1) * D.mixF z j q₀ =
        D.G q₀.1 (max (D.f z j q₀.1) (min q₀.2 (D.f z (j + 1) q₀.1))) - D.g z j q₀.1 := by
      unfold mixF mix sfun
      rw [hw₀, h0, ← clamp_affine hfpos]
      have : D.g z (j + 1) q₀.1 - D.g z j q₀.1 ≠ 0 := (sub_pos.2 hgpos).ne'
      field_simp
      ring_nf
    rw [← hval]
    exact (D.continuousWithinAt_Δg hj hsub hq₀).mul hmix

/-- **The fibre maps are continuous at the link**, from inside the dual cell. -/
lemma continuousWithinAt_boundary {z : P} (hL : ContinuousOn D.Gp (spanned (Ioi z) ×ˢ univ))
    {q₀ : OrdReal P × ℝ} (h : q₀.1 ∈ spanned (Ioi z)) :
    ContinuousWithinAt D.Gp (dualCell z ×ˢ univ) q₀ := by
  have hq₀ : q₀.1 ∈ spanned (Ici z) := spanned_mono (fun _ h ↦ le_of_lt h) h
  -- the value, telescoped
  have htel : D.Gp q₀ = D.g z 0 q₀.1 + ∑ j ∈ Finset.range (D.n z - 1),
      (D.G q₀.1 (max (D.f z j q₀.1) (min q₀.2 (D.f z (j + 1) q₀.1))) - D.g z j q₀.1) := by
    have hcut : ∀ j < D.n z, D.g z j q₀.1 = D.G q₀.1 (D.f z j q₀.1) :=
      fun j hj ↦ (D.G_cut hq₀ hj).symm
    have hs := sum_clamp_telescope (fun j ↦ D.f z j q₀.1) (D.G q₀.1) q₀.2 (D.n z - 1)
      fun i j hij hj ↦ D.f_le hij (by have := D.n_pos z; omega) hq₀
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [hcut j (by have := Finset.mem_range.1 hj; omega)], hs, hcut 0 (D.n_pos z)]
    simp only [add_sub_cancel]
    -- the clamp does not change the value
    set c := leastVertex q₀.1
    have hc : q₀.1 ∈ dualCell c := rfl
    obtain ⟨hf0, -⟩ := D.land_zero z q₀.1 hq₀
    obtain ⟨hfl, -⟩ := D.land_last z q₀.1 hq₀
    unfold Gp
    rw [hf0, hfl]
    rcases le_or_gt q₀.2 (D.f c 0 q₀.1) with hy | hy
    · rw [min_eq_left (hy.trans (D.f_le_on (Nat.zero_le _) (Nat.sub_lt (D.n_pos c) one_pos) hc)),
        max_eq_left hy, D.G_of_le hc hy, D.G_of_le hc le_rfl]
    rcases le_or_gt (D.f c (D.n c - 1) q₀.1) q₀.2 with hy' | hy'
    · rw [min_eq_right hy', max_eq_right (D.f_le_on (Nat.zero_le _)
        (Nat.sub_lt (D.n_pos c) one_pos) hc), D.G_of_ge hc hy', D.G_of_ge hc le_rfl]
    · rw [min_eq_left hy'.le, max_eq_right hy.le]
  unfold ContinuousWithinAt
  rw [htel]
  have hsum := tendsto_finsetSum (Finset.range (D.n z - 1)) fun j hj ↦
    D.tendsto_termF_boundary (j := j) (by have := Finset.mem_range.1 hj; omega) hL h
  have hg0 : Tendsto (fun q : OrdReal P × ℝ ↦ D.g z 0 q.1) (𝓝[dualCell z ×ˢ univ] q₀)
      (𝓝 (D.g z 0 q₀.1)) :=
    ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
      ((D.continuousOn_g z 0 (D.n_pos z)) _ hq₀) continuousWithinAt_fst
      fun q hq ↦ mem_spanned_of_dualCell hq.1
  refine (hg0.add hsum).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (D.Gp_eq_sum hq.1).symm

/-- **Continuity over the closed dual cells**, by induction from the vertices. -/
theorem continuousOn_Ici (z : P) : ContinuousOn D.Gp (spanned (Ici z) ×ˢ univ) := by
  induction z using WellFoundedGT.induction with
  | _ z ih =>
  have hL : ContinuousOn D.Gp (spanned (Ioi z) ×ˢ univ) := by
    rw [spanned_Ioi_eq_iUnion, iUnion_prod_const]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun c ↦ (isClosed_spanned _).prod isClosed_univ) fun c ↦ ih c.1 c.2
  rintro ⟨x, y⟩ ⟨hx, -⟩
  rcases (spanned_Ici_eq z ▸ hx : x ∈ dualCell z ∪ spanned (Ioi z)) with h | h
  · refine ContinuousWithinAt.mono_of_mem_nhdsWithin (D.continuousWithinAt_interior hL h) ?_
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod (dualCell_mem_nhdsWithin h) self_mem_nhdsWithin
  · rw [show spanned (Ici z) ×ˢ (univ : Set ℝ) =
        (dualCell z ×ˢ univ) ∪ (spanned (Ioi z) ×ˢ univ) by rw [spanned_Ici_eq, union_prod]]
    exact (D.continuousWithinAt_boundary hL h).union (hL _ ⟨h, trivial⟩)

/-- **The fibre maps are jointly continuous.** -/
theorem continuous_Gp : Continuous D.Gp := by
  refine (locallyFinite_of_finite fun z : P ↦ spanned (Ici z) ×ˢ (univ : Set ℝ)).continuous
    ?_ (fun z ↦ (isClosed_spanned _).prod isClosed_univ) D.continuousOn_Ici
  refine eq_univ_of_forall fun q ↦ mem_iUnion.2 ⟨leastVertex q.1, fun c hc ↦ leastVertex_le _ hc,
    trivial⟩

/-! ### The fibre maps as maps of fibres -/

lemma G_mem_Icc {c : P} {x : OrdReal P} (hx : x ∈ dualCell c) {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) :
    D.G x y ∈ Icc (D.g c 0 x) (D.g c (D.n c - 1) x) := by
  have hc := mem_spanned_of_dualCell hx
  rw [← D.G_cut hc (D.n_pos c), ← D.G_cut hc (Nat.sub_lt (D.n_pos c) one_pos)]
  exact ⟨D.monotone_G x hy.1, D.monotone_G x hy.2⟩

omit [DecidableEq P] [Fintype P] in
lemma f_mem_Icc {c : P} {x : OrdReal P} (hx : x ∈ dualCell c) {i : ℕ} (hi : i < D.n c) :
    D.f c i x ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x) :=
  ⟨D.f_le_on (Nat.zero_le i) hi hx, D.f_le_on (by omega) (Nat.sub_lt (D.n_pos c) one_pos) hx⟩

/-- Comparisons with cuts are kept. -/
lemma lt_iff_lt_G {c : P} {x : OrdReal P} (hx : x ∈ dualCell c) {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) {i : ℕ} (hi : i < D.n c) :
    D.f c i x < y ↔ D.g c i x < D.G x y := by
  rw [← D.G_cut (mem_spanned_of_dualCell hx) hi]
  exact ((D.strictMonoOn_G hx).lt_iff_lt (D.f_mem_Icc hx hi) hy).symm

lemma eq_iff_eq_G {c : P} {x : OrdReal P} (hx : x ∈ dualCell c) {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) {i : ℕ} (hi : i < D.n c) :
    D.f c i x = y ↔ D.g c i x = D.G x y := by
  rw [← D.G_cut (mem_spanned_of_dualCell hx) hi]
  exact ((D.strictMonoOn_G hx).injOn.eq_iff (D.f_mem_Icc hx hi) hy).symm

/-- **The fibre map is onto the target fibre.** -/
lemma exists_G_eq {c : P} {x : OrdReal P} (hx : x ∈ dualCell c) {y' : ℝ}
    (hy' : y' ∈ Icc (D.g c 0 x) (D.g c (D.n c - 1) x)) :
    ∃ y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x), D.G x y = y' := by
  have hc := mem_spanned_of_dualCell hx
  have hcont : ContinuousOn (D.G x) (Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) :=
    (D.continuous_Gp.comp (Continuous.prodMk_right x)).continuousOn
  have hle := D.f_le_on (Nat.zero_le _) (Nat.sub_lt (D.n_pos c) one_pos) hx
  have := intermediate_value_Icc hle hcont
  rw [D.G_cut hc (D.n_pos c), D.G_cut hc (Nat.sub_lt (D.n_pos c) one_pos)] at this
  exact this hy'

end CutPair

end FCT.Mesh.Interp
