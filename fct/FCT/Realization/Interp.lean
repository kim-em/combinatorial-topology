module

public import FCT.Realization.RadialProjection

/-!
# Radial interpolation of cut systems over `|Δ P|`

The analytic core of the bundle isomorphism for conservativity (Dorn–Douglas, *Framed
combinatorial topology*, Constr 4.92 and Prop 4.86, arXiv:2112.14700).

A **cut pair** `D : CutPair P` is two systems of cuts `f` and `g` over the dual cells of the cells
of a lower set `A ⊆ P`, so over the open subspace `cellsOf A` of `|Δ P|` (the base): over the
dual cell of `z ∈ A` there are `n z` cuts, strictly increasing for `f` and weakly increasing for
`g` (the cuts of `g` may collide, as the images of cuts under a degeneracy do; `CutPair.GStrict`
says they do not).  Both systems extend continuously to the closed dual cell `spanned (Ici z)`
within the base, the cuts `g` are bounded there, and they land on cuts of the boundary cells in
the base, **with the same index for `f` and for `g`** (`CutPair.land`).  This is what the entrance path trusses of two 1-mesh bundles over a cellular
base see; for closed bundles over a compact base, `A` is everything.

`CutPair.K z x` is a fibre map over a point `x` of the dual cell of `z` taking the `f`-cuts to the
`g`-cuts.  It is defined by recursion from the vertices (the maximal cells) downwards, using the
cone structure of closed dual cells (FCT/Realization/RadialProjection.lean): on the `j`-th interval it is,
in relative coordinates `s`,
`(s · x_z + (1 - x_z) · (K_w(relative s) - g_j(w))) / ((1 - x_z) · Δg_j(w) + x_z)`,
where `w` is the radial projection of `x` to the link and `Δg_j(w)` the length of the limit of
the interval over `w`.  Near the link (`x_z → 0`) this is the map over `w` read in relative
coordinates, when the limit interval is nondegenerate; it degenerates to the linear map exactly
when the limit interval collapses.  This replaces the critical regions and interval contours of DD's
construction (Constr 4.90): the weight `Δg_j(w)` vanishes exactly where the limit interval collapses.

Over a partial base, `x_z` is replaced by the collar weight `CutPair.cw z x =
x_z / (ν(w) (1 - x_z) + x_z)`, where `ν(w)` (`CutPair.nu`) is the total coordinate of `w` on the
cells of the base.  It is `x_z` when the base is everything, and `1`, so the map is linear, where
`w` leaves the base: DD's critical regions (Constr 4.90) are only taken for boundary cells
in the base.  Only `g` needs to be bounded near the cells off the base.

* `CutPair.G x = K (leastVertex x) x`, **`CutPair.G_cut`** (cuts go to cuts),
  **`CutPair.monotone_G`**, `G_of_le`, `G_of_ge`, over the base;
  **`CutPair.strictMonoOn_G_piece`** (strictly increasing on each interval whose `g`-cuts do not
  collide) and **`CutPair.strictMonoOn_G`** (strictly increasing on the fibre, when `GStrict`).
* **`CutPair.continuousOn_Gp`**: the fibre maps are jointly continuous over the base
  (`continuous_Gp` when the base is everything).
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

/-- A function continuous over a closed dual cell is bounded on it. -/
lemma bdd_of_continuousOn [Finite P] {g : OrdReal P → ℝ} {z : P}
    (hg : ContinuousOn g (spanned (Ici z)))
    (S : Set (OrdReal P)) : ∃ B, ∀ x ∈ spanned (Ici z) ∩ S, |g x| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_spanned (Ici z)).exists_bound_of_continuousOn hg
  exact ⟨C, fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx.1⟩

/-- **Cut pairs** over the dual cells of the cells `A` of `|Δ P|`, a lower set, so that the base
`cellsOf A` is open.  Both systems are only given over the base; the second is bounded on each
closed dual cell. -/
structure CutPair (P : Type*) [PartialOrder P] where
  /-- The cells of the base. -/
  A : Set P
  isLowerSet_A : IsLowerSet A
  /-- The number of cuts over the dual cell of `z`. -/
  n : P → ℕ
  /-- The first system of cuts. -/
  f : P → ℕ → OrdReal P → ℝ
  /-- The second system of cuts. -/
  g : P → ℕ → OrdReal P → ℝ
  n_pos : ∀ z ∈ A, 0 < n z
  continuousOn_f : ∀ z ∈ A, ∀ j, j < n z → ContinuousOn (f z j) (spanned (Ici z) ∩ cellsOf A)
  continuousOn_g : ∀ z ∈ A, ∀ j, j < n z → ContinuousOn (g z j) (spanned (Ici z) ∩ cellsOf A)
  /-- The second system is bounded over each closed dual cell, within the base. -/
  bdd_g : ∀ z ∈ A, ∀ j, j < n z → ∃ B, ∀ x ∈ spanned (Ici z) ∩ cellsOf A, |g z j x| ≤ B
  f_lt : ∀ z ∈ A, ∀ {i j}, i < j → j < n z → ∀ x ∈ dualCell z, f z i x < f z j x
  /-- The second system is weakly increasing: its cuts may collide. -/
  g_mono : ∀ z ∈ A, ∀ {i j}, i < j → j < n z → ∀ x ∈ dualCell z, g z i x ≤ g z j x
  /-- The cuts land on cuts of the boundary cells, with the same index for both systems. -/
  land : ∀ z ∈ A, ∀ j, j < n z → ∀ x ∈ spanned (Ici z) ∩ cellsOf A, ∃ m < n (leastVertex x),
    f z j x = f (leastVertex x) m x ∧ g z j x = g (leastVertex x) m x
  land_zero : ∀ z ∈ A, ∀ x ∈ spanned (Ici z) ∩ cellsOf A,
    f z 0 x = f (leastVertex x) 0 x ∧ g z 0 x = g (leastVertex x) 0 x
  land_last : ∀ z ∈ A, ∀ x ∈ spanned (Ici z) ∩ cellsOf A,
    f z (n z - 1) x = f (leastVertex x) (n (leastVertex x) - 1) x ∧
      g z (n z - 1) x = g (leastVertex x) (n (leastVertex x) - 1) x

namespace CutPair

variable (D : CutPair P)

/-- The relative coordinate of `y` on the `j`-th interval over `x`, clamped. -/
def sfun (z : P) (j : ℕ) (x : OrdReal P) (y : ℝ) : ℝ :=
  clamp01 ((y - D.f z j x) / (D.f z (j + 1) x - D.f z j x))

/-- The mix, with weight `a`, of the linear relative map and of the relative map `k` over `w`. -/
def mix (z : P) (j : ℕ) (a : ℝ) (w : OrdReal P) (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s * a + (1 - a) * (k (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) - D.g z j w)) /
    ((1 - a) * (D.g z (j + 1) w - D.g z j w) + a)

/-! ### Elementary facts -/

lemma mem_A_of_dualCell {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) (hxA : x ∈ cellsOf D.A) :
    z ∈ D.A := hx ▸ hxA

lemma dualCell_subset {z : P} (hz : z ∈ D.A) : dualCell z ⊆ cellsOf D.A := fun x hx ↦ by
  change leastVertex x ∈ D.A
  rw [show leastVertex x = z from hx]
  exact hz

lemma f_lt_succ {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.f z j x < D.f z (j + 1) x := D.f_lt z hz (Nat.lt_succ_self j) hj x hx

/-- The second system is **strict**: its cuts do not collide. -/
def GStrict : Prop :=
  ∀ z ∈ D.A, ∀ {i j}, i < j → j < D.n z → ∀ x ∈ dualCell z, D.g z i x < D.g z j x

lemma g_le_succ {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.g z j x ≤ D.g z (j + 1) x :=
  D.g_mono z hz (Nat.lt_succ_self j) hj x hx

lemma g_lt_succ (hg : D.GStrict) {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    {x : OrdReal P} (hx : x ∈ dualCell z) : D.g z j x < D.g z (j + 1) x :=
  hg z hz (Nat.lt_succ_self j) hj x hx

lemma f_le_on {z : P} (hz : z ∈ D.A) {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.f z i x ≤ D.f z j x := by
  rcases hij.lt_or_eq with h | rfl
  · exact (D.f_lt z hz h hj x hx).le
  · exact le_rfl

lemma g_le_on {z : P} (hz : z ∈ D.A) {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.g z i x ≤ D.g z j x := by
  rcases hij.lt_or_eq with h | rfl
  · exact D.g_mono z hz h hj x hx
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

lemma f_le {z : P} (hz : z ∈ D.A) {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ spanned (Ici z)) (hxA : x ∈ cellsOf D.A) : D.f z i x ≤ D.f z j x := by
  have hcl : x ∈ closure (dualCell z) := (closure_dualCell z).symm ▸ hx
  have hsub : dualCell z ⊆ spanned (Ici z) ∩ cellsOf D.A := fun y hy ↦
    ⟨closure_dualCell z ▸ subset_closure hy, D.dualCell_subset hz hy⟩
  exact ContinuousWithinAt.closure_le hcl
    ((D.continuousOn_f z hz i (hij.trans_lt hj) x ⟨hx, hxA⟩).mono hsub)
    ((D.continuousOn_f z hz j hj x ⟨hx, hxA⟩).mono hsub) fun _ hy ↦ D.f_le_on hz hij hj hy

lemma g_le {z : P} (hz : z ∈ D.A) {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ spanned (Ici z)) (hxA : x ∈ cellsOf D.A) : D.g z i x ≤ D.g z j x := by
  have hcl : x ∈ closure (dualCell z) := (closure_dualCell z).symm ▸ hx
  have hsub : dualCell z ⊆ spanned (Ici z) ∩ cellsOf D.A := fun y hy ↦
    ⟨closure_dualCell z ▸ subset_closure hy, D.dualCell_subset hz hy⟩
  exact ContinuousWithinAt.closure_le hcl
    ((D.continuousOn_g z hz i (hij.trans_lt hj) x ⟨hx, hxA⟩).mono hsub)
    ((D.continuousOn_g z hz j hj x ⟨hx, hxA⟩).mono hsub) fun _ hy ↦ D.g_le_on hz hij hj hy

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
lemma radProj'_mem {z : P} {x : OrdReal P} (hx : x ∈ spanned (Ici z)) (h1 : coords x z < 1) :
    radProj' z x ∈ spanned (Ioi z) := by
  unfold radProj'
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  exact radProj_mem h1 hx

variable [DecidableEq P] in
lemma lt_leastVertex_radProj' {z : P} {x : OrdReal P} (hx : x ∈ spanned (Ici z))
    (h1 : coords x z < 1) : z < leastVertex (radProj' z x) :=
  radProj'_mem hx h1 (leastVertex_mem _)

variable [DecidableEq P] in
lemma not_lt_leastVertex_radProj' {z : P} {x : OrdReal P} (hx : x ∈ dualCell z)
    (h1 : ¬ coords x z < 1) : ¬ z < leastVertex (radProj' z x) := by
  unfold radProj'
  rw [dite_eq_right_of_eq_false (eq_false h1), hx]
  exact lt_irrefl z

lemma mem_spanned_Ici_of_lt {z : P} {w : OrdReal P} (h : z < leastVertex w) :
    w ∈ spanned (Ici z) := fun _ hc ↦ (h.trans_le (leastVertex_le w hc)).le

lemma mem_spanned_Ioi_of_lt {z : P} {w : OrdReal P} (h : z < leastVertex w) :
    w ∈ spanned (Ioi z) := fun _ hc ↦ h.trans_le (leastVertex_le w hc)

/-! ### The relative coordinate -/

lemma sfun_cut {z : P} (hz : z ∈ D.A) {i j : ℕ} (hi : i < D.n z) (hj : j + 1 < D.n z)
    {x : OrdReal P} (hx : x ∈ dualCell z) :
    D.sfun z j x (D.f z i x) = if j < i then 1 else 0 := by
  have hΔ := sub_pos.2 (D.f_lt_succ hz hj hx)
  unfold sfun
  split_ifs with hji
  · refine clamp01_of_one_le ?_
    rw [le_div_iff₀ hΔ, one_mul]
    linarith [D.f_le_on hz (show j + 1 ≤ i by omega) hi hx]
  · refine clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg ?_ hΔ.le)
    linarith [D.f_le_on hz (show i ≤ j by omega) (by omega) hx]

lemma sfun_of_le {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) {y : ℝ} (hy : y ≤ D.f z 0 x) : D.sfun z j x y = 0 := by
  have hΔ := sub_pos.2 (D.f_lt_succ hz hj hx)
  refine clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg ?_ hΔ.le)
  linarith [D.f_le_on hz (Nat.zero_le j) (by omega) hx]

lemma sfun_of_ge {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) {y : ℝ} (hy : D.f z (D.n z - 1) x ≤ y) : D.sfun z j x y = 1 := by
  have hΔ := sub_pos.2 (D.f_lt_succ hz hj hx)
  refine clamp01_of_one_le ?_
  rw [le_div_iff₀ hΔ, one_mul]
  linarith [D.f_le_on hz (show j + 1 ≤ D.n z - 1 by omega) (by omega) hx]

lemma monotone_sfun {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : Monotone (D.sfun z j x) := fun y y' h ↦ by
  have hΔ := sub_pos.2 (D.f_lt_succ hz hj hx)
  exact monotone_clamp01 (div_le_div_of_nonneg_right (by linarith) hΔ.le)

/-! ### The mix -/

lemma mix_zero {z : P} {j : ℕ} {a : ℝ} {w : OrdReal P} {k : ℝ → ℝ}
    (hk : k (D.f z j w) = D.g z j w) : D.mix z j a w k 0 = 0 := by
  simp [mix, hk]

lemma mix_one {z : P} {j : ℕ} {a : ℝ} {w : OrdReal P} {k : ℝ → ℝ}
    (hk : k (D.f z (j + 1) w) = D.g z (j + 1) w)
    (hd : (1 - a) * (D.g z (j + 1) w - D.g z j w) + a ≠ 0) :
    D.mix z j a w k 1 = 1 := by
  unfold mix
  rw [div_eq_one_iff_eq hd, one_mul, one_mul, add_sub_cancel, hk]
  ring

lemma strictMono_mix {z : P} {j : ℕ} {a : ℝ} {w : OrdReal P} {k : ℝ → ℝ} (hk : Monotone k)
    (ha : 0 < a) (ha1 : a ≤ 1) (hf : D.f z j w ≤ D.f z (j + 1) w)
    (hg : D.g z j w ≤ D.g z (j + 1) w) : StrictMono (D.mix z j a w k) := by
  intro s s' hss'
  have hden : 0 < (1 - a) * (D.g z (j + 1) w - D.g z j w) + a := by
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
/-- The weight of a point on the cells of the base: positive exactly over the base. -/
def nu [Fintype P] (w : OrdReal P) : ℝ := ∑ a ∈ Finset.univ.filter (· ∈ D.A), coords w a

/-- **The collar weight** of `x` over the dual cell of `z`: the collar coordinate `x_z`, rescaled
by the weight of the base at the radial projection `w` of `x`.  It is `x_z` when the base is
everything, and `1` when `w` lies off the base (where DD interpolates linearly, outside
the critical regions of cells of the base, Constr 4.90). -/
def cw [Fintype P] (z : P) (x : OrdReal P) : ℝ :=
  coords x z / (D.nu (radProj' z x) * (1 - coords x z) + coords x z)

open Classical in
/-- **The interpolated fibre map** over a point `x` of the dual cell of `z`, by recursion from the
vertices downwards. -/
def K [Fintype P] (z : P) (x : OrdReal P) : ℝ → ℝ := fun y ↦
  D.g z 0 x + ∑ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
    if _h : z < leastVertex (radProj' z x) then
      D.mix z j (D.cw z x) (radProj' z x) (K (leastVertex (radProj' z x)) (radProj' z x))
        (D.sfun z j x y)
    else D.sfun z j x y
termination_by (Finset.univ.filter (z < ·)).card
decreasing_by exact card_lt_of_lt (by assumption)

/-- The fibre map over `x`. -/
def G [Fintype P] (x : OrdReal P) : ℝ → ℝ := D.K (leastVertex x) x

open Classical in
/-- The relative map on the `j`-th interval over `x`. -/
def lev [Fintype P] (z : P) (j : ℕ) (x : OrdReal P) (s : ℝ) : ℝ :=
  if z < leastVertex (radProj' z x) then
    D.mix z j (D.cw z x) (radProj' z x) (D.G (radProj' z x)) s
  else s

variable [Fintype P]

lemma K_eq (z : P) (x : OrdReal P) (y : ℝ) :
    D.K z x y = D.g z 0 x + ∑ j ∈ Finset.range (D.n z - 1),
      (D.g z (j + 1) x - D.g z j x) * D.lev z j x (D.sfun z j x y) := by
  rw [K.eq_1]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)
  unfold lev G
  split_ifs <;> rfl

/-! ### The weights -/

open Classical in
omit [DecidableEq P] in
lemma nu_nonneg (w : OrdReal P) : 0 ≤ D.nu w := Finset.sum_nonneg fun a _ ↦ coords_nonneg w a

omit [DecidableEq P] in
lemma sum_coords (w : OrdReal P) : ∑ a, coords w a = 1 := by
  rw [← AbstractSimplicialComplex.Realization.sum_eq_one _ w,
    Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  rfl

open Classical in
omit [DecidableEq P] in
lemma nu_le_one (w : OrdReal P) : D.nu w ≤ 1 := by
  rw [← sum_coords w]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun a _ _ ↦ coords_nonneg w a

open Classical in
omit [DecidableEq P] in
lemma nu_pos {w : OrdReal P} (hw : w ∈ cellsOf D.A) : 0 < D.nu w := by
  refine lt_of_lt_of_le (coords_pos_of_dualCell (z := leastVertex w) rfl) ?_
  exact Finset.single_le_sum (f := fun a ↦ coords w a) (fun a _ ↦ coords_nonneg w a)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)

open Classical in
omit [DecidableEq P] in
lemma nu_eq_zero {w : OrdReal P} (hw : w ∉ cellsOf D.A) : D.nu w = 0 := by
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have haA := (Finset.mem_filter.1 ha).2
  by_contra hne
  have hmem : a ∈ w.val.support := Finsupp.mem_support_iff.2 hne
  exact hw (D.isLowerSet_A (leastVertex_le w hmem) haA)

open Classical in
omit [DecidableEq P] in
lemma nu_univ (hA : D.A = univ) (w : OrdReal P) : D.nu w = 1 := by
  rw [← sum_coords w]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a; simp [hA]

lemma cw_den_pos {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) :
    0 < D.nu (radProj' z x) * (1 - coords x z) + coords x z := by
  have := mul_nonneg (D.nu_nonneg (radProj' z x)) (sub_nonneg.2 (coords_le_one x z))
  linarith [coords_pos_of_dualCell hx]

lemma cw_pos {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) : 0 < D.cw z x :=
  div_pos (coords_pos_of_dualCell hx) (D.cw_den_pos hx)

lemma cw_le_one {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) : D.cw z x ≤ 1 := by
  rw [cw, div_le_one (D.cw_den_pos hx)]
  have := mul_nonneg (D.nu_nonneg (radProj' z x)) (sub_nonneg.2 (coords_le_one x z))
  linarith

lemma cw_eq_one_of_nu {z : P} {x : OrdReal P} (hx : x ∈ dualCell z)
    (hν : D.nu (radProj' z x) = 0) : D.cw z x = 1 := by
  rw [cw, hν, zero_mul, zero_add, div_self (coords_pos_of_dualCell hx).ne']

lemma cw_univ (hA : D.A = univ) (z : P) (x : OrdReal P) : D.cw z x = coords x z := by
  rw [cw, D.nu_univ hA, one_mul, sub_add_cancel, div_one]

/-- Near the vertex the collar weight tends to `1`. -/
lemma one_sub_cw_le {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) :
    1 - D.cw z x ≤ (1 - coords x z) / coords x z := by
  have hd := D.cw_den_pos hx
  have ha := coords_pos_of_dualCell hx
  have h1 := sub_nonneg.2 (coords_le_one x z)
  have hν := sub_nonneg.2 (D.nu_le_one (radProj' z x))
  have hν0 := D.nu_nonneg (radProj' z x)
  rw [cw, one_sub_div hd.ne', div_le_div_iff₀ hd ha]
  nlinarith [mul_nonneg (mul_nonneg hν0 h1) h1, mul_nonneg (mul_nonneg h1 ha.le) hν]

lemma mix_of_cw_eq_one {z : P} {j : ℕ} {x w : OrdReal P} {k : ℝ → ℝ} (h1 : D.cw z x = 1) :
    D.mix z j (D.cw z x) w k = id := by
  funext s; rw [h1]; simp [mix]

/-! ### Fibre properties, by induction -/

/-- The inductive fibre properties over a point: cuts go to cuts, and monotonicity. -/
def FibOK (x : OrdReal P) : Prop :=
  (∀ i < D.n (leastVertex x), D.G x (D.f (leastVertex x) i x) = D.g (leastVertex x) i x) ∧
    Monotone (D.G x)

variable {D} in
lemma FibOK.cut_of_mem {w : OrdReal P} (hw : D.FibOK w) {z : P} (hz : z ∈ D.A)
    (hwz : w ∈ spanned (Ici z)) (hwA : w ∈ cellsOf D.A) {j : ℕ} (hj : j < D.n z) :
    D.G w (D.f z j w) = D.g z j w := by
  obtain ⟨m, hm, hf, hg⟩ := D.land z hz j hj w ⟨hwz, hwA⟩
  rw [hf, hg, hw.1 m hm]

/-- The relative map over `x` fixes `0` and `1` and is strictly monotone, given the inductive
properties over the radial projection. -/
lemma lev_props {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) (hw : z < leastVertex (radProj' z x) →
      radProj' z x ∈ cellsOf D.A → D.FibOK (radProj' z x)) :
    D.lev z j x 0 = 0 ∧ D.lev z j x 1 = 1 ∧ StrictMono (D.lev z j x) := by
  unfold lev
  split_ifs with h
  · set w := radProj' z x
    have hwz := mem_spanned_Ici_of_lt h
    have ha := D.cw_pos hx
    have ha1 := D.cw_le_one hx
    by_cases hwA : w ∈ cellsOf D.A
    · have hg := D.g_le hz (Nat.le_succ j) hj hwz hwA
      have hw := hw h hwA
      have hf := D.f_le hz (Nat.le_succ j) hj hwz hwA
      refine ⟨D.mix_zero (hw.cut_of_mem hz hwz hwA (by omega)),
        D.mix_one (hw.cut_of_mem hz hwz hwA hj) ?_, D.strictMono_mix hw.2 ha ha1 hf hg⟩
      have := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hg); linarith
    · rw [D.mix_of_cw_eq_one (D.cw_eq_one_of_nu hx (D.nu_eq_zero hwA))]
      exact ⟨rfl, rfl, strictMono_id⟩
  · exact ⟨rfl, rfl, strictMono_id⟩

lemma lev_mem {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) (hw : z < leastVertex (radProj' z x) →
      radProj' z x ∈ cellsOf D.A → D.FibOK (radProj' z x)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : D.lev z j x s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, hm⟩ := D.lev_props hz hj hx hw
  exact ⟨h0 ▸ hm.monotone hs.1, h1 ▸ hm.monotone hs.2⟩

omit [DecidableEq P] [Fintype P] in
lemma sum_ite_lt (g : ℕ → ℝ) {k i : ℕ} (hi : i ≤ k) :
    ∑ j ∈ Finset.range k, (g (j + 1) - g j) * (if j < i then 1 else 0) = g i - g 0 := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have : (Finset.range k).filter (· < i) = Finset.range i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_range_sub]

lemma K_cut {z : P} (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell z)
    (hw : z < leastVertex (radProj' z x) → radProj' z x ∈ cellsOf D.A →
      D.FibOK (radProj' z x)) {i : ℕ} (hi : i < D.n z) :
    D.K z x (D.f z i x) = D.g z i x := by
  rw [K_eq]
  have : ∀ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
      D.lev z j x (D.sfun z j x (D.f z i x)) =
      (D.g z (j + 1) x - D.g z j x) * (if j < i then 1 else 0) := fun j hj ↦ by
    have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
    obtain ⟨h0, h1, -⟩ := D.lev_props hz hj hx hw
    rw [D.sfun_cut hz hi hj hx]
    split_ifs
    · rw [h1]
    · rw [h0]
  rw [Finset.sum_congr rfl this, sum_ite_lt (fun j ↦ D.g z j x) (by omega)]
  ring

lemma monotone_K {z : P} (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell z)
    (hw : z < leastVertex (radProj' z x) → radProj' z x ∈ cellsOf D.A →
      D.FibOK (radProj' z x)) : Monotone (D.K z x) := by
  intro y y' hy
  rw [K_eq, K_eq]
  refine (add_le_add_iff_left _).2 (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
  exact mul_le_mul_of_nonneg_left ((D.lev_props hz hj hx hw).2.2.monotone
    (D.monotone_sfun hz hj hx hy)) (sub_nonneg.2 (D.g_le_succ hz hj hx))

/-- **The inductive fibre properties hold over the base.** -/
theorem fibOK {x : OrdReal P} (hxA : x ∈ cellsOf D.A) : D.FibOK x := by
  suffices h : ∀ z, ∀ x : OrdReal P, leastVertex x = z → x ∈ cellsOf D.A → D.FibOK x from
    h _ x rfl hxA
  intro z
  induction z using WellFoundedGT.induction with
  | _ z ih =>
    intro x hx hxA
    have hz : z ∈ D.A := hx ▸ hxA
    have hw : z < leastVertex (radProj' z x) → radProj' z x ∈ cellsOf D.A →
        D.FibOK (radProj' z x) := fun h hA ↦ ih _ h _ rfl hA
    unfold FibOK G
    rw [hx]
    exact ⟨fun i hi ↦ D.K_cut hz hx hw hi, D.monotone_K hz hx hw⟩

lemma hw_of (z : P) (x : OrdReal P) : z < leastVertex (radProj' z x) →
    radProj' z x ∈ cellsOf D.A → D.FibOK (radProj' z x) := fun _ h ↦ D.fibOK h

lemma G_eq {z : P} {x : OrdReal P} (hx : x ∈ dualCell z) : D.G x = D.K z x := by
  unfold G; rw [show leastVertex x = z from hx]

/-- **Cuts go to cuts.** -/
theorem G_cut {z : P} (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ spanned (Ici z))
    (hxA : x ∈ cellsOf D.A) {j : ℕ} (hj : j < D.n z) : D.G x (D.f z j x) = D.g z j x :=
  (D.fibOK hxA).cut_of_mem hz hx hxA hj

theorem monotone_G {x : OrdReal P} (hxA : x ∈ cellsOf D.A) : Monotone (D.G x) := (D.fibOK hxA).2

lemma G_of_le {z : P} (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell z) {y : ℝ}
    (hy : y ≤ D.f z 0 x) : D.G x y = D.g z 0 x := by
  rw [G_eq D hx, K_eq]
  have : ∀ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
      D.lev z j x (D.sfun z j x y) = 0 := fun j hj ↦ by
    have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
    rw [D.sfun_of_le hz hj hx hy, (D.lev_props hz hj hx (D.hw_of z x)).1, mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_const_zero, add_zero]

lemma G_of_ge {z : P} (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell z) {y : ℝ}
    (hy : D.f z (D.n z - 1) x ≤ y) : D.G x y = D.g z (D.n z - 1) x := by
  rw [G_eq D hx, K_eq]
  have : ∀ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
      D.lev z j x (D.sfun z j x y) = (D.g z (j + 1) x - D.g z j x) := fun j hj ↦ by
    have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
    rw [D.sfun_of_ge hz hj hx hy, (D.lev_props hz hj hx (D.hw_of z x)).2.1, mul_one]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun j ↦ D.g z j x)]
  ring

omit [DecidableEq P] [Fintype P] in
/-- **A point of the fibre strictly below the top cut lies in a piece**, below its upper cut. -/
lemma exists_piece {z : P} (hz : z ∈ D.A) {x : OrdReal P} {y : ℝ} (hy₀ : D.f z 0 x ≤ y)
    (hy : y < D.f z (D.n z - 1) x) :
    ∃ j, j + 1 < D.n z ∧ D.f z j x ≤ y ∧ y < D.f z (j + 1) x := by
  by_contra hne
  push Not at hne
  have : ∀ j, j < D.n z → D.f z j x ≤ y := by
    intro j hj
    induction j with
    | zero => exact hy₀
    | succ j ih => exact hne j hj (ih (by omega))
  have := this (D.n z - 1) (by have := D.n_pos z hz; omega)
  linarith

/-- **The fibre map is strictly increasing from a point of a piece** whose second cuts do not
collide. -/
theorem G_lt_of_piece {z : P} (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell z) {j : ℕ}
    (hj : j + 1 < D.n z) (hgj : D.g z j x < D.g z (j + 1) x) {y y' : ℝ} (hj₁ : D.f z j x ≤ y)
    (hj₂ : y < D.f z (j + 1) x) (hlt : y < y') : D.G x y < D.G x y' := by
  rw [G_eq D hx, K_eq, K_eq]
  refine (add_lt_add_iff_left _).2 ?_
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨j, Finset.mem_range.2 (by omega), ?_⟩
  · have hi : i + 1 < D.n z := by have := Finset.mem_range.1 hi; omega
    exact mul_le_mul_of_nonneg_left ((D.lev_props hz hi hx (D.hw_of z x)).2.2.monotone
      (D.monotone_sfun hz hi hx hlt.le)) (sub_nonneg.2 (D.g_le_succ hz hi hx))
  · refine mul_lt_mul_of_pos_left ((D.lev_props hz hj hx (D.hw_of z x)).2.2 ?_) (sub_pos.2 hgj)
    have hΔ := sub_pos.2 (D.f_lt_succ hz hj hx)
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

/-- **The fibre map is strictly monotone on each piece whose second cuts do not collide.** -/
theorem strictMonoOn_G_piece {z : P} (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell z) {j : ℕ}
    (hj : j + 1 < D.n z) (hgj : D.g z j x < D.g z (j + 1) x) :
    StrictMonoOn (D.G x) (Icc (D.f z j x) (D.f z (j + 1) x)) :=
  fun _ hy _ hy' hlt ↦ D.G_lt_of_piece hz hx hj hgj hy.1 (hlt.trans_le hy'.2) hlt

/-- **The fibre map is strictly monotone on the fibre**, when the second cuts do not collide. -/
theorem strictMonoOn_G (hg : D.GStrict) {z : P} (hz : z ∈ D.A) {x : OrdReal P}
    (hx : x ∈ dualCell z) : StrictMonoOn (D.G x) (Icc (D.f z 0 x) (D.f z (D.n z - 1) x)) := by
  intro y hy y' hy' hlt
  obtain ⟨j, hj, hj₁, hj₂⟩ := D.exists_piece hz hy.1 (hlt.trans_le hy'.2)
  exact D.G_lt_of_piece hz hx hj (D.g_lt_succ hg hz hj hx) hj₁ hj₂ hlt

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
  D.mix z j (D.cw z q.1) (radProj' z q.1) (D.G (radProj' z q.1)) (D.sfun z j q.1 q.2)

lemma lev_eq_mixF {z : P} {j : ℕ} {x : OrdReal P} (hx : x ∈ spanned (Ici z))
    (h1 : coords x z < 1) (y : ℝ) : D.lev z j x (D.sfun z j x y) = D.mixF z j (x, y) := by
  unfold lev mixF
  simp only [lt_leastVertex_radProj' hx h1, ite_true]

omit [DecidableEq P] [Fintype P] in
lemma exists_bound {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) :
    ∃ B, 0 ≤ B ∧ ∀ w ∈ spanned (Ici z) ∩ cellsOf D.A, D.g z (j + 1) w - D.g z j w ≤ B := by
  obtain ⟨C₁, hC₁⟩ := D.bdd_g z hz (j + 1) hj
  obtain ⟨C₀, hC₀⟩ := D.bdd_g z hz j (by omega)
  refine ⟨max (C₁ + C₀) 0, le_max_right _ _, fun w hw ↦ ?_⟩
  have h₁ := (le_abs_self _).trans (hC₁ w hw)
  have h₀ := (neg_abs_le _).trans' (neg_le_neg (hC₀ w hw))
  exact (by linarith : D.g z (j + 1) w - D.g z j w ≤ C₁ + C₀).trans (le_max_left _ _)

lemma G_mem_bracket {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {w : OrdReal P}
    (hw : w ∈ spanned (Ici z)) (hwA : w ∈ cellsOf D.A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.g z j w ≤ D.G w (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) ∧
      D.G w (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) ≤ D.g z (j + 1) w := by
  have hΔ := sub_nonneg.2 (D.f_le hz (Nat.le_succ j) hj hw hwA)
  constructor
  · rw [← D.G_cut hz hw hwA (by omega : j < D.n z)]
    exact D.monotone_G hwA (by nlinarith [hs.1])
  · rw [← D.G_cut hz hw hwA hj]
    exact D.monotone_G hwA (by nlinarith [hs.2])

/-- Where the collar weight is near `1`, the relative map is close to the identity. -/
lemma abs_lev_sub_le {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w ∈ spanned (Ici z) ∩ cellsOf D.A, D.g z (j + 1) w - D.g z j w ≤ B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |D.lev z j x s - s| ≤ (1 - D.cw z x) * B / D.cw z x := by
  have ha := D.cw_pos hx
  have ha1 := D.cw_le_one hx
  have hrhs : 0 ≤ (1 - D.cw z x) * B / D.cw z x :=
    div_nonneg (mul_nonneg (sub_nonneg.2 ha1) hB0) ha.le
  unfold lev
  split_ifs with h
  · set w := radProj' z x
    have hwz := mem_spanned_Ici_of_lt h
    by_cases hwA : w ∈ cellsOf D.A
    · obtain ⟨hN₁, hN₂⟩ := D.G_mem_bracket hz hj hwz hwA hs
      have hg := D.g_le hz (Nat.le_succ j) hj hwz hwA
      set a := D.cw z x
      set N := D.G w (D.f z j w + s * (D.f z (j + 1) w - D.f z j w)) - D.g z j w with hN
      set Δ := D.g z (j + 1) w - D.g z j w with hΔ
      have hden : a ≤ (1 - a) * Δ + a := by nlinarith
      have hden0 : 0 < (1 - a) * Δ + a := by linarith
      have key : D.mix z j a w (D.G w) s - s = (1 - a) * (N - s * Δ) / ((1 - a) * Δ + a) := by
        unfold mix
        rw [← hN, ← hΔ]
        field_simp
        ring
      rw [key, abs_div, abs_of_pos hden0, abs_mul, abs_of_nonneg (sub_nonneg.2 ha1)]
      have hNs : |N - s * Δ| ≤ Δ := by
        rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
      have h1 : (1 - a) * |N - s * Δ| ≤ (1 - a) * B :=
        mul_le_mul_of_nonneg_left (hNs.trans (hB w ⟨hwz, hwA⟩)) (sub_nonneg.2 ha1)
      rw [div_le_div_iff₀ hden0 ha]
      exact mul_le_mul h1 hden ha.le (mul_nonneg (sub_nonneg.2 ha1) hB0)
    · rw [D.mix_of_cw_eq_one (D.cw_eq_one_of_nu hx (D.nu_eq_zero hwA))]
      simpa using hrhs
  · simpa using hrhs

omit [DecidableEq P] [Fintype P] in
/-- Where the limits of two consecutive first cuts collide, so do the limits of the second cuts
(same landing index). -/
lemma g_eq_of_f_eq {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) {w : OrdReal P}
    (hw : w ∈ spanned (Ici z)) (hwA : w ∈ cellsOf D.A) (he : D.f z j w = D.f z (j + 1) w) :
    D.g z j w = D.g z (j + 1) w := by
  obtain ⟨m, hm, hf, hg⟩ := D.land z hz j (by omega) w ⟨hw, hwA⟩
  obtain ⟨m', hm', hf', hg'⟩ := D.land z hz (j + 1) hj w ⟨hw, hwA⟩
  rw [hf, hf'] at he
  rw [hg, hg']
  have hlt : ∀ {i k}, i < k → k < D.n (leastVertex w) →
      D.f (leastVertex w) i w < D.f (leastVertex w) k w := fun hik hk ↦ D.f_lt _ hwA hik hk w rfl
  rcases lt_trichotomy m m' with hl | rfl | hl
  · exact absurd he (hlt hl hm').ne
  · rfl
  · exact absurd he (hlt hl hm).ne'

omit [DecidableEq P] [Fintype P] in
lemma f_eq_iff_g_eq (hg : D.GStrict) {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    {w : OrdReal P} (hw : w ∈ spanned (Ici z)) (hwA : w ∈ cellsOf D.A) :
    D.f z j w = D.f z (j + 1) w ↔ D.g z j w = D.g z (j + 1) w := by
  refine ⟨D.g_eq_of_f_eq hz hj hw hwA, fun he ↦ ?_⟩
  obtain ⟨m, hm, hf, hg₁⟩ := D.land z hz j (by omega) w ⟨hw, hwA⟩
  obtain ⟨m', hm', hf', hg'⟩ := D.land z hz (j + 1) hj w ⟨hw, hwA⟩
  rw [hg₁, hg'] at he
  rw [hf, hf']
  have hlt : ∀ {i k}, i < k → k < D.n (leastVertex w) →
      D.g (leastVertex w) i w < D.g (leastVertex w) k w := fun hik hk ↦ hg _ hwA hik hk w rfl
  rcases lt_trichotomy m m' with hl | rfl | hl
  · exact absurd he (hlt hl hm').ne
  · rfl
  · exact absurd he (hlt hl hm).ne'

omit [Fintype P] in
lemma radProj'_of_mem_Ioi {z : P} {w : OrdReal P} (hw : w ∈ spanned (Ioi z)) :
    radProj' z w = w := by
  have h0 := coords_apply_eq_zero_of_mem_spanned_Ioi hw
  unfold radProj'
  rw [dite_eq_left_of_eq_true (eq_true (by rw [h0]; exact zero_lt_one))]
  exact radProj_of_coords_eq_zero h0

omit [DecidableEq P] in
lemma continuous_nu : Continuous D.nu := by
  unfold nu
  exact continuous_finsetSum _ fun a _ ↦ continuous_coords_apply a

/-- The collar weight is continuous off the vertex, where its denominator does not vanish. -/
lemma continuousAt_cw {z : P} {x : OrdReal P} (h1 : coords x z < 1)
    (hd : D.nu (radProj' z x) * (1 - coords x z) + coords x z ≠ 0) :
    ContinuousAt (D.cw z) x := by
  have hw : ContinuousAt (radProj' z) x :=
    (continuousOn_radProj' z).continuousAt ((isOpen_coords_lt z).mem_nhds h1)
  have hc := (continuous_coords_apply z).continuousAt (x := x)
  exact hc.div (((D.continuous_nu.continuousAt).comp hw).mul (continuousAt_const.sub hc) |>.add hc)
    hd

/-- At the vertex, or where the radial projection leaves the base, the collar weight tends
to `1`. -/
lemma tendsto_cw_one {z : P} (hz : z ∈ D.A) {q₀ : OrdReal P × ℝ} (h : q₀.1 ∈ dualCell z)
    (hcase : coords q₀.1 z = 1 ∨ radProj' z q₀.1 ∉ cellsOf D.A) :
    Tendsto (fun q : OrdReal P × ℝ ↦ D.cw z q.1) (𝓝[dualCell z ×ˢ univ] q₀) (𝓝 1) := by
  rcases hcase with h1 | hwA
  · have hc : Continuous fun q : OrdReal P × ℝ ↦ coords q.1 z :=
      (continuous_coords_apply z).comp continuous_fst
    have hb : Tendsto (fun q : OrdReal P × ℝ ↦ (1 - coords q.1 z) / coords q.1 z)
        (𝓝[dualCell z ×ˢ univ] q₀) (𝓝 0) := by
      have hn : Continuous fun q : OrdReal P × ℝ ↦ 1 - coords q.1 z := continuous_const.sub hc
      have := (hn.continuousAt (x := q₀)).div hc.continuousAt (by rw [h1]; exact one_ne_zero)
      have h0 : (1 - coords q₀.1 z) / coords q₀.1 z = 0 := by rw [h1]; ring
      rw [← h0]
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    have hsq : Tendsto (fun q : OrdReal P × ℝ ↦ 1 - D.cw z q.1) (𝓝[dualCell z ×ˢ univ] q₀)
        (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hb
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact sub_nonneg.2 (D.cw_le_one hq.1)
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact D.one_sub_cw_le hq.1
    have := hsq.const_sub 1
    simpa using this
  · have h1 : coords q₀.1 z < 1 := by
      by_contra h1
      have : radProj' z q₀.1 = q₀.1 := by
        unfold radProj'; rw [dite_eq_right_of_eq_false (eq_false h1)]
      rw [this] at hwA
      exact hwA (D.dualCell_subset hz h)
    have hv : D.cw z q₀.1 = 1 := D.cw_eq_one_of_nu h (D.nu_eq_zero hwA)
    rw [← hv]
    exact ((D.continuousAt_cw h1 (D.cw_den_pos h).ne').comp continuousAt_fst).tendsto.mono_left
      nhdsWithin_le_nhds

/-- **The mix is continuous** away from the vertex, where the radial projection stays in the
base and the interval and the mixing denominator do not degenerate. -/
lemma continuousWithinAt_mixF {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp ((spanned (Ioi z) ∩ cellsOf D.A) ×ˢ univ)) {q₀ : OrdReal P × ℝ}
    (hq₀ : q₀.1 ∈ spanned (Ici z)) (hq₀A : q₀.1 ∈ cellsOf D.A) (h1 : coords q₀.1 z < 1)
    (hwA : radProj' z q₀.1 ∈ cellsOf D.A)
    (hf : D.f z (j + 1) q₀.1 - D.f z j q₀.1 ≠ 0)
    (hcd : D.nu (radProj' z q₀.1) * (1 - coords q₀.1 z) + coords q₀.1 z ≠ 0)
    (hd : (1 - D.cw z q₀.1) * (D.g z (j + 1) (radProj' z q₀.1) -
      D.g z j (radProj' z q₀.1)) + D.cw z q₀.1 ≠ 0) :
    ContinuousWithinAt (D.mixF z j) ((spanned (Ici z) ∩ cellsOf D.A) ×ˢ univ) q₀ := by
  set V := {x | coords x z < 1} ∩ radProj' z ⁻¹' cellsOf D.A
  have hV : IsOpen V := (continuousOn_radProj' z).isOpen_inter_preimage (isOpen_coords_lt z)
    (isOpen_cellsOf D.isLowerSet_A)
  set S' := (spanned (Ici z) ∩ cellsOf D.A ∩ V) ×ˢ (univ : Set ℝ)
  have hS' : S' ∈ 𝓝[(spanned (Ici z) ∩ cellsOf D.A) ×ˢ univ] q₀ := by
    refine mem_nhdsWithin.2 ⟨V ×ˢ univ, hV.prod isOpen_univ, ⟨⟨h1, hwA⟩, trivial⟩, ?_⟩
    rintro q ⟨⟨hq1, -⟩, hq2, -⟩
    exact ⟨⟨hq2, hq1⟩, trivial⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hS'
  have hw : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ radProj' z q.1) S' q₀ :=
    (((continuousOn_radProj' z).continuousAt ((isOpen_coords_lt z).mem_nhds h1)).comp
      continuousAt_fst).continuousWithinAt
  have hmaps : MapsTo (fun q : OrdReal P × ℝ ↦ radProj' z q.1) S'
      (spanned (Ioi z) ∩ cellsOf D.A) :=
    fun q hq ↦ ⟨radProj'_mem hq.1.1.1 hq.1.2.1, hq.1.2.2⟩
  have hmaps' : MapsTo (fun q : OrdReal P × ℝ ↦ radProj' z q.1) S'
      (spanned (Ici z) ∩ cellsOf D.A) :=
    fun q hq ↦ ⟨spanned_mono (fun _ h ↦ le_of_lt h) (hmaps hq).1, (hmaps hq).2⟩
  have hq₀S : q₀ ∈ S' := ⟨⟨⟨hq₀, hq₀A⟩, h1, hwA⟩, trivial⟩
  have hfw : ∀ i, i < D.n z → ContinuousWithinAt
      (fun q : OrdReal P × ℝ ↦ D.f z i (radProj' z q.1)) S' q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ radProj' z q.1)
      ((D.continuousOn_f z hz i hi) _ (hmaps' hq₀S)) hw hmaps'
  have hgw : ∀ i, i < D.n z → ContinuousWithinAt
      (fun q : OrdReal P × ℝ ↦ D.g z i (radProj' z q.1)) S' q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ radProj' z q.1)
      ((D.continuousOn_g z hz i hi) _ (hmaps' hq₀S)) hw hmaps'
  have hfx : ∀ i, i < D.n z → ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.f z i q.1) S' q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
      ((D.continuousOn_f z hz i hi) _ ⟨hq₀, hq₀A⟩) continuousWithinAt_fst fun q hq ↦ hq.1.1
  have ha : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.cw z q.1) S' q₀ :=
    ((D.continuousAt_cw h1 hcd).comp continuousAt_fst).continuousWithinAt
  have hs : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.sfun z j q.1 q.2) S' q₀ :=
    continuous_clamp01.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_snd.sub (hfx j (by omega))).div
        ((hfx (j + 1) hj).sub (hfx j (by omega))) hf)
  have harg : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ (radProj' z q.1,
      D.f z j (radProj' z q.1) + D.sfun z j q.1 q.2 *
        (D.f z (j + 1) (radProj' z q.1) - D.f z j (radProj' z q.1)))) S' q₀ :=
    hw.prodMk ((hfw j (by omega)).add (hs.mul ((hfw (j + 1) hj).sub (hfw j (by omega)))))
  have hGw : ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.G (radProj' z q.1)
      (D.f z j (radProj' z q.1) + D.sfun z j q.1 q.2 *
        (D.f z (j + 1) (radProj' z q.1) - D.f z j (radProj' z q.1)))) S' q₀ :=
    (hL _ ⟨hmaps hq₀S, trivial⟩).comp harg fun q hq ↦ ⟨hmaps hq, trivial⟩
  exact ((hs.mul ha).add ((continuousWithinAt_const.sub ha).mul
    (hGw.sub (hgw j (by omega))))).div
    (((continuousWithinAt_const.sub ha).mul ((hgw (j + 1) hj).sub (hgw j (by omega)))).add ha) hd

lemma Gp_eq_sum {z : P} {q : OrdReal P × ℝ} (hq : q.1 ∈ dualCell z) :
    D.Gp q = D.g z 0 q.1 + ∑ j ∈ Finset.range (D.n z - 1), D.termF z j q := by
  unfold Gp termF
  rw [D.G_eq hq, K_eq]

omit [DecidableEq P] [Fintype P] in
lemma continuousWithinAt_sfun {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    {T : Set (OrdReal P × ℝ)} (hT : T ⊆ (spanned (Ici z) ∩ cellsOf D.A) ×ˢ univ)
    {q₀ : OrdReal P × ℝ} (hq₀ : q₀.1 ∈ spanned (Ici z) ∩ cellsOf D.A)
    (hf : D.f z (j + 1) q₀.1 - D.f z j q₀.1 ≠ 0) :
    ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.sfun z j q.1 q.2) T q₀ := by
  have hfx : ∀ i, i < D.n z → ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.f z i q.1) T q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
      ((D.continuousOn_f z hz i hi) _ hq₀) continuousWithinAt_fst fun q hq ↦ (hT hq).1
  exact continuous_clamp01.continuousAt.comp_continuousWithinAt
    ((continuousWithinAt_snd.sub (hfx j (by omega))).div
      ((hfx (j + 1) hj).sub (hfx j (by omega))) hf)

omit [DecidableEq P] [Fintype P] in
lemma continuousWithinAt_Δg {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    {T : Set (OrdReal P × ℝ)} (hT : T ⊆ (spanned (Ici z) ∩ cellsOf D.A) ×ˢ univ)
    {q₀ : OrdReal P × ℝ} (hq₀ : q₀.1 ∈ spanned (Ici z) ∩ cellsOf D.A) :
    ContinuousWithinAt (fun q : OrdReal P × ℝ ↦ D.g z (j + 1) q.1 - D.g z j q.1) T q₀ :=
  ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
    (((D.continuousOn_g z hz (j + 1) hj).sub (D.continuousOn_g z hz j (by omega))) _ hq₀)
    continuousWithinAt_fst fun q hq ↦ (hT hq).1

omit [DecidableEq P] [Fintype P] in
lemma dualCell_prod_subset {z : P} (hz : z ∈ D.A) :
    dualCell z ×ˢ (univ : Set ℝ) ⊆ (spanned (Ici z) ∩ cellsOf D.A) ×ˢ univ :=
  prod_mono (fun _ h ↦ ⟨mem_spanned_of_dualCell h, D.dualCell_subset hz h⟩) subset_rfl

lemma lev_eq_of_cw {z : P} {j : ℕ} {x : OrdReal P} (hx : x ∈ dualCell z)
    (hcase : coords x z = 1 ∨ radProj' z x ∉ cellsOf D.A) (s : ℝ) : D.lev z j x s = s := by
  unfold lev
  split_ifs with h
  · rcases hcase with h1 | hwA
    · exact absurd h (not_lt_leastVertex_radProj' hx (by rw [h1]; exact lt_irrefl _))
    · rw [D.mix_of_cw_eq_one (D.cw_eq_one_of_nu hx (D.nu_eq_zero hwA))]; rfl
  · rfl

/-- Continuity of each term over the open dual cell. -/
lemma continuousWithinAt_termF_interior {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp ((spanned (Ioi z) ∩ cellsOf D.A) ×ˢ univ)) {q₀ : OrdReal P × ℝ}
    (h : q₀.1 ∈ dualCell z) : ContinuousWithinAt (D.termF z j) (dualCell z ×ˢ univ) q₀ := by
  have hq₀ := mem_spanned_of_dualCell h
  have hq₀A := D.dualCell_subset hz h
  have hsub := D.dualCell_prod_subset hz
  have hf : D.f z (j + 1) q₀.1 - D.f z j q₀.1 ≠ 0 := (sub_pos.2 (D.f_lt_succ hz hj h)).ne'
  refine (D.continuousWithinAt_Δg hz hj hsub ⟨hq₀, hq₀A⟩).mul ?_
  have hs := D.continuousWithinAt_sfun hz hj hsub ⟨hq₀, hq₀A⟩ hf
  by_cases hA : coords q₀.1 z < 1 ∧ radProj' z q₀.1 ∈ cellsOf D.A
  · obtain ⟨h1, hwA⟩ := hA
    have hwz := lt_leastVertex_radProj' hq₀ h1
    have hg := D.g_le hz (Nat.le_succ j) hj (mem_spanned_Ici_of_lt hwz) hwA
    have hd : (1 - D.cw z q₀.1) * (D.g z (j + 1) (radProj' z q₀.1) -
        D.g z j (radProj' z q₀.1)) + D.cw z q₀.1 ≠ 0 := by
      have := mul_nonneg (sub_nonneg.2 (D.cw_le_one h)) (sub_nonneg.2 hg)
      linarith [D.cw_pos h]
    have hev : (fun q : OrdReal P × ℝ ↦ D.lev z j q.1 (D.sfun z j q.1 q.2))
        =ᶠ[𝓝[dualCell z ×ˢ univ] q₀] D.mixF z j := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (((isOpen_coords_lt z).preimage continuous_fst).mem_nhds h1), self_mem_nhdsWithin]
        with q hq1 hq2
      exact D.lev_eq_mixF (mem_spanned_of_dualCell hq2.1) hq1 q.2
    exact ((D.continuousWithinAt_mixF hz hj hL hq₀ hq₀A h1 hwA hf (D.cw_den_pos h).ne'
      hd).mono hsub).congr_of_eventuallyEq hev (D.lev_eq_mixF hq₀ h1 q₀.2)
  · -- at the vertex, or where the radial projection leaves the base
    have hcase : coords q₀.1 z = 1 ∨ radProj' z q₀.1 ∉ cellsOf D.A := by
      by_cases h1 : coords q₀.1 z < 1
      · exact Or.inr fun hw ↦ hA ⟨h1, hw⟩
      · exact Or.inl (le_antisymm (coords_le_one _ _) (not_lt.1 h1))
    have hval : D.lev z j q₀.1 (D.sfun z j q₀.1 q₀.2) = D.sfun z j q₀.1 q₀.2 :=
      D.lev_eq_of_cw h hcase _
    obtain ⟨B, hB0, hB⟩ := D.exists_bound hz hj
    have hbd : Tendsto (fun q : OrdReal P × ℝ ↦ (1 - D.cw z q.1) * B / D.cw z q.1)
        (𝓝[dualCell z ×ˢ univ] q₀) (𝓝 0) := by
      have := (((D.tendsto_cw_one hz h hcase).const_sub 1).mul_const B).div
        (D.tendsto_cw_one hz h hcase) one_ne_zero
      simp only [sub_self, zero_mul, div_one] at this
      exact this
    have hdiff : Tendsto (fun q : OrdReal P × ℝ ↦
        D.lev z j q.1 (D.sfun z j q.1 q.2) - D.sfun z j q.1 q.2) (𝓝[dualCell z ×ˢ univ] q₀)
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbd
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [Real.norm_eq_abs]
      exact D.abs_lev_sub_le hz hj hq.1 hB0 hB (clamp01_mem _)
    have := hs.tendsto.add hdiff
    simp only [add_sub_cancel, add_zero] at this
    show Tendsto _ _ (𝓝 (D.lev z j q₀.1 (D.sfun z j q₀.1 q₀.2)))
    rw [hval]
    exact this

lemma continuousWithinAt_interior {z : P} (hz : z ∈ D.A)
    (hL : ContinuousOn D.Gp ((spanned (Ioi z) ∩ cellsOf D.A) ×ˢ univ))
    {q₀ : OrdReal P × ℝ} (h : q₀.1 ∈ dualCell z) :
    ContinuousWithinAt D.Gp (dualCell z ×ˢ univ) q₀ := by
  have hsum : ContinuousWithinAt
      (fun q : OrdReal P × ℝ ↦ D.g z 0 q.1 + ∑ j ∈ Finset.range (D.n z - 1), D.termF z j q)
      (dualCell z ×ˢ univ) q₀ := by
    refine ContinuousWithinAt.add ?_ ?_
    · exact ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
        ((D.continuousOn_g z hz 0 (D.n_pos z hz)) _
          ⟨mem_spanned_of_dualCell h, D.dualCell_subset hz h⟩)
        continuousWithinAt_fst fun q hq ↦ ⟨mem_spanned_of_dualCell hq.1, D.dualCell_subset hz hq.1⟩
    · exact tendsto_finsetSum _ fun j hj ↦
        D.continuousWithinAt_termF_interior hz (by have := Finset.mem_range.1 hj; omega) hL h
  exact hsum.congr (fun q hq ↦ D.Gp_eq_sum hq.1) (D.Gp_eq_sum h)

/-- The limit of each term at a point of the link in the base. -/
lemma tendsto_termF_boundary {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp ((spanned (Ioi z) ∩ cellsOf D.A) ×ˢ univ)) {q₀ : OrdReal P × ℝ}
    (h : q₀.1 ∈ spanned (Ioi z)) (hA : q₀.1 ∈ cellsOf D.A) :
    Tendsto (D.termF z j) (𝓝[dualCell z ×ˢ univ] q₀)
      (𝓝 (D.G q₀.1 (max (D.f z j q₀.1) (min q₀.2 (D.f z (j + 1) q₀.1))) - D.g z j q₀.1)) := by
  have hq₀ : q₀.1 ∈ spanned (Ici z) := spanned_mono (fun _ h ↦ le_of_lt h) h
  have hsub := D.dualCell_prod_subset hz
  have hfle := D.f_le hz (Nat.le_succ j) hj hq₀ hA
  have hgle := D.g_le hz (Nat.le_succ j) hj hq₀ hA
  have h0 := coords_apply_eq_zero_of_mem_spanned_Ioi h
  by_cases hdeg : D.g z j q₀.1 = D.g z (j + 1) q₀.1
  · -- a collapsing interval: the term tends to `0`
    have htgt : D.G q₀.1 (max (D.f z j q₀.1) (min q₀.2 (D.f z (j + 1) q₀.1))) -
        D.g z j q₀.1 = 0 := by
      have h₁ := D.monotone_G hA (le_max_left (D.f z j q₀.1) (min q₀.2 (D.f z (j + 1) q₀.1)))
      have h₂ := D.monotone_G hA (max_le hfle (min_le_right q₀.2 (D.f z (j + 1) q₀.1)))
      rw [D.G_cut hz hq₀ hA (by omega)] at h₁
      rw [D.G_cut hz hq₀ hA hj, ← hdeg] at h₂
      linarith
    rw [htgt]
    have hΔ := D.continuousWithinAt_Δg hz hj hsub ⟨hq₀, hA⟩
    rw [ContinuousWithinAt, ← hdeg, sub_self] at hΔ
    refine squeeze_zero_norm' ?_ (hΔ.norm.trans (by rw [norm_zero]))
    filter_upwards [self_mem_nhdsWithin] with q hq
    unfold termF
    rw [norm_mul]
    have hl : D.lev z j q.1 (D.sfun z j q.1 q.2) ∈ Icc (0 : ℝ) 1 :=
      D.lev_mem hz hj hq.1 (D.hw_of z q.1) (clamp01_mem _)
    have : ‖D.lev z j q.1 (D.sfun z j q.1 q.2)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hl.1]; exact hl.2
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  · have hgpos : D.g z j q₀.1 < D.g z (j + 1) q₀.1 := lt_of_le_of_ne hgle hdeg
    have hfpos : D.f z j q₀.1 < D.f z (j + 1) q₀.1 :=
      lt_of_le_of_ne hfle fun he ↦ hdeg (D.g_eq_of_f_eq hz hj hq₀ hA he)
    have hw₀ := radProj'_of_mem_Ioi h
    have h1 : coords q₀.1 z < 1 := by rw [h0]; exact zero_lt_one
    have hc0 : D.cw z q₀.1 = 0 := by rw [cw, h0, zero_div]
    have hcd : D.nu (radProj' z q₀.1) * (1 - coords q₀.1 z) + coords q₀.1 z ≠ 0 := by
      rw [hw₀, h0, sub_zero, mul_one, add_zero]; exact (D.nu_pos hA).ne'
    have hd : (1 - D.cw z q₀.1) * (D.g z (j + 1) (radProj' z q₀.1) -
        D.g z j (radProj' z q₀.1)) + D.cw z q₀.1 ≠ 0 := by
      rw [hw₀, hc0]; simp only [sub_zero, one_mul, add_zero]; exact (sub_pos.2 hgpos).ne'
    have hmix := (D.continuousWithinAt_mixF hz hj hL hq₀ hA h1 (hw₀.symm ▸ hA)
      (sub_pos.2 hfpos).ne' hcd hd).mono hsub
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
      rw [hc0, hw₀, ← clamp_affine hfpos]
      have : D.g z (j + 1) q₀.1 - D.g z j q₀.1 ≠ 0 := (sub_pos.2 hgpos).ne'
      field_simp
      ring_nf
    rw [← hval]
    exact (D.continuousWithinAt_Δg hz hj hsub ⟨hq₀, hA⟩).mul hmix

/-- **The fibre maps are continuous at the link**, from inside the dual cell, over the base. -/
lemma continuousWithinAt_boundary {z : P} (hz : z ∈ D.A)
    (hL : ContinuousOn D.Gp ((spanned (Ioi z) ∩ cellsOf D.A) ×ˢ univ))
    {q₀ : OrdReal P × ℝ} (h : q₀.1 ∈ spanned (Ioi z)) (hA : q₀.1 ∈ cellsOf D.A) :
    ContinuousWithinAt D.Gp (dualCell z ×ˢ univ) q₀ := by
  have hq₀ : q₀.1 ∈ spanned (Ici z) := spanned_mono (fun _ h ↦ le_of_lt h) h
  -- the value, telescoped
  have htel : D.Gp q₀ = D.g z 0 q₀.1 + ∑ j ∈ Finset.range (D.n z - 1),
      (D.G q₀.1 (max (D.f z j q₀.1) (min q₀.2 (D.f z (j + 1) q₀.1))) - D.g z j q₀.1) := by
    have hcut : ∀ j < D.n z, D.g z j q₀.1 = D.G q₀.1 (D.f z j q₀.1) :=
      fun j hj ↦ (D.G_cut hz hq₀ hA hj).symm
    have hs := sum_clamp_telescope (fun j ↦ D.f z j q₀.1) (D.G q₀.1) q₀.2 (D.n z - 1)
      fun i j hij hj ↦ D.f_le hz hij (by have := D.n_pos z hz; omega) hq₀ hA
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [hcut j (by have := Finset.mem_range.1 hj; omega)], hs, hcut 0 (D.n_pos z hz)]
    simp only [add_sub_cancel]
    -- the clamp does not change the value
    set c := leastVertex q₀.1
    have hc : q₀.1 ∈ dualCell c := rfl
    have hcA : c ∈ D.A := hA
    obtain ⟨hf0, -⟩ := D.land_zero z hz q₀.1 ⟨hq₀, hA⟩
    obtain ⟨hfl, -⟩ := D.land_last z hz q₀.1 ⟨hq₀, hA⟩
    unfold Gp
    rw [hf0, hfl]
    rcases le_or_gt q₀.2 (D.f c 0 q₀.1) with hy | hy
    · rw [min_eq_left (hy.trans (D.f_le_on hcA (Nat.zero_le _)
        (Nat.sub_lt (D.n_pos c hcA) one_pos) hc)), max_eq_left hy, D.G_of_le hcA hc hy,
        D.G_of_le hcA hc le_rfl]
    rcases le_or_gt (D.f c (D.n c - 1) q₀.1) q₀.2 with hy' | hy'
    · rw [min_eq_right hy', max_eq_right (D.f_le_on hcA (Nat.zero_le _)
        (Nat.sub_lt (D.n_pos c hcA) one_pos) hc), D.G_of_ge hcA hc hy', D.G_of_ge hcA hc le_rfl]
    · rw [min_eq_left hy'.le, max_eq_right hy.le]
  unfold ContinuousWithinAt
  rw [htel]
  have hsum := tendsto_finsetSum (Finset.range (D.n z - 1)) fun j hj ↦
    D.tendsto_termF_boundary hz (j := j) (by have := Finset.mem_range.1 hj; omega) hL h hA
  have hg0 : Tendsto (fun q : OrdReal P × ℝ ↦ D.g z 0 q.1) (𝓝[dualCell z ×ˢ univ] q₀)
      (𝓝 (D.g z 0 q₀.1)) :=
    ContinuousWithinAt.comp (f := fun q : OrdReal P × ℝ ↦ q.1)
      ((D.continuousOn_g z hz 0 (D.n_pos z hz)) _ ⟨hq₀, hA⟩) continuousWithinAt_fst
      fun q hq ↦ ⟨mem_spanned_of_dualCell hq.1, D.dualCell_subset hz hq.1⟩
  refine (hg0.add hsum).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (D.Gp_eq_sum hq.1).symm

omit [DecidableEq P] [Fintype P] in
/-- Continuity over a finite union of closed pieces, at a point of the base, from continuity over
the parts of the pieces in the base. -/
lemma continuousWithinAt_of_pieces {g : OrdReal P × ℝ → ℝ} {ι : Type*} [Finite ι]
    (K : ι → Set (OrdReal P)) (hK : ∀ i, IsClosed (K i)) {q : OrdReal P × ℝ}
    (hq : q.1 ∈ cellsOf D.A)
    (h : ∀ i, q.1 ∈ K i → ContinuousWithinAt g ((K i ∩ cellsOf D.A) ×ˢ univ) q) :
    ContinuousWithinAt g ((⋃ i, K i) ×ˢ univ) q := by
  have hU : cellsOf D.A ×ˢ (univ : Set ℝ) ∈ 𝓝 q :=
    ((isOpen_cellsOf D.isLowerSet_A).prod isOpen_univ).mem_nhds ⟨hq, trivial⟩
  rw [iUnion_prod_const, ContinuousWithinAt,
    (locallyFinite_of_finite fun i ↦ K i ×ˢ (univ : Set ℝ)).nhdsWithin_iUnion, tendsto_iSup]
  intro i
  by_cases hi : q.1 ∈ K i
  · have := h i hi
    rwa [inter_prod, continuousWithinAt_inter hU] at this
  · have hcl : q ∉ closure (K i ×ˢ (univ : Set ℝ)) := by
      rw [((hK i).prod isClosed_univ).closure_eq]; exact fun h' ↦ hi h'.1
    exact continuousWithinAt_of_notMem_closure hcl

/-- **Continuity over the closed dual cells**, within the base, by induction from the vertices. -/
theorem continuousOn_Ici (z : P) (hz : z ∈ D.A) :
    ContinuousOn D.Gp ((spanned (Ici z) ∩ cellsOf D.A) ×ˢ univ) := by
  induction z using WellFoundedGT.induction with
  | _ z ih =>
  have hL : ContinuousOn D.Gp ((spanned (Ioi z) ∩ cellsOf D.A) ×ˢ univ) := by
    rintro q ⟨⟨-, hqA⟩, -⟩
    refine ContinuousWithinAt.mono ?_ (prod_mono inter_subset_left subset_rfl)
    rw [spanned_Ioi_eq_iUnion]
    refine D.continuousWithinAt_of_pieces _ (fun _ ↦ isClosed_spanned _) hqA fun c hc ↦ ?_
    have hcA : c.1 ∈ D.A := D.isLowerSet_A (hc (leastVertex_mem q.1)) hqA
    exact ih c.1 c.2 hcA q ⟨⟨hc, hqA⟩, trivial⟩
  rintro ⟨x, y⟩ ⟨⟨hx, hxA⟩, -⟩
  rcases (spanned_Ici_eq z ▸ hx : x ∈ dualCell z ∪ spanned (Ioi z)) with h | h
  · refine ContinuousWithinAt.mono_of_mem_nhdsWithin (D.continuousWithinAt_interior hz hL h) ?_
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod (nhdsWithin_mono _ inter_subset_left (dualCell_mem_nhdsWithin h))
      self_mem_nhdsWithin
  · refine ((D.continuousWithinAt_boundary hz hL h hxA).union (hL _ ⟨⟨h, hxA⟩, trivial⟩)).mono ?_
    rintro ⟨x', y'⟩ ⟨⟨hx', hx'A⟩, -⟩
    rcases (spanned_Ici_eq z ▸ hx' : x' ∈ dualCell z ∪ spanned (Ioi z)) with h' | h'
    · exact Or.inl ⟨h', trivial⟩
    · exact Or.inr ⟨⟨h', hx'A⟩, trivial⟩

/-- **The fibre maps are jointly continuous over the base.** -/
theorem continuousOn_Gp : ContinuousOn D.Gp (cellsOf D.A ×ˢ univ) := by
  rintro q ⟨hqA, -⟩
  have hU : cellsOf D.A ×ˢ (univ : Set ℝ) ∈ 𝓝 q :=
    ((isOpen_cellsOf D.isLowerSet_A).prod isOpen_univ).mem_nhds ⟨hqA, trivial⟩
  have hall : (⋃ c : P, spanned (Ici c)) ×ˢ (univ : Set ℝ) = univ :=
    eq_univ_of_forall fun q' ↦ ⟨mem_iUnion.2 ⟨leastVertex q'.1, fun c hc ↦ leastVertex_le _ hc⟩,
      trivial⟩
  have := D.continuousWithinAt_of_pieces (fun c : P ↦ spanned (Ici c))
    (fun _ ↦ isClosed_spanned _) hqA fun c hc ↦
      D.continuousOn_Ici c (D.isLowerSet_A (hc (leastVertex_mem q.1)) hqA) q ⟨⟨hc, hqA⟩, trivial⟩
  rw [hall] at this
  exact this.mono (subset_univ _)

/-- **The fibre maps are jointly continuous** when the base is everything. -/
theorem continuous_Gp (hA : D.A = univ) : Continuous D.Gp := by
  have := D.continuousOn_Gp
  rw [hA, show cellsOf (univ : Set P) = univ from eq_univ_of_forall fun _ ↦ trivial,
    univ_prod_univ] at this
  exact continuousOn_univ.1 this

/-! ### The fibre maps as maps of fibres -/

lemma G_mem_Icc {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c) {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) :
    D.G x y ∈ Icc (D.g c 0 x) (D.g c (D.n c - 1) x) := by
  have hxs := mem_spanned_of_dualCell hx
  have hxA := D.dualCell_subset hc hx
  rw [← D.G_cut hc hxs hxA (D.n_pos c hc),
    ← D.G_cut hc hxs hxA (Nat.sub_lt (D.n_pos c hc) one_pos)]
  exact ⟨D.monotone_G hxA hy.1, D.monotone_G hxA hy.2⟩

omit [DecidableEq P] [Fintype P] in
lemma f_mem_Icc {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c) {i : ℕ}
    (hi : i < D.n c) : D.f c i x ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x) :=
  ⟨D.f_le_on hc (Nat.zero_le i) hi hx,
    D.f_le_on hc (by omega) (Nat.sub_lt (D.n_pos c hc) one_pos) hx⟩

/-- Comparisons with cuts are kept. -/
lemma lt_iff_lt_G (hg : D.GStrict) {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c)
    {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) {i : ℕ} (hi : i < D.n c) :
    D.f c i x < y ↔ D.g c i x < D.G x y := by
  rw [← D.G_cut hc (mem_spanned_of_dualCell hx) (D.dualCell_subset hc hx) hi]
  exact ((D.strictMonoOn_G hg hc hx).lt_iff_lt (D.f_mem_Icc hc hx hi) hy).symm

lemma eq_iff_eq_G (hg : D.GStrict) {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c)
    {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) {i : ℕ} (hi : i < D.n c) :
    D.f c i x = y ↔ D.g c i x = D.G x y := by
  rw [← D.G_cut hc (mem_spanned_of_dualCell hx) (D.dualCell_subset hc hx) hi]
  exact ((D.strictMonoOn_G hg hc hx).injOn.eq_iff (D.f_mem_Icc hc hx hi) hy).symm

/-- **The fibre map is onto the target fibre.** -/
lemma exists_G_eq {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c) {y' : ℝ}
    (hy' : y' ∈ Icc (D.g c 0 x) (D.g c (D.n c - 1) x)) :
    ∃ y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x), D.G x y = y' := by
  have hxs := mem_spanned_of_dualCell hx
  have hxA := D.dualCell_subset hc hx
  have hcont : ContinuousOn (D.G x) (Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) :=
    D.continuousOn_Gp.comp (Continuous.prodMk_right x).continuousOn fun _ _ ↦ ⟨hxA, trivial⟩
  have hle := D.f_le_on hc (Nat.zero_le _) (Nat.sub_lt (D.n_pos c hc) one_pos) hx
  have := intermediate_value_Icc hle hcont
  rw [D.G_cut hc hxs hxA (D.n_pos c hc),
    D.G_cut hc hxs hxA (Nat.sub_lt (D.n_pos c hc) one_pos)] at this
  exact this hy'

end CutPair

end FCT.Mesh.Interp
