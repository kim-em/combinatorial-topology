module

public import FCT.Mesh.LiftTests
public import FCT.Realization.CellularOpen
public import FCT.Realization.Interval

/-!
# Tests: a mixed 2-mesh whose total space is not locally compact

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Rmk 4.53, says that general
`n`-meshes are regular cell stratifications (arXiv Def 4.42: constructible substratifications of
regular cell complexes), and thus conical (arXiv Obs B.77, through Rmk B.74: constructible
substratifications inherit conicality). The mixed 2-mesh below is regular cell in that sense
(`FCT.Mesh.IsCellular` at every stage), but its top total space is not locally compact. We claim
that it is therefore not conical, so that the second half of Rmk 4.53, and Rmk B.74 for
substratifications that are not open, fail.

The argument for the claim, which is not formalized (the repository defines neither open cones nor
conical stratifications): at the point `p₀` below, the stratum is a point, so a tubular
neighbourhood is an open cone `L × (0, 1] ∪ {⊤}` with the quotient topology, `⊤ ↦ p₀`. The point
`p₀` has a countable neighbourhood basis, which forces `L` to be countably compact; `L` embeds in
the metrizable space of points other than `p₀`, so it is compact. Then the image of
`L × [1/2, 1]` is a compact neighbourhood of `p₀`, which contradicts
`Tests.NotLC.not_exists_isCompact_mem_nhds`.

**The mesh** `Tests.NotLC.mesh : NMesh 2`.
* **Stage 1** (`Tests.NotLC.base`): the closed interval `[-1, 1]` with a cut at `0`.
* **Stage 2** (`Tests.NotLC.upper`): fibres in `[0, 1]`, closed at the top with a cut there. The
  lower end is closed, with a cut, over every stratum of stage 1 except the open interval `(0, 1)`.
  Over `(0, 1)` the lower end is open, and there is one interior cut `ℓ(x) = x (1 - x)`. As `x`
  tends to `0` (or to `1`), this cut tends to the lower end `0` of the closed fibre over `0`.

**What we check.**
* It is a 2-mesh with singular limits (`Tests.NotLC.isBundleTower`,
  `Tests.NotLC.hasSingularLimits`). It has monotone open ends below the top
  (`Tests.NotLC.regEndsMono`), as every 2-mesh does.
  Stage 2 itself does not have monotone open ends (`Tests.NotLC.not_regEndsMono_upper`): its
  lower end is open over `(0, 1)` and closed over `0`.
* So it is cellular at every stage (`Tests.NotLC.forall_isCellular`, from
  `FCT.Mesh.NMesh.forall_isCellular_of_le_two`): a constructible substratification of a
  regular-cell stratification.
* **The total space of stage 2 is not locally compact** at the lower end `(0, 0)` of the fibre over
  `0` (`Tests.NotLC.not_exists_isCompact_mem_nhds`, `Tests.NotLC.not_weaklyLocallyCompactSpace`).
  Every neighbourhood of it contains points `(ε, y)` with `0 < y` small, whose limit `(ε, 0)` is
  missing from the total space.
* **Its total stratification is not a regular-cell stratification**
  (`Tests.NotLC.not_isRegularCellStrat`): the closure of the region below the cut over `(0, 1)` is
  not compact (`Tests.NotLC.not_isCompact_closure_region`), while the closure of a regular cell is.

The last item is about the stricter notion `FCT.Mesh.IsRegularCellStrat` (every stratum a regular
cell with compact closure: a regular cell complex), not about arXiv Def 4.42.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh.Tests.NotLC

open MeshFamily

/-! ### Stage 1: the interval `[-1, 1]` with a cut at `0` -/

/-- Stage 1: the closed interval `[-1, 1]`, with cuts at `-1`, `0` and `1`. -/
def base : MeshFamily pointStrat.{0, 0} where
  lo _ := -1
  hi _ := 1
  loClosed _ := True
  hiClosed _ := True
  ncut _ := 3
  cut _ i _ := (i : ℝ) - 1
  lo_le_hi _ := by norm_num
  closed_of_eq _ _ := ⟨trivial, trivial⟩
  cut_lt _ {i j} hij _ := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  cut_mem _ {i} hi := by
    change i < 3 at hi
    interval_cases i <;> norm_num
  lo_cut _ _ := ⟨by norm_num, by norm_num⟩
  hi_cut _ _ := ⟨by norm_num, by norm_num⟩
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

lemma base_cut (s : PUnit) (i : ℕ) (b : PUnit) : base.cut s i b = (i : ℝ) - 1 := rfl

lemma mem_base_total {y : ℝ} (h₁ : -1 ≤ y) (h₂ : y ≤ 1) : ((PUnit.unit, y) : PUnit × ℝ) ∈ base.total :=
  ⟨h₁.lt_or_eq.imp id fun h ↦ ⟨trivial, h.symm⟩, h₂.lt_or_eq.imp id fun h ↦ ⟨trivial, h⟩⟩

/-- The open interval `(0, 1)` is the stratum of height `4` of stage 1. -/
lemma base_height_eq_four (b : base.total) :
    base.height b.1.1 b.1.2 = 4 ↔ 0 < b.1.2 ∧ b.1.2 < 1 := by
  have h3 : (1 : ℕ) < base.ncut (pointStrat b.1.1) := by show 1 < 3; norm_num
  have h5 : (2 : ℕ) < base.ncut (pointStrat b.1.1) := by show 2 < 3; norm_num
  have c1 := base.cut_le_iff_height (b := b.1.1) (y := b.1.2) h3
  have c2 := base.le_cut_iff_height (b := b.1.1) (y := b.1.2) h5
  have e1 := base.height_eq_odd_iff (b := b.1.1) (y := b.1.2) (i := 1)
  have e2 := base.height_eq_odd_iff (b := b.1.1) (y := b.1.2) (i := 2)
  simp only [base_cut, Nat.cast_one, Nat.cast_ofNat, sub_self] at c1 c2 e1 e2
  norm_num at c2 e2
  constructor
  · intro h
    have hy0 : 0 ≤ b.1.2 := c1.2 (by omega)
    have hy1 : b.1.2 ≤ 1 := c2.2 (by omega)
    refine ⟨hy0.lt_of_ne fun h' ↦ ?_, hy1.lt_of_ne fun h' ↦ ?_⟩
    · have := e1.2 ⟨h3, h'.symm⟩; omega
    · have := e2.2 ⟨h5, h'⟩; omega
  · rintro ⟨h0, h1⟩
    have a := c1.1 h0.le
    have a' := c2.1 h1.le
    have n3 : base.height b.1.1 b.1.2 ≠ 2 * 1 + 1 := fun h ↦ h0.ne' (e1.1 h).2
    have n5 : base.height b.1.1 b.1.2 ≠ 2 * 2 + 1 := fun h ↦ h1.ne (e2.1 h).2
    omega

/-! ### Stage 2 -/

/-- The lower cut of stage 2: `x (1 - x)` over `(0, 1)`, and `0` elsewhere. -/
def ell (b : base.total) : ℝ := max 0 (b.1.2 * (1 - b.1.2))

lemma continuous_ell : Continuous ell :=
  continuous_const.max ((continuous_snd.comp continuous_subtypeVal).mul
    (continuous_const.sub (continuous_snd.comp continuous_subtypeVal)))

lemma ell_lt_one (b : base.total) : ell b < 1 :=
  (max_le (by norm_num) (by nlinarith [sq_nonneg (b.1.2 - 1 / 2)]) : ell b ≤ 1 / 4).trans_lt
    (by norm_num)

lemma ell_pos {b : base.total} (h : 0 < b.1.2 ∧ b.1.2 < 1) : 0 < ell b :=
  lt_max_of_lt_right (mul_pos h.1 (by linarith [h.2]))

lemma ell_eq_zero {b : base.total} (h : ¬ (0 < b.1.2 ∧ b.1.2 < 1)) : ell b = 0 := by
  have hle : b.1.2 ≤ 1 := base.le_hi_of_mem b.2
  refine max_eq_left ?_
  by_cases h0 : 0 < b.1.2
  · have : b.1.2 = 1 := le_antisymm hle (not_lt.1 fun h1 ↦ h ⟨h0, h1⟩)
    rw [this]; norm_num
  · nlinarith [not_lt.1 h0]

/-- The cuts of stage 2: `ell`, then the constant `1`. -/
def cut2 (i : ℕ) : base.total → ℝ := if i = 0 then ell else fun _ ↦ 1

lemma cut2_zero : cut2 0 = ell := rfl

lemma cut2_one : cut2 1 = fun _ ↦ 1 := rfl

lemma continuous_cut2 (i : ℕ) : Continuous (cut2 i) := by
  unfold cut2
  split_ifs
  exacts [continuous_ell, continuous_const]

/-- Stage 2: fibres in `[0, 1]` with cuts `ell` and `1`, closed at the top, and closed at the
bottom except over the open interval `(0, 1)` of stage 1 (the stratum of height `4`). -/
def upper : MeshFamily base.tot where
  lo _ := 0
  hi _ := 1
  loClosed t := t.2 ≠ 4
  hiClosed _ := True
  ncut _ := 2
  cut _ := cut2
  lo_le_hi _ := zero_le_one
  closed_of_eq _ h := absurd h zero_ne_one
  cut_lt b {i j} hij hj := by
    change j < 2 at hj
    obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    exact ell_lt_one b
  cut_mem b {i} hi := by
    change i < 2 at hi
    interval_cases i
    · refine ⟨?_, Or.inl (ell_lt_one b)⟩
      by_cases h : 0 < b.1.2 ∧ b.1.2 < 1
      · exact Or.inl (ell_pos h)
      · exact Or.inr ⟨fun h' ↦ h ((base_height_eq_four b).1 h'), ell_eq_zero h⟩
    · exact ⟨Or.inl zero_lt_one, Or.inr ⟨trivial, rfl⟩⟩
  lo_cut b h := ⟨two_pos, ell_eq_zero fun h' ↦ h ((base_height_eq_four b).2 h')⟩
  hi_cut _ _ := ⟨two_pos, rfl⟩
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ i _ := (continuous_cut2 i).continuousOn

/-- **Stage 2 has singular limits**: its cuts are restrictions of continuous functions on all of
stage 1. -/
theorem hasSingularLimits_upper : upper.HasSingularLimits := fun _ i hi _ _ ↦
  ⟨i, hi, (continuous_cut2 i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- The `i`-th cut sheet of stage 2, over all of stage 1, is closed. -/
lemma isClosed_sheet (i : ℕ) :
    IsClosed {q : upper.total | q.1.2 = cut2 i q.1.1} :=
  isClosed_eq (continuous_snd.comp continuous_subtypeVal)
    ((continuous_cut2 i).comp (continuous_fst.comp continuous_subtypeVal))

/-- **Stage 2 is a 1-mesh bundle.** Formal entrance paths from the `i`-th cut sheet stay on the
`i`-th cut sheets, and singular limits provide the lift. -/
theorem isBundle_upper : upper.IsBundle := by
  refine ⟨continuous_const, continuous_const, ?_⟩
  intro r s hrs p hp hsing
  obtain ⟨i, hi, hpi⟩ := hsing
  have hi2 : i < 2 := hi
  have inv : ∀ w, Entr upper.tot (upper.tot p) w → w.2 = 2 * i + 1 := fun w hw ↦
    entr_mem_of_isClosed (W := {t | t.2 = 2 * i + 1}) (isClosed_sheet i)
      (fun q hq ↦ (upper.height_eq_odd_iff.1 hq).2)
      (fun q hq ↦ upper.height_eq_odd_iff.2 ⟨hi2, hq⟩) hpi hw
  obtain ⟨j, -, hj⟩ := hasSingularLimits_upper.exists_sing_lift hrs p hp ⟨i, hi, hpi⟩
  have hji : j = i := by have := inv _ hj; simp only at this; omega
  subst hji
  exact ⟨(s, 2 * j + 1), ⟨rfl, hj, j, hi2, rfl⟩, fun v hv hpv ↦ Prod.ext hv (inv v hpv)⟩

/-! ### The 2-mesh -/

/-- **The 2-mesh**: stage 1 is `base`, stage 2 is `upper`. -/
def mesh : NMesh 2 := ⟨base, ⟨upper, PUnit.unit⟩⟩

/-- **It is a 2-mesh.** -/
theorem isBundleTower : mesh.IsBundleTower :=
  ⟨isBundle_pointStrat base, isBundle_upper, trivial⟩

/-- **It has singular limits.** -/
theorem hasSingularLimits : mesh.HasSingularLimits :=
  ⟨hasSingularLimits_point base, hasSingularLimits_upper, trivial⟩

/-- **It has monotone open ends below the top**: stage 1 lies over the point. -/
theorem regEndsMono : mesh.RegEndsMono :=
  ⟨fun _ x y _ ↦ by
    obtain rfl := fpos_pointStrat_subsingleton x y
    exact ⟨id, id⟩, fun h ↦ absurd rfl h, trivial⟩

/-- **It is cellular at every stage** (`NMesh.forall_isCellular_of_le_two`). -/
theorem forall_isCellular : mesh.Forall IsCellular :=
  NMesh.forall_isCellular_of_le_two le_rfl mesh isBundleTower hasSingularLimits

/-! ### Stage 2 does not have monotone open ends -/

/-- A continuous path through stage 1, clamped to `[-1, 1]`. -/
def path (e : ℝ) : base.total :=
  ⟨(PUnit.unit, max (-1) (min e 1)), mem_base_total (le_max_left _ _)
    (max_le (by norm_num) (min_le_right _ _))⟩

lemma continuous_path : Continuous path :=
  (continuous_const.prodMk (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _

/-- **Stage 2 does not have monotone open ends**: its lower end is open over `(0, 1)` and closed
over `0`, which lies in the closure of `(0, 1)`. So no stage can be stacked on this mesh within
the hypotheses of `FCT.Mesh.etrsConserv_of_meshRegEndsMono`. -/
theorem not_regEndsMono_upper : ¬ upper.RegEndsMono := by
  intro h
  have hx : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have h3 : base.height (path 0).1.1 (path 0).1.2 = 2 * 1 + 1 :=
    base.height_eq_odd_iff.2 ⟨show 1 < 3 by norm_num, by simp [path, base_cut]⟩
  let x : FPos base.tot := ⟨(PUnit.unit, 4), ⟨⟨(PUnit.unit, 1 / 2), mem_base_total (by norm_num) (by norm_num)⟩,
    Prod.ext rfl ((base_height_eq_four _).2 hx)⟩⟩
  let y : FPos base.tot := ⟨(PUnit.unit, 3), ⟨path 0, Prod.ext rfl h3⟩⟩
  have hcl : path 0 ∈ closure (base.tot ⁻¹' {(PUnit.unit, 4)}) := by
    refine mem_closure_of_tendsto (continuous_path.continuousWithinAt (s := Ioi 0)
      (x := 0)).tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with e he
    refine Prod.ext rfl ((base_height_eq_four _).2 ?_)
    simpa only [path, min_eq_left he.2.le, max_eq_right (show (-1 : ℝ) ≤ e by linarith [he.1])]
      using (show 0 < e ∧ e < 1 from he)
  have hxy : x ≤ y := FPos.le_def.2 (.single ⟨path 0, hcl, Prod.ext rfl h3⟩)
  exact (h hxy).1 (fun h' ↦ h' rfl) (show (3 : ℕ) ≠ 4 by decide)

/-! ### Stage 2 is not locally compact -/

/-- The point `x` of stage 1, for `x ∈ (0, 1)`. -/
def pt {x : ℝ} (hx : 0 < x ∧ x < 1) : base.total :=
  ⟨(PUnit.unit, x), mem_base_total (by linarith [hx.1]) hx.2.le⟩

lemma height_pt {x : ℝ} (hx : 0 < x ∧ x < 1) : base.height (pt hx).1.1 (pt hx).1.2 = 4 :=
  (base_height_eq_four (pt hx)).2 hx

/-- Over a point of `(0, 1)`, the lower end `0` of stage 2 is missing. -/
lemma notMem_total {x : ℝ} (hx : 0 < x ∧ x < 1) : (pt hx, (0 : ℝ)) ∉ upper.total := by
  rintro ⟨h | ⟨h, -⟩, -⟩
  · exact lt_irrefl _ h
  · exact h (height_pt hx)

lemma mem_total {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    (pt hx, y) ∈ upper.total :=
  ⟨Or.inl hy.1, Or.inl hy.2⟩

/-- A compact subset of stage 2 cannot contain a whole segment `{x} × (0, δ)` with `x ∈ (0, 1)`:
its image in `base.total × ℝ` would be closed, and so it would contain the missing point
`(x, 0)`. -/
lemma not_isCompact_of_segment {A : Set upper.total} {x δ : ℝ} (hx : 0 < x ∧ x < 1)
    (hδ : 0 < δ) (hA : ∀ y (hy : y ∈ Ioo 0 δ ∧ y < 1), (⟨(pt hx, y), mem_total hx ⟨hy.1.1, hy.2⟩⟩ :
      upper.total) ∈ A) : ¬ IsCompact A := by
  intro hK
  have hcl : IsClosed (((↑) : upper.total → base.total × ℝ) '' A) :=
    (hK.image continuous_subtypeVal).isClosed
  have hmem : (pt hx, (0 : ℝ)) ∈ ((↑) : upper.total → base.total × ℝ) '' A := by
    refine hcl.mem_of_tendsto (f := fun y : ℝ ↦ (pt hx, y)) (b := 𝓝[>] (0 : ℝ))
      ((continuous_const.prodMk continuous_id).continuousWithinAt.tendsto) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with y hy
    exact ⟨_, hA y ⟨⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩, hy.2.trans_le (min_le_right _ _)⟩,
      rfl⟩
  obtain ⟨q, -, hq⟩ := hmem
  exact notMem_total hx (hq ▸ q.2)

/-- The lower end of the closed fibre over `0`. -/
def p₀ : upper.total :=
  ⟨(⟨(PUnit.unit, 0), mem_base_total (by norm_num) (by norm_num)⟩, 0),
    Or.inr ⟨fun h ↦ (lt_irrefl (0 : ℝ) ((base_height_eq_four _).1 h).1), rfl⟩,
    Or.inl zero_lt_one⟩

/-- **The total space of stage 2 is not locally compact at `p₀`**, the lower end of the closed
fibre over `0`: no neighbourhood of it is compact. -/
theorem not_exists_isCompact_mem_nhds : ¬ ∃ K ∈ 𝓝 p₀, IsCompact K := by
  rintro ⟨K, hK, hKc⟩
  obtain ⟨u, hu, huK⟩ := mem_nhds_subtype _ _ _ |>.1 hK
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hu
  obtain ⟨u', hu', hu'U⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  have hg : Tendsto (fun e : ℝ ↦ ((PUnit.unit, e) : PUnit × ℝ)) (𝓝[>] 0)
      (𝓝 ((PUnit.unit, 0) : PUnit × ℝ)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto
  obtain ⟨x, hxu, hx⟩ := ((hg.eventually hu').and (Ioo_mem_nhdsGT one_pos)).exists
  refine not_isCompact_of_segment hx (lt_min hδ (ell_pos (b := pt hx) hx)) (fun y hy ↦ huK (hUV ⟨hu'U hxu, ?_⟩))
    hKc
  refine hδV ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1.1]
  exact hy.1.2.trans_le (min_le_left _ _)

/-- **The total space of stage 2 is not (weakly) locally compact.** -/
theorem not_weaklyLocallyCompactSpace : ¬ WeaklyLocallyCompactSpace upper.total := fun _ ↦
  let ⟨K, hK, hKn⟩ := exists_compact_mem_nhds p₀
  not_exists_isCompact_mem_nhds ⟨K, hKn, hK⟩

/-! ### Stage 2 is not a regular-cell stratification -/

/-- The label of the region below the cut `ell` over the open interval `(0, 1)` of stage 1. -/
def region : (PUnit.{1} × ℕ) × ℕ := ((PUnit.unit, 4), 0)

lemma tot_eq_region {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < ell (pt hx)) :
    upper.tot ⟨(pt hx, y), mem_total hx ⟨hy.1, hy.2.trans (ell_lt_one _)⟩⟩ = region := by
  have h0 : (0 : ℕ) < upper.ncut (base.tot (pt hx)) := two_pos
  have c := upper.le_cut_iff_height (b := pt hx) (y := y) h0
  have e := upper.height_eq_odd_iff (b := pt hx) (y := y) (i := 0)
  have hle : upper.height (pt hx) y ≤ 2 * 0 + 1 := c.1 hy.2.le
  have hne : upper.height (pt hx) y ≠ 2 * 0 + 1 := fun h ↦ hy.2.ne (e.1 h).2
  refine Prod.ext (Prod.ext rfl (height_pt hx)) ?_
  change upper.height (pt hx) y = 0
  omega

/-- **The closure of the region below `ell` is not compact.** -/
theorem not_isCompact_closure_region : ¬ IsCompact (closure (upper.tot ⁻¹' {region})) := by
  have hx : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  exact not_isCompact_of_segment hx (ell_pos hx) fun y hy ↦
    subset_closure (tot_eq_region hx ⟨hy.1.1, hy.1.2⟩)

/-- **The total stratification of stage 2 is not a regular-cell stratification**: the closure of
a regular cell is compact, and the closure of the region below `ell` is not. -/
theorem not_isRegularCellStrat : ¬ IsRegularCellStrat upper.tot := by
  intro h
  have hx : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨m, f, hf, -, hr, -⟩ := h.isRegularCell region
    ⟨_, tot_eq_region hx ⟨half_pos (ell_pos hx), half_lt_self (ell_pos hx)⟩⟩
  have := isCompact_iff_compactSpace.1
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
  exact not_isCompact_closure_region (hr ▸ isCompact_range hf)

end FCT.Mesh.Tests.NotLC
