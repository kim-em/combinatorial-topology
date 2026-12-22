module

public import FCT.Geometry.DualCellFlat
public import FCT.Geometry.EuclideanPair
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# PL homogeneity of finite subsets of the open cube

Two finite subsets of the open cube `(-1, 1)ⁿ` (`openDisk n`, sup norm) with the same number of
points are exchanged by a bi-PL homeomorphism of the closed cube, for `0 < n`
(`plPairEquiv_of_ncard_eq`).  This is the Euclidean half of Wei's `m = 0` case of the
framing-existence conjecture (TT `FramingExistence.zero_dimensional`, `PointTangleFraming`).  W
builds a point tower with prescribed positions instead; natively any tower with the right number
of points is moved into place.

* `pushIn c v₀ ρ`, `pushOut c v₀ ρ`: for `‖v₀‖ < 1` and `0 ≤ ρ`, mutually inverse PL maps of
  `ℝⁿ`, the identity off the open ball `B(c, ρ)`, with `pushIn (c + ρ v₀) = c`.  The inverse is
  explicit through the gauge `pushGauge` of `FCT.Geometry.DualCellFlat`.
* `IsCubeMove e`: a bijection of `ℝⁿ`, PL both ways, fixing every point of norm at least `1`; it
  restricts to a bi-PL homeomorphism of the closed cube (`IsCubeMove.homeomorph`).
* `exists_cubeMove_of_isPreconnected`: inside an open preconnected `U` of the open cube missing
  `F`, any point is moved to any other by a cube move fixing `F` (by `IsPreconnected.induction₂`).
  The open cube minus a finite set is connected for `2 ≤ n`; for `n = 1` the moves are
  increasing and the points are moved in order.
* `EProperFlatCharts.finite_subset_openDisk_of_zero`: a compact `0`-dimensional marking with
  proper flat charts is a finite subset of the open cube with empty boundary (W
  `zero_marking_finite_interior`).

Row GE19 of `docs/ReferenceResults.md`.
-/

@[expose] public section

open Set Topology Metric

namespace FCT.Geometry

variable {n : ℕ}

/-! ### PL arithmetic -/

section PL

variable {s : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}

lemma isPLOn_const' (r : ℝ) (s : Set (Fin n → ℝ)) : TauCeti.IsPLOn (fun _ : Fin n → ℝ => r) s :=
  TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (Fin n → ℝ) r) s

lemma isPLOn_addConst (c : Fin n → ℝ) (s : Set (Fin n → ℝ)) :
    TauCeti.IsPLOn (fun v : Fin n → ℝ => v + c) s :=
  (TauCeti.isPLOn_id s).add' (TauCeti.isPLOn_continuousAffineMap
    (ContinuousAffineMap.const ℝ (Fin n → ℝ) c) s)

lemma isPLOn_max_zero (hf : TauCeti.IsPLOn f s) : TauCeti.IsPLOn (fun x => max 0 (f x)) s := by
  refine ((hf.add' ((TauCeti.isPLOn_abs univ).comp hf fun _ _ => mem_univ _)).smul_const'
    (1 / 2 : ℝ)).congr fun x _ => ?_
  simp only [smul_eq_mul, Function.comp_apply]
  rcases le_total 0 (f x) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

lemma isPLOn_min_const (hf : TauCeti.IsPLOn f s) (r : ℝ) :
    TauCeti.IsPLOn (fun x => min (f x) r) s := by
  have h := isPLOn_max_zero (hf.add' (isPLOn_const' (-r) s))
  refine (hf.add' (h.smul_const' (-1 : ℝ))).congr fun x _ => ?_
  simp only [smul_eq_mul]
  rcases le_total (f x) r with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

end PL

/-! ### Push maps -/

section Push

/-- The push map `c + ρ v₀ ↦ c`, the identity off the open ball `B(c, ρ)`. -/
noncomputable def pushIn (c v₀ : Fin n → ℝ) (ρ : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  v + (min (pushGauge v₀ (v - c - ρ • v₀)) ρ - ρ) • v₀

/-- The inverse push map `v ↦ v + max(0, ρ - ‖v - c‖) v₀`. -/
noncomputable def pushOut (c v₀ : Fin n → ℝ) (ρ : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  v + max 0 (ρ - ‖v - c‖) • v₀

variable {c v₀ : Fin n → ℝ} {ρ : ℝ}

lemma pushOut_pushIn (hv₀ : ‖v₀‖ < 1) (hρ : 0 ≤ ρ) (v : Fin n → ℝ) :
    pushOut c v₀ ρ (pushIn c v₀ ρ v) = v := by
  set y := v - c - ρ • v₀
  set g := pushGauge v₀ y
  have hv : pushIn c v₀ ρ v - c = y + g • v₀ + (min g ρ - g) • v₀ := by
    simp only [pushIn, y, g, sub_smul]; abel
  rcases le_or_gt g ρ with h | h
  · rw [pushOut, hv, min_eq_left h, sub_self, zero_smul, add_zero,
      norm_add_pushGauge_smul hv₀, max_eq_right (by linarith), pushIn, min_eq_left h, add_assoc,
      ← add_smul]
    simp [g]
  · have hn : ρ < ‖v - c‖ := by
      by_contra hle
      have := (pushGauge_le_iff hv₀ y hρ).2 (by
        simpa [y, sub_add_cancel] using (not_lt.1 hle))
      linarith
    have hi : pushIn c v₀ ρ v = v := by simp [pushIn, min_eq_right h.le, g, y]
    rw [hi, pushOut, max_eq_left (by linarith), zero_smul, add_zero]

lemma pushIn_pushOut (hv₀ : ‖v₀‖ < 1) (v : Fin n → ℝ) :
    pushIn c v₀ ρ (pushOut c v₀ ρ v) = v := by
  set u := v - c
  rcases le_or_gt ρ ‖u‖ with h | h
  · have ho : pushOut c v₀ ρ v = v := by simp [pushOut, u, max_eq_left (sub_nonpos.2 h)]
    rw [ho]
    set y := v - c - ρ • v₀
    have hg : ρ ≤ pushGauge v₀ y := by
      by_contra hlt
      push Not at hlt
      have hy := norm_add_pushGauge_smul hv₀ y
      have he : u = (y + pushGauge v₀ y • v₀) + (ρ - pushGauge v₀ y) • v₀ := by
        simp only [y, u, sub_smul]; abel
      have h1 : ‖u‖ ≤ pushGauge v₀ y + (ρ - pushGauge v₀ y) * ‖v₀‖ := by
        conv_lhs => rw [he]
        refine (norm_add_le _ _).trans ?_
        rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [norm_nonneg v₀]
    simp [pushIn, min_eq_right hg, y]
  · have ho : pushOut c v₀ ρ v = v + (ρ - ‖u‖) • v₀ := by
      simp [pushOut, u, max_eq_right (sub_nonneg.2 h.le)]
    have hy : pushOut c v₀ ρ v - c - ρ • v₀ = u - ‖u‖ • v₀ := by
      rw [ho]; simp only [u, sub_smul]; abel
    rw [pushIn, hy, pushGauge_sub_norm_smul hv₀, min_eq_left h.le, ho, add_assoc, ← add_smul]
    simp

lemma pushOut_of_le {v : Fin n → ℝ} (h : ρ ≤ ‖v - c‖) : pushOut c v₀ ρ v = v := by
  simp [pushOut, max_eq_left (sub_nonpos.2 h)]

lemma pushIn_of_le (hv₀ : ‖v₀‖ < 1) {v : Fin n → ℝ} (h : ρ ≤ ‖v - c‖) : pushIn c v₀ ρ v = v := by
  conv_lhs => rw [← pushOut_of_le (v₀ := v₀) h]
  exact pushIn_pushOut hv₀ v

lemma pushIn_center (hv₀ : ‖v₀‖ < 1) (hρ : 0 ≤ ρ) : pushIn c v₀ ρ (c + ρ • v₀) = c := by
  simp [pushIn, pushGauge_zero hv₀, min_eq_left hρ]

lemma isPLOn_pushIn (c v₀ : Fin n → ℝ) (ρ : ℝ) (s : Set (Fin n → ℝ)) :
    TauCeti.IsPLOn (pushIn c v₀ ρ) s := by
  have hy : TauCeti.IsPLOn (fun v : Fin n → ℝ => v - c - ρ • v₀) univ :=
    (isPLOn_addConst (-c - ρ • v₀) univ).congr fun v _ => by abel_nf
  have hg := isPLOn_min_const ((isPLOn_pushGauge v₀ univ).comp hy fun _ _ => mem_univ _) ρ
  exact ((TauCeti.isPLOn_id s).add' (((hg.mono (subset_univ s)).add'
    (isPLOn_const' (-ρ) s)).smul_const' v₀)).congr fun v _ => by
      simp [pushIn, sub_eq_add_neg]

lemma isPLOn_pushOut (c v₀ : Fin n → ℝ) (ρ : ℝ) (s : Set (Fin n → ℝ)) :
    TauCeti.IsPLOn (pushOut c v₀ ρ) s := by
  have hn : TauCeti.IsPLOn (fun v : Fin n → ℝ => ρ - ‖v - c‖) s :=
    ((isPLOn_const' ρ s).add' (((isPLOn_norm univ).comp (isPLOn_addConst (-c) s)
      fun _ _ => mem_univ _).smul_const' (-1 : ℝ))).congr fun v _ => by
        simp [sub_eq_add_neg]
  exact ((TauCeti.isPLOn_id s).add' ((isPLOn_max_zero hn).smul_const' v₀)).congr fun v _ => rfl

/-- The push map as a bijection of `ℝⁿ`. -/
noncomputable def pushEquiv (c v₀ : Fin n → ℝ) (ρ : ℝ) (hv₀ : ‖v₀‖ < 1) (hρ : 0 ≤ ρ) :
    (Fin n → ℝ) ≃ (Fin n → ℝ) where
  toFun := pushIn c v₀ ρ
  invFun := pushOut c v₀ ρ
  left_inv := pushOut_pushIn hv₀ hρ
  right_inv := pushIn_pushOut hv₀

end Push

/-! ### Cube moves -/

/-- A **cube move**: a bijection of `ℝⁿ`, PL both ways, fixing every point of norm at least
`1`. -/
def IsCubeMove (e : (Fin n → ℝ) ≃ (Fin n → ℝ)) : Prop :=
  TauCeti.IsPLOn e univ ∧ TauCeti.IsPLOn e.symm univ ∧ ∀ z : Fin n → ℝ, 1 ≤ ‖z‖ → e z = z

namespace IsCubeMove

variable {e e' : (Fin n → ℝ) ≃ (Fin n → ℝ)}

lemma refl : IsCubeMove (Equiv.refl (Fin n → ℝ)) :=
  ⟨TauCeti.isPLOn_id _, TauCeti.isPLOn_id _, fun _ _ => rfl⟩

lemma symm (h : IsCubeMove e) : IsCubeMove e.symm :=
  ⟨h.2.1, h.1, fun z hz => by rw [Equiv.symm_apply_eq]; exact (h.2.2 z hz).symm⟩

lemma trans (h : IsCubeMove e) (h' : IsCubeMove e') : IsCubeMove (e.trans e') :=
  ⟨h'.1.comp h.1 fun _ _ => mem_univ _, h.2.1.comp h'.2.1 fun _ _ => mem_univ _,
    fun z hz => by simp [h.2.2 z hz, h'.2.2 z hz]⟩

lemma norm_lt_one_iff (h : IsCubeMove e) (z : Fin n → ℝ) : ‖e z‖ < 1 ↔ ‖z‖ < 1 := by
  constructor
  · intro hz
    by_contra hle
    rw [h.2.2 z (not_lt.1 hle)] at hz
    exact hle hz
  · intro hz
    by_contra hle
    have := h.symm.2.2 _ (not_lt.1 hle)
    rw [Equiv.symm_apply_apply] at this
    rw [← this] at hle
    exact hle hz

lemma norm_le_one_iff (h : IsCubeMove e) (z : Fin n → ℝ) : ‖e z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  constructor
  · intro hz
    by_contra hlt
    rw [h.2.2 z (not_le.1 hlt).le] at hz
    exact hlt hz
  · intro hz
    by_contra hlt
    have := h.symm.2.2 _ (not_le.1 hlt).le
    rw [Equiv.symm_apply_apply] at this
    rw [← this] at hlt
    exact hlt hz

/-- A cube move restricts to a homeomorphism of the closed cube. -/
noncomputable def homeomorph (h : IsCubeMove e) : closedDisk n ≃ₜ closedDisk n where
  toEquiv := e.subtypeEquiv fun z => by
    simp only [closedDisk, mem_closedBall, dist_zero_right]; exact (h.norm_le_one_iff z).symm
  continuous_toFun := ((continuousOn_univ.1 h.1.continuousOn).comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuousOn_univ.1 h.2.1.continuousOn).comp
    continuous_subtypeVal).subtype_mk _

lemma homeomorph_apply (h : IsCubeMove e) (z : closedDisk n) : (h.homeomorph z : Fin n → ℝ) = e z :=
  rfl

lemma isPLEquiv_homeomorph (h : IsCubeMove e) : IsPLEquiv h.homeomorph :=
  ⟨⟨e, h.1.mono (subset_univ _), fun _ => rfl⟩, ⟨e.symm, h.2.1.mono (subset_univ _), fun _ => rfl⟩⟩

end IsCubeMove

lemma isCubeMove_pushEquiv {c v₀ : Fin n → ℝ} {ρ : ℝ} (hv₀ : ‖v₀‖ < 1) (hρ : 0 ≤ ρ)
    (hc : ‖c‖ + ρ ≤ 1) : IsCubeMove (pushEquiv c v₀ ρ hv₀ hρ) := by
  refine ⟨isPLOn_pushIn c v₀ ρ univ, isPLOn_pushOut c v₀ ρ univ, fun z hz => ?_⟩
  refine pushIn_of_le hv₀ ?_
  have := norm_sub_norm_le z c
  linarith

/-! ### Moving one point -/

/-- **One point moves to any other** inside an open preconnected subset `U` of the open cube
missing `F`, by a cube move fixing `F` in a class `Q` that is closed under composition and
inverses and contains the push maps. -/
theorem exists_cubeMove_of_isPreconnected (Q : ((Fin n → ℝ) ≃ (Fin n → ℝ)) → Prop)
    (hQt : ∀ e e', Q e → Q e' → Q (e.trans e')) (hQs : ∀ e, Q e → Q e.symm)
    (hQp : ∀ c v₀ ρ (hv₀ : ‖v₀‖ < 1) (hρ : 0 ≤ ρ), Q (pushEquiv c v₀ ρ hv₀ hρ))
    {U F : Set (Fin n → ℝ)} (hU : IsOpen U) (hUc : IsPreconnected U) (hUd : U ⊆ ball 0 1)
    (hF : Disjoint F U) {x y : Fin n → ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ e, IsCubeMove e ∧ Q e ∧ (∀ z ∈ F, e z = z) ∧ e x = y := by
  let P : (Fin n → ℝ) → (Fin n → ℝ) → Prop := fun x y =>
    ∃ e, IsCubeMove e ∧ Q e ∧ (∀ z ∈ F, e z = z) ∧ e x = y
  refine hUc.induction₂' P (fun p hp => ?_) (fun x y z _ _ _ hxy hyz => ?_) hx hy
  · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
    have hp1 : ‖p‖ < 1 := by simpa using hUd hp
    set ρ := min (ε / 2) ((1 - ‖p‖) / 2)
    have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
    have hρε : ρ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hρc : ‖p‖ + ρ ≤ 1 := by linarith [min_le_right (ε / 2) ((1 - ‖p‖) / 2)]
    refine Filter.mem_of_superset (nhdsWithin_le_nhds (ball_mem_nhds p hρ)) fun x hx => ?_
    have hxp : ‖x - p‖ < ρ := by simpa [dist_eq_norm] using hx
    set v₀ := ρ⁻¹ • (x - p)
    have hv₀ : ‖v₀‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), inv_mul_lt_iff₀ hρ, mul_one]
      exact hxp
    have hxe : p + ρ • v₀ = x := by simp [v₀, smul_smul, mul_inv_cancel₀ hρ.ne']
    have hm := isCubeMove_pushEquiv (c := p) hv₀ hρ.le hρc
    have hfix : ∀ z ∈ F, pushEquiv p v₀ ρ hv₀ hρ.le z = z := fun z hz => by
      refine pushIn_of_le hv₀ ?_
      by_contra hlt
      have : z ∈ U := hεU (by rw [mem_ball, dist_eq_norm]; linarith [not_le.1 hlt])
      exact disjoint_left.1 hF hz this
    have hpx : pushEquiv p v₀ ρ hv₀ hρ.le x = p := by
      rw [← hxe]; exact pushIn_center hv₀ hρ.le
    refine ⟨⟨_, hm.symm, hQs _ (hQp _ _ _ _ _), fun z hz => ?_, ?_⟩,
      ⟨_, hm, hQp _ _ _ _ _, hfix, hpx⟩⟩
    · rw [Equiv.symm_apply_eq]; exact (hfix z hz).symm
    · rw [Equiv.symm_apply_eq]; exact hpx.symm
  · obtain ⟨e, he, hQ, hF₁, rfl⟩ := hxy
    obtain ⟨e', he', hQ', hF₂, rfl⟩ := hyz
    exact ⟨e.trans e', he.trans he', hQt _ _ hQ hQ', fun z hz => by simp [hF₁ z hz, hF₂ z hz],
      rfl⟩

/-- The open cube minus a finite set is preconnected when `2 ≤ n`. -/
lemma isPreconnected_ball_diff (hn : 2 ≤ n) {F : Set (Fin n → ℝ)} (hF : F.Finite) :
    IsPreconnected (ball (0 : Fin n → ℝ) 1 \ F) := by
  let h := Homeomorph.unitBall (E := Fin n → ℝ)
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x => (h x : Fin n → ℝ)
  have hf : Continuous f := continuous_subtypeVal.comp h.continuous
  have hinj : Function.Injective f := Subtype.val_injective.comp h.injective
  have hcount : (f ⁻¹' F).Countable := Set.Finite.countable (hF.preimage hinj.injOn)
  have hrank : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]; exact_mod_cast hn
  have hc := (Set.Countable.isConnected_compl_of_one_lt_rank hrank hcount).image f
    hf.continuousOn
  refine (show f '' (f ⁻¹' F)ᶜ = ball 0 1 \ F from ?_) ▸ hc.isPreconnected
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(h x).2, hx⟩
  · rintro ⟨hy, hyF⟩
    refine ⟨h.symm ⟨y, hy⟩, ?_, by simp [f]⟩
    change f (h.symm ⟨y, hy⟩) ∉ F
    simpa [f] using hyF

/-! ### Moving finitely many points -/

/-- For `2 ≤ n`, finitely many distinct points of the open cube are moved onto any other
equally many distinct points by a cube move. -/
theorem exists_cubeMove_family (hn : 2 ≤ n) : ∀ {k : ℕ} (s t : Fin k → Fin n → ℝ),
    Function.Injective s → Function.Injective t → (∀ i, ‖s i‖ < 1) → (∀ i, ‖t i‖ < 1) →
    ∃ e, IsCubeMove e ∧ ∀ i, e (s i) = t i
  | 0, _, _, _, _, _, _ => ⟨Equiv.refl _, IsCubeMove.refl, fun i => i.elim0⟩
  | k + 1, s, t, hs, ht, hsd, htd => by
    obtain ⟨e₁, he₁, h₁⟩ := exists_cubeMove_family hn (s ∘ Fin.castSucc) (t ∘ Fin.castSucc)
      (hs.comp (Fin.castSucc_injective _)) (ht.comp (Fin.castSucc_injective _))
      (fun i => hsd _) (fun i => htd _)
    let F := range (t ∘ Fin.castSucc)
    have hFf : F.Finite := finite_range _
    have hx : e₁ (s (Fin.last k)) ∈ ball (0 : Fin n → ℝ) 1 \ F := by
      refine ⟨by simpa using (he₁.norm_lt_one_iff _).2 (hsd _), ?_⟩
      rintro ⟨i, hi⟩
      have := h₁ i
      simp only [Function.comp_apply] at this hi
      rw [hi] at this
      exact Fin.castSucc_ne_last i (hs (e₁.injective this))
    have hy : t (Fin.last k) ∈ ball (0 : Fin n → ℝ) 1 \ F := by
      refine ⟨by simpa using htd _, ?_⟩
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last i (ht hi)
    obtain ⟨e₂, he₂, -, hF, h₂⟩ := exists_cubeMove_of_isPreconnected (fun _ => True)
      (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (isOpen_ball.sdiff hFf.isClosed) (isPreconnected_ball_diff hn hFf) sdiff_subset
      disjoint_sdiff_right hx hy
    refine ⟨e₁.trans e₂, he₁.trans he₂, Fin.lastCases ?_ fun i => ?_⟩
    · exact h₂
    · have := h₁ i
      simp only [Function.comp_apply] at this
      simp only [Equiv.trans_apply, this]
      exact hF _ ⟨i, rfl⟩

/-! ### The line -/

/-- Maps of the line increasing in the coordinate. -/
def IncrOne (e : (Fin 1 → ℝ) ≃ (Fin 1 → ℝ)) : Prop := ∀ x y : Fin 1 → ℝ, x 0 < y 0 → e x 0 < e y 0

lemma eq_of_apply_zero_eq {x y : Fin 1 → ℝ} (h : x 0 = y 0) : x = y :=
  funext fun i => by rwa [Subsingleton.elim i 0]

lemma norm_eq_abs_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  rw [← Real.norm_eq_abs]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    (norm_le_pi_norm x 0)
  rw [Subsingleton.elim i 0]

lemma IncrOne.symm {e : (Fin 1 → ℝ) ≃ (Fin 1 → ℝ)} (h : IncrOne e) : IncrOne e.symm := by
  intro x y hxy
  rcases lt_trichotomy (e.symm x 0) (e.symm y 0) with hl | he | hg
  · exact hl
  · have := e.symm.injective (eq_of_apply_zero_eq he)
    rw [this] at hxy
    exact (lt_irrefl _ hxy).elim
  · have := h _ _ hg
    simp only [Equiv.apply_symm_apply] at this
    exact (lt_asymm hxy this).elim

lemma incrOne_pushEquiv (c v₀ : Fin 1 → ℝ) (ρ : ℝ) (hv₀ : ‖v₀‖ < 1) (hρ : 0 ≤ ρ) :
    IncrOne (pushEquiv c v₀ ρ hv₀ hρ) := by
  have hout : IncrOne (pushEquiv c v₀ ρ hv₀ hρ).symm := by
    intro x y hxy
    change (pushOut c v₀ ρ x) 0 < (pushOut c v₀ ρ y) 0
    simp only [pushOut, Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_eq_abs_one,
      Pi.sub_apply]
    have hv := (norm_eq_abs_one v₀).symm ▸ hv₀
    set a := max 0 (ρ - |x 0 - c 0|)
    set b := max 0 (ρ - |y 0 - c 0|)
    have hab : |b - a| ≤ y 0 - x 0 := by
      have h0 := abs_max_sub_max_le_abs (ρ - |y 0 - c 0|) (ρ - |x 0 - c 0|) 0
      rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h0
      refine h0.trans ?_
      have := abs_abs_sub_abs_le_abs_sub (y 0 - c 0) (x 0 - c 0)
      rw [show ρ - |y 0 - c 0| - (ρ - |x 0 - c 0|) = -(|y 0 - c 0| - |x 0 - c 0|) by ring,
        abs_neg]
      refine this.trans (le_of_eq ?_)
      rw [show y 0 - c 0 - (x 0 - c 0) = y 0 - x 0 by ring, abs_of_pos (by linarith)]
    have h1 : |(b - a) * v₀ 0| ≤ (y 0 - x 0) * |v₀ 0| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    have h2 := neg_abs_le ((b - a) * v₀ 0)
    nlinarith [abs_nonneg (v₀ 0)]
  simpa using hout.symm

/-- On the line, finitely many increasing points of the open interval are moved onto any other
equally many increasing points by an increasing cube move. -/
theorem exists_cubeMove_family_one : ∀ {k : ℕ} (s t : Fin k → Fin 1 → ℝ),
    StrictMono (fun i => s i 0) → StrictMono (fun i => t i 0) → (∀ i, ‖s i‖ < 1) →
    (∀ i, ‖t i‖ < 1) → ∃ e, IsCubeMove e ∧ IncrOne e ∧ ∀ i, e (s i) = t i
  | 0, _, _, _, _, _, _ => ⟨Equiv.refl _, IsCubeMove.refl, fun _ _ h => h, fun i => i.elim0⟩
  | k + 1, s, t, hs, ht, hsd, htd => by
    obtain ⟨e₁, he₁, hi₁, h₁⟩ := exists_cubeMove_family_one (s ∘ Fin.castSucc)
      (t ∘ Fin.castSucc) (hs.comp (Fin.strictMono_castSucc)) (ht.comp Fin.strictMono_castSucc)
      (fun i => hsd _) (fun i => htd _)
    -- the earlier targets lie at or below `a`, the two remaining points above it
    obtain ⟨a, haF, hax, hay⟩ : ∃ a : ℝ, (∀ i : Fin k, t i.castSucc 0 ≤ a) ∧
        a < e₁ (s (Fin.last k)) 0 ∧ a < t (Fin.last k) 0 := by
      rcases k with _ | k
      · refine ⟨-1, fun i => i.elim0, ?_, ?_⟩
        · have := (he₁.norm_lt_one_iff _).2 (hsd (Fin.last 0))
          rw [norm_eq_abs_one] at this; linarith [(abs_lt.1 this).1]
        · have := htd (Fin.last 0)
          rw [norm_eq_abs_one] at this; linarith [(abs_lt.1 this).1]
      · refine ⟨t (Fin.last k).castSucc 0, fun i => ht.monotone
          (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)), ?_, ht (Fin.castSucc_lt_last _)⟩
        have := hi₁ _ _ (hs (Fin.castSucc_lt_last (Fin.last k)))
        rwa [show e₁ (s (Fin.last k).castSucc) = t (Fin.last k).castSucc from h₁ _] at this
    let U : Set (Fin 1 → ℝ) := ball 0 1 ∩ {z | a < z 0}
    have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0))
    have hUc : IsPreconnected U := by
      refine ((convex_ball 0 1).inter ?_).isPreconnected
      exact (convex_Ioi a).is_linear_preimage (𝕜 := ℝ) (f := fun z : Fin 1 → ℝ => z 0)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    let F := range (t ∘ Fin.castSucc)
    have hF : Disjoint F U := by
      refine disjoint_left.2 ?_
      rintro _ ⟨i, rfl⟩ ⟨-, hi⟩
      exact (not_lt.2 (haF i)) hi
    have hx : e₁ (s (Fin.last k)) ∈ U :=
      ⟨by simpa using (he₁.norm_lt_one_iff _).2 (hsd _), hax⟩
    have hy : t (Fin.last k) ∈ U := ⟨by simpa using htd _, hay⟩
    obtain ⟨e₂, he₂, hi₂, hF₂, h₂⟩ := exists_cubeMove_of_isPreconnected IncrOne
      (fun e e' h h' x y hxy => h' _ _ (h _ _ hxy)) (fun e h => h.symm)
      (incrOne_pushEquiv) hUo hUc inter_subset_left hF hx hy
    refine ⟨e₁.trans e₂, he₁.trans he₂, fun x y hxy => hi₂ _ _ (hi₁ _ _ hxy),
      Fin.lastCases ?_ fun i => ?_⟩
    · exact h₂
    · have := h₁ i
      simp only [Function.comp_apply] at this
      simp only [Equiv.trans_apply, this]
      exact hF₂ _ ⟨i, rfl⟩

/-! ### Finite sets of the open cube -/

lemma exists_enum {α : Type*} {S : Set α} (hS : S.Finite) :
    ∃ s : Fin S.ncard → α, Function.Injective s ∧ range s = S := by
  have := hS.to_subtype
  let f : Fin S.ncard ≃ S :=
    (finCongr (Nat.card_coe_set_eq S).symm).trans (Finite.equivFin S).symm
  refine ⟨fun i => (f i : α), Subtype.val_injective.comp f.injective, ?_⟩
  ext z
  refine ⟨?_, fun hz => ⟨f.symm ⟨z, hz⟩, by simp⟩⟩
  rintro ⟨i, rfl⟩
  exact (f i).2

lemma exists_enum_one {S : Set (Fin 1 → ℝ)} (hS : S.Finite) :
    ∃ s : Fin S.ncard → (Fin 1 → ℝ), StrictMono (fun i => s i 0) ∧ range s = S := by
  have hinj : Function.Injective (fun z : Fin 1 → ℝ => z 0) := fun _ _ h => eq_of_apply_zero_eq h
  let S₀ : Finset ℝ := (hS.image fun z => z 0).toFinset
  have hc : S₀.card = S.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ (hS.image _), Set.ncard_image_of_injective _ hinj]
  let g := S₀.orderEmbOfFin hc
  refine ⟨fun i _ => g i, g.strictMono, ?_⟩
  ext z
  have hz : (fun _ : Fin 1 => z 0) = z := eq_of_apply_zero_eq rfl
  constructor
  · rintro ⟨i, rfl⟩
    have : g i ∈ S₀ := S₀.orderEmbOfFin_mem hc i
    obtain ⟨w, hw, hwz⟩ := (hS.image _).mem_toFinset.1 this
    have hw' : w = fun _ => g i := eq_of_apply_zero_eq hwz
    show (fun _ : Fin 1 => g i) ∈ S
    rw [← hw']
    exact hw
  · intro hzS
    have : z 0 ∈ (S₀ : Set ℝ) := (hS.image _).mem_toFinset.2 ⟨z, hzS, rfl⟩
    rw [← Finset.range_orderEmbOfFin S₀ hc] at this
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by rw [← hz]; funext; exact hi⟩

lemma mem_iff_of_family {e : (Fin n → ℝ) ≃ (Fin n → ℝ)} {k : ℕ}
    {s t : Fin k → Fin n → ℝ} {S T : Set (Fin n → ℝ)} (hS : range s = S) (hT : range t = T)
    (he : ∀ i, e (s i) = t i) (z : Fin n → ℝ) : z ∈ S ↔ e z ∈ T := by
  subst hS hT
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (he i).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, e.injective ((he i).trans hi)⟩

/-- **PL homogeneity of finite subsets of the open cube**: for `0 < n`, two finite subsets of
`(-1, 1)ⁿ` with the same number of points are exchanged by a cube move. -/
theorem exists_cubeMove_of_ncard_eq (hn : 0 < n) {S T : Set (Fin n → ℝ)} (hS : S.Finite)
    (hT : T.Finite) (hSd : S ⊆ openDisk n) (hTd : T ⊆ openDisk n) (h : S.ncard = T.ncard) :
    ∃ e, IsCubeMove e ∧ ∀ z, z ∈ S ↔ e z ∈ T := by
  have hd {U : Set (Fin n → ℝ)} (hU : U ⊆ openDisk n) {z} (hz : z ∈ U) : ‖z‖ < 1 := by
    simpa [openDisk] using hU hz
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    obtain ⟨s, hs, hsS⟩ := exists_enum_one hS
    obtain ⟨t, ht, htT⟩ := exists_enum_one hT
    obtain ⟨e, he, -, hst⟩ := exists_cubeMove_family_one s (t ∘ Fin.cast h)
      hs (ht.comp (Fin.cast_strictMono h)) (fun i => hd hSd (hsS.subset (mem_range_self _)))
      (fun i => hd hTd (htT.subset (mem_range_self _)))
    exact ⟨e, he, mem_iff_of_family hsS (((finCongr h).surjective.range_comp t).trans htT)
      hst⟩
  · obtain ⟨s, hs, hsS⟩ := exists_enum hS
    obtain ⟨t, ht, htT⟩ := exists_enum hT
    obtain ⟨e, he, hst⟩ := exists_cubeMove_family h2 s (t ∘ Fin.cast h) hs
      (ht.comp (Fin.cast_injective h)) (fun i => hd hSd (hsS.subset (mem_range_self _)))
      (fun i => hd hTd (htT.subset (mem_range_self _)))
    exact ⟨e, he, mem_iff_of_family hsS (((finCongr h).surjective.range_comp t).trans htT)
      hst⟩

/-- **PL homogeneity of finite subsets of the open cube**, as a PL pair equivalence of marked
closed cubes. -/
theorem plPairEquiv_of_ncard_eq (hn : 0 < n) {S T : Set (Fin n → ℝ)} (hS : S.Finite)
    (hT : T.Finite) (hSd : S ⊆ openDisk n) (hTd : T ⊆ openDisk n) (h : S.ncard = T.ncard) :
    PLPairEquiv (closedDisk n) S (closedDisk n) T := by
  obtain ⟨e, he, hm⟩ := exists_cubeMove_of_ncard_eq hn hS hT hSd hTd h
  exact ⟨he.homeomorph, he.isPLEquiv_homeomorph, fun x => hm x⟩

/-! ### Zero-dimensional markings -/

/-- **A compact `0`-dimensional marking with proper flat charts** in the closed cube has empty
boundary and is a finite subset of the open cube (W `zero_marking_finite_interior`). -/
theorem EProperFlatCharts.finite_subset_openDisk_of_zero {M bM : Set (Fin n → ℝ)}
    (hM : IsCompact M) (h : EProperFlatCharts (closedDisk n) M (diskBoundary n) bM n 0) :
    bM = ∅ ∧ M.Finite ∧ M ⊆ openDisk n := by
  have hb : bM = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => lt_irrefl 0 (h.2.2.2.1 ⟨x, hx⟩)
  have hloc : ∀ p ∈ M, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ p ∈ U ∧ M ∩ U ⊆ {p} := by
    intro p hp
    obtain ⟨U, hU, hpU, φ, -, h0, hmark⟩ := h.2.2.2.2.1 p ⟨hp, by simp [hb]⟩
    refine ⟨U, hU, hpU.2, fun x ⟨hxM, hxU⟩ => ?_⟩
    have hx := (hmark ⟨x, h.2.1 hxM, hxU⟩).1 hxM
    have hφ : (φ ⟨x, h.2.1 hxM, hxU⟩ : Fin n → ℝ) = φ ⟨p, hpU⟩ := by
      rw [h0]; funext i; exact hx i (Nat.zero_le _)
    exact congrArg Subtype.val (φ.injective (Subtype.ext hφ))
  choose! U hUo hpU hiso using hloc
  obtain ⟨t, htM, hcov⟩ := hM.elim_nhds_subcover U fun p hp => (hUo p hp).mem_nhds (hpU p hp)
  refine ⟨hb, t.finite_toSet.subset fun z hz => ?_, fun x hx => ?_⟩
  · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (hcov hz)
    rw [hiso p (htM p hp) ⟨hz, hzp⟩]
    exact hp
  · have hc : ‖x‖ ≤ 1 := by simpa [closedDisk] using h.2.1 hx
    suffices ‖x‖ < 1 by simpa [openDisk] using this
    refine (lt_or_eq_of_le hc).resolve_right fun he => ?_
    have : x ∈ M ∩ diskBoundary n := ⟨hx, by simpa [diskBoundary] using he⟩
    rw [h.2.2.1, hb] at this
    exact this

end FCT.Geometry
