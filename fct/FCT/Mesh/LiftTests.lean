module

public import FCT.Mesh.Lifts

/-!
# Tests: where the lifting results need singular limits

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Prop 4.1.63, Obs 4.1.67;
`docs/ReferenceResults.md` rows DD4 and DD14.

## Frontier-constructibility of the total stratification needs more than a frontier-constructible base

`Tests.slit` is a 1-mesh bundle over a slit cylinder.
* **Base.** The cylinder `S¹ × ℝ`, minus the open lower half-strip of angles in `(0, 1/2)` and
  heights below `0`. It is stratified by the line `s` of angle `0` and its complement `r`. Both
  strata are connected, and `s` lies in the closure of `r`. The base is frontier-constructible
  (`Tests.isFrontierConstructible_slitσ`).
* **Fibres.** The fibre is `(-1, 1)` with one cut, at the angle coordinate. So it is the pullback
  of `Tests.circ`.
* **Bundle.** Near points of `s` at height `≥ 0`, the cut over `r` approaches from both sides of
  the line. From one side it tends to the cut `0` over `s`, and from the other to the open end
  `1`. Below height `0`, only the second side is present. The open end is not in the total space,
  so the cut sheet over `r` has a unique lift over `s`. The family is a 1-mesh bundle
  (`Tests.isBundle_slit`).
* **Not frontier-constructible.** The closure of the cut sheet over `r` meets the cut sheet over
  `s` only at heights `≥ 0`. So the total stratification is not frontier-constructible
  (`Tests.not_isFrontierConstructible_slit`). Compare `MeshFamily.IsBundle.isFrontierConstructible`,
  which assumes singular limits.

## Pullback to a cellular refinement needs singular limits

`Tests.circRefined` pulls `Tests.circ` back along the identity to the cell structure of the circle
with vertices at angles `0` and `1/2` and the two arcs between them. Over the arc of angles in
`(1/2, 1)`, the cut tends to the open end at the vertex `0`, so the cut sheet over that arc has no
lift over the vertex. The pullback is not a 1-mesh bundle (`Tests.not_isBundle_circRefined`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

namespace MeshFamily

variable {F : MeshFamily σ}

/-- If a closed subset of the total space is exactly the union of the strata with labels in `W`,
then formal entrance paths from those strata stay among them. -/
lemma entr_mem_of_isClosed {K : Set F.total} (hK : IsClosed K) {W : Set (S × ℕ)}
    (H1 : ∀ q : F.total, F.tot q ∈ W → q ∈ K) (H2 : ∀ q ∈ K, F.tot q ∈ W) {t w : S × ℕ}
    (ht : t ∈ W) (hw : Entr F.tot t w) : w ∈ W := by
  induction hw with
  | refl => exact ht
  | @tail v w' _ hvw ih =>
    obtain ⟨q, hq, rfl⟩ := hvw
    refine H2 q (closure_minimal (fun q' hq' ↦ H1 q' ?_) hK hq)
    have hq'' : F.tot q' = v := hq'
    rw [hq'']; exact ih

end MeshFamily

namespace Tests

open MeshFamily

/-! ### The slit cylinder -/

/-- The slit cylinder: the cylinder minus the lower half-strip of angles in `(0, 1/2)`. -/
def slitCyl : Set (UnitAddCircle × ℝ) := {p | 0 ≤ p.2 ∨ angle p.1 ∉ Ioo (0 : ℝ) (1 / 2)}

/-- The projection of the slit cylinder to the circle. -/
def slitProj : slitCyl → UnitAddCircle := fun p ↦ p.1.1

lemma continuous_slitProj : Continuous slitProj := continuous_fst.comp continuous_subtypeVal

/-- The slit cylinder stratified by the line of angle `0` and its complement. -/
def slitσ (p : slitCyl) : Prop := p.1.1 = 0

/-- The family over the slit cylinder: the pullback of `circ`. -/
def slit : MeshFamily slitσ := circ.pullback continuous_slitProj (g := id) fun _ ↦ rfl

lemma slit_tot_iff (q : slit.total) {r : Prop} :
    slit.tot q = (r, 2 * 0 + 1) ↔ slitσ q.1.1 = r ∧ q.1.2 = angle q.1.1.1.1 := by
  rw [slit.tot_eq_sing_iff]
  simp [slit, MeshFamily.pullback, circ, slitProj]

lemma mem_slit_total {b : slitCyl} {y : ℝ} (h₁ : -1 < y) (h₂ : y < 1) : (b, y) ∈ slit.total :=
  ⟨Or.inl h₁, Or.inl h₂⟩

lemma lt_one_of_mem_slit (q : slit.total) : q.1.2 < 1 := by
  rcases q.2.2 with h | ⟨h, -⟩
  · exact h
  · exact h.elim

/-- The point of angle `0` and height `0`. -/
def slitB₀ : slitCyl := ⟨(((0 : ℝ) : UnitAddCircle), 0), Or.inl le_rfl⟩

lemma slitσ_B₀ : slitσ slitB₀ = True := eq_true (by simp [slitσ, slitB₀])

/-- The cut sheet over `r` reaches the cut sheet over `s`. -/
lemma closureMeets_slit : ClosureMeets slit.tot (False, 2 * 0 + 1) (True, 2 * 0 + 1) := by
  refine ⟨⟨(slitB₀, 0), mem_slit_total (by norm_num) (by norm_num)⟩, ?_, ?_⟩
  · rw [closure_subtype]
    set f : ℝ → slitCyl × ℝ := fun t ↦ (⟨((t : UnitAddCircle), 0), Or.inl le_rfl⟩, t)
    have hf : Continuous f :=
      (((AddCircle.continuous_mk' 1).prodMk continuous_const).subtype_mk _).prodMk continuous_id
    refine mem_closure_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [eventually_zero] with t ht
    refine ⟨⟨f t, mem_slit_total (by linarith [ht.1]) ht.2⟩, ?_, rfl⟩
    refine (slit_tot_iff _).2 ⟨eq_false (coe_ne_zero ht), (angle_coe ⟨ht.1.le, ht.2⟩).symm⟩
  · refine (slit_tot_iff _).2 ⟨slitσ_B₀, ?_⟩
    show (0 : ℝ) = angle ((0 : ℝ) : UnitAddCircle)
    rw [angle_coe ⟨le_rfl, one_pos⟩]

/-- The stratum of angle `0` is closed. -/
lemma isClosed_slitσ_true : IsClosed (slitσ ⁻¹' {True}) := by
  have : slitσ ⁻¹' {True} = {p : slitCyl | p.1.1 = 0} := by ext p; simp [slitσ]
  rw [this]
  exact isClosed_eq continuous_slitProj continuous_const

/-- **The slit cylinder is frontier-constructible.** -/
theorem isFrontierConstructible_slitσ : IsFrontierConstructible slitσ := by
  rintro r s ⟨x, hx, hxs⟩ y hy
  by_cases hrs : r = s
  · subst hrs; exact subset_closure hy
  by_cases hr : r
  · obtain rfl : r = True := eq_true hr
    rw [isClosed_slitσ_true.closure_eq] at hx
    exact absurd (hx.symm.trans hxs) hrs
  have hy0 : y.1.1 = 0 := by
    have hs : s := by
      by_contra hs
      exact hrs (by rw [eq_false hr, eq_false hs])
    have : slitσ y = s := hy
    rw [← this] at hs
    exact hs
  obtain rfl : r = False := eq_false hr
  rw [closure_subtype]
  have hlim : Tendsto (fun u : ℝ ↦ ((u : UnitAddCircle), y.1.2)) (𝓝[<] 1) (𝓝 (y : _)) := by
    have := ((AddCircle.continuous_mk' 1).prodMk continuous_const).tendsto (1 : ℝ)
      (f := fun u : ℝ ↦ ((u : UnitAddCircle), y.1.2))
    rw [AddCircle.coe_period] at this
    have hy' : ((0 : UnitAddCircle), y.1.2) = (y : UnitAddCircle × ℝ) := Prod.ext hy0.symm rfl
    rw [hy'] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with u hu
  have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  refine ⟨⟨((u : UnitAddCircle), y.1.2), Or.inr fun h ↦ ?_⟩,
    eq_false (fun h : ((u : UnitAddCircle) = 0) ↦ coe_ne_zero ⟨by linarith [hu.1], hu.2⟩ h), rfl⟩
  rw [angle_coe hu'] at h
  linarith [h.2, hu.1]

/-- In the base, formal entrance paths lift to the cut sheets. -/
lemma entr_slit {r s : Prop} (h : Entr slitσ r s) :
    Entr slit.tot (r, 2 * 0 + 1) (s, 2 * 0 + 1) := by
  induction h with
  | refl => exact .refl
  | @tail a a' _ haa ih =>
    refine ih.trans ?_
    by_cases he : a' = a
    · rw [he]
    obtain ⟨x, hx, rfl⟩ := haa
    by_cases ha : a
    · obtain rfl : a = True := eq_true ha
      rw [isClosed_slitσ_true.closure_eq] at hx
      exact absurd hx he
    obtain rfl : a = False := eq_false ha
    have hx' : slitσ x = True := eq_true (by
      by_contra h'
      exact he (eq_false h'))
    rw [hx']
    exact .single closureMeets_slit

/-- **The slit family is a 1-mesh bundle.** -/
theorem isBundle_slit : slit.IsBundle := by
  refine ⟨continuous_const, continuous_const, ?_⟩
  intro r s hrs p hp hsing
  obtain ⟨i, hi, hpi⟩ := hsing
  have hi0 : i = 0 := by simp [slit, MeshFamily.pullback, circ] at hi; omega
  subst hi0
  have hp' : slit.tot p = (r, 2 * 0 + 1) := Prod.ext hp hpi
  have hK : IsClosed {q : slit.total | ((q.1.2 : UnitAddCircle) = q.1.1.1.1) ∧ 0 ≤ q.1.2} :=
    (isClosed_eq ((AddCircle.continuous_mk' 1).comp (continuous_snd.comp continuous_subtypeVal))
      (continuous_slitProj.comp (continuous_fst.comp continuous_subtypeVal))).inter
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtypeVal))
  have hstay : ∀ w, Entr slit.tot (r, 2 * 0 + 1) w → w = (w.1, 2 * 0 + 1) := by
    intro w hw
    refine entr_eq_of_isClosed hK (h := fun _ ↦ 2 * 0 + 1) ?_ ?_ hw
    · intro q hq
      have := ((slit_tot_iff q).1 hq).2
      exact ⟨by rw [this, coe_angle], by rw [this]; exact (angle_mem _).1⟩
    · rintro q ⟨h₁, h₂⟩
      refine (slit_tot_iff q).2 ⟨rfl, ?_⟩
      rw [← h₁, angle_coe ⟨h₂, lt_one_of_mem_slit q⟩]
  refine ⟨(s, 2 * 0 + 1), ⟨rfl, hp' ▸ entr_slit hrs, 0,
    by simp [slit, MeshFamily.pullback, circ], rfl⟩, ?_⟩
  intro v hv hpv
  rw [hp'] at hpv
  rw [hstay v hpv, hv]

/-- **The total stratification of the slit family is not frontier-constructible**: the point of
angle `0`, height `-1` and fibre coordinate `0` lies on the cut sheet over the line, which meets
the closure of the cut sheet over the complement, but it is not in that closure. -/
theorem not_isFrontierConstructible_slit : ¬ IsFrontierConstructible slit.tot := by
  intro h
  set b₁ : slitCyl := ⟨(((0 : ℝ) : UnitAddCircle), -1), Or.inr fun h ↦ by
    rw [angle_coe ⟨le_rfl, one_pos⟩] at h; exact lt_irrefl _ h.1⟩
  set q₁ : slit.total := ⟨(b₁, 0), mem_slit_total (by norm_num) (by norm_num)⟩
  have hq₁ : q₁ ∈ slit.tot ⁻¹' {(True, 2 * 0 + 1)} := by
    refine (slit_tot_iff q₁).2 ⟨eq_true (by simp [slitσ, q₁, b₁]), ?_⟩
    show (0 : ℝ) = angle ((0 : ℝ) : UnitAddCircle)
    rw [angle_coe ⟨le_rfl, one_pos⟩]
  have hcl := h _ _ closureMeets_slit hq₁
  have hC : IsClosed {q : slit.total | 0 ≤ q.1.1.1.2 ∨ 1 / 2 ≤ q.1.2} :=
    (isClosed_le continuous_const
      (continuous_snd.comp (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)))).union
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtypeVal))
  have hsub : slit.tot ⁻¹' {(False, 2 * 0 + 1)} ⊆
      {q : slit.total | 0 ≤ q.1.1.1.2 ∨ 1 / 2 ≤ q.1.2} := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := (slit_tot_iff q).1 hq
    rcases q.1.1.2 with h | h
    · exact Or.inl h
    · right
      rw [h₂]
      have hne : q.1.1.1.1 ≠ 0 := fun he ↦ by
        have : slitσ q.1.1 := he
        rw [h₁] at this
        exact this
      have ha : angle q.1.1.1.1 ≠ 0 := fun ha ↦ hne (by rw [← coe_angle q.1.1.1.1, ha]; simp)
      by_contra hlt
      push Not at hlt
      exact h ⟨lt_of_le_of_ne (angle_mem _).1 (Ne.symm ha), hlt⟩
  rcases closure_minimal hsub hC hcl with h' | h'
  · change (0 : ℝ) ≤ -1 at h'
    norm_num at h'
  · change (1 / 2 : ℝ) ≤ 0 at h'
    norm_num at h'

/-! ### Pullback of the circle family to a cell structure -/

open Classical in
/-- The cell structure of the circle: vertices at angles `0` and `1/2` (labels `0`, `1`), and the
arcs of angles in `(0, 1/2)` and `(1/2, 1)` (labels `2`, `3`). -/
def cellLabel (x : UnitAddCircle) : ℕ :=
  if x = 0 then 0 else if x = ((1 / 2 : ℝ) : UnitAddCircle) then 1
  else if angle x < 1 / 2 then 2 else 3

lemma cellLabel_of_one {x : UnitAddCircle} (hx0 : x ≠ 0) (hx : x = ((1 / 2 : ℝ) : UnitAddCircle)) :
    cellLabel x = 1 := by
  unfold cellLabel
  simp only [hx0, ↓reduceIte]
  split_ifs with h
  · rfl
  · exact absurd hx h

lemma cellLabel_of_three {x : UnitAddCircle} (hx0 : x ≠ 0)
    (hx : x ≠ ((1 / 2 : ℝ) : UnitAddCircle)) (ha : ¬ angle x < 1 / 2) : cellLabel x = 3 := by
  unfold cellLabel
  simp only [hx0, hx, ha, ↓reduceIte]

lemma cellLabel_eq_zero (x : UnitAddCircle) : (id x = 0) = (fun k : ℕ ↦ k = 0) (cellLabel x) := by
  apply propext
  unfold cellLabel
  split_ifs with h₀ h₁ h₂ <;> simp_all

lemma cellLabel_eq_one {x : UnitAddCircle} (h : cellLabel x = 1) :
    x = ((1 / 2 : ℝ) : UnitAddCircle) := by
  unfold cellLabel at h
  split_ifs at h with h₀ h₁ h₂ <;> simp_all

lemma cellLabel_eq_three {x : UnitAddCircle} (h : cellLabel x = 3) : ¬ angle x < 1 / 2 := by
  unfold cellLabel at h
  split_ifs at h with h₀ h₁ h₂ <;> simp_all

/-- The pullback of `circ` to the cell structure. -/
def circRefined : MeshFamily cellLabel :=
  circ.pullback continuous_id (g := fun k : ℕ ↦ k = 0) cellLabel_eq_zero

/-- **The pullback of the circle family to a cell structure is not a 1-mesh bundle**: the cut sheet
over the arc of angles in `(1/2, 1)` tends to the open end at the vertex `0`, so it has no lift
there. -/
theorem not_isBundle_circRefined : ¬ circRefined.IsBundle := by
  intro h
  set P := circRefined
  have htot : ∀ (q : P.total) (k : ℕ),
      P.tot q = (k, 2 * 0 + 1) ↔ cellLabel q.1.1 = k ∧ q.1.2 = angle q.1.1 := by
    intro q k
    rw [P.tot_eq_sing_iff]
    simp [P, circRefined, MeshFamily.pullback, circ]
  have hlt1 : ∀ q : P.total, q.1.2 < 1 := fun q ↦ by
    rcases q.2.2 with h | ⟨h, -⟩
    · exact h
    · exact h.elim
  have hne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := coe_ne_zero ⟨by norm_num, by norm_num⟩
  have hK : IsClosed {q : P.total | ((q.1.2 : UnitAddCircle) = q.1.1) ∧ 1 / 2 ≤ q.1.2} :=
    (isClosed_eq ((AddCircle.continuous_mk' 1).comp (continuous_snd.comp continuous_subtypeVal))
      (continuous_fst.comp continuous_subtypeVal)).inter
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtypeVal))
  set W : Set (ℕ × ℕ) := {(1, 2 * 0 + 1), (3, 2 * 0 + 1)}
  have H1 : ∀ q : P.total, P.tot q ∈ W →
      q ∈ {q : P.total | ((q.1.2 : UnitAddCircle) = q.1.1) ∧ 1 / 2 ≤ q.1.2} := by
    intro q hq
    rcases hq with hq | hq
    · obtain ⟨h₁, h₂⟩ := (htot q 1).1 hq
      have hx := cellLabel_eq_one h₁
      rw [hx, angle_coe ⟨by norm_num, by norm_num⟩] at h₂
      exact ⟨by rw [h₂, hx], h₂.ge⟩
    · obtain ⟨h₁, h₂⟩ := (htot q 3).1 (by simpa using hq)
      exact ⟨by rw [h₂, coe_angle], by rw [h₂]; exact not_lt.1 (cellLabel_eq_three h₁)⟩
  have H2 : ∀ q ∈ {q : P.total | ((q.1.2 : UnitAddCircle) = q.1.1) ∧ 1 / 2 ≤ q.1.2},
      P.tot q ∈ W := by
    rintro q ⟨h₁, h₂⟩
    have hy : q.1.2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hlt1 q⟩
    have ha : angle q.1.1 = q.1.2 := by rw [← h₁, angle_coe hy]
    have hx0 : q.1.1 ≠ 0 := by
      rw [← h₁]; exact coe_ne_zero ⟨by linarith, hlt1 q⟩
    rcases h₂.eq_or_lt with he | hlt
    · left
      have hx : q.1.1 = ((1 / 2 : ℝ) : UnitAddCircle) := by rw [← h₁, ← he]
      exact (htot q 1).2 ⟨cellLabel_of_one hx0 hx, by rw [ha]⟩
    · right
      have hx : q.1.1 ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun hx ↦ by
        rw [hx, angle_coe ⟨by norm_num, by norm_num⟩] at ha
        linarith
      exact (htot q 3).2 ⟨cellLabel_of_three hx0 hx (by rw [ha]; exact not_lt.2 hlt.le),
        by rw [ha]⟩
  -- a point of the cut sheet over the arc `(1/2, 1)`
  have hmem : (((3 / 4 : ℝ) : UnitAddCircle), (3 / 4 : ℝ)) ∈ P.total :=
    ⟨Or.inl (by simp [P, circRefined, MeshFamily.pullback, circ]; norm_num),
      Or.inl (by simp [P, circRefined, MeshFamily.pullback, circ]; norm_num)⟩
  set p : P.total := ⟨_, hmem⟩
  have hp : P.tot p ∈ W := H2 p ⟨rfl, by norm_num [p]⟩
  have hp3 : P.tot p = (3, 2 * 0 + 1) := by
    rcases hp with hp | hp
    · have := cellLabel_eq_one ((htot p 1).1 hp).1
      have := congrArg angle this
      rw [angle_coe ⟨by norm_num, by norm_num⟩, angle_coe ⟨by norm_num, by norm_num⟩] at this
      norm_num at this
    · simpa using hp
  have hentr : Entr cellLabel 3 0 := by
    refine Relation.ReflTransGen.single ⟨0, ?_, by simp [cellLabel]⟩
    have hlim : Tendsto (fun u : ℝ ↦ (u : UnitAddCircle)) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun u : ℝ ↦ (u : UnitAddCircle)) (𝓝 1) (𝓝 ((1 : ℝ) : UnitAddCircle)) :=
        (AddCircle.continuous_mk' 1).tendsto 1
      rw [AddCircle.coe_period] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with u hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    have hx0 : (u : UnitAddCircle) ≠ 0 := coe_ne_zero ⟨by linarith [hu.1], hu.2⟩
    have hx1 : (u : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun hx ↦ by
      have := congrArg angle hx
      rw [angle_coe hu', angle_coe ⟨by norm_num, by norm_num⟩] at this
      linarith [hu.1]
    exact cellLabel_of_three hx0 hx1 (by rw [angle_coe hu']; exact not_lt.2 hu.1.le)
  obtain ⟨u, ⟨hu, hpu, -⟩, -⟩ := h.constructible 3 0 hentr p ((htot p 3).1 hp3).1
    ⟨0, by simp [P, circRefined, MeshFamily.pullback, circ], by rw [hp3]⟩
  rw [hp3] at hpu
  have := entr_mem_of_isClosed hK H1 H2 (Or.inr rfl) hpu
  rcases this with h' | h'
  · rw [h'] at hu; simp at hu
  · rw [h'] at hu; simp at hu

end Tests

end FCT.Mesh
