module

public import FCT.Geometry.ClosedLayer
public import FCT.Truss.SingMap

/-!
# A closed 1-truss layer embeds in base × height

For a 1-truss bundle `p : Bundle B E` with closed fibres and heights `h` (`IsHeight p h`), a point
`x` of `|Δ E|` is determined by its base point `map p.proj x` and its height `height h x`
(`eq_of_map_eq_of_height_eq`).

The proof works fibre by fibre.  Over a base vertex `b` the point `x` has a **mass** (the base
coordinate at `b`) and a **moment** `fibMom h x b`, the sum of its weights against heights over
`b`; the height is the sum of the moments.

* *Moments are comparable* (`fibMom_le_or_ge`): two points over one base point cannot have
  moments ordered one way over `b₁` and the other way over `b₂`.  A strict moment order gives
  frame-ordered support elements (`exists_lt_of_fibMom_lt`), and two crossing pairs over
  comparable base vertices contradict the bimonotonicity of the arrow bordism.  So equal heights
  give equal moments everywhere.
* *Fibre determination* (`coords_eq_of_fibMom_eq`): the support over `b` is a chain in a 1-truss,
  so one element or two frame neighbours, and the mass and moment determine the weights.

This is part of piece 3b of `ClosedCoarseningRealised` (Wei, `lift_affine`, statement only).
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex FCT.Geometry

namespace FCT.Truss.Bundle

open OneTrussStr

universe u w

variable {B : Type w} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}
  {h : E → ℝ}

/-! ### Heights compare the frame order -/

lemma IsHeight.fLT_of_lt (hh : IsHeight p h) {y : B} {s t : {e : E // p.proj e = y}}
    (hlt : h s.1 < h t.1) : (p.fibre y).FLT s t := by
  rcases eq_or_ne s t with rfl | hne
  · exact absurd hlt (lt_irrefl _)
  rcases (p.fibre y).fLT_or_fLT_of_ne hne with h' | h'
  · exact h'
  · exact absurd (hh.1 y t s h') (not_lt.2 hlt.le)

lemma IsHeight.fLE_of_le (hh : IsHeight p h) {y : B} {s t : {e : E // p.proj e = y}}
    (hle : h s.1 ≤ h t.1) : (p.fibre y).FLE s t :=
  le_of_not_gt (α := (p.fibre y).Fr) fun hts => absurd (hh.1 y t s hts) (not_lt.2 hle)

lemma IsHeight.eq_of_eq (hh : IsHeight p h) {e e' : E} (hp : p.proj e = p.proj e')
    (heq : h e = h e') : e = e' := by
  by_contra hne
  have hne' : (⟨e, hp⟩ : {a : E // p.proj a = p.proj e'}) ≠ ⟨e', rfl⟩ :=
    fun h' => hne (congrArg Subtype.val h')
  rcases (p.fibre _).fLT_or_fLT_of_ne hne' with h' | h'
  · exact absurd (hh.1 _ _ _ h') (by simp [heq])
  · exact absurd (hh.1 _ _ _ h') (by simp [heq])

lemma IsHeight.nonneg (hh : IsHeight p h) (e : E) : 0 ≤ h e := by
  have := hh.le ((p.fibre (p.proj e)).fmin_fLE ⟨e, rfl⟩)
  rwa [hh.2.1] at this

lemma IsHeight.le_one (hh : IsHeight p h) (e : E) : h e ≤ 1 := by
  have := hh.le ((p.fibre (p.proj e)).fLE_fmax ⟨e, rfl⟩)
  rwa [hh.2.2] at this

/-! ### Supports, masses and moments over a base vertex -/

variable [DecidableEq B]

/-- The support of `x` over the base vertex `b`. -/
def supp (p : Bundle B E) (x : OrdReal E) (b : B) : Finset E :=
  {e ∈ x.val.support | p.proj e = b}

lemma mem_supp {x : OrdReal E} {b : B} {e : E} :
    e ∈ p.supp x b ↔ e ∈ x.val.support ∧ p.proj e = b := Finset.mem_filter

/-- The **moment** of `x` over `b`: its weights over `b` against the heights. -/
noncomputable def fibMom (p : Bundle B E) (h : E → ℝ) (x : OrdReal E) (b : B) : ℝ :=
  ∑ e ∈ p.supp x b, coords x e * h e

/-- The base coordinate at `b` is the **mass** of `x` over `b`. -/
lemma coords_map_proj (x : OrdReal E) (b : B) :
    coords (OrdReal.map p.proj x) b = ∑ e ∈ p.supp x b, coords x e := by
  rw [OrdReal.coords_map, supp, Finset.sum_filter]

/-- The height is the sum of the moments. -/
lemma height_eq_sum_fibMom (x : OrdReal E) :
    height h x = ∑ b ∈ (OrdReal.map p.proj x).val.support, p.fibMom h x b := by
  rw [height, ← Finset.sum_fiberwise_of_maps_to (g := p.proj)
    (t := (OrdReal.map p.proj x).val.support)]
  · rfl
  · intro e he
    rw [OrdReal.support_map]
    exact Finset.mem_image_of_mem _ he

lemma supp_eq_empty_of_mass_eq_zero {x : OrdReal E} {b : B}
    (hm : ∑ e ∈ p.supp x b, coords x e = 0) : p.supp x b = ∅ := by
  have hm' := (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
    AbstractSimplicialComplex.Realization.nonneg _ x e).1 hm
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  exact (Finsupp.mem_support_iff.1 (mem_supp.1 he).1) (hm' e he)

lemma mass_pos {x : OrdReal E} {b : B} {e : E} (he : e ∈ p.supp x b) :
    0 < ∑ e ∈ p.supp x b, coords x e :=
  Finset.sum_pos' (fun _ ha => (coords_pos (mem_supp.1 ha).1).le)
    ⟨e, he, coords_pos (mem_supp.1 he).1⟩

/-- The cross-moment identity behind every moment comparison. -/
lemma mass_mul_fibMom_sub (x x' : OrdReal E) (b : B) :
    (∑ e ∈ p.supp x b, coords x e) * p.fibMom h x' b -
        p.fibMom h x b * (∑ e ∈ p.supp x' b, coords x' e) =
      ∑ a ∈ p.supp x b, ∑ a' ∈ p.supp x' b, coords x a * coords x' a' * (h a' - h a) := by
  rw [fibMom, fibMom, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- **Weak moment comparison**: if over `b` every weight of `x'` is at most as high as every
weight of `x`, at equal mass, then the moment of `x'` is at most that of `x`. -/
lemma fibMom_le_of_forall {x x' : OrdReal E} {b : B}
    (hm : ∑ e ∈ p.supp x b, coords x e = ∑ e ∈ p.supp x' b, coords x' e)
    (hle : ∀ a ∈ p.supp x b, ∀ a' ∈ p.supp x' b, h a' ≤ h a) :
    p.fibMom h x' b ≤ p.fibMom h x b := by
  have hD := mass_mul_fibMom_sub (p := p) (h := h) x x' b
  have hD0 : ∑ a ∈ p.supp x b, ∑ a' ∈ p.supp x' b, coords x a * coords x' a' * (h a' - h a) ≤ 0 :=
    Finset.sum_nonpos fun a ha => Finset.sum_nonpos fun a' ha' =>
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (coords_pos (mem_supp.1 ha).1).le (coords_pos (mem_supp.1 ha').1).le)
        (sub_nonpos.2 (hle a ha a' ha'))
  rcases (Finset.sum_nonneg fun e _ =>
      AbstractSimplicialComplex.Realization.nonneg _ x e : 0 ≤ ∑ e ∈ p.supp x b, coords x e).lt_or_eq
    with hpos | hzero
  · rw [← hm] at hD
    nlinarith
  · have h1 := supp_eq_empty_of_mass_eq_zero hzero.symm
    have h2 := supp_eq_empty_of_mass_eq_zero (hm ▸ hzero.symm)
    simp [fibMom, h1, h2]

/-- **Strict moment comparison**, with a strict witness pair. -/
lemma fibMom_lt_of_forall {x x' : OrdReal E} {b : B}
    (hm : ∑ e ∈ p.supp x b, coords x e = ∑ e ∈ p.supp x' b, coords x' e)
    (hle : ∀ a ∈ p.supp x b, ∀ a' ∈ p.supp x' b, h a' ≤ h a) {u u' : E}
    (hu : u ∈ p.supp x b) (hu' : u' ∈ p.supp x' b) (hlt : h u' < h u) :
    p.fibMom h x' b < p.fibMom h x b := by
  have hD := mass_mul_fibMom_sub (p := p) (h := h) x x' b
  have hD0 : ∑ a ∈ p.supp x b, ∑ a' ∈ p.supp x' b, coords x a * coords x' a' * (h a' - h a) < 0 := by
    refine Finset.sum_neg' (fun a ha => Finset.sum_nonpos fun a' ha' =>
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (coords_pos (mem_supp.1 ha).1).le (coords_pos (mem_supp.1 ha').1).le)
        (sub_nonpos.2 (hle a ha a' ha'))) ⟨u, hu, ?_⟩
    refine Finset.sum_neg' (fun a' ha' =>
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (coords_pos (mem_supp.1 hu).1).le (coords_pos (mem_supp.1 ha').1).le)
        (sub_nonpos.2 (hle u hu a' ha'))) ⟨u', hu', ?_⟩
    exact mul_neg_of_pos_of_neg
      (mul_pos (coords_pos (mem_supp.1 hu).1) (coords_pos (mem_supp.1 hu').1)) (sub_neg.2 hlt)
  have hpos := mass_pos hu
  rw [← hm] at hD
  nlinarith

/-- A strict moment order at equal mass gives a strictly height-ordered pair of support
elements. -/
lemma exists_lt_of_fibMom_lt {x x' : OrdReal E} {b : B}
    (hm : ∑ e ∈ p.supp x b, coords x e = ∑ e ∈ p.supp x' b, coords x' e)
    (hlt : p.fibMom h x b < p.fibMom h x' b) :
    ∃ a ∈ p.supp x b, ∃ a' ∈ p.supp x' b, h a < h a' := by
  by_contra hne
  push Not at hne
  exact absurd (fibMom_le_of_forall hm hne) (not_le.2 hlt)

/-! ### Moments are comparable -/

/-- Support elements over one base vertex that are face-comparable are frame neighbours. -/
lemma fCov_or_fCov {x : OrdReal E} {b : B} {a a' : E} (ha : a ∈ p.supp x b)
    (ha' : a' ∈ p.supp x b) (hne : a ≠ a') :
    (p.fibre b).FCov ⟨a, (mem_supp.1 ha).2⟩ ⟨a', (mem_supp.1 ha').2⟩ ∨
      (p.fibre b).FCov ⟨a', (mem_supp.1 ha').2⟩ ⟨a, (mem_supp.1 ha).2⟩ := by
  have hle := OrdReal.support_isChain x (mem_supp.1 ha).1 (mem_supp.1 ha').1 hne
  refine ((p.fibre b).lt_or_gt_iff _ _).1 ?_
  rcases hle with h' | h'
  · exact Or.inl (lt_of_le_of_ne h' fun h'' => hne (congrArg Subtype.val h''))
  · exact Or.inr (lt_of_le_of_ne h' fun h'' => hne (congrArg Subtype.val h'').symm)

/-- **Moments do not cross**: over a common base point, the moments of two points are not ordered
one way over `b₁` and the other way over `b₂`. -/
theorem not_fibMom_lt_lt (hh : IsHeight p h) {x x' : OrdReal E}
    (hy : OrdReal.map p.proj x = OrdReal.map p.proj x') (b₁ b₂ : B)
    (h₁ : p.fibMom h x b₁ < p.fibMom h x' b₁) (h₂ : p.fibMom h x' b₂ < p.fibMom h x b₂) :
    False := by
  have hm (b : B) : ∑ e ∈ p.supp x b, coords x e = ∑ e ∈ p.supp x' b, coords x' e := by
    rw [← coords_map_proj, ← coords_map_proj, hy]
  obtain ⟨a, ha, a', ha', haa⟩ := exists_lt_of_fibMom_lt (hm b₁) h₁
  obtain ⟨d', hd', d, hd, hdd⟩ := exists_lt_of_fibMom_lt (hm b₂).symm h₂
  rcases eq_or_ne b₁ b₂ with rfl | hb
  · exact lt_asymm h₁ h₂
  have hpa := (mem_supp.1 ha).2
  have hpa' := (mem_supp.1 ha').2
  have hpd := (mem_supp.1 hd).2
  have hpd' := (mem_supp.1 hd').2
  have hne : a ≠ d := fun h' => hb (hpa.symm.trans (h' ▸ hpd))
  have hne' : a' ≠ d' := fun h' => hb (hpa'.symm.trans (h' ▸ hpd'))
  have hc := OrdReal.support_isChain x (mem_supp.1 ha).1 (mem_supp.1 hd).1 hne
  have hc' := OrdReal.support_isChain x' (mem_supp.1 ha').1 (mem_supp.1 hd').1 hne'
  have f₁ : (p.fibre b₁).FLT ⟨a, hpa⟩ ⟨a', hpa'⟩ := hh.fLT_of_lt haa
  have f₂ : (p.fibre b₂).FLT ⟨d', hpd'⟩ ⟨d, hpd⟩ := hh.fLT_of_lt hdd
  rcases hc with hc | hc <;> rcases hc' with hc' | hc'
  · have hb12 : b₁ ≤ b₂ := hpa ▸ hpd ▸ p.proj.monotone hc
    exact (p.arrow hb12).bimono f₁ f₂ hc hc'
  · exact hb (le_antisymm (hpa ▸ hpd ▸ p.proj.monotone hc) (hpd' ▸ hpa' ▸ p.proj.monotone hc'))
  · exact hb (le_antisymm (hpa' ▸ hpd' ▸ p.proj.monotone hc') (hpd ▸ hpa ▸ p.proj.monotone hc))
  · have hb21 : b₂ ≤ b₁ := hpd ▸ hpa ▸ p.proj.monotone hc
    exact (p.arrow hb21).bimono f₂ f₁ hc' hc

/-- Over one base point, equal heights give equal moments over every base vertex. -/
theorem fibMom_eq_of_height_eq (hh : IsHeight p h) {x x' : OrdReal E}
    (hy : OrdReal.map p.proj x = OrdReal.map p.proj x') (ht : height h x = height h x') (b : B) :
    p.fibMom h x b = p.fibMom h x' b := by
  have hm (b : B) : ∑ e ∈ p.supp x b, coords x e = ∑ e ∈ p.supp x' b, coords x' e := by
    rw [← coords_map_proj, ← coords_map_proj, hy]
  set S := (OrdReal.map p.proj x).val.support
  have hx := height_eq_sum_fibMom (p := p) (h := h) x
  have hx' := height_eq_sum_fibMom (p := p) (h := h) x'
  rw [← hy] at hx'
  by_cases hbS : b ∈ S
  · by_cases hle : ∀ b ∈ S, p.fibMom h x b ≤ p.fibMom h x' b
    · exact ((Finset.sum_eq_sum_iff_of_le hle).1 (hx.symm.trans (ht.trans hx'))) b hbS
    · push Not at hle
      obtain ⟨b₂, -, hb₂⟩ := hle
      have hge : ∀ b ∈ S, p.fibMom h x' b ≤ p.fibMom h x b := fun b₁ _ =>
        le_of_not_gt fun h₁ => not_fibMom_lt_lt hh hy b₁ b₂ h₁ hb₂
      exact (((Finset.sum_eq_sum_iff_of_le hge).1 (hx'.symm.trans (ht.symm.trans hx))) b hbS).symm
  · have hz : ∑ e ∈ p.supp x b, coords x e = 0 := by
      rw [← coords_map_proj]
      exact Finsupp.notMem_support_iff.1 hbS
    have h1 := supp_eq_empty_of_mass_eq_zero hz
    have h2 := supp_eq_empty_of_mass_eq_zero ((hm b) ▸ hz)
    simp [fibMom, h1, h2]

/-! ### Fibre determination -/

/-- If `u` is strictly higher than every weight of `x'` over `b`, then every weight of `x'` is at
most as high as every weight of `x`. -/
lemma forall_le_of_top (hh : IsHeight p h) {x x' : OrdReal E} {b₀ : B}
    {u₀ : E} (hu : u₀ ∈ p.supp x b₀) (htop : ∀ a' ∈ p.supp x' b₀, h a' < h u₀) :
    ∀ a ∈ p.supp x b₀, ∀ a' ∈ p.supp x' b₀, h a' ≤ h a := by
  intro a ha a' ha'
  rcases eq_or_ne a u₀ with rfl | hne
  · exact (htop a' ha').le
  rcases fCov_or_fCov ha hu hne with hcov | hcov
  · have hlt : (p.fibre b₀).FLT ⟨a', (mem_supp.1 ha').2⟩ ⟨u₀, (mem_supp.1 hu).2⟩ :=
      hh.fLT_of_lt (htop a' ha')
    exact hh.le ((p.fibre b₀).fLE_of_fLT_of_fCov hcov hlt)
  · exact ((htop a' ha').trans (hh.1 _ _ _ ((p.fibre b₀).fLT_of_fCov hcov))).le

/-- Mirror of `forall_le_of_top`. -/
lemma forall_le_of_bot (hh : IsHeight p h) {x x' : OrdReal E} {b₀ : B}
    {l₀ : E} (hl : l₀ ∈ p.supp x b₀) (hbot : ∀ a' ∈ p.supp x' b₀, h l₀ < h a') :
    ∀ a ∈ p.supp x b₀, ∀ a' ∈ p.supp x' b₀, h a ≤ h a' := by
  intro a ha a' ha'
  rcases eq_or_ne a l₀ with rfl | hne
  · exact (hbot a' ha').le
  rcases fCov_or_fCov ha hl hne with hcov | hcov
  · exact ((hh.1 _ _ _ ((p.fibre b₀).fLT_of_fCov hcov)).trans (hbot a' ha')).le
  · have hlt : (p.fibre b₀).FLT ⟨l₀, (mem_supp.1 hl).2⟩ ⟨a', (mem_supp.1 ha').2⟩ :=
      hh.fLT_of_lt (hbot a' ha')
    exact hh.le ((p.fibre b₀).fLE_of_fCov_of_fLT hcov hlt)

/-- **Fibre determination**: at equal mass and moment over `b`, two points have the same weights
over `b`. -/
theorem coords_eq_of_fibMom_eq (hh : IsHeight p h) {x x' : OrdReal E} {b : B}
    (hm : ∑ e ∈ p.supp x b, coords x e = ∑ e ∈ p.supp x' b, coords x' e)
    (hM : p.fibMom h x b = p.fibMom h x' b) {e : E} (he : p.proj e = b) :
    coords x e = coords x' e := by
  classical
  set T := p.supp x b ∪ p.supp x' b
  have hzero (z : OrdReal E) {a : E} (ha : p.proj a = b) (hz : a ∉ p.supp z b) : coords z a = 0 :=
    Finsupp.notMem_support_iff.1 fun h' => hz (mem_supp.2 ⟨h', ha⟩)
  by_cases hT : T.Nonempty
  swap
  · have h1 : e ∉ p.supp x b := fun h' => hT ⟨e, Finset.mem_union_left _ h'⟩
    have h2 : e ∉ p.supp x' b := fun h' => hT ⟨e, Finset.mem_union_right _ h'⟩
    rw [hzero x he h1, hzero x' he h2]
  obtain ⟨u, huT, humax⟩ := Finset.exists_max_image T h hT
  obtain ⟨l, hlT, hlmin⟩ := Finset.exists_min_image T h hT
  have hTb {a : E} (ha : a ∈ T) : p.proj a = b := by
    rcases Finset.mem_union.1 ha with h' | h' <;> exact (mem_supp.1 h').2
  -- The top `u` lies in both supports.
  have htop (z z' : OrdReal E)
      (hmz : ∑ e ∈ p.supp z b, coords z e = ∑ e ∈ p.supp z' b, coords z' e)
      (hMz : p.fibMom h z b = p.fibMom h z' b)
      (hTz : ∀ a ∈ p.supp z' b, h a ≤ h u) (hu : u ∈ p.supp z b) : u ∈ p.supp z' b := by
    by_contra hu'
    have hlt : ∀ a' ∈ p.supp z' b, h a' < h u := fun a' ha' =>
      lt_of_le_of_ne (hTz a' ha') fun h' =>
        hu' (hh.eq_of_eq ((mem_supp.1 ha').2.trans (mem_supp.1 hu).2.symm) h' ▸ ha')
    obtain ⟨a', ha'⟩ : (p.supp z' b).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have := mass_pos hu
      rw [hmz, hne, Finset.sum_empty] at this
      exact lt_irrefl _ this
    exact absurd hMz (fibMom_lt_of_forall hmz (forall_le_of_top hh hu hlt) hu ha' (hlt a' ha')).ne'
  have hbot (z z' : OrdReal E)
      (hmz : ∑ e ∈ p.supp z b, coords z e = ∑ e ∈ p.supp z' b, coords z' e)
      (hMz : p.fibMom h z b = p.fibMom h z' b)
      (hTz : ∀ a ∈ p.supp z' b, h l ≤ h a) (hl : l ∈ p.supp z b) : l ∈ p.supp z' b := by
    by_contra hl'
    have hlt : ∀ a' ∈ p.supp z' b, h l < h a' := fun a' ha' =>
      lt_of_le_of_ne (hTz a' ha') fun h' =>
        hl' (hh.eq_of_eq ((mem_supp.1 ha').2.trans (mem_supp.1 hl).2.symm) h'.symm ▸ ha')
    obtain ⟨a', ha'⟩ : (p.supp z' b).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have := mass_pos hl
      rw [hmz, hne, Finset.sum_empty] at this
      exact lt_irrefl _ this
    have hle := forall_le_of_bot hh hl hlt
    exact absurd hMz (fibMom_lt_of_forall hmz.symm (fun a ha a' ha' => hle a' ha' a ha) ha' hl
      (hlt a' ha')).ne
  have hTx (a : E) (ha : a ∈ p.supp x b) : a ∈ T := Finset.mem_union_left _ ha
  have hTx' (a : E) (ha : a ∈ p.supp x' b) : a ∈ T := Finset.mem_union_right _ ha
  have hu : u ∈ p.supp x b ∧ u ∈ p.supp x' b := by
    rcases Finset.mem_union.1 huT with h' | h'
    · exact ⟨h', htop x x' hm hM (fun a ha => humax a (hTx' a ha)) h'⟩
    · exact ⟨htop x' x hm.symm hM.symm (fun a ha => humax a (hTx a ha)) h', h'⟩
  have hl : l ∈ p.supp x b ∧ l ∈ p.supp x' b := by
    rcases Finset.mem_union.1 hlT with h' | h'
    · exact ⟨h', hbot x x' hm hM (fun a ha => hlmin a (hTx' a ha)) h'⟩
    · exact ⟨hbot x' x hm.symm hM.symm (fun a ha => hlmin a (hTx a ha)) h', h'⟩
  -- Both supports lie in `{l, u}`.
  have hsub (z : OrdReal E) (hl : l ∈ p.supp z b) (hu : u ∈ p.supp z b)
      (hzT : ∀ a ∈ p.supp z b, a ∈ T) : p.supp z b ⊆ {l, u} := by
    intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    push Not at hne
    have hpl := (mem_supp.1 hl).2
    have hpu := (mem_supp.1 hu).2
    have hpa := (mem_supp.1 ha).2
    have h1 : h l < h a := lt_of_le_of_ne (hlmin a (hzT a ha)) fun h' =>
      hne.1 (hh.eq_of_eq (hpa.trans hpl.symm) h'.symm)
    have h2 : h a < h u := lt_of_le_of_ne (humax a (hzT a ha)) fun h' =>
      hne.2 (hh.eq_of_eq (hpa.trans hpu.symm) h')
    rcases fCov_or_fCov hl hu (fun h' => by rw [h'] at h1; exact lt_asymm h1 h2) with hc | hc
    · exact hc.2 (hh.fLT_of_lt (s := ⟨l, hpl⟩) (t := ⟨a, hpa⟩) h1)
        (hh.fLT_of_lt (s := ⟨a, hpa⟩) (t := ⟨u, hpu⟩) h2)
    · exact absurd (hh.1 _ _ _ ((p.fibre b).fLT_of_fCov hc)) (not_lt.2 (h1.trans h2).le)
  have hsx := hsub x hl.1 hu.1 hTx
  have hsx' := hsub x' hl.2 hu.2 hTx'
  have hmass (z : OrdReal E) (hs : p.supp z b ⊆ {l, u}) :
      ∑ e ∈ p.supp z b, coords z e = ∑ e ∈ ({l, u} : Finset E), coords z e :=
    Finset.sum_subset hs fun a ha ha' => hzero z (by
      rcases Finset.mem_insert.1 ha with rfl | h'
      · exact (mem_supp.1 hl.1).2
      · rw [Finset.mem_singleton.1 h']; exact (mem_supp.1 hu.1).2) ha'
  have hmom (z : OrdReal E) (hs : p.supp z b ⊆ {l, u}) :
      p.fibMom h z b = ∑ e ∈ ({l, u} : Finset E), coords z e * h e :=
    Finset.sum_subset hs fun a ha ha' => by
      rw [hzero z (by
        rcases Finset.mem_insert.1 ha with rfl | h'
        · exact (mem_supp.1 hl.1).2
        · rw [Finset.mem_singleton.1 h']; exact (mem_supp.1 hu.1).2) ha', zero_mul]
  have hm' := hm
  rw [hmass x hsx, hmass x' hsx'] at hm'
  have hM' := hM
  rw [hmom x hsx, hmom x' hsx'] at hM'
  by_cases hel : e ∈ ({l, u} : Finset E)
  swap
  · rw [hzero x he fun h' => hel (hsx h'), hzero x' he fun h' => hel (hsx' h')]
  rcases eq_or_ne l u with hlu | hlu
  · rw [hlu, Finset.insert_eq_of_mem (Finset.mem_singleton_self u), Finset.sum_singleton,
      Finset.sum_singleton] at hm'
    rw [hlu, Finset.insert_eq_of_mem (Finset.mem_singleton_self u), Finset.mem_singleton] at hel
    rw [hel]
    exact hm'
  · rw [Finset.sum_pair hlu, Finset.sum_pair hlu] at hm' hM'
    have hhlu : h l ≠ h u := fun h' =>
      hlu (hh.eq_of_eq ((mem_supp.1 hl.1).2.trans (mem_supp.1 hu.1).2.symm) h')
    have hxu : coords x u = coords x' u := by
      have : (coords x u - coords x' u) * (h u - h l) = 0 := by linear_combination hM' - h l * hm'
      rcases mul_eq_zero.1 this with h' | h'
      · exact sub_eq_zero.1 h'
      · exact absurd (sub_eq_zero.1 h').symm hhlu
    rcases Finset.mem_insert.1 hel with rfl | h'
    · linarith
    · rw [Finset.mem_singleton.1 h']; exact hxu

/-- **A point over a closed layer is determined by its base point and its height.** -/
theorem eq_of_map_eq_of_height_eq (hh : IsHeight p h) {x x' : OrdReal E}
    (hy : OrdReal.map p.proj x = OrdReal.map p.proj x') (ht : height h x = height h x') :
    x = x' := by
  refine coords_injective (funext fun e => ?_)
  refine coords_eq_of_fibMom_eq hh ?_ (fibMom_eq_of_height_eq hh hy ht (p.proj e)) rfl
  rw [← coords_map_proj, ← coords_map_proj, hy]

end FCT.Truss.Bundle
