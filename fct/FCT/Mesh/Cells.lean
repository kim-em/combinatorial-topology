module

public import FCT.Mesh.Trivialize

/-!
# Cellularity lifts, in the uniform cases

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Lemma 4.1.64 (cellularity lifts),
in the cases of the arXiv Prop 4.43 (closed and open bundles over regular cell bases), and
Term 4.1.61 (cellular stratifications); `docs/ReferenceResults.md` row DD14.

A subset `A` of a space is a **regular cell** (`FCT.Mesh.IsRegularCell`) when it has a
characteristic map: a continuous injection of the closed unit ball of some `ℝᵐ` onto the closure
of `A` that carries the open ball exactly onto `A`.  This is the condition on the cells of a
regular CW complex (an injective characteristic map); on the compact ball such a map is an
embedding.  There is no topological regular-cell predicate elsewhere in the repository (the
cells of F1 are combinatorial), so this one is the bridge to a future regular CW library.

* **`MeshFamily.IsClosedBundle.isRegularCell`**: if every base stratum is a regular cell, then
  every stratum of a closed 1-mesh bundle, as a subset of `B × ℝ`, is a regular cell.  A cut sheet
  is the graph of its section, which extends over the closure of its base cell
  (`isRegularCell_sing`).  An interval sheet lies between two consecutive cuts, and the region
  between their extensions over the closed base cell is a closed disk by Obs 4.1.65
  (`isRegularCell_reg`, from `exists_homeomorph_between`).
* **`MeshFamily.IsBundle.isRegularCell`**: the same holds for every 1-mesh bundle with singular
  limits, in particular for open bundles with singular limits.  Its strata are exactly strata of
  its compactification (**`image_tot_eq_image_compact`**), which is a closed 1-mesh bundle.  So
  the total stratification is a constructible substratification of a stratification by regular
  cells, which is the AMS notion of a cellular stratification.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace FCT.Mesh

/-! ### Regular cells -/

section RegularCell

variable {X : Type*} [TopologicalSpace X]

/-- A **regular cell**: the image of the open unit ball under a continuous injection of the closed
unit ball whose image is the closure. -/
def IsRegularCell (A : Set X) : Prop :=
  ∃ (m : ℕ) (f : closedBall (0 : 𝔼 m) 1 → X), Continuous f ∧ Function.Injective f ∧
    range f = closure A ∧ ∀ x, f x ∈ A ↔ (x : 𝔼 m) ∈ ball 0 1

/-- The open ball is dense in the closed ball. -/
lemma mem_closure_ball_subtype {m : ℕ} (x : closedBall (0 : 𝔼 m) 1) :
    x ∈ closure {y : closedBall (0 : 𝔼 m) 1 | (y : 𝔼 m) ∈ ball 0 1} := by
  rw [closure_subtype]
  have : ((↑) : closedBall (0 : 𝔼 m) 1 → 𝔼 m) '' {y | (y : 𝔼 m) ∈ ball 0 1} = ball 0 1 := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hz; exact ⟨⟨z, ball_subset_closedBall hz⟩, hz, rfl⟩
  rw [this, closure_ball _ one_ne_zero]
  exact x.2

/-- A continuous injection of the closed ball, carrying exactly the open ball into `A` and
covering `A`, is a characteristic map: its image is the closure of `A`. -/
lemma isRegularCell_of [T2Space X] {A : Set X} {m : ℕ} (f : closedBall (0 : 𝔼 m) 1 → X)
    (hf : Continuous f) (hinj : Function.Injective f) (hA : A ⊆ range f)
    (hball : ∀ x, f x ∈ A ↔ (x : 𝔼 m) ∈ ball 0 1) : IsRegularCell A := by
  have : CompactSpace (closedBall (0 : 𝔼 m) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨m, f, hf, hinj, Subset.antisymm ?_ (closure_minimal hA (isCompact_range hf).isClosed),
    hball⟩
  rintro _ ⟨x, rfl⟩
  exact map_mem_closure hf (mem_closure_ball_subtype x) fun y hy ↦ (hball y).2 hy

open Classical in
/-- Extension by `0` of a function on the closed ball. -/
def ballExt {m : ℕ} (f : closedBall (0 : 𝔼 m) 1 → ℝ) (x : 𝔼 m) : ℝ :=
  if h : x ∈ closedBall (0 : 𝔼 m) 1 then f ⟨x, h⟩ else 0

lemma ballExt_of_mem {m : ℕ} (f : closedBall (0 : 𝔼 m) 1 → ℝ) {x : 𝔼 m}
    (h : x ∈ closedBall (0 : 𝔼 m) 1) : ballExt f x = f ⟨x, h⟩ := by
  simp only [ballExt, h, ↓reduceDIte]

lemma continuousOn_ballExt {m : ℕ} {f : closedBall (0 : 𝔼 m) 1 → ℝ} (hf : Continuous f) :
    ContinuousOn (ballExt f) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hf using 1
  funext x
  exact ballExt_of_mem f x.2

end RegularCell

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

namespace MeshFamily

variable {F : MeshFamily σ}

/-! ### Interval sheets -/

/-- Strictly between the cuts `i - 1` and `i`, there are exactly `i` cuts below. -/
lemma below_eq_iff_of_notMem {b : B} {y : ℝ} (hy : y ∉ F.cutSet b) {i : ℕ} (hi₁ : 1 ≤ i)
    (hin : i < F.ncut (σ b)) :
    F.below b y = i ↔ F.cut (σ b) (i - 1) b < y ∧ y < F.cut (σ b) i b := by
  constructor
  · intro h
    refine ⟨not_le.1 fun hle ↦ ?_, not_le.1 fun hle ↦ ?_⟩
    · have hsub : (Finset.range (F.ncut (σ b))).filter (fun j ↦ F.cut (σ b) j b < y) ⊆
          Finset.range (i - 1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        by_contra hj'
        exact (lt_of_lt_of_le hj.2 hle).not_ge (F.cut_le (not_lt.1 hj') hj.1)
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      unfold below at h
      omega
    · have hne : y ≠ F.cut (σ b) i b := fun he ↦ hy (F.mem_cutSet.2 ⟨i, hin, he.symm⟩)
      have hlt : F.cut (σ b) i b < y := lt_of_le_of_ne hle hne.symm
      have hsub : Finset.range (i + 1) ⊆
          (Finset.range (F.ncut (σ b))).filter (fun j ↦ F.cut (σ b) j b < y) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨by omega, (F.cut_le (by omega) hin).trans_lt hlt⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      unfold below at h
      omega
  · rintro ⟨h₁, h₂⟩
    have : (Finset.range (F.ncut (σ b))).filter (fun j ↦ F.cut (σ b) j b < y) =
        Finset.range i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, hlt⟩
        by_contra h'
        exact (F.cut_le (not_lt.1 h') hj).not_gt (hlt.trans h₂)
      · intro hj
        exact ⟨by omega, (F.cut_le (by omega) (by omega)).trans_lt h₁⟩
    unfold below
    rw [this, Finset.card_range]

/-- The interval sheet `(r, 2 i)`, for `1 ≤ i < ncut r`, is the region strictly between the cuts
`i - 1` and `i` over `r`. -/
lemma tot_eq_reg_iff {q : F.total} {r : S} {i : ℕ} (hi₁ : 1 ≤ i) (hin : i < F.ncut r) :
    F.tot q = (r, 2 * i) ↔
      σ q.1.1 = r ∧ F.cut r (i - 1) q.1.1 < q.1.2 ∧ q.1.2 < F.cut r i q.1.1 := by
  constructor
  · intro h
    have hr : σ q.1.1 = r := congrArg Prod.fst h
    have hh : F.height q.1.1 q.1.2 = 2 * i := congrArg Prod.snd h
    have hnot : q.1.2 ∉ F.cutSet q.1.1 := by
      intro hc
      simp only [height, hc, ite_true] at hh
      omega
    rw [F.height_even_of_notMem hnot] at hh
    have := (below_eq_iff_of_notMem hnot hi₁ (hr ▸ hin)).1 (by omega)
    rw [hr] at this
    exact ⟨hr, this⟩
  · rintro ⟨hr, h₁, h₂⟩
    subst hr
    have hnot : q.1.2 ∉ F.cutSet q.1.1 := by
      intro hc
      obtain ⟨j, hj, hjy⟩ := F.mem_cutSet.1 hc
      rw [← hjy] at h₁ h₂
      have h₃ : i ≤ j := by
        by_contra h'
        exact h₁.not_ge (F.cut_le (by omega) (by omega))
      exact h₂.not_ge (F.cut_le h₃ hj)
    have hb := (below_eq_iff_of_notMem hnot hi₁ hin).2 ⟨h₁, h₂⟩
    refine Prod.ext rfl ?_
    show F.height _ _ = _
    rw [F.height_even_of_notMem hnot, hb]

lemma image_reg_sheet {r : S} {i : ℕ} (hi₁ : 1 ≤ i) (hin : i < F.ncut r) :
    ((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {(r, 2 * i)}) =
      {p | σ p.1 = r ∧ F.cut r (i - 1) p.1 < p.2 ∧ p.2 < F.cut r i p.1} := by
  ext ⟨b, y⟩
  constructor
  · rintro ⟨q, hq, e⟩
    rw [← e]
    exact (tot_eq_reg_iff hi₁ hin).1 hq
  · rintro ⟨hr, h₁, h₂⟩
    have hb : σ b = r := hr
    have hm₁ := F.cut_mem b (i := i - 1) (by rw [hb]; omega)
    have hm₂ := F.cut_mem b (i := i) (by rw [hb]; omega)
    rw [hb] at hm₁ hm₂
    have hmem : (b, y) ∈ F.total := by
      refine ⟨Or.inl ?_, Or.inl ?_⟩
      · exact (F.lo_le_of_mem (b := b) (hb ▸ hm₁)).trans_lt h₁
      · exact h₂.trans_le (F.le_hi_of_mem (b := b) (hb ▸ hm₂))
    exact ⟨⟨(b, y), hmem⟩, (tot_eq_reg_iff hi₁ hin).2 ⟨hr, h₁, h₂⟩, rfl⟩

/-! ### Cells of the total stratification -/

lemma HasSingularLimits.tendsto_extendCut (hL : F.HasSingularLimits) {r : S} {i : ℕ}
    (hi : i < F.ncut r) {b : B} (hb : b ∈ closure (σ ⁻¹' {r})) :
    Tendsto (F.cut r i) (𝓝[σ ⁻¹' {r}] b) (𝓝 (F.extendCut r i b)) := by
  obtain ⟨j, -, he, h⟩ := hL.extendCut_eq hi hb
  rw [he]; exact h

lemma HasSingularLimits.extendCut_le (hL : F.HasSingularLimits) {r : S} {i j : ℕ} (hij : i ≤ j)
    (hj : j < F.ncut r) {b : B} (hb : b ∈ closure (σ ⁻¹' {r})) :
    F.extendCut r i b ≤ F.extendCut r j b := by
  have : NeBot (𝓝[σ ⁻¹' {r}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  refine le_of_tendsto_of_tendsto (hL.tendsto_extendCut (hij.trans_lt hj) hb)
    (hL.tendsto_extendCut hj hb) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : σ x = r)
  have := F.cut_le (b := x) hij (hx ▸ hj)
  rwa [hx] at this

/-- In a closed fibre every interval point lies strictly between two cuts. -/
lemma below_bounds_of_closed {b : B} (hcl : F.loClosed (σ b) ∧ F.hiClosed (σ b)) {y : ℝ}
    (hy : y ∈ F.supp b) (hnot : y ∉ F.cutSet b) :
    1 ≤ F.below b y ∧ F.below b y < F.ncut (σ b) := by
  obtain ⟨hpos, h₀⟩ := F.lo_cut b hcl.1
  obtain ⟨-, hlast⟩ := F.hi_cut b hcl.2
  have hne₀ : y ≠ F.cut (σ b) 0 b := fun he ↦ hnot (F.mem_cutSet.2 ⟨0, hpos, he.symm⟩)
  have hne₁ : y ≠ F.cut (σ b) (F.ncut (σ b) - 1) b := fun he ↦
    hnot (F.mem_cutSet.2 ⟨_, Nat.sub_lt hpos one_pos, he.symm⟩)
  have hlt₀ : F.cut (σ b) 0 b < y := lt_of_le_of_ne (h₀ ▸ F.lo_le_of_mem hy) hne₀.symm
  have hlt₁ : y < F.cut (σ b) (F.ncut (σ b) - 1) b :=
    lt_of_le_of_ne (hlast ▸ F.le_hi_of_mem hy) hne₁
  constructor
  · unfold below
    exact Finset.card_pos.2 ⟨0, by simp [hpos, hlt₀]⟩
  · have hsub : (Finset.range (F.ncut (σ b))).filter (fun j ↦ F.cut (σ b) j b < y) ⊆
        Finset.range (F.ncut (σ b) - 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      by_contra h'
      have : j = F.ncut (σ b) - 1 := by omega
      rw [this] at hj
      exact lt_irrefl _ (hj.2.trans hlt₁)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold below
    omega

/-! ### Strata of a bundle are strata of its compactification -/

lemma compact_cut_apply (s : S) (k : ℕ) (b : B) : F.compact.cut s k b =
    if k < F.loNew s then F.lo b
    else if k < F.loNew s + F.ncut s then F.cut s (k - F.loNew s) b else F.hi b := rfl

lemma lo_lt_of_loNew {b : B} {y : ℝ} (hy : y ∈ F.supp b) (h : 0 < F.loNew (σ b)) :
    F.lo b < y := by
  rcases hy.1 with h' | ⟨h', -⟩
  · exact h'
  · simp [loNew, h'] at h

lemma lt_hi_of_hiNew {b : B} {y : ℝ} (hy : y ∈ F.supp b) (h : 0 < F.hiNew (σ b)) :
    y < F.hi b := by
  rcases hy.2 with h' | ⟨h', -⟩
  · exact h'
  · simp [hiNew, h'] at h

lemma compact_below {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    F.compact.below b y = F.below b y + F.loNew (σ b) := by
  have ha := F.loNew_le (σ b)
  have he := F.hiNew_le (σ b)
  have key : (Finset.range (F.compact.ncut (σ b))).filter (fun k ↦ F.compact.cut (σ b) k b < y) =
      Finset.range (F.loNew (σ b)) ∪ ((Finset.range (F.ncut (σ b))).filter
        (fun i ↦ F.cut (σ b) i b < y)).map (addLeftEmbedding (F.loNew (σ b))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map,
      addLeftEmbedding_apply, compact_ncut]
    rw [compact_cut_apply]
    by_cases h₁ : k < F.loNew (σ b)
    · simp only [h₁, ↓reduceIte, true_or, iff_true]
      exact ⟨by omega, lo_lt_of_loNew hy (by omega)⟩
    by_cases h₂ : k < F.loNew (σ b) + F.ncut (σ b)
    · simp only [h₁, h₂, ↓reduceIte, false_or]
      constructor
      · rintro ⟨-, h⟩; exact ⟨k - F.loNew (σ b), ⟨by omega, h⟩, by omega⟩
      · rintro ⟨i, ⟨hi, h⟩, rfl⟩
        exact ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩
    · simp only [h₁, h₂, ↓reduceIte, false_or]
      constructor
      · rintro ⟨hk, h⟩
        exact absurd h (not_lt.2 (lt_hi_of_hiNew hy (by omega)).le)
      · rintro ⟨i, ⟨hi, -⟩, rfl⟩
        omega
  unfold below
  rw [key, Finset.card_union_of_disjoint, Finset.card_range, Finset.card_map, add_comm]
  rw [Finset.disjoint_left]
  intro k hk hk'
  simp only [Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at hk hk'
  obtain ⟨i, -, rfl⟩ := hk'
  omega

lemma mem_compact_cutSet {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    y ∈ F.compact.cutSet b ↔ y ∈ F.cutSet b := by
  rw [F.compact.mem_cutSet, F.mem_cutSet]
  constructor
  · rintro ⟨k, hk, hky⟩
    rw [compact_ncut] at hk
    rw [compact_cut_apply] at hky
    by_cases h₁ : k < F.loNew (σ b)
    · simp only [h₁, ite_true] at hky
      exact absurd hky (lo_lt_of_loNew hy (by omega)).ne
    by_cases h₂ : k < F.loNew (σ b) + F.ncut (σ b)
    · simp only [h₁, h₂, ite_true, ite_false] at hky
      exact ⟨_, by omega, hky⟩
    · simp only [h₁, h₂, ite_false] at hky
      exact absurd hky.symm (lt_hi_of_hiNew hy (by omega)).ne
  · rintro ⟨i, hi, hiy⟩
    refine ⟨F.loNew (σ b) + i, by rw [compact_ncut]; omega, ?_⟩
    rw [F.compact_cut_old hi]; exact hiy

lemma total_subset_compact : F.total ⊆ F.compact.total := fun _ hp ↦
  F.mem_total_compact.2 ⟨F.lo_le_of_mem hp, F.le_hi_of_mem hp⟩

lemma compact_tot (q : F.total) :
    F.compact.tot ⟨q.1, total_subset_compact q.2⟩ = F.shift (F.tot q) := by
  simp only [tot, shift, height, compact_below q.2, mem_compact_cutSet q.2]
  congr 1
  ring

lemma height_le (q : F.total) : F.height q.1.1 q.1.2 ≤ 2 * F.ncut (σ q.1.1) := by
  have hb : F.below q.1.1 q.1.2 ≤ F.ncut (σ q.1.1) := by
    unfold below
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  by_cases hc : q.1.2 ∈ F.cutSet q.1.1
  · obtain ⟨i, hi, hiy⟩ := F.mem_cutSet.1 hc
    rw [← hiy, (F.height_eq_odd_iff (i := i)).2 ⟨hi, rfl⟩]
    omega
  · rw [F.height_even_of_notMem hc]; omega

/-- **The strata of a family are strata of its compactification.** -/
theorem image_tot_eq_image_compact {t : S × ℕ} (ht : (F.tot ⁻¹' {t}).Nonempty) :
    ((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t}) =
      ((↑) : F.compact.total → B × ℝ) '' (F.compact.tot ⁻¹' {F.shift t}) := by
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨⟨q.1, total_subset_compact q.2⟩, ?_, rfl⟩
    have hq' : F.tot q = t := hq
    show F.compact.tot _ = _
    rw [compact_tot, hq']
  · rintro _ ⟨q, hq, rfl⟩
    have hq' : F.compact.tot q = F.shift t := hq
    have hσ : σ q.1.1 = t.1 := congrArg Prod.fst hq'
    have hh : F.compact.height q.1.1 q.1.2 = t.2 + 2 * F.loNew t.1 := congrArg Prod.snd hq'
    obtain ⟨q₀, hq₀⟩ := ht
    have hq₀' : F.tot q₀ = t := hq₀
    have hσ₀ : σ q₀.1.1 = t.1 := congrArg Prod.fst hq₀'
    have ht₂ : t.2 ≤ 2 * F.ncut t.1 := by
      have := height_le q₀
      rw [hσ₀] at this
      have h' : F.height q₀.1.1 q₀.1.2 = t.2 := congrArg Prod.snd hq₀'
      omega
    obtain ⟨h₁, h₂⟩ := F.mem_total_compact.1 q.2
    have hmem : q.1 ∈ F.total := by
      refine mem_supp_iff'.2 ⟨⟨h₁, h₂⟩, fun he ↦ ?_, fun he ↦ ?_⟩
      · by_contra hc
        have ha : F.loNew (σ q.1.1) = 1 := by simp [loNew, hc]
        have := (F.compact.tot_eq_sing_iff (i := 0)).2 ⟨rfl, (F.compact.lo_cut q.1.1 trivial).1,
          he.trans (F.compact.lo_cut q.1.1 trivial).2.symm⟩
        have := congrArg Prod.snd (hq'.symm.trans this)
        simp only [shift] at this
        rw [hσ] at ha
        omega
      · by_contra hc
        have he1 : F.hiNew (σ q.1.1) = 1 := by simp [hiNew, hc]
        have hpos := (F.compact.hi_cut q.1.1 trivial).1
        have := (F.compact.tot_eq_sing_iff (i := F.compact.ncut (σ q.1.1) - 1)).2
          ⟨rfl, Nat.sub_lt hpos one_pos, he.trans (F.compact.hi_cut q.1.1 trivial).2.symm⟩
        have := congrArg Prod.snd (hq'.symm.trans this)
        simp only [shift, compact_ncut] at this
        rw [hσ] at this he1
        have := F.loNew_le t.1
        omega
    refine ⟨⟨q.1, hmem⟩, ?_, rfl⟩
    have hc := compact_tot ⟨q.1, hmem⟩
    have : F.shift (F.tot ⟨q.1, hmem⟩) = F.shift t := hc.symm.trans hq'
    simp only [shift, Prod.mk.injEq] at this
    show F.tot _ = t
    refine Prod.ext this.1 ?_
    have h1 := this.1
    have h2 := this.2
    simp only [tot] at h1 h2 ⊢
    rw [h1] at h2
    omega

variable [T2Space B]

/-- **A cut sheet over a regular cell is a regular cell**: the graph of the extended section over
the closed cell is its closure. -/
theorem isRegularCell_sing (hL : F.HasSingularLimits) {r : S} {i : ℕ} (hi : i < F.ncut r)
    (hr : IsRegularCell (σ ⁻¹' {r})) :
    IsRegularCell (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {(r, 2 * i + 1)})) := by
  obtain ⟨m, f, hf, hinj, hrange, hball⟩ := hr
  have hfcl : ∀ x, f x ∈ closure (σ ⁻¹' {r}) := fun x ↦ hrange ▸ mem_range_self x
  have hext : Continuous fun x ↦ F.extendCut r i (f x) :=
    (hL.continuousOn_extendCut hi).comp_continuous hf hfcl
  rw [F.image_sheet hi]
  refine isRegularCell_of (fun x ↦ (f x, F.extendCut r i (f x))) (hf.prodMk hext)
    (fun x y h ↦ hinj (congrArg Prod.fst h)) ?_ fun x ↦ ?_
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨x, hx⟩ : b ∈ range f := hrange ▸ subset_closure hb
    refine ⟨x, ?_⟩
    simp only [hx]
    rw [extendCut_eq_cut_of_continuousOn hi hb]
  · rw [← hball x]
    constructor
    · rintro ⟨b, hb, e⟩
      have : b = f x := congrArg Prod.fst e
      rw [← this]; exact hb
    · intro hx
      exact ⟨f x, hx, Prod.ext rfl (extendCut_eq_cut_of_continuousOn hi hx).symm⟩

/-- **An interval sheet over a regular cell is a regular cell**: the region between the extended
sections of its two bounding cuts over the closed cell is a closed disk (DD Obs 4.1.65). -/
theorem isRegularCell_reg (hL : F.HasSingularLimits) {r : S} {i : ℕ} (hi₁ : 1 ≤ i)
    (hin : i < F.ncut r) (hr : IsRegularCell (σ ⁻¹' {r})) :
    IsRegularCell (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {(r, 2 * i)})) := by
  obtain ⟨m, f, hf, hinj, hrange, hball⟩ := hr
  have hfcl : ∀ x, f x ∈ closure (σ ⁻¹' {r}) := fun x ↦ hrange ▸ mem_range_self x
  have hi₀ : i - 1 < F.ncut r := by omega
  set lo' := ballExt fun x ↦ F.extendCut r (i - 1) (f x)
  set hi' := ballExt fun x ↦ F.extendCut r i (f x)
  have hlo' := continuousOn_ballExt ((hL.continuousOn_extendCut hi₀).comp_continuous hf hfcl)
  have hhi' := continuousOn_ballExt ((hL.continuousOn_extendCut hin).comp_continuous hf hfcl)
  have hlo'x : ∀ x : closedBall (0 : 𝔼 m) 1, lo' x = F.extendCut r (i - 1) (f x) :=
    fun x ↦ ballExt_of_mem _ x.2
  have hhi'x : ∀ x : closedBall (0 : 𝔼 m) 1, hi' x = F.extendCut r i (f x) :=
    fun x ↦ ballExt_of_mem _ x.2
  -- on the open cell the extensions are the cuts
  have hcutx : ∀ x : closedBall (0 : 𝔼 m) 1, (x : 𝔼 m) ∈ ball 0 1 →
      lo' x = F.cut r (i - 1) (f x) ∧ hi' x = F.cut r i (f x) := by
    intro x hx
    have hx' : σ (f x) = r := (hball x).2 hx
    exact ⟨(hlo'x x).trans (extendCut_eq_cut_of_continuousOn hi₀ hx'),
      (hhi'x x).trans (extendCut_eq_cut_of_continuousOn hin hx')⟩
  have hle : ∀ x : 𝔼 m, ‖x‖ ≤ 1 → lo' x ≤ hi' x := by
    intro x hx
    have hx' : x ∈ closedBall (0 : 𝔼 m) 1 := mem_closedBall_zero_iff.2 hx
    rw [hlo'x ⟨x, hx'⟩, hhi'x ⟨x, hx'⟩]
    exact hL.extendCut_le (by omega) hin (hfcl _)
  have hlt : ∀ x : 𝔼 m, ‖x‖ < 1 → lo' x < hi' x := by
    intro x hx
    have hx' : x ∈ ball (0 : 𝔼 m) 1 := mem_ball_zero_iff.2 hx
    obtain ⟨h₁, h₂⟩ := hcutx ⟨x, ball_subset_closedBall hx'⟩ hx'
    rw [h₁, h₂]
    have hσ : σ (f ⟨x, ball_subset_closedBall hx'⟩) = r := (hball _).2 hx'
    have := F.cut_lt (f ⟨x, ball_subset_closedBall hx'⟩) (i := i - 1) (j := i) (by omega)
      (hσ ▸ hin)
    rwa [hσ] at this
  obtain ⟨e, he⟩ := exists_homeomorph_between hlo' hhi' hle hlt
  -- the characteristic map
  set g : closedBall (0 : 𝔼 (m + 1)) 1 → B × ℝ := fun z ↦
    (f ⟨(e.symm z : (𝔼 m) × ℝ).1, (e.symm z).2.1⟩, (e.symm z : (𝔼 m) × ℝ).2)
  have hg : Continuous g := by
    have h₀ : Continuous fun z ↦ (e.symm z : (𝔼 m) × ℝ) := continuous_subtypeVal.comp e.symm.continuous
    exact (hf.comp ((continuous_fst.comp h₀).subtype_mk _)).prodMk (continuous_snd.comp h₀)
  rw [image_reg_sheet hi₁ hin]
  refine isRegularCell_of g hg (fun z z' h ↦ ?_) ?_ fun z ↦ ?_
  · have h₁ := hinj (congrArg Prod.fst h)
    have h₂ := congrArg Prod.snd h
    have h₁' := congrArg Subtype.val h₁
    exact e.symm.injective (Subtype.ext (Prod.ext h₁' h₂))
  · rintro ⟨b, y⟩ ⟨hb, h₁, h₂⟩
    obtain ⟨x, hx⟩ : b ∈ range f := hrange ▸ subset_closure (show b ∈ σ ⁻¹' {r} from hb)
    have hxb : (x : 𝔼 m) ∈ ball 0 1 := (hball x).1 (by rw [hx]; exact hb)
    obtain ⟨hc₁, hc₂⟩ := hcutx x hxb
    have hp : ((x : 𝔼 m), y) ∈ between (closedBall 0 1) lo' hi' :=
      ⟨x.2, by rw [hc₁, hx]; exact h₁.le, by rw [hc₂, hx]; exact h₂.le⟩
    refine ⟨e ⟨_, hp⟩, ?_⟩
    simp only [g, Homeomorph.symm_apply_apply]
    rw [← hx]
  · set p := e.symm z
    have hez : (e p : 𝔼 (m + 1)) = z := by simp [p]
    rw [← hez, he p]
    set x : closedBall (0 : 𝔼 m) 1 := ⟨(p : (𝔼 m) × ℝ).1, p.2.1⟩
    show (σ (f x) = r ∧ F.cut r (i - 1) (f x) < (p : (𝔼 m) × ℝ).2 ∧
      (p : (𝔼 m) × ℝ).2 < F.cut r i (f x)) ↔ _
    constructor
    · rintro ⟨hσ, h₁, h₂⟩
      have hxb : (x : 𝔼 m) ∈ ball 0 1 := (hball x).1 hσ
      obtain ⟨hc₁, hc₂⟩ := hcutx x hxb
      exact ⟨mem_ball_zero_iff.1 hxb, lt_of_eq_of_lt hc₁ h₁, lt_of_lt_of_eq h₂ hc₂.symm⟩
    · rintro ⟨hn, h₁, h₂⟩
      have hxb : (x : 𝔼 m) ∈ ball 0 1 := mem_ball_zero_iff.2 hn
      obtain ⟨hc₁, hc₂⟩ := hcutx x hxb
      exact ⟨(hball x).2 hxb, lt_of_eq_of_lt hc₁.symm h₁, lt_of_lt_of_eq h₂ hc₂⟩

/-- **Cellularity lifts, closed case** (DD Lemma 4.1.64; arXiv Prop 4.43): over a base whose
strata are regular cells, every stratum of a closed 1-mesh bundle is a regular cell. -/
theorem IsClosedBundle.isRegularCell (hF : F.IsClosedBundle)
    (hB : ∀ r, (σ ⁻¹' {r}).Nonempty → IsRegularCell (σ ⁻¹' {r})) {t : S × ℕ}
    (ht : (F.tot ⁻¹' {t}).Nonempty) :
    IsRegularCell (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t})) := by
  have hL := hF.hasSingularLimits
  obtain ⟨q, hq⟩ := ht
  have hq' : F.tot q = t := hq
  have hr : IsRegularCell (σ ⁻¹' {t.1}) := hB _ ⟨q.1.1, by rw [← hq']; rfl⟩
  by_cases hc : q.1.2 ∈ F.cutSet q.1.1
  · obtain ⟨i, hi, hiy⟩ := F.mem_cutSet.1 hc
    have : t = (t.1, 2 * i + 1) := by
      rw [← hq']
      exact (F.tot_eq_sing_iff.2 ⟨rfl, hi, hiy.symm⟩)
    rw [this]
    rw [this] at hr
    exact isRegularCell_sing hL (by rw [← hq']; exact hi) hr
  · obtain ⟨h₁, h₂⟩ := below_bounds_of_closed (hF.2 q.1.1) q.2 hc
    have : t = (t.1, 2 * F.below q.1.1 q.1.2) := by
      rw [← hq']
      exact Prod.ext rfl (F.height_even_of_notMem hc)
    rw [this]
    rw [this] at hr
    exact isRegularCell_reg hL h₁ (by rw [← hq']; exact h₂) hr

/-- **Cellularity lifts, with singular limits** (DD Lemma 4.1.64 for bundles with singular
limits, in particular open bundles with singular limits; arXiv Prop 4.43): over a base whose
strata are regular cells, every stratum of a 1-mesh bundle with singular limits is a regular cell,
and it is a stratum of the compactification. -/
theorem IsBundle.isRegularCell (hF : F.IsBundle) (hL : F.HasSingularLimits)
    (hB : ∀ r, (σ ⁻¹' {r}).Nonempty → IsRegularCell (σ ⁻¹' {r})) {t : S × ℕ}
    (ht : (F.tot ⁻¹' {t}).Nonempty) :
    IsRegularCell (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t})) := by
  rw [image_tot_eq_image_compact ht]
  refine (hF.compact hL).1.isRegularCell hB ?_
  obtain ⟨q, hq⟩ := ht
  exact ⟨⟨q.1, total_subset_compact q.2⟩, by
    show F.compact.tot _ = _
    rw [compact_tot]; exact congrArg F.shift hq⟩

end MeshFamily

end FCT.Mesh
