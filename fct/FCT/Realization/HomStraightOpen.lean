module

public import FCT.Realization.HomStraight

/-!
# Straightening maps out of open and mixed mesh towers

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Term 4.17 and Term 4.59
(mesh degeneracies, with the interval-strata clause), Constr 4.92 (the interpolation of cuts),
Rmk 4.101 and Prop 4.82, for sources that need not be closed.

FCT/Realization/HomStraight.lean straightens maps out of closed bundles over bases with (full)
cellular models. Here the source `F` is any 1-mesh bundle with singular limits over a base with a
**partial** cellular model, as the stages of open and mixed meshes are, and the target `F'` any
1-mesh bundle.

* The cuts of the source are those of its fibrewise compactification `F.compact`, a closed bundle.
  A map `d` surjective on fibres extends to the new ends (`MeshFamily.imHtE`): an open lower end
  goes to the lower bound of the target fibre, an open upper end to the upper bound. The extension
  is continuous on the compactified total space (`MeshFamily.continuousOn_imHtE`), by monotonicity
  in the fibres and continuity at interior points.
* The images of the cuts need not be bounded over the open dual cells of the base, so they are
  normalized fibrewise by `MeshFamily.nrm` (as in `MeshFamily.transportFamP`):
  `MeshFamily.straightPairP` is the cut pair, and the straightened fibre map is the normalized
  interpolation read back by `MeshFamily.dnm`.
* **`MeshFamily.straightP`**, with **`MeshFamily.exists_straightP_eq`** (every point goes to the
  image under `d` of a point of its stratum), **`MeshFamily.tot_straightP`**,
  `MeshFamily.isSingular_straightP`, **`MeshFamily.fibSurj_straightP`**,
  **`MeshFamily.intvStrict_straightP`** and `MeshFamily.isStrictDegeneracy_straightP`.
* Towers: **`MeshTower.Hom.exists_straightP`** (bundle towers with singular limits and partial
  cellular models of their bases, into bundle towers with singular limits; every stage is
  transported by `MeshFamily.Hom.transportO`, then straightened) and
  **`MeshTower.Hom.exists_isStrictDegeneracy_sameLab_part`**.
* `n`-meshes: fullness on mesh degeneracies in DD's sense, open
  (**`NMesh.exists_isStrictDegeneracy_etrs_open`**) and mixed
  (**`NMesh.exists_isStrictDegeneracy_etrs_of_regEndsMono`**); the fibres of `ETrs` on them are
  nonempty and contractible (**`NMesh.contractibleSpace_strictDegMshFib_open_full`**,
  **`NMesh.contractibleSpace_strictDegMshFib_mixed_full`**,
  `NMesh.contractibleSpace_strictDegMshFib_full_of_allRegEndsMono`), and the packaging:
  **`meshStrictDegWeakEquivOpen`**, **`meshStrictDegWeakEquivMixed`**,
  `meshStrictDegWeakEquivMixedMono` and `meshStrictDegWeakEquivOne`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

namespace MeshFamily

universe u v w

/-! ### Extending maps surjective on fibres to the compactification -/

section Ext

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} {b : StratMap τ τ'} (d : Hom F F' b)

lemma mem_supp_of_Ioo {G : MeshFamily τ'} {x : X'} {y : ℝ} (h₁ : G.lo x < y) (h₂ : y < G.hi x) :
    y ∈ G.supp x :=
  ⟨Or.inl h₁, Or.inl h₂⟩

/-- A lower bound in the fibre is a closed end, the first cut. -/
lemma height_of_eq_lo {G : MeshFamily τ'} {x : X'} {y : ℝ} (hy : y ∈ G.supp x)
    (he : y = G.lo x) : G.height x y = 2 * 0 + 1 := by
  have hc : G.loClosed (τ' x) := by
    rcases hy.1 with h | ⟨h, -⟩
    · exact absurd he.symm h.ne
    · exact h
  obtain ⟨hpos, hcut⟩ := G.lo_cut x hc
  exact G.height_eq_odd_iff.2 ⟨hpos, by rw [hcut, he]⟩

lemma height_of_eq_hi {G : MeshFamily τ'} {x : X'} {y : ℝ} (hy : y ∈ G.supp x)
    (he : y = G.hi x) : G.height x y = 2 * (G.ncut (τ' x) - 1) + 1 := by
  have hc : G.hiClosed (τ' x) := by
    rcases hy.2 with h | ⟨h, -⟩
    · exact absurd he h.ne
    · exact h
  obtain ⟨hpos, hcut⟩ := G.hi_cut x hc
  exact G.height_eq_odd_iff.2 ⟨by omega, by rw [hcut, he]⟩

/-- Points of a fibre at the lower bound are singular. -/
lemma isSing_of_eq_lo {G : MeshFamily τ'} (q : G.total) (he : q.1.2 = G.lo q.1.1) :
    G.IsSing (G.tot q) :=
  (G.isSing_tot_iff_odd q).2 (by
    change G.height q.1.1 q.1.2 % 2 = 1
    rw [height_of_eq_lo q.2 he])

lemma isSing_of_eq_hi {G : MeshFamily τ'} (q : G.total) (he : q.1.2 = G.hi q.1.1) :
    G.IsSing (G.tot q) :=
  (G.isSing_tot_iff_odd q).2 (by
    change G.height q.1.1 q.1.2 % 2 = 1
    rw [height_of_eq_hi q.2 he]; omega)

variable (hS : d.FibSurj)

include hS in
/-- Below every value above the lower bound of the target fibre there is an image. -/
lemma exists_im_lt_of_lo_lt (x : X) {c : ℝ} (hc : F'.lo (b.toFun x) < c) :
    ∃ p : F.total, p.1.1 = x ∧ (d.toFun p).1.2 < c := by
  have ht : ∃ t ∈ F'.supp (b.toFun x), t < c := by
    rcases (F'.lo_le_hi (b.toFun x)).lt_or_eq with hlt | heq
    · refine ⟨(F'.lo (b.toFun x) + min c (F'.hi (b.toFun x))) / 2, mem_supp_of_Ioo ?_ ?_, ?_⟩
      · have := lt_min hc hlt; linarith
      · have := min_le_right c (F'.hi (b.toFun x)); linarith
      · have := min_le_left c (F'.hi (b.toFun x)); linarith
    · obtain ⟨h₁, h₂⟩ := F'.closed_of_eq _ heq
      exact ⟨F'.lo (b.toFun x), ⟨Or.inr ⟨h₁, rfl⟩, Or.inr ⟨h₂, heq⟩⟩, hc⟩
  obtain ⟨t, ht, htc⟩ := ht
  obtain ⟨p, hp, hpq⟩ := hS x ⟨(b.toFun x, t), ht⟩ rfl
  exact ⟨p, hp, by rw [hpq]; exact htc⟩

include hS in
lemma exists_im_gt_of_lt_hi (x : X) {c : ℝ} (hc : c < F'.hi (b.toFun x)) :
    ∃ p : F.total, p.1.1 = x ∧ c < (d.toFun p).1.2 := by
  have ht : ∃ t ∈ F'.supp (b.toFun x), c < t := by
    rcases (F'.lo_le_hi (b.toFun x)).lt_or_eq with hlt | heq
    · refine ⟨(max c (F'.lo (b.toFun x)) + F'.hi (b.toFun x)) / 2, mem_supp_of_Ioo ?_ ?_, ?_⟩
      · have := le_max_right c (F'.lo (b.toFun x)); linarith
      · have := max_lt hc hlt; linarith
      · have := le_max_left c (F'.lo (b.toFun x)); linarith
    · obtain ⟨h₁, h₂⟩ := F'.closed_of_eq _ heq
      exact ⟨F'.hi (b.toFun x), ⟨Or.inr ⟨h₁, heq.symm⟩, Or.inr ⟨h₂, rfl⟩⟩, hc⟩
  obtain ⟨t, ht, htc⟩ := ht
  obtain ⟨p, hp, hpq⟩ := hS x ⟨(b.toFun x, t), ht⟩ rfl
  exact ⟨p, hp, by rw [hpq]; exact htc⟩

omit hS

open Classical in
/-- The height of the image under `d` of a point of the compactified total space: the image on
the total space, the bounds of the target fibre at the new ends. -/
def imHtE (q : X × ℝ) : ℝ :=
  if h : q ∈ F.total then (d.toFun ⟨q, h⟩).1.2
  else if q.2 ≤ F.lo q.1 then F'.lo (b.toFun q.1) else F'.hi (b.toFun q.1)

lemma imHtE_of_mem {q : X × ℝ} (h : q ∈ F.total) : imHtE d q = (d.toFun ⟨q, h⟩).1.2 := by
  simp [imHtE, h]

lemma imHtE_eq_imHt {q : X × ℝ} (h : q ∈ F.total) : imHtE d q = imHt d q := by
  rw [imHtE_of_mem d h, imHt_of_mem d h]

include hS in
/-- **The extension sends the lower bound to the lower bound.** -/
lemma imHtE_lo (x : X) : imHtE d (x, F.lo x) = F'.lo (b.toFun x) := by
  by_cases h : (x, F.lo x) ∈ F.total
  · rw [imHtE_of_mem d h]
    refine le_antisymm ?_ (F'.lo_le_of_mem (im_mem d ⟨_, h⟩))
    by_contra hlt
    push Not at hlt
    obtain ⟨p, hp, hpc⟩ := exists_im_lt_of_lo_lt d hS x hlt
    have hpx : p.1.2 ∈ F.supp x := hp ▸ p.2
    have := d.mono ⟨_, h⟩ p hp.symm (F.lo_le_of_mem hpx)
    linarith
  · simp [imHtE, h]

include hS in
lemma imHtE_hi (x : X) : imHtE d (x, F.hi x) = F'.hi (b.toFun x) := by
  by_cases h : (x, F.hi x) ∈ F.total
  · rw [imHtE_of_mem d h]
    refine le_antisymm (F'.le_hi_of_mem (im_mem d ⟨_, h⟩)) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨p, hp, hpc⟩ := exists_im_gt_of_lt_hi d hS x hlt
    have hpx : p.1.2 ∈ F.supp x := hp ▸ p.2
    have := d.mono p ⟨_, h⟩ hp (F.le_hi_of_mem hpx)
    linarith
  · have hne : ¬ F.hi x ≤ F.lo x := fun hle ↦ h (by
      have heq : F.lo x = F.hi x := le_antisymm (F.lo_le_hi x) hle
      obtain ⟨h₁, h₂⟩ := F.closed_of_eq x heq
      exact ⟨Or.inr ⟨h₁, heq.symm⟩, Or.inr ⟨h₂, rfl⟩⟩)
    simp [imHtE, h, hne]

/-- A point of the compactification off the total space is at a bound. -/
lemma eq_lo_or_eq_hi {q : X × ℝ} (hq : q ∈ F.compact.total) (h : q ∉ F.total) :
    q.2 = F.lo q.1 ∨ q.2 = F.hi q.1 := by
  rw [mem_total_compact] at hq
  by_contra hne
  push Not at hne
  exact h (mem_supp_of_Ioo (lt_of_le_of_ne hq.1 hne.1.symm) (lt_of_le_of_ne hq.2 hne.2))

lemma mem_total_of_Ioo {q : X × ℝ} (h₁ : F.lo q.1 < q.2) (h₂ : q.2 < F.hi q.1) : q ∈ F.total :=
  mem_supp_of_Ioo h₁ h₂

include hS in
/-- The extension lands in the closed target fibre. -/
lemma imHtE_mem {q : X × ℝ} (hq : q ∈ F.compact.total) :
    F'.lo (b.toFun q.1) ≤ imHtE d q ∧ imHtE d q ≤ F'.hi (b.toFun q.1) := by
  by_cases h : q ∈ F.total
  · rw [imHtE_of_mem d h]
    exact ⟨F'.lo_le_of_mem (im_mem d ⟨q, h⟩), F'.le_hi_of_mem (im_mem d ⟨q, h⟩)⟩
  · obtain ⟨x, y⟩ := q
    rcases eq_lo_or_eq_hi hq h with he | he
    · change y = F.lo x at he
      rw [he, imHtE_lo d hS]; exact ⟨le_rfl, F'.lo_le_hi _⟩
    · change y = F.hi x at he
      rw [he, imHtE_hi d hS]; exact ⟨F'.lo_le_hi _, le_rfl⟩

include hS in
/-- **The extension is monotone on fibres.** -/
lemma imHtE_mono {x : X} {y y' : ℝ} (hy : (x, y) ∈ F.compact.total)
    (hy' : (x, y') ∈ F.compact.total) (h : y ≤ y') : imHtE d (x, y) ≤ imHtE d (x, y') := by
  have hy₀ := (F.mem_total_compact.1 hy)
  have hy₀' := (F.mem_total_compact.1 hy')
  change F.lo x ≤ y ∧ y ≤ F.hi x at hy₀
  change F.lo x ≤ y' ∧ y' ≤ F.hi x at hy₀'
  rcases hy₀.1.lt_or_eq with h₁ | h₁
  · rcases hy₀'.2.lt_or_eq with h₂ | h₂
    · have hm : (x, y) ∈ F.total := mem_total_of_Ioo h₁ (h.trans_lt h₂)
      have hm' : (x, y') ∈ F.total := mem_total_of_Ioo (h₁.trans_le h) h₂
      rw [imHtE_of_mem d hm, imHtE_of_mem d hm']
      exact d.mono ⟨_, hm⟩ ⟨_, hm'⟩ rfl h
    · rw [h₂, imHtE_hi d hS]
      exact (imHtE_mem d hS hy).2
  · rw [← h₁, imHtE_lo d hS]
    exact (imHtE_mem d hS hy').1

variable (hF : F.IsBundle) (hF' : F'.IsBundle)

include hF in
/-- The total space contains a neighbourhood of every point strictly between the bounds. -/
lemma total_mem_nhds {q : X × ℝ} (h₁ : F.lo q.1 < q.2) (h₂ : q.2 < F.hi q.1) :
    F.total ∈ 𝓝 q := by
  have hU : IsOpen {p : X × ℝ | F.lo p.1 < p.2 ∧ p.2 < F.hi p.1} :=
    (isOpen_lt (hF.continuous_lo.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (hF.continuous_hi.comp continuous_fst))
  exact Filter.mem_of_superset (hU.mem_nhds ⟨h₁, h₂⟩) fun p hp ↦ mem_total_of_Ioo hp.1 hp.2

include hF in
/-- Strictly between the bounds the extension is continuous. -/
lemma continuousAt_imHtE {q : X × ℝ} (h₁ : F.lo q.1 < q.2) (h₂ : q.2 < F.hi q.1) :
    ContinuousAt (imHtE d) q := by
  have hn := total_mem_nhds hF h₁ h₂
  have hc : ContinuousAt (imHt d) q :=
    ((continuousOn_imHt d) q (mem_of_mem_nhds hn)).continuousAt hn
  exact hc.congr (Filter.mem_of_superset hn fun p hp ↦ (imHtE_eq_imHt d hp).symm)

include hS in
/-- Above every point of a fibre below the upper bound there are points of the open fibre where
the extension is below any value above it. -/
lemma exists_imHtE_above {x : X} {y : ℝ} (hy : (x, y) ∈ F.compact.total) (hyh : y < F.hi x) {c : ℝ}
    (hc : imHtE d (x, y) < c) :
    ∃ y₁, y < y₁ ∧ F.lo x < y₁ ∧ y₁ < F.hi x ∧ imHtE d (x, y₁) < c := by
  have hy₀ := (F.mem_total_compact.1 hy)
  change F.lo x ≤ y ∧ y ≤ F.hi x at hy₀
  by_cases hm : (x, y) ∈ F.total
  · -- continuity of the map along the fibre
    have hcw : ContinuousWithinAt (imHt d) F.total (x, y) := continuousOn_imHt d _ hm
    have hT : Tendsto (fun s : ℝ ↦ (x, s)) (𝓝[Ioo y (F.hi x)] y) (𝓝[F.total] (x, y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.prodMk_right x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
          mem_total_of_Ioo (hy₀.1.trans_lt hs.1) hs.2)
    have h₁ := (hcw.tendsto.comp hT).eventually (gt_mem_nhds (show imHt d (x, y) < c by
      rwa [← imHtE_eq_imHt d hm]))
    have : (𝓝[Ioo y (F.hi x)] y).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hyh.ne]
      exact ⟨le_rfl, hyh.le⟩
    obtain ⟨s, hs₁, hs₂⟩ := (h₁.and self_mem_nhdsWithin).exists
    have hsm : (x, s) ∈ F.total := mem_total_of_Ioo (hy₀.1.trans_lt hs₂.1) hs₂.2
    refine ⟨s, hs₂.1, hy₀.1.trans_lt hs₂.1, hs₂.2, ?_⟩
    rw [imHtE_eq_imHt d hsm]
    exact hs₁
  · -- an open lower end
    have hyl : y = F.lo x := by
      rcases eq_lo_or_eq_hi hy hm with h | h
      · exact h
      · exact absurd h hyh.ne
    subst hyl
    rw [imHtE_lo d hS] at hc
    obtain ⟨p, hp, hpc⟩ := exists_im_lt_of_lo_lt d hS x hc
    obtain ⟨⟨x', s⟩, hps⟩ := p
    change x' = x at hp
    subst hp
    have hsl : F.lo x' < s := lt_of_le_of_ne (F.lo_le_of_mem hps) fun he ↦ hm (he ▸ hps)
    have hsh : s ≤ F.hi x' := F.le_hi_of_mem hps
    set y₁ := (F.lo x' + s) / 2
    have h₁ : F.lo x' < y₁ := by simp only [y₁]; linarith
    have h₂ : y₁ < s := by simp only [y₁]; linarith
    refine ⟨y₁, h₁, h₁, h₂.trans_le hsh, ?_⟩
    have hm₁ : (x', y₁) ∈ F.total := mem_total_of_Ioo h₁ (h₂.trans_le hsh)
    rw [imHtE_of_mem d hm₁]
    exact (d.mono ⟨_, hm₁⟩ ⟨_, hps⟩ rfl h₂.le).trans_lt hpc

include hS in
lemma exists_imHtE_below {x : X} {y : ℝ} (hy : (x, y) ∈ F.compact.total) (hyl : F.lo x < y) {c : ℝ}
    (hc : c < imHtE d (x, y)) :
    ∃ y₁, y₁ < y ∧ F.lo x < y₁ ∧ y₁ < F.hi x ∧ c < imHtE d (x, y₁) := by
  have hy₀ := (F.mem_total_compact.1 hy)
  change F.lo x ≤ y ∧ y ≤ F.hi x at hy₀
  by_cases hm : (x, y) ∈ F.total
  · have hcw : ContinuousWithinAt (imHt d) F.total (x, y) := continuousOn_imHt d _ hm
    have hT : Tendsto (fun s : ℝ ↦ (x, s)) (𝓝[Ioo (F.lo x) y] y) (𝓝[F.total] (x, y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.prodMk_right x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
          mem_total_of_Ioo hs.1 (hs.2.trans_le hy₀.2))
    have h₁ := (hcw.tendsto.comp hT).eventually (lt_mem_nhds (show c < imHt d (x, y) by
      rwa [← imHtE_eq_imHt d hm]))
    have : (𝓝[Ioo (F.lo x) y] y).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hyl.ne]
      exact ⟨hyl.le, le_rfl⟩
    obtain ⟨s, hs₁, hs₂⟩ := (h₁.and self_mem_nhdsWithin).exists
    have hsm : (x, s) ∈ F.total := mem_total_of_Ioo hs₂.1 (hs₂.2.trans_le hy₀.2)
    refine ⟨s, hs₂.2, hs₂.1, hs₂.2.trans_le hy₀.2, ?_⟩
    rw [imHtE_eq_imHt d hsm]
    exact hs₁
  · have hyh : y = F.hi x := by
      rcases eq_lo_or_eq_hi hy hm with h | h
      · exact absurd h hyl.ne'
      · exact h
    subst hyh
    rw [imHtE_hi d hS] at hc
    obtain ⟨p, hp, hpc⟩ := exists_im_gt_of_lt_hi d hS x hc
    obtain ⟨⟨x', s⟩, hps⟩ := p
    change x' = x at hp
    subst hp
    have hsh : s < F.hi x' := lt_of_le_of_ne (F.le_hi_of_mem hps) fun he ↦ hm (he ▸ hps)
    have hsl : F.lo x' ≤ s := F.lo_le_of_mem hps
    set y₁ := (s + F.hi x') / 2
    have h₁ : y₁ < F.hi x' := by simp only [y₁]; linarith
    have h₂ : s < y₁ := by simp only [y₁]; linarith
    refine ⟨y₁, h₁, hsl.trans_lt h₂, h₁, ?_⟩
    have hm₁ : (x', y₁) ∈ F.total := mem_total_of_Ioo (hsl.trans_lt h₂) h₁
    rw [imHtE_of_mem d hm₁]
    exact hpc.trans_le (d.mono ⟨_, hps⟩ ⟨_, hm₁⟩ rfl h₂.le)

include hF hF' hS in
/-- **The extension is continuous on the compactified total space.** -/
theorem continuousOn_imHtE : ContinuousOn (imHtE d) F.compact.total := by
  rintro ⟨x₀, y₀⟩ hq₀
  have hq₀' := F.mem_total_compact.1 hq₀
  change F.lo x₀ ≤ y₀ ∧ y₀ ≤ F.hi x₀ at hq₀'
  have hlo' : Continuous fun q : X × ℝ ↦ F'.lo (b.toFun q.1) :=
    hF'.continuous_lo.comp (b.continuous.comp continuous_fst)
  have hhi' : Continuous fun q : X × ℝ ↦ F'.hi (b.toFun q.1) :=
    hF'.continuous_hi.comp (b.continuous.comp continuous_fst)
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · -- from below
    rcases hq₀'.1.lt_or_eq with hl | hl
    · obtain ⟨y₁, hy₁, h₁, h₂, h₃⟩ := exists_imHtE_below d hS hq₀ hl hc
      have hev : ∀ᶠ q in 𝓝 (x₀, y₀), y₁ < q.2 ∧ c < imHtE d (q.1, y₁) ∧
          F.lo q.1 < y₁ ∧ y₁ < F.hi q.1 := by
        have hE : ContinuousAt (fun q : X × ℝ ↦ imHtE d (q.1, y₁)) (x₀, y₀) :=
          ContinuousAt.comp (g := imHtE d) (f := fun q : X × ℝ ↦ (q.1, y₁))
            (continuousAt_imHtE d hF (q := (x₀, y₁)) h₁ h₂)
            (continuous_fst.prodMk continuous_const).continuousAt
        exact (continuous_snd.continuousAt.eventually (lt_mem_nhds hy₁)).and
          ((hE.eventually (lt_mem_nhds h₃)).and
          (((hF.continuous_lo.comp continuous_fst).continuousAt.eventually (gt_mem_nhds h₁)).and
          ((hF.continuous_hi.comp continuous_fst).continuousAt.eventually (lt_mem_nhds h₂))))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with q hq hqc
      obtain ⟨x, y⟩ := q
      have hm₁ : (x, y₁) ∈ F.compact.total :=
        F.mem_total_compact.2 ⟨hq.2.2.1.le, hq.2.2.2.le⟩
      exact hq.2.1.trans_le (imHtE_mono d hS hm₁ hqc hq.1.le)
    · -- at the lower bound
      rw [← hl, imHtE_lo d hS] at hc
      filter_upwards [nhdsWithin_le_nhds (hlo'.continuousAt.eventually (lt_mem_nhds hc)),
        self_mem_nhdsWithin] with q hq hqc
      exact hq.trans_le (imHtE_mem d hS hqc).1
  · -- from above
    rcases hq₀'.2.lt_or_eq with hh | hh
    · obtain ⟨y₁, hy₁, h₁, h₂, h₃⟩ := exists_imHtE_above d hS hq₀ hh hc
      have hev : ∀ᶠ q in 𝓝 (x₀, y₀), q.2 < y₁ ∧ imHtE d (q.1, y₁) < c ∧
          F.lo q.1 < y₁ ∧ y₁ < F.hi q.1 := by
        have hE : ContinuousAt (fun q : X × ℝ ↦ imHtE d (q.1, y₁)) (x₀, y₀) :=
          ContinuousAt.comp (g := imHtE d) (f := fun q : X × ℝ ↦ (q.1, y₁))
            (continuousAt_imHtE d hF (q := (x₀, y₁)) h₁ h₂)
            (continuous_fst.prodMk continuous_const).continuousAt
        exact (continuous_snd.continuousAt.eventually (gt_mem_nhds hy₁)).and
          ((hE.eventually (gt_mem_nhds h₃)).and
          (((hF.continuous_lo.comp continuous_fst).continuousAt.eventually (gt_mem_nhds h₁)).and
          ((hF.continuous_hi.comp continuous_fst).continuousAt.eventually (lt_mem_nhds h₂))))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with q hq hqc
      obtain ⟨x, y⟩ := q
      have hm₁ : (x, y₁) ∈ F.compact.total :=
        F.mem_total_compact.2 ⟨hq.2.2.1.le, hq.2.2.2.le⟩
      exact (imHtE_mono d hS hqc hm₁ hq.1.le).trans_lt hq.2.1
    · rw [hh, imHtE_hi d hS] at hc
      filter_upwards [nhdsWithin_le_nhds (hhi'.continuousAt.eventually (gt_mem_nhds hc)),
        self_mem_nhdsWithin] with q hq hqc
      exact (imHtE_mem d hS hqc).2.trans_lt hq

end Ext

/-! ### The straightening cut pair over a partial cellular base -/

section StraightP

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsBundle) (hL : F.HasSingularLimits)
  (hF' : F'.IsBundle) {b : StratMap τ τ'} (d : Hom F F' b) (hS : d.FibSurj)
  {P : Type w} [PartialOrder P] {A : Set P} (hA : IsLowerSet A) (M : PCellModel τ P A)

include hF hL in
lemma isClosedBundle_compact : F.compact.IsClosedBundle := (hF.compact hL).1

lemma ncut_pos_cellP {z : P} (hz : z ∈ A) : 0 < F.compact.ncut (M.ι z) := by
  have := (F.compact.lo_cut (M.pt hz) trivial).1
  rwa [M.label_pt hz] at this

include hF hL in
/-- The extended cuts of the compactification land on its cuts. -/
lemma extendCut_mem_compact {r : I} {j : ℕ} (hj : j < F.compact.ncut r) {x : X}
    (hx : x ∈ closure (τ ⁻¹' {r})) : (x, F.compact.extendCut r j x) ∈ F.compact.total := by
  obtain ⟨m, hm, he, -⟩ :=
    (isClosedBundle_compact hF hL).hasSingularLimits.extendCut_eq hj hx
  change F.compact.extendCut r j x ∈ F.compact.supp x
  rw [he]
  exact F.compact.cut_mem _ hm

include hF hL hF' hS in
lemma continuousOn_gP {r : I} {j : ℕ} (hj : j < F.compact.ncut r) :
    ContinuousOn (fun x ↦ F'.nrm (b.toFun x) (imHtE d (x, F.compact.extendCut r j x)))
      (closure (τ ⁻¹' {r})) :=
  (F'.continuous_nrm hF'.continuous_lo hF'.continuous_hi).comp_continuousOn
    (b.continuous.continuousOn.prodMk ((continuousOn_imHtE d hS hF hF').comp
      (continuousOn_id.prodMk
        ((isClosedBundle_compact hF hL).hasSingularLimits.continuousOn_extendCut hj))
      fun _ hx ↦ extendCut_mem_compact hF hL hj hx))

/-- **The straightening cut pair** of a map `d` of 1-mesh families surjective on fibres, out of a
1-mesh bundle with singular limits over a partial cellular model of its base: the cuts of the
compactification of the source, and the normalized heights of their images under `d`, extended to
the new ends, which may collide. -/
def straightPairP [Finite P] : Interp.CutPair P where
  A := A
  isLowerSet_A := hA
  n z := F.compact.ncut (M.ι z)
  f z j := M.ext (F.compact.extendCut (M.ι z) j)
  g z j := M.ext fun x ↦ F'.nrm (b.toFun x) (imHtE d (x, F.compact.extendCut (M.ι z) j x))
  n_pos z hz := ncut_pos_cellP M hz
  continuousOn_f z hz j hj := M.continuousOn_ext inter_subset_right
    (((isClosedBundle_compact hF hL).hasSingularLimits.continuousOn_extendCut hj).mono
      fun x hx ↦ by rw [M.closure_preimage_label hz]; exact hx.1)
  continuousOn_g z hz j hj := M.continuousOn_ext inter_subset_right
    ((continuousOn_gP hF hL hF' d hS hj).mono fun x hx ↦ by
      rw [M.closure_preimage_label hz]; exact hx.1)
  bdd_g z hz j hj := ⟨1, fun v hv ↦ by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf hv.2
    rw [M.ext_apply]
    have hm := extendCut_mem_compact hF hL hj (x := x)
      (by rw [M.closure_preimage_label hz]; exact hv.1)
    exact F'.abs_nrm_le (imHtE_mem d hS hm).1 (imHtE_mem d hS hm).2⟩
  f_lt z hz i j hij hj v hv := by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf ((show OrdReal.leastVertex v = z from hv) ▸ hz)
    have hτ : τ x = M.ι z := by rw [M.label]; exact congrArg _ hv
    rw [M.ext_apply, M.ext_apply, extendCut_eq_cut_of_continuousOn (hij.trans hj) hτ,
      extendCut_eq_cut_of_continuousOn hj hτ]
    have := F.compact.cut_lt x hij (by rw [hτ]; exact hj)
    rwa [hτ] at this
  g_mono z hz i j hij hj v hv := by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf ((show OrdReal.leastVertex v = z from hv) ▸ hz)
    have hτ : τ x = M.ι z := by rw [M.label]; exact congrArg _ hv
    rw [M.ext_apply, M.ext_apply, extendCut_eq_cut_of_continuousOn (hij.trans hj) hτ,
      extendCut_eq_cut_of_continuousOn hj hτ, F'.nrm_le_nrm]
    have hlt := F.compact.cut_lt x hij (by rw [hτ]; exact hj)
    have hm₁ := F.compact.cut_mem x (i := i) (by rw [hτ]; exact hij.trans hj)
    have hm₂ := F.compact.cut_mem x (i := j) (by rw [hτ]; exact hj)
    rw [hτ] at hlt hm₁ hm₂
    exact imHtE_mono d hS hm₁ hm₂ hlt.le
  land z hz j hj v hv := by
    obtain ⟨hv, hvA⟩ := hv
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf hvA
    have hx : x ∈ closure (τ ⁻¹' {M.ι z}) := by rw [M.closure_preimage_label hz]; exact hv
    obtain ⟨m, hm, he, -⟩ := (isClosedBundle_compact hF hL).hasSingularLimits.extendCut_eq hj hx
    have hτ : τ x = M.ι (OrdReal.leastVertex (M.φ x)) := M.label x
    rw [hτ] at hm he
    have he' : F.compact.extendCut (M.ι z) j x =
        F.compact.extendCut (M.ι (OrdReal.leastVertex (M.φ x))) m x :=
      he.trans (extendCut_eq_cut_of_continuousOn hm hτ).symm
    refine ⟨m, hm, ?_, ?_⟩
    · rw [M.ext_apply, M.ext_apply, he']
    · rw [M.ext_apply, M.ext_apply, he']
  land_zero z hz v hv := by
    obtain ⟨hv, hvA⟩ := hv
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf hvA
    have hx : x ∈ closure (τ ⁻¹' {M.ι z}) := by rw [M.closure_preimage_label hz]; exact hv
    have hxs : x ∈ closure (τ ⁻¹' {M.ι (OrdReal.leastVertex (M.φ x))}) :=
      subset_closure (M.label x)
    have he : F.compact.extendCut (M.ι z) 0 x =
        F.compact.extendCut (M.ι (OrdReal.leastVertex (M.φ x))) 0 x := by
      rw [extendCut_zero_eq_lo (isClosedBundle_compact hF hL) hx (ncut_pos_cellP M hz),
        extendCut_zero_eq_lo (isClosedBundle_compact hF hL) hxs
          (ncut_pos_cellP M (M.leastVertex_mem x))]
    exact ⟨by rw [M.ext_apply, M.ext_apply, he], by rw [M.ext_apply, M.ext_apply, he]⟩
  land_last z hz v hv := by
    obtain ⟨hv, hvA⟩ := hv
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf hvA
    have hx : x ∈ closure (τ ⁻¹' {M.ι z}) := by rw [M.closure_preimage_label hz]; exact hv
    have hxs : x ∈ closure (τ ⁻¹' {M.ι (OrdReal.leastVertex (M.φ x))}) :=
      subset_closure (M.label x)
    have he : F.compact.extendCut (M.ι z) (F.compact.ncut (M.ι z) - 1) x =
        F.compact.extendCut (M.ι (OrdReal.leastVertex (M.φ x)))
          (F.compact.ncut (M.ι (OrdReal.leastVertex (M.φ x))) - 1) x := by
      rw [extendCut_last_eq_hi (isClosedBundle_compact hF hL) hx (ncut_pos_cellP M hz),
        extendCut_last_eq_hi (isClosedBundle_compact hF hL) hxs
          (ncut_pos_cellP M (M.leastVertex_mem x))]
    exact ⟨by rw [M.ext_apply, M.ext_apply, he], by rw [M.ext_apply, M.ext_apply, he]⟩

variable [Finite P]

lemma straightPairP_n (x : X) :
    (straightPairP hF hL hF' d hS hA M).n (OrdReal.leastVertex (M.φ x)) =
      F.compact.ncut (τ x) := by
  change F.compact.ncut _ = _
  rw [← M.label x]

lemma straightPairP_f (x : X) {i : ℕ} (hi : i < F.compact.ncut (τ x)) :
    (straightPairP hF hL hF' d hS hA M).f (OrdReal.leastVertex (M.φ x)) i (M.φ x) =
      F.compact.cut (τ x) i x := by
  change M.ext _ (M.φ x) = _
  rw [M.ext_apply, ← M.label x]
  exact extendCut_eq_cut_of_continuousOn hi rfl

lemma straightPairP_g (x : X) {i : ℕ} (hi : i < F.compact.ncut (τ x)) :
    (straightPairP hF hL hF' d hS hA M).g (OrdReal.leastVertex (M.φ x)) i (M.φ x) =
      F'.nrm (b.toFun x) (imHtE d (x, F.compact.cut (τ x) i x)) := by
  change M.ext (fun x' ↦ F'.nrm (b.toFun x')
    (imHtE d (x', F.compact.extendCut (M.ι (OrdReal.leastVertex (M.φ x))) i x'))) (M.φ x) = _
  rw [M.ext_apply, ← M.label x, extendCut_eq_cut_of_continuousOn hi rfl]

variable [Fintype P] [DecidableEq P]

/-- The straightened fibre map sends the cuts of the compactification to the normalized images. -/
lemma G_straightPairP_cut (x : X) {i : ℕ} (hi : i < F.compact.ncut (τ x)) :
    (straightPairP hF hL hF' d hS hA M).G (M.φ x) (F.compact.cut (τ x) i x) =
      F'.nrm (b.toFun x) (imHtE d (x, F.compact.cut (τ x) i x)) := by
  have := (straightPairP hF hL hF' d hS hA M).G_cut (M.leastVertex_mem x)
    (Interp.CutPair.mem_spanned_of_dualCell rfl) (M.leastVertex_mem x)
    (by rw [straightPairP_n]; exact hi)
  rwa [straightPairP_f hF hL hF' d hS hA M x hi, straightPairP_g hF hL hF' d hS hA M x hi] at this

/-- The straightened fibre map, in the heights of the target. -/
def straightVal (x : X) (t : ℝ) : ℝ :=
  F'.dnm (b.toFun x) ((straightPairP hF hL hF' d hS hA M).G (M.φ x) t)

/-- **Every point goes to the image under `d` of a point of its stratum.** -/
theorem exists_straightP_eq {x : X} {t : ℝ} (hq : (x, t) ∈ F.total) :
    ∃ s, ∃ hs : (x, s) ∈ F.total, F.height x s = F.height x t ∧
      straightVal hF hL hF' d hS hA M x t = (d.toFun ⟨(x, s), hs⟩).1.2 := by
  set D := straightPairP hF hL hF' d hS hA M
  set c := OrdReal.leastVertex (M.φ x)
  have hcA : c ∈ A := M.leastVertex_mem x
  have hn : D.n c = F.compact.ncut (τ x) := straightPairP_n hF hL hF' d hS hA M x
  have hqc : (x, t) ∈ F.compact.total := mem_supp_compact hq
  have hpos : 0 < F.compact.ncut (τ x) := (F.compact.lo_cut x trivial).1
  have hlo : F.compact.cut (τ x) 0 x = F.lo x := (F.compact.lo_cut x trivial).2
  have hhi : F.compact.cut (τ x) (F.compact.ncut (τ x) - 1) x = F.hi x :=
    (F.compact.hi_cut x trivial).2
  have hq' : F.lo x ≤ t ∧ t ≤ F.hi x := F.mem_total_compact.1 hqc
  by_cases hc : t ∈ F.compact.cutSet x
  · obtain ⟨i, hi, rfl⟩ := F.compact.mem_cutSet.1 hc
    refine ⟨_, hq, rfl, ?_⟩
    unfold straightVal
    rw [G_straightPairP_cut hF hL hF' d hS hA M x hi, imHtE_of_mem d hq, F'.dnm_nrm]
  -- the interior of a piece
  have hlast : t < F.compact.cut (τ x) (F.compact.ncut (τ x) - 1) x :=
    lt_of_le_of_ne (hhi ▸ hq'.2) fun h ↦ hc (F.compact.mem_cutSet.2 ⟨_, by omega, h.symm⟩)
  obtain ⟨j, hj, hj₁, hj₂⟩ := D.exists_piece (z := c) (x := M.φ x) (y := t) hcA
    (by rw [straightPairP_f hF hL hF' d hS hA M x hpos, hlo]; exact hq'.1)
    (by rw [hn, straightPairP_f hF hL hF' d hS hA M x (by omega)]; exact hlast)
  rw [hn] at hj
  have hfj := straightPairP_f hF hL hF' d hS hA M x (i := j) (by omega)
  have hfj' := straightPairP_f hF hL hF' d hS hA M x hj
  set a := F.compact.cut (τ x) j x
  set a' := F.compact.cut (τ x) (j + 1) x
  rw [hfj] at hj₁
  rw [hfj'] at hj₂
  have ha : a < t := lt_of_le_of_ne hj₁ fun h ↦ hc (F.compact.mem_cutSet.2 ⟨j, by omega, h⟩)
  have hma : (x, a) ∈ F.compact.total := F.compact.cut_mem x (i := j) (by omega)
  have hma' : (x, a') ∈ F.compact.total := F.compact.cut_mem x hj
  have hla := F.mem_total_compact.1 hma
  have hla' := F.mem_total_compact.1 hma'
  have hGa := G_straightPairP_cut hF hL hF' d hS hA M x (i := j) (by omega)
  have hGa' := G_straightPairP_cut hF hL hF' d hS hA M x hj
  have hda : imHtE d (x, a) ≤ imHtE d (x, t) := imHtE_mono d hS hma hqc ha.le
  have hda' : imHtE d (x, t) ≤ imHtE d (x, a') := imHtE_mono d hS hqc hma' hj₂.le
  have hGm := D.monotone_G (x := M.φ x) hcA
  have hG₁ : D.G (M.φ x) a ≤ D.G (M.φ x) t := hGm ha.le
  have hG₂ : D.G (M.φ x) t ≤ D.G (M.φ x) a' := hGm hj₂.le
  rcases (hda.trans hda').lt_or_eq with hlt | heq
  · -- a piece that is not collapsed
    have hgj : D.g c j (M.φ x) < D.g c (j + 1) (M.φ x) := by
      rw [straightPairP_g hF hL hF' d hS hA M x (i := j) (by omega),
        straightPairP_g hF hL hF' d hS hA M x hj]
      exact F'.nrm_lt_nrm.2 hlt
    have hjD : j + 1 < D.n c := by rw [hn]; exact hj
    have e₁ : D.G (M.φ x) a < D.G (M.φ x) t := D.G_lt_of_piece hcA rfl hjD hgj
      hfj.le (by rw [hfj']; exact F.compact.cut_lt x (Nat.lt_succ_self j) hj) ha
    have e₂ : D.G (M.φ x) t < D.G (M.φ x) a' := D.G_lt_of_piece hcA rfl hjD hgj
      (by rw [hfj]; exact hj₁) (by rw [hfj']; exact hj₂) hj₂
    have hcont : ContinuousOn (fun s ↦ F'.nrm (b.toFun x) (imHtE d (x, s))) (Icc a a') :=
      ((F'.continuous_nrm hF'.continuous_lo hF'.continuous_hi).comp
        (Continuous.prodMk_right (b.toFun x))).comp_continuousOn
        ((continuousOn_imHtE d hS hF hF').comp (Continuous.prodMk_right x).continuousOn
          fun s hs ↦ F.mem_total_compact.2 ⟨hla.1.trans hs.1, hs.2.trans hla'.2⟩)
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (ha.trans hj₂).le hcont
      (show D.G (M.φ x) t ∈ Icc (F'.nrm (b.toFun x) (imHtE d (x, a)))
          (F'.nrm (b.toFun x) (imHtE d (x, a'))) by
        rw [← hGa, ← hGa']; exact ⟨e₁.le, e₂.le⟩)
    change F'.nrm (b.toFun x) (imHtE d (x, s)) = _ at hse
    have hs₁ : a < s := lt_of_le_of_ne hs.1 fun h ↦ by
      subst h; rw [← hGa] at hse; exact e₁.ne hse
    have hs₂ : s < a' := lt_of_le_of_ne hs.2 fun h ↦ by
      subst h; rw [← hGa'] at hse; exact e₂.ne' hse
    have hms : (x, s) ∈ F.total := mem_total_of_Ioo (hla.1.trans_lt hs₁) (hs₂.trans_le hla'.2)
    have hh₁ : F.compact.height x s = F.height x s + 2 * F.loNew (τ x) := compact_height hms
    have hh₂ : F.compact.height x t = F.height x t + 2 * F.loNew (τ x) := compact_height hq
    have hh₃ := F.compact.height_of_between hj hs₁ hs₂
    have hh₄ := F.compact.height_of_between hj ha hj₂
    refine ⟨s, hms, by omega, ?_⟩
    unfold straightVal
    rw [← hse, imHtE_of_mem d hms, F'.dnm_nrm]
  · -- a collapsed piece
    have hGt : D.G (M.φ x) t = F'.nrm (b.toFun x) (imHtE d (x, t)) := by
      have e₁ : imHtE d (x, a) = imHtE d (x, t) := le_antisymm hda (heq ▸ hda')
      rw [hGa, e₁] at hG₁
      rw [hGa', ← heq, e₁] at hG₂
      exact le_antisymm hG₂ hG₁
    refine ⟨t, hq, rfl, ?_⟩
    unfold straightVal
    rw [hGt, imHtE_of_mem d hq, F'.dnm_nrm]

lemma straightVal_mem (q : F.total) :
    straightVal hF hL hF' d hS hA M q.1.1 q.1.2 ∈ F'.supp (b.toFun q.1.1) := by
  obtain ⟨s, hs, -, he⟩ := exists_straightP_eq hF hL hF' d hS hA M q.2
  rw [he]
  exact im_mem d ⟨_, hs⟩

/-- **The straightened map**, as a map of total spaces. -/
def straightFunP (q : F.total) : F'.total :=
  ⟨(b.toFun q.1.1, straightVal hF hL hF' d hS hA M q.1.1 q.1.2),
    straightVal_mem hF hL hF' d hS hA M q⟩

/-- Every point goes to the image under `d` of a point of its stratum in its fibre. -/
lemma exists_straightFunP_eq (q : F.total) :
    ∃ p : F.total, p.1.1 = q.1.1 ∧ F.tot p = F.tot q ∧
      straightFunP hF hL hF' d hS hA M q = d.toFun p := by
  obtain ⟨s, hs, hh, he⟩ := exists_straightP_eq hF hL hF' d hS hA M q.2
  refine ⟨⟨_, hs⟩, rfl, Prod.ext rfl hh, Subtype.ext (Prod.ext ?_ he)⟩
  change b.toFun q.1.1 = (d.toFun ⟨(q.1.1, s), hs⟩).1.1
  rw [d.fst]

lemma continuous_straightFunP : Continuous (straightFunP hF hL hF' d hS hA M) := by
  set D := straightPairP hF hL hF' d hS hA M
  have hbq : Continuous fun q : F.total ↦ b.toFun q.1.1 :=
    b.continuous.comp (continuous_fst.comp continuous_subtypeVal)
  have hG : Continuous fun q : F.total ↦ D.G (M.φ q.1.1) q.1.2 :=
    D.continuousOn_Gp.comp_continuous
      ((M.isEmbedding.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal))
      fun q ↦ ⟨M.leastVertex_mem q.1.1, trivial⟩
  exact Continuous.subtype_mk (hbq.prodMk
    ((F'.continuous_dnm hF'.continuous_lo hF'.continuous_hi).comp (hbq.prodMk hG))) _

/-- **The straightening** of a map of 1-mesh families surjective on fibres, out of a 1-mesh bundle
with singular limits over a partial cellular model of the base, into a 1-mesh bundle: over every
point of the base, the cuts of the compactified fibre go to their images, the new ends to the
bounds of the target fibre, and each interval between consecutive cuts goes onto the interval
between their images by the interpolation of cuts (DD Constr 4.92) of the normalized heights,
strictly monotonically unless these images agree. -/
def straightP : Hom F F' b where
  toFun := straightFunP hF hL hF' d hS hA M
  continuous := continuous_straightFunP hF hL hF' d hS hA M
  lab := d.lab
  comm q := by
    obtain ⟨p, -, hp, he⟩ := exists_straightFunP_eq hF hL hF' d hS hA M q
    rw [he, d.comm, hp]
  fst _ := rfl
  mono p q hpq h := by
    change F'.dnm _ _ ≤ F'.dnm _ _
    rw [hpq, F'.dnm_le_dnm]
    exact (straightPairP hF hL hF' d hS hA M).monotone_G (M.leastVertex_mem _) h

/-- **The straightening sends every point to the stratum of its image.** -/
lemma tot_straightP (q : F.total) :
    F'.tot ((straightP hF hL hF' d hS hA M).toFun q) = F'.tot (d.toFun q) := by
  rw [(straightP hF hL hF' d hS hA M).comm, d.comm]
  rfl

lemma isSingular_straightP (hs : d.IsSingular) : (straightP hF hL hF' d hS hA M).IsSingular :=
  fun z hz ↦ by rw [tot_straightP]; exact hs z hz

/-- Two points of a fibre in the same point stratum are equal. -/
lemma eq_of_tot_eq_of_isSing {G : MeshFamily τ'} {q₁ q₂ : G.total} (hb : q₁.1.1 = q₂.1.1)
    (h : G.tot q₁ = G.tot q₂) (hs : G.IsSing (G.tot q₂)) : q₁ = q₂ := by
  obtain ⟨i, -, hi⟩ := hs
  have e₂ : G.tot q₂ = ((G.tot q₂).1, 2 * i + 1) := Prod.ext rfl hi
  have e₁ : G.tot q₁ = ((G.tot q₂).1, 2 * i + 1) := h.trans e₂
  obtain ⟨-, -, h₁⟩ := G.tot_eq_sing_iff.1 e₁
  obtain ⟨-, -, h₂⟩ := G.tot_eq_sing_iff.1 e₂
  refine Subtype.ext (Prod.ext hb ?_)
  rw [h₁, h₂, hb]

/-- **The straightening is surjective on fibres.** -/
theorem fibSurj_straightP : (straightP hF hL hF' d hS hA M).FibSurj := by
  intro x q' hq'
  set D := straightPairP hF hL hF' d hS hA M
  have hcA := M.leastVertex_mem x
  have hn : D.n (OrdReal.leastVertex (M.φ x)) = F.compact.ncut (τ x) :=
    straightPairP_n hF hL hF' d hS hA M x
  have hpos : 0 < F.compact.ncut (τ x) := (F.compact.lo_cut x trivial).1
  have hlo : F.compact.cut (τ x) 0 x = F.lo x := (F.compact.lo_cut x trivial).2
  have hhi : F.compact.cut (τ x) (F.compact.ncut (τ x) - 1) x = F.hi x :=
    (F.compact.hi_cut x trivial).2
  have hy : q'.1.2 ∈ F'.supp (b.toFun x) := hq' ▸ q'.2
  have hm : F'.nrm (b.toFun x) q'.1.2 ∈ Icc (D.g (OrdReal.leastVertex (M.φ x)) 0 (M.φ x))
      (D.g (OrdReal.leastVertex (M.φ x)) (D.n (OrdReal.leastVertex (M.φ x)) - 1) (M.φ x)) := by
    rw [hn, straightPairP_g hF hL hF' d hS hA M x hpos,
      straightPairP_g hF hL hF' d hS hA M x (by omega), hlo, hhi, imHtE_lo d hS, imHtE_hi d hS]
    exact ⟨F'.nrm_le_nrm.2 (F'.lo_le_of_mem hy), F'.nrm_le_nrm.2 (F'.le_hi_of_mem hy)⟩
  obtain ⟨y, hy₁, hye⟩ := D.exists_G_eq hcA rfl hm
  rw [hn, straightPairP_f hF hL hF' d hS hA M x hpos,
    straightPairP_f hF hL hF' d hS hA M x (by omega), hlo, hhi] at hy₁
  have hval : straightVal hF hL hF' d hS hA M x y = q'.1.2 := by
    unfold straightVal; rw [hye, F'.dnm_nrm]
  by_cases hmy : (x, y) ∈ F.total
  · exact ⟨⟨(x, y), hmy⟩, rfl, Subtype.ext (Prod.ext hq'.symm hval)⟩
  -- otherwise `y` is a new end, so the target point is a bound of its fibre, a point stratum
  have hsing : F'.IsSing (F'.tot q') := by
    rcases eq_lo_or_eq_hi (q := (x, y)) (F.mem_total_compact.2 hy₁) hmy with he | he
    · change y = F.lo x at he
      refine isSing_of_eq_lo q' ?_
      rw [hq', ← hval]
      unfold straightVal
      rw [he, ← hlo, G_straightPairP_cut hF hL hF' d hS hA M x hpos, hlo, imHtE_lo d hS,
        F'.dnm_nrm]
    · change y = F.hi x at he
      refine isSing_of_eq_hi q' ?_
      rw [hq', ← hval]
      unfold straightVal
      rw [he, ← hhi, G_straightPairP_cut hF hL hF' d hS hA M x (by omega), hhi, imHtE_hi d hS,
        F'.dnm_nrm]
  obtain ⟨p, hpb, hpq⟩ := hS x q' hq'
  obtain ⟨p', hp'b, hp't, hp'e⟩ := exists_straightFunP_eq hF hL hF' d hS hA M p
  refine ⟨p, hpb, ?_⟩
  change straightFunP hF hL hF' d hS hA M p = q'
  rw [hp'e]
  refine eq_of_tot_eq_of_isSing ?_ ?_ hsing
  · rw [d.fst, hp'b, hpb, hq']
  · rw [d.comm, hp't, ← d.comm, hpq]

/-- **The straightening of a singular map is strictly increasing on every interval stratum it
does not collapse** (DD Term 4.17). -/
theorem intvStrict_straightP (hs : d.IsSingular) : (straightP hF hL hF' d hS hA M).IntvStrict := by
  intro p q hpq _ hns hlt
  set D := straightPairP hF hL hF' d hS hA M
  obtain ⟨⟨x, t⟩, hp⟩ := p
  obtain ⟨⟨x', t'⟩, hq⟩ := q
  obtain rfl : x = x' := hpq
  change t < t' at hlt
  change F'.dnm _ (D.G (M.φ x) t) < F'.dnm _ (D.G (M.φ x) t')
  rw [F'.dnm_lt_dnm]
  rw [tot_straightP] at hns
  set c := OrdReal.leastVertex (M.φ x)
  have hcA : c ∈ A := M.leastVertex_mem x
  have hn : D.n c = F.compact.ncut (τ x) := straightPairP_n hF hL hF' d hS hA M x
  have hpc : (x, t) ∈ F.compact.total := mem_supp_compact hp
  have hqc : (x, t') ∈ F.compact.total := mem_supp_compact hq
  have hpos : 0 < F.compact.ncut (τ x) := (F.compact.lo_cut x trivial).1
  have hlo : F.compact.cut (τ x) 0 x = F.lo x := (F.compact.lo_cut x trivial).2
  have hhi : F.compact.cut (τ x) (F.compact.ncut (τ x) - 1) x = F.hi x :=
    (F.compact.hi_cut x trivial).2
  have hp' := F.mem_total_compact.1 hpc
  have hq' := F.mem_total_compact.1 hqc
  obtain ⟨j, hj, hj₁, hj₂⟩ := D.exists_piece (z := c) (x := M.φ x) (y := t) hcA
    (by rw [straightPairP_f hF hL hF' d hS hA M x hpos, hlo]; exact hp'.1)
    (by rw [hn, straightPairP_f hF hL hF' d hS hA M x (by omega), hhi]
        exact hlt.trans_le hq'.2)
  have hjD := hj
  rw [hn] at hj
  have hfj := straightPairP_f hF hL hF' d hS hA M x (i := j) (by omega)
  have hfj' := straightPairP_f hF hL hF' d hS hA M x hj
  refine D.G_lt_of_piece hcA rfl hjD ?_ hj₁ hj₂ hlt
  rw [straightPairP_g hF hL hF' d hS hA M x (i := j) (by omega),
    straightPairP_g hF hL hF' d hS hA M x hj, F'.nrm_lt_nrm]
  rw [hfj] at hj₁
  rw [hfj'] at hj₂
  set a := F.compact.cut (τ x) j x
  have hma : (x, a) ∈ F.compact.total := F.compact.cut_mem x (i := j) (by omega)
  have hma' : (x, F.compact.cut (τ x) (j + 1) x) ∈ F.compact.total := F.compact.cut_mem x hj
  have hda : imHtE d (x, a) ≤ imHtE d (x, t) := imHtE_mono d hS hma hpc hj₁
  have hda' : imHtE d (x, t) ≤ imHtE d (x, F.compact.cut (τ x) (j + 1) x) :=
    imHtE_mono d hS hpc hma' hj₂.le
  refine lt_of_le_of_ne (hda.trans hda') fun heq ↦ hns ?_
  -- otherwise the image of `p` is the image of the cut `j`, a singular point
  have hEt : imHtE d (x, t) = imHtE d (x, a) := le_antisymm (heq ▸ hda') hda
  rw [imHtE_of_mem d hp] at hEt
  by_cases hmaF : (x, a) ∈ F.total
  · rw [imHtE_of_mem d hmaF] at hEt
    have hpt : d.toFun ⟨(x, t), hp⟩ = d.toFun ⟨(x, a), hmaF⟩ :=
      Subtype.ext (Prod.ext (by rw [d.fst, d.fst]) hEt)
    rw [hpt]
    refine hs _ ((F.isSing_tot_iff_odd _).2 ?_)
    change F.height x a % 2 = 1
    have h₁ : F.compact.height x a = F.height x a + 2 * F.loNew (τ x) := compact_height hmaF
    have h₂ : F.compact.height x a = 2 * j + 1 :=
      F.compact.height_eq_odd_iff.2 ⟨by omega, rfl⟩
    omega
  · have hal : a = F.lo x := by
      rcases eq_lo_or_eq_hi hma hmaF with h | h
      · exact h
      · exfalso
        have := F.compact.cut_lt x (Nat.lt_succ_self j) hj
        have := (F.mem_total_compact.1 hma').2
        change a = F.hi x at h
        linarith
    rw [hal, imHtE_lo d hS] at hEt
    refine isSing_of_eq_lo _ ?_
    rw [hEt, d.fst]

/-- **The straightening of a mesh degeneracy is a mesh degeneracy in DD's sense.** -/
theorem isStrictDegeneracy_straightP (hd : d.IsDegeneracy) :
    (straightP hF hL hF' d hS hA M).IsStrictDegeneracy :=
  ⟨⟨isSingular_straightP hF hL hF' d hS hA M hd.1, fibSurj_straightP hF hL hF' d hS hA M,
    hd.2.2⟩, intvStrict_straightP hF hL hF' d hS hA M hd.1⟩

end StraightP

end MeshFamily

/-! ### Towers -/

namespace MeshTower

universe u v w

/-- **Straightening maps out of mesh bundle towers with singular limits.** A singular map `h`
surjective on fibres, out of a mesh bundle tower with singular limits and partial cellular models
of its bases, into a mesh bundle tower with singular limits, sends every point to the same stratum
as a singular map over any base map `f'` with the same strata of images as the base map of `h`,
surjective on fibres and strictly increasing on every interval stratum it does not collapse.

At each stage the map is transported to the new base map (`MeshFamily.Hom.transportO`), then
straightened (`MeshFamily.straightP`); the upper stages are straightened over the straightened
stage. -/
theorem Hom.exists_straightP : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.IsBundleTower → T.HasSingularLimits →
    T.HasPCells.{u, v, w} → T'.IsBundleTower → T'.HasSingularLimits →
    {f f' : StratMap σ σ'} → (∀ b, σ' (f'.toFun b) = σ' (f.toFun b)) →
    (h : T.Hom T' f) → h.IsSingular → h.IsFibSurj →
    ∃ k : T.Hom T' f', k.SameLab h ∧ k.IsSingular ∧ k.IsFibSurj ∧ k.IsIntvStrict
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨PUnit.unit, trivial, trivial, trivial, trivial⟩
  | _ + 1, B, _, _, σ, B', _, _, σ', ⟨F, T⟩, ⟨F', T'⟩, ⟨hF, hT⟩, ⟨hL, hLT⟩,
    ⟨⟨P, _, _, _, A, hA, ⟨M⟩⟩, hC⟩, ⟨hF', hT'⟩, ⟨hL', hLT'⟩, f, f', hff, ⟨c, h⟩, ⟨hcs, hs⟩,
    ⟨hcS, hS⟩ => by
    -- the bottom stage, transported to the new base map
    have hβ : Continuous fun p : Unit × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
    have hη : Continuous fun p : Unit × B ↦ f'.toFun p.2 := f'.continuous.comp continuous_snd
    set c₁ := MeshFamily.Hom.transportO hF' hL' hA M hβ hη (g := f.lab) (fun p ↦ f.comm p.2)
      (fun p ↦ (hff p.2).trans (f.comm p.2)) (f := fun _ ↦ f) (f' := fun _ ↦ f')
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ c) ()
    have hc₁ : ∀ q, F'.tot (c₁.toFun q) = F'.tot (c.toFun q) := fun q ↦
      MeshFamily.Hom.tot_transportO _ _ _ _ _ _ _ _ _ _ _ _ q
    have hc₁s : c₁.IsSingular := fun z hz ↦ by rw [hc₁]; exact hcs z hz
    have hc₁S : c₁.FibSurj :=
      MeshFamily.Hom.fibSurj_transportO _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ hcS) ()
    -- then straightened
    set c' := MeshFamily.straightP hF hL hF' c₁ hc₁S hA M
    have hc' : ∀ q, F'.tot (c'.toFun q) = F'.tot (c.toFun q) := fun q ↦
      (MeshFamily.tot_straightP hF hL hF' c₁ hc₁S hA M q).trans (hc₁ q)
    -- the upper stages, over the straightened stage
    obtain ⟨k, hkl, hks, hkS, hkI⟩ := Hom.exists_straightP hT hLT hC hT' hLT'
      (f := c.toStratMap) (f' := c'.toStratMap) hc' h hs hS
    exact ⟨⟨c', k⟩, ⟨hc', hkl⟩, ⟨MeshFamily.isSingular_straightP hF hL hF' c₁ hc₁S hA M hc₁s, hks⟩,
      ⟨MeshFamily.fibSurj_straightP hF hL hF' c₁ hc₁S hA M, hkS⟩,
      ⟨MeshFamily.intvStrict_straightP hF hL hF' c₁ hc₁S hA M hc₁s, hkI⟩⟩

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {T : MeshTower n σ} {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- **Every mesh degeneracy out of a mesh bundle tower with singular limits sends every point to
the same stratum as a mesh degeneracy in DD's sense** (DD Term 4.17 and Term 4.59), when the
source has partial cellular models of its bases and the target is a mesh bundle tower with
singular limits: its straightening. -/
theorem Hom.exists_isStrictDegeneracy_sameLab_part (hB : T.IsBundleTower)
    (hL : T.HasSingularLimits) (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower)
    (hL' : T'.HasSingularLimits) (h : T.Hom T' f) (hd : h.IsDegeneracy) :
    ∃ k : T.Hom T' f, k.IsStrictDegeneracy ∧ k.SameLab h := by
  obtain ⟨k, hkl, -, hkS, hkI⟩ :=
    Hom.exists_straightP hB hL hC hB' hL' (f' := f) (fun _ ↦ rfl) h hd.isSingular hd.isFibSurj
  exact ⟨k, (Hom.isStrictDegeneracy_iff k).2
    ⟨Hom.isDegeneracy_of_sameLab (fun _ ↦ rfl) hkl hd hkS, hkI⟩, hkl⟩

/-- **Fullness on mesh degeneracies in DD's sense, out of mesh bundle towers with singular
limits**: every mesh degeneracy has the entrance path truss map of a mesh degeneracy in DD's sense,
when the source has partial cellular models of its bases and the target is a mesh bundle tower with
singular limits. -/
theorem Hom.exists_isStrictDegeneracy_etrs_part [Fact (IsEntrAntisymm σ)]
    [Fact (IsEntrAntisymm σ')] (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (hB : T.IsBundleTower) (hL : T.HasSingularLimits) (hC : T.HasPCells.{u, v, w})
    (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits) (h : T.Hom T' f)
    (hd : h.IsDegeneracy) :
    ∃ k : T.Hom T' f, k.IsStrictDegeneracy ∧ ETrsGen.map hTf hT'f k = ETrsGen.map hTf hT'f h := by
  obtain ⟨k, hk, hkl⟩ := Hom.exists_isStrictDegeneracy_sameLab_part hB hL hC hB' hL' h hd
  exact ⟨k, hk, Tower.Hom.eq_of_eqv _ _ (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab hkl))⟩

end MeshTower

/-! ### Open and mixed `n`-meshes -/

namespace NMesh

universe w

variable {n : ℕ}

/-- **Fullness of `ETrs` on mesh degeneracies in DD's sense, `n`-meshes with monotone regular
ends** (DD Term 4.17, Term 4.59 and Rmk 4.101): every degeneracy of the entrance path trusses of
`n`-meshes with singular limits whose entrance path trusses have monotone regular ends below the
top is the entrance path truss map of a mesh degeneracy in DD's sense. -/
theorem exists_isStrictDegeneracy_etrs_of_regEndsMono (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
    (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsStrictDegeneracy ∧ ETrsGen.map _ _ h = c := by
  obtain ⟨h, hh, rfl⟩ := exists_isDegeneracy_etrs_of_regEndsMono M M' hM hM' hL hL' hU hU' c hc
  exact MeshTower.Hom.exists_isStrictDegeneracy_etrs_part _ _ hM hL
    (M.hasPCells_of_regEndsMono hM hL hU) hM' hL' h hh

/-- **Fullness of `ETrs` on mesh degeneracies in DD's sense, open `n`-meshes** (DD Term 4.17,
Term 4.59 and Rmk 4.101): every degeneracy of the entrance path trusses of open `n`-meshes with
singular limits is the entrance path truss map of a mesh degeneracy in DD's sense. -/
theorem exists_isStrictDegeneracy_etrs_open (M M' : NMesh n) (hM : M.IsOpenTower)
    (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsStrictDegeneracy ∧ ETrsGen.map _ _ h = c := by
  obtain ⟨h, hh, rfl⟩ := exists_isDegeneracy_etrs_open M M' hM hM' hL hL' c hc
  exact MeshTower.Hom.exists_isStrictDegeneracy_etrs_part _ _
    (MeshTower.isBundleTower_of_isOpenTower hM) hL (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' h hh

/-- **Weak faithfulness and fullness on mesh degeneracies in DD's sense, open `n`-meshes** (DD
Rmk 4.101 for degeneracies, open case, with Term 4.17 in full): over every degeneracy of entrance
path trusses the fibre of `ETrs` on mesh degeneracies is nonempty and contractible. -/
theorem contractibleSpace_strictDegMshFib_open_full (M M' : NMesh n) (hM : M.IsOpenTower)
    (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ := exists_isStrictDegeneracy_etrs_open M M' hM hM' hL hL' c hc
  have hne : (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsStrictDegMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, contractibleSpace_strictDegMshFib_open M M' hM hM' hL hL' c hne⟩

/-- **Weak faithfulness and fullness on mesh degeneracies in DD's sense, mixed `n`-meshes** (DD
Rmk 4.101 for degeneracies, with Term 4.17 in full): for `n`-meshes with singular limits whose
entrance path trusses have monotone regular ends below the top, when the stage totals of the
source are locally compact, over every degeneracy of entrance path trusses the fibre of `ETrs` on
mesh degeneracies is nonempty and contractible. -/
theorem contractibleSpace_strictDegMshFib_mixed_full (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
    (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ :=
    exists_isStrictDegeneracy_etrs_of_regEndsMono M M' hM hM' hL hL' hU hU' c hc
  have hne : (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsStrictDegMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, contractibleSpace_strictDegMshFib_mixed M M' hM hM' hL hL' hU hLC c hne⟩

/-- **Weak faithfulness and fullness on mesh degeneracies in DD's sense, `n`-meshes with monotone
open ends at every stage** (DD Rmk 4.101 for degeneracies, with Term 4.17 in full): no local
compactness hypothesis. -/
theorem contractibleSpace_strictDegMshFib_full_of_allRegEndsMono (M M' : NMesh n)
    (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits) (hR : M.AllRegEndsMono)
    (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_strictDegMshFib_mixed_full M M' hM hM' hL hL'
    (regEndsMono_etrs_of_allRegEndsMono M hM hL hR) hU' (M.hasLCTotals_of_allRegEndsMono hM hR) c
    hc

/-! ### Packaging, open `n`-meshes -/

section StrictDegOpen

variable (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
  (hL' : M'.HasSingularLimits)

/-- The entrance path truss functor on mesh degeneracies in DD's sense of open `n`-meshes, into
the discrete space of truss degeneracies; continuous by DD Prop 4.82
(`MeshTower.isLocallyConstant_etrsStrictDegMsh`). -/
def etrsStrictDegMshMapOpen :
    C(MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat),
      DegTrussHomOpen M M' hM hM' hL hL') where
  toFun e := ⟨MeshTower.etrsStrictDegMsh _ _ e, MeshTower.etrsDegMsh_isDegeneracy _ _ _⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsStrictDegMsh
      (MeshTower.hasEntrBundles_of_isOpenTower hM hL)
      (MeshTower.hasEntrBundles_of_isOpenTower hM' hL') (f := StratMap.id pointStrat)).isOpen_fiber
      b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsStrictDegMshMapOpen (d : DegTrussHomOpen M M' hM hM' hL hL') :
    etrsStrictDegMshMapOpen M M' hM hM' hL hL' ⁻¹' {d} =
      MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- **The space of mesh degeneracies in DD's sense of open `n`-meshes with singular limits is
homotopy equivalent, through `ETrs`, to the discrete set of degeneracies of their entrance path
trusses** (DD Rmk 4.101 and Prop 4.82, open case). -/
theorem etrsStrictDegMshMapOpen_homotopyEquiv : ∃ g : C(DegTrussHomOpen M M' hM hM' hL hL',
      MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsStrictDegMshMapOpen M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsStrictDegMshMapOpen M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_strictDegMshFib_open_full M M' hM hM' hL hL' d.1 d.2).2
    exact (Homeomorph.setCongr
      (preimage_etrsStrictDegMshMapOpen M M' hM hM' hL hL' d)).contractibleSpace

/-- **The path components of the space of mesh degeneracies in DD's sense of open `n`-meshes with
singular limits are the degeneracies of their entrance path trusses.** -/
def zerothHomotopyStrictDegOpenEquiv :
    ZerothHomotopy (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) ≃
      DegTrussHomOpen M M' hM hM' hL hL' :=
  zerothHomotopyEquivOfFibres (etrsStrictDegMshMapOpen M M' hM hM' hL hL')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ := contractibleSpace_strictDegMshFib_open_full M M' hM hM' hL hL' d.1 d.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_strictDegMshFib_open_full M M' hM hM' hL hL' _
        (etrsStrictDegMshMapOpen M M' hM hM' hL hL' b).2).2
      have ha : a ∈ MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _
          (etrsStrictDegMshMapOpen M M' hM hM' hL hL' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.StrictDegMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyStrictDegOpenEquiv_mk
    (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyStrictDegOpenEquiv M M' hM hM' hL hL' (ZerothHomotopy.mk e) =
      etrsStrictDegMshMapOpen M M' hM hM' hL hL' e := rfl

include hM hM' hL hL' in
/-- **All homotopy groups of the space of mesh degeneracies in DD's sense of open `n`-meshes with
singular limits vanish**, at every base point and in every positive dimension. -/
theorem subsingleton_homotopyGroup_strictDeg_open (N : Type w) [Nonempty N]
    (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton
      (HomotopyGroup N (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsStrictDegMsh (MeshTower.hasEntrBundles_of_isOpenTower hM hL)
        (MeshTower.hasEntrBundles_of_isOpenTower hM' hL') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_strictDegMshFib_lc
    (MeshTower.hasLCTotals_of_isOpenTower hM) (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' _ _ _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset
    (etrsStrictDegMshMapOpen M M' hM hM' hL hL').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

end StrictDegOpen

/-! ### Packaging, mixed `n`-meshes -/

section StrictDegMixed

variable (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)

/-- The entrance path truss functor on mesh degeneracies in DD's sense of `n`-meshes with singular
limits, into the discrete space of truss degeneracies; continuous by DD Prop 4.82
(`MeshTower.isLocallyConstant_etrsStrictDegMsh`). -/
def etrsStrictDegMshMapMixed :
    C(MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat),
      DegTrussHomMixed M M' hM hM' hL hL') where
  toFun e := ⟨MeshTower.etrsStrictDegMsh _ _ e, MeshTower.etrsDegMsh_isDegeneracy _ _ _⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsStrictDegMsh
      (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
      (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')
      (f := StratMap.id pointStrat)).isOpen_fiber b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsStrictDegMshMapMixed (d : DegTrussHomMixed M M' hM hM' hL hL') :
    etrsStrictDegMshMapMixed M M' hM hM' hL hL' ⁻¹' {d} =
      MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- **`ETrs` on mesh degeneracies in DD's sense `M → M'` is a weak equivalence onto truss
degeneracies**: the map `ETrs` from the space of mesh degeneracies in DD's sense to the discrete
set of degeneracies of entrance path trusses is a homotopy equivalence and a bijection on path
components, and all homotopy groups of positive dimension of the space vanish. -/
def StrictDegWeakEquivMixed : Prop :=
  (∃ g : C(DegTrussHomMixed M M' hM hM' hL hL',
      MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsStrictDegMshMapMixed M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsStrictDegMshMapMixed M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _)) ∧
  (∃ E : ZerothHomotopy (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) ≃
      DegTrussHomMixed M M' hM hM' hL hL',
    ∀ e, E (ZerothHomotopy.mk e) = etrsStrictDegMshMapMixed M M' hM hM' hL hL' e) ∧
  ∀ (N : Type) [Nonempty N] (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
    Subsingleton (HomotopyGroup N (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) e)

variable (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
  (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
  (hLC : M.HasLCTotals)

include hU hU' hLC in
/-- **The space of mesh degeneracies in DD's sense of mixed `n`-meshes is homotopy equivalent,
through `ETrs`, to the discrete set of degeneracies of their entrance path trusses**, under the
hypotheses of `contractibleSpace_strictDegMshFib_mixed_full` (DD Rmk 4.101 and Prop 4.82). -/
theorem etrsStrictDegMshMapMixed_homotopyEquiv : ∃ g : C(DegTrussHomMixed M M' hM hM' hL hL',
      MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsStrictDegMshMapMixed M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsStrictDegMshMapMixed M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_strictDegMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC d.1
      d.2).2
    exact (Homeomorph.setCongr
      (preimage_etrsStrictDegMshMapMixed M M' hM hM' hL hL' d)).contractibleSpace

/-- **The path components of the space of mesh degeneracies in DD's sense of mixed `n`-meshes are
the degeneracies of their entrance path trusses**, under the hypotheses of
`contractibleSpace_strictDegMshFib_mixed_full`. -/
def zerothHomotopyStrictDegMixedEquiv :
    ZerothHomotopy (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) ≃
      DegTrussHomMixed M M' hM hM' hL hL' :=
  zerothHomotopyEquivOfFibres (etrsStrictDegMshMapMixed M M' hM hM' hL hL')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ :=
        contractibleSpace_strictDegMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC d.1 d.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_strictDegMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC _
        (etrsStrictDegMshMapMixed M M' hM hM' hL hL' b).2).2
      have ha : a ∈ MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _
          (etrsStrictDegMshMapMixed M M' hM hM' hL hL' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.StrictDegMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyStrictDegMixedEquiv_mk
    (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyStrictDegMixedEquiv M M' hM hM' hL hL' hU hU' hLC (ZerothHomotopy.mk e) =
      etrsStrictDegMshMapMixed M M' hM hM' hL hL' e := rfl

include hM hM' hL hL' hU hLC in
/-- **All homotopy groups of the space of mesh degeneracies in DD's sense of mixed `n`-meshes
vanish**, at every base point and in every positive dimension, when the source has monotone
regular ends and locally compact stage totals. -/
theorem subsingleton_homotopyGroup_strictDeg_mixed (N : Type w) [Nonempty N]
    (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton
      (HomotopyGroup N (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsStrictDegMsh (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
        (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_strictDegMshFib_lc hLC
    (M.hasPCells_of_regEndsMono hM hL hU) hM' hL' _ _ _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset
    (etrsStrictDegMshMapMixed M M' hM hM' hL hL').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

include hU hU' hLC in
/-- **`ETrs` on mesh degeneracies in DD's sense of mixed `n`-meshes is a weak equivalence onto
truss degeneracies**, when the entrance path trusses have monotone regular ends below the top and
the source has locally compact stage totals. -/
theorem strictDegWeakEquivMixed : StrictDegWeakEquivMixed M M' hM hM' hL hL' :=
  ⟨etrsStrictDegMshMapMixed_homotopyEquiv M M' hM hM' hL hL' hU hU' hLC,
    ⟨zerothHomotopyStrictDegMixedEquiv M M' hM hM' hL hL' hU hU' hLC, fun _ ↦ rfl⟩,
    fun N _ e ↦ subsingleton_homotopyGroup_strictDeg_mixed M M' hM hM' hL hL' hU hLC N e⟩

include hU' in
/-- **`ETrs` on mesh degeneracies in DD's sense is a weak equivalence onto truss degeneracies when
the source has monotone open ends at every stage**: no local compactness hypothesis. -/
theorem strictDegWeakEquivMixed_of_allRegEndsMono (hR : M.AllRegEndsMono) :
    StrictDegWeakEquivMixed M M' hM hM' hL hL' :=
  strictDegWeakEquivMixed M M' hM hM' hL hL' (regEndsMono_etrs_of_allRegEndsMono M hM hL hR) hU'
    (M.hasLCTotals_of_allRegEndsMono hM hR)

end StrictDegMixed

/-- **`ETrs` on mesh degeneracies in DD's sense of 1-meshes of any end types is a weak equivalence
onto truss degeneracies.** -/
theorem strictDegWeakEquivMixed_one (M M' : NMesh 1) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits) :
    StrictDegWeakEquivMixed M M' hM hM' hL hL' :=
  strictDegWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_one _)
    M.allRegEndsMono_one

end NMesh

/-- **`ETrs` on mesh degeneracies in DD's sense of open `n`-meshes is a weak equivalence onto
truss degeneracies** (DD Term 4.17, Term 4.59, Rmk 4.101 and Prop 4.82): for open `n`-meshes `M`,
`M'` with singular limits, the map `ETrs` from the space of mesh degeneracies `M → M'` in DD's
sense to the discrete set of degeneracies of entrance path trusses is a homotopy equivalence and a
bijection on path components, and all homotopy groups of positive dimension of the space vanish. -/
def MeshStrictDegWeakEquivOpen (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    (∃ g : C(NMesh.DegTrussHomOpen M M' hM hM' hL hL',
        MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
      (g.comp (NMesh.etrsStrictDegMshMapOpen M M' hM hM' hL hL')).Homotopic
          (ContinuousMap.id _) ∧
        ((NMesh.etrsStrictDegMshMapOpen M M' hM hM' hL hL').comp g).Homotopic
          (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) ≃
        NMesh.DegTrussHomOpen M M' hM hM' hL hL',
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsStrictDegMshMapOpen M M' hM hM' hL hL' e) ∧
    ∀ (N : Type) [Nonempty N] (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
      Subsingleton
        (HomotopyGroup N (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) e)

/-- `ETrs` on mesh degeneracies in DD's sense of open `n`-meshes is a weak equivalence onto truss
degeneracies. -/
theorem meshStrictDegWeakEquivOpen (n : ℕ) : MeshStrictDegWeakEquivOpen n :=
  fun M M' hM hM' hL hL' ↦
    ⟨NMesh.etrsStrictDegMshMapOpen_homotopyEquiv M M' hM hM' hL hL',
      ⟨NMesh.zerothHomotopyStrictDegOpenEquiv M M' hM hM' hL hL', fun _ ↦ rfl⟩,
      fun N _ e ↦ NMesh.subsingleton_homotopyGroup_strictDeg_open M M' hM hM' hL hL' N e⟩

/-- **`ETrs` on mesh degeneracies in DD's sense of mixed `n`-meshes is a weak equivalence onto
truss degeneracies** (DD Term 4.17, Term 4.59, Rmk 4.101 and Prop 4.82): for `n`-meshes `M`, `M'`
with singular limits whose entrance path trusses have monotone regular ends below the top, when
the stage totals of `M` are locally compact. -/
def MeshStrictDegWeakEquivMixed (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono →
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono →
    M.HasLCTotals → NMesh.StrictDegWeakEquivMixed M M' hM hM' hL hL'

/-- `ETrs` on mesh degeneracies in DD's sense of mixed `n`-meshes is a weak equivalence onto truss
degeneracies. -/
theorem meshStrictDegWeakEquivMixed (n : ℕ) : MeshStrictDegWeakEquivMixed n :=
  fun M M' hM hM' hL hL' hU hU' hLC ↦ NMesh.strictDegWeakEquivMixed M M' hM hM' hL hL' hU hU' hLC

/-- **`ETrs` on mesh degeneracies in DD's sense is a weak equivalence onto truss degeneracies for
`n`-meshes whose source has monotone open ends at every stage**, when the entrance path truss of
the target has monotone regular ends below the top. -/
def MeshStrictDegWeakEquivMixedMono (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits), M.AllRegEndsMono →
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono →
    NMesh.StrictDegWeakEquivMixed M M' hM hM' hL hL'

/-- `ETrs` on mesh degeneracies in DD's sense is a weak equivalence onto truss degeneracies for
`n`-meshes whose source has monotone open ends at every stage. -/
theorem meshStrictDegWeakEquivMixedMono (n : ℕ) : MeshStrictDegWeakEquivMixedMono n :=
  fun M M' hM hM' hL hL' hR hU' ↦
    NMesh.strictDegWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' hU' hR

/-- **`ETrs` on mesh degeneracies in DD's sense of 1-meshes is a weak equivalence onto truss
degeneracies**, for 1-meshes with singular limits of any end types. -/
def MeshStrictDegWeakEquivOne : Prop :=
  ∀ (M M' : NMesh 1) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits), NMesh.StrictDegWeakEquivMixed M M' hM hM' hL hL'

/-- `ETrs` on mesh degeneracies in DD's sense of 1-meshes is a weak equivalence onto truss
degeneracies. -/
theorem meshStrictDegWeakEquivOne : MeshStrictDegWeakEquivOne :=
  fun M M' hM hM' hL hL' ↦ NMesh.strictDegWeakEquivMixed_one M M' hM hM' hL hL'

end FCT.Mesh
