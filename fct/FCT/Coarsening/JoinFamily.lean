module

public import FCT.Coarsening.Join
public import FCT.Realization.Tower
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Joins of families of 1-meshes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering): Def 5.2.11 (joins of mesh
bundles), the fibre part of Lemma 5.2.14 (the join of two 1-mesh bundles with the same support is
a stratified bundle with 1-mesh fibres) and Lemma 5.2.16 for 1-mesh families;
`docs/ReferenceResults.md` row DD10.

## Setting

`F : MeshFamily σ` and `F' : MeshFamily σ'` are families of 1-meshes over the same space `B`, for
two base stratifications, with the same support (`F'.supp b = F.supp b`).  Their total spaces
are then the same subset of `B × ℝ`, which we take to be `F.total`.  On it we join the two total
stratifications (`MeshJoin.T`), and on `B` the two base stratifications (`join σ σ'`).

## The join cuts

A join stratum is *singular* (`MeshJoin.JSing`) when all its points are cuts of both families.
The *join cuts* over `b` (`MeshJoin.jcut`) are the points of the fibre whose join stratum is
singular, and the *join height* (`MeshJoin.jh`) of a point counts the join cuts below it, as
`MeshFamily.height` does for a single family.

**`MeshJoin.T_eq_iff`**: two points lie in the same join stratum exactly when they lie over the
same join stratum of the base and have the same join height.  So the join strata are the sheets
of a family of 1-meshes over the join of the bases: singular strata are graphs of join cuts over
a whole base join stratum, and regular strata are the regions between consecutive join cuts.
The number of join cuts is constant on base join strata (`MeshJoin.card_jcut_eq`).

## The proof

Over a stratum `s` of either base, a join stratum is a union of sheets of that family.  So the
join cuts over `s` are the cuts of a fixed set of indices, and the join height is a function of
the sheet (`MeshJoin.jh_eq_of_lab_eq`).  Within one fibre, between consecutive join cuts, the join
stratum is locally constant (`MeshJoin.T_eq_of_fibre`).  This is clear away from points that are
cuts of both families.  At such a point `w` of a join stratum `K` that is not singular, if the
points just below `w` are not in `K`, the set of points of `K` with this property is a union of
sheets of both families (`MeshJoin.isSat_lowOut`), hence all of `K`.  Then `K` has no regular
points of either family, so it is singular.  The same holds above.  Finally, the property "the
fibre points of a given join height lie in a given join stratum" is constant on base strata of
both families, hence on base join strata (`FCT.Mesh.eq_of_join_eq`).

No continuity, finiteness or constructibility is needed for this part.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Relation

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} (F : MeshFamily σ)

/-- The sheet label of a point of `B × ℝ`: its base stratum and its height. -/
def lab (p : B × ℝ) : S × ℕ := (σ p.1, F.height p.1 p.2)

lemma tot_eq_lab (p : F.total) : F.tot p = F.lab p.1 := rfl

variable {F}

lemma mem_supp_of_lt {b : B} {y : ℝ} (h₁ : F.lo b < y) (h₂ : y < F.hi b) : y ∈ F.supp b :=
  ⟨Or.inl h₁, Or.inl h₂⟩

lemma lo_le_cut {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) : F.lo b ≤ F.cut (σ b) i b := by
  rcases (F.cut_mem b hi).1 with h | ⟨-, h⟩
  exacts [h.le, h.ge]

lemma cut_le_hi {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) : F.cut (σ b) i b ≤ F.hi b := by
  rcases (F.cut_mem b hi).2 with h | ⟨-, h⟩
  exacts [h.le, h.le]

lemma cut_mem_supp {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) : F.cut (σ b) i b ∈ F.supp b :=
  F.cut_mem b hi

lemma height_cut {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) :
    F.height b (F.cut (σ b) i b) = 2 * i + 1 :=
  F.height_eq_odd_iff.2 ⟨hi, rfl⟩

/-- A point of the support that is not a cut lies strictly inside the realization bounds. -/
lemma lt_of_notMem {b : B} {y : ℝ} (hy : y ∈ F.supp b) (hc : y ∉ F.cutSet b) :
    F.lo b < y ∧ y < F.hi b := by
  refine ⟨?_, ?_⟩
  · rcases hy.1 with h | ⟨hcl, rfl⟩
    · exact h
    · obtain ⟨hpos, hcut⟩ := F.lo_cut b hcl
      exact absurd (F.mem_cutSet.2 ⟨0, hpos, hcut⟩) hc
  · rcases hy.2 with h | ⟨hcl, rfl⟩
    · exact h
    · obtain ⟨hpos, hcut⟩ := F.hi_cut b hcl
      exact absurd (F.mem_cutSet.2 ⟨_, by omega, hcut⟩) hc

/-- A point of the support strictly between the cuts `i - 1` and `i` has height `2 i`. -/
lemma height_eq_of_between {b : B} {y : ℝ} {i : ℕ} (hi : i ≤ F.ncut (σ b))
    (h₁ : ∀ j, j + 1 = i → F.cut (σ b) j b < y) (h₂ : i < F.ncut (σ b) → y < F.cut (σ b) i b) :
    F.height b y = 2 * i := by
  have hc : y ∉ F.cutSet b := by
    intro hy
    obtain ⟨j, hj, rfl⟩ := F.mem_cutSet.1 hy
    rcases lt_or_ge j i with hji | hji
    · exact (h₁ (i - 1) (by omega)).not_ge (F.cut_le (by omega) (by omega))
    · exact (h₂ (by omega)).not_ge (F.cut_le hji hj)
  rw [F.height_even_of_notMem hc]
  congr 1
  apply le_antisymm
  · rcases lt_or_eq_of_le hi with hlt | heq
    · by_contra h
      exact (h₂ hlt).not_gt ((cut_lt_iff_below hlt).2 (by omega))
    · exact heq ▸ below_le_ncut b y
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · omega
    · have := (cut_lt_iff_below (F := F) (b := b) (y := y) (j := i - 1) (by omega)).1
        (h₁ _ (by omega))
      omega

/-- Away from the cuts, the height is locally constant. -/
theorem eventually_height_of_notMem {b : B} {y : ℝ} (hy : y ∈ F.supp b)
    (hc : y ∉ F.cutSet b) :
    ∀ᶠ y' in 𝓝 y, y' ∈ F.supp b ∧ F.height b y' = F.height b y := by
  obtain ⟨hlo, hhi⟩ := lt_of_notMem hy hc
  set i := F.below b y
  have hi : i ≤ F.ncut (σ b) := below_le_ncut b y
  have hyh : F.height b y = 2 * i := F.height_even_of_notMem hc
  have e₁ : ∀ᶠ y' in 𝓝 y, ∀ j, j + 1 = i → F.cut (σ b) j b < y' := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · exact Eventually.of_forall fun y' j hj ↦ by omega
    · have : F.cut (σ b) (i - 1) b < y := (cut_lt_iff_below (by omega)).2 (by omega)
      filter_upwards [eventually_gt_nhds this] with y' hy' j hj
      rwa [show j = i - 1 by omega]
  have e₂ : ∀ᶠ y' in 𝓝 y, i < F.ncut (σ b) → y' < F.cut (σ b) i b := by
    by_cases hlt : i < F.ncut (σ b)
    · have hne : F.cut (σ b) i b ≠ y := fun h ↦ hc (F.mem_cutSet.2 ⟨i, hlt, h⟩)
      have : y < F.cut (σ b) i b := by
        refine lt_of_le_of_ne (not_lt.1 fun h ↦ ?_) hne.symm
        have := (cut_lt_iff_below hlt).1 h
        omega
      filter_upwards [eventually_lt_nhds this] with y' hy' _ using hy'
    · exact Eventually.of_forall fun _ h ↦ absurd h hlt
  filter_upwards [e₁, e₂, eventually_gt_nhds hlo, eventually_lt_nhds hhi] with y' h₁ h₂ h₃ h₄
  exact ⟨mem_supp_of_lt h₃ h₄, (height_eq_of_between hi h₁ h₂).trans hyh.symm⟩

/-- Just below a cut that is not a closed lower end, the points have the height of the interval
below the cut. -/
theorem eventually_height_below {b : B} {i : ℕ} (hi : i < F.ncut (σ b))
    (hlo : ¬ (i = 0 ∧ F.loClosed (σ b))) :
    ∀ᶠ y' in 𝓝[<] (F.cut (σ b) i b), y' ∈ F.supp b ∧ F.height b y' = 2 * i := by
  have hlo' : F.lo b < F.cut (σ b) i b := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rcases (F.cut_mem b hi).1 with h | ⟨hcl, -⟩
      · exact h
      · exact absurd ⟨rfl, hcl⟩ hlo
    · exact (lo_le_cut (by omega)).trans_lt (F.cut_lt b hpos hi)
  have e₁ : ∀ᶠ y' in 𝓝 (F.cut (σ b) i b), ∀ j, j + 1 = i → F.cut (σ b) j b < y' := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · exact Eventually.of_forall fun y' j hj ↦ by omega
    · filter_upwards [eventually_gt_nhds (F.cut_lt b (show i - 1 < i by omega) hi)] with y' hy' j hj
      rwa [show j = i - 1 by omega]
  filter_upwards [nhdsWithin_le_nhds e₁, nhdsWithin_le_nhds (eventually_gt_nhds hlo'),
    self_mem_nhdsWithin] with y' h₁ h₃ (h₄ : y' < _)
  exact ⟨mem_supp_of_lt h₃ (h₄.trans_le (cut_le_hi hi)),
    height_eq_of_between hi.le h₁ fun _ ↦ h₄⟩

/-- Just above a cut that is not a closed upper end, the points have the height of the interval
above the cut. -/
theorem eventually_height_above {b : B} {i : ℕ} (hi : i < F.ncut (σ b))
    (hhi : ¬ (i + 1 = F.ncut (σ b) ∧ F.hiClosed (σ b))) :
    ∀ᶠ y' in 𝓝[>] (F.cut (σ b) i b), y' ∈ F.supp b ∧ F.height b y' = 2 * (i + 1) := by
  have hhi' : F.cut (σ b) i b < F.hi b := by
    by_cases hlast : i + 1 = F.ncut (σ b)
    · rcases (F.cut_mem b hi).2 with h | ⟨hcl, -⟩
      · exact h
      · exact absurd ⟨hlast, hcl⟩ hhi
    · exact (F.cut_lt b (show i < i + 1 by omega) (by omega)).trans_le (cut_le_hi (by omega))
  have e₂ : ∀ᶠ y' in 𝓝 (F.cut (σ b) i b), i + 1 < F.ncut (σ b) →
      y' < F.cut (σ b) (i + 1) b := by
    by_cases hlt : i + 1 < F.ncut (σ b)
    · filter_upwards [eventually_lt_nhds (F.cut_lt b (show i < i + 1 by omega) hlt)] with y' hy' _
      exact hy'
    · exact Eventually.of_forall fun _ h ↦ absurd h hlt
  filter_upwards [nhdsWithin_le_nhds e₂, nhdsWithin_le_nhds (eventually_lt_nhds hhi'),
    self_mem_nhdsWithin] with y' h₂ h₃ (h₄ : _ < y')
  refine ⟨mem_supp_of_lt ((lo_le_cut hi).trans_lt h₄) h₃,
    height_eq_of_between (by omega) (fun j hj ↦ ?_) h₂⟩
  rwa [show j = i by omega]

/-- Nothing of the support lies below a closed lower end. -/
lemma notMem_supp_of_lt_lo {b : B} {y : ℝ} (h : y < F.lo b) : y ∉ F.supp b :=
  fun hy ↦ h.not_ge (F.lo_le_of_mem hy)

/-- Nothing of the support lies above a closed upper end. -/
lemma notMem_supp_of_hi_lt {b : B} {y : ℝ} (h : F.hi b < y) : y ∉ F.supp b :=
  fun hy ↦ h.not_ge (F.le_hi_of_mem hy)

/-- Comparing a point with a cut is comparing heights. -/
lemma cut_lt_iff_height {b : B} {y : ℝ} {j : ℕ} (hj : j < F.ncut (σ b)) :
    F.cut (σ b) j b < y ↔ 2 * j + 1 < F.height b y := by
  rw [lt_iff_le_and_ne, cut_le_iff_height hj]
  constructor
  · rintro ⟨h, hne⟩
    refine lt_of_le_of_ne h fun he ↦ hne ?_
    exact ((F.height_eq_odd_iff (i := j)).1 he.symm).2.symm
  · intro h
    exact ⟨h.le, fun he ↦ by rw [← he, height_cut hj] at h; omega⟩

/-- Two points over one stratum with the same height: a point over any other point of the
stratum has the same label. -/
lemma exists_lab_eq {b b' : B} (hbb' : σ b' = σ b) {y : ℝ} (hy : y ∈ F.supp b) :
    ∃ y' ∈ F.supp b', F.lab (b', y') = F.lab (b, y) := by
  obtain ⟨y', hy', hh⟩ := exists_height (F := F) b' (k := F.height b y)
    (hbb' ▸ minH_le_height hy) (hbb' ▸ height_le_maxH hy)
  exact ⟨y', hy', Prod.ext hbb' hh⟩

end MeshFamily

/-! ### The join of two families with the same support -/

namespace MeshJoin

variable {B : Type*} [TopologicalSpace B] {S S' : Type*} {σ : B → S} {σ' : B → S'}
  (F : MeshFamily σ) (F' : MeshFamily σ')

/-- The first total stratification, on `F.total`. -/
def τ₁ (p : F.total) : S × ℕ := F.lab p.1

/-- The second total stratification, on `F.total`. -/
def τ₂ (p : F.total) : S' × ℕ := F'.lab p.1

/-- **The join of the total stratifications** (DD Def 5.2.11). -/
def T : F.total → JoinLab (τ₁ F) (τ₂ F F') := join _ _

/-- Points that are cuts of both families. -/
def DS (r : F.total) : Prop := r.1.2 ∈ F.cutSet r.1.1 ∧ r.1.2 ∈ F'.cutSet r.1.1

/-- A singular join stratum: all its points are cuts of both families. -/
def JSing (K : JoinLab (τ₁ F) (τ₂ F F')) : Prop := ∀ r, T F F' r = K → DS F F' r

open Classical in
/-- **The join cuts** over `b`: the points of the fibre whose join stratum is singular. -/
def jcut (b : B) : Finset ℝ :=
  (F.cutSet b).filter fun y ↦ ∃ h : (b, y) ∈ F.total, JSing F F' (T F F' ⟨(b, y), h⟩)

open Classical in
/-- **The join height**: twice the number of join cuts below, plus one at a join cut. -/
def jh (p : F.total) : ℕ :=
  2 * ((jcut F F' p.1.1).filter (· < p.1.2)).card + if p.1.2 ∈ jcut F F' p.1.1 then 1 else 0

variable {F F'}

lemma mem_jcut_iff {b : B} {y : ℝ} :
    y ∈ jcut F F' b ↔ ∃ h : (b, y) ∈ F.total, JSing F F' (T F F' ⟨(b, y), h⟩) := by
  classical
  unfold jcut
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨h, hs⟩ ↦ ⟨(hs _ rfl).1, h, hs⟩⟩

lemma T_eq_of_τ₁ {p q : F.total} (h : F.lab p.1 = F.lab q.1) : T F F' p = T F F' q :=
  join_eq_of_left h

lemma T_eq_of_τ₂ {p q : F.total} (h : F'.lab p.1 = F'.lab q.1) : T F F' p = T F F' q :=
  join_eq_of_right h

/-! #### Generators

The statements below hold for either family `G ∈ {F, F'}`: a family with the same support whose
sheets lie in join strata and whose cut set contains the doubly singular points. -/

section Generator

variable {K : Type*} {κ : B → K} {G : MeshFamily κ}

/-- `G` is one of the two families being joined. -/
structure IsGen (F : MeshFamily σ) (F' : MeshFamily σ') (G : MeshFamily κ) : Prop where
  supp_eq : ∀ b, G.supp b = F.supp b
  coarsens : Coarsens (T F F') fun p : F.total ↦ G.lab p.1
  cut_of_ds : ∀ r, DS F F' r → r.1.2 ∈ G.cutSet r.1.1

variable (F F') in
lemma isGen_left : IsGen F F' F :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ T_eq_of_τ₁, fun _ h ↦ h.1⟩

lemma isGen_right (hs : ∀ b, F'.supp b = F.supp b) : IsGen F F' F' :=
  ⟨hs, fun _ _ ↦ T_eq_of_τ₂, fun _ h ↦ h.2⟩

variable (hG : IsGen F F' G)
include hG

lemma IsGen.mem_total {b : B} {y : ℝ} (hy : y ∈ G.supp b) : (b, y) ∈ F.total := by
  show y ∈ F.supp b
  rwa [← hG.supp_eq]

/-- The cut `i` over `b`, as a point of the total space. -/
def IsGen.cutPt {b : B} {i : ℕ} (hi : i < G.ncut (κ b)) : F.total :=
  ⟨(b, G.cut (κ b) i b), hG.mem_total (MeshFamily.cut_mem_supp hi)⟩

omit hG in
variable (F F' G) in
/-- The cut `i` over the stratum `k` of `G` lies in a singular join stratum. -/
def Good (k : K) (i : ℕ) : Prop :=
  ∀ r : F.total, G.lab r.1 = (k, 2 * i + 1) → JSing F F' (T F F' r)

lemma IsGen.good_iff {b : B} {i : ℕ} (hi : i < G.ncut (κ b)) :
    Good F F' G (κ b) i ↔ JSing F F' (T F F' (hG.cutPt hi)) := by
  refine ⟨fun h ↦ h _ (Prod.ext rfl (MeshFamily.height_cut hi)), fun h r hr ↦ ?_⟩
  rwa [hG.coarsens r (hG.cutPt hi) (hr.trans (Prod.ext rfl (MeshFamily.height_cut hi).symm))]

/-- Over a stratum of `G`, the join cuts are the cuts of the good indices. -/
lemma IsGen.mem_jcut_iff {b : B} {y : ℝ} :
    y ∈ jcut F F' b ↔ ∃ i < G.ncut (κ b), Good F F' G (κ b) i ∧ y = G.cut (κ b) i b := by
  rw [MeshJoin.mem_jcut_iff]
  constructor
  · rintro ⟨h, hs⟩
    have := hG.cut_of_ds _ (hs _ rfl)
    obtain ⟨i, hi, he⟩ := G.mem_cutSet.1 this
    have he : G.cut (κ b) i b = y := he
    subst he
    exact ⟨i, hi, (hG.good_iff hi).2 hs, rfl⟩
  · rintro ⟨i, hi, hs, rfl⟩
    exact ⟨_, (hG.good_iff hi).1 hs⟩

open Classical in
/-- The join cuts below a point, as indices of cuts of `G`. -/
lemma IsGen.filter_jcut_lt (b : B) (y : ℝ) :
    (jcut F F' b).filter (· < y) =
      ((Finset.range (G.ncut (κ b))).filter fun i ↦
        Good F F' G (κ b) i ∧ 2 * i + 1 < G.height b y).image fun i ↦ G.cut (κ b) i b := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, hG.mem_jcut_iff]
  constructor
  · rintro ⟨⟨i, hi, hs, rfl⟩, hc⟩
    exact ⟨i, ⟨hi, hs, (MeshFamily.cut_lt_iff_height hi).1 hc⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hs, hlt⟩, rfl⟩
    exact ⟨⟨i, hi, hs, rfl⟩, (MeshFamily.cut_lt_iff_height hi).2 hlt⟩

omit hG in
lemma injOn_cut (b : B) (P : ℕ → Prop) [DecidablePred P] :
    Set.InjOn (fun i ↦ G.cut (κ b) i b) ↑((Finset.range (G.ncut (κ b))).filter P) := by
  intro i hi j hj hij
  simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi hj
  exact G.cut_injective hi.1 hj.1 hij

open Classical in
lemma IsGen.card_filter_jcut_lt (b : B) (y : ℝ) :
    ((jcut F F' b).filter (· < y)).card =
      ((Finset.range (G.ncut (κ b))).filter fun i ↦
        Good F F' G (κ b) i ∧ 2 * i + 1 < G.height b y).card := by
  rw [hG.filter_jcut_lt b y, Finset.card_image_of_injOn (injOn_cut b _)]

lemma IsGen.mem_jcut_iff_height (b : B) (y : ℝ) :
    y ∈ jcut F F' b ↔ ∃ i, Good F F' G (κ b) i ∧ G.height b y = 2 * i + 1 := by
  rw [hG.mem_jcut_iff]
  constructor
  · rintro ⟨i, hi, hs, rfl⟩
    exact ⟨i, hs, MeshFamily.height_cut hi⟩
  · rintro ⟨i, hs, he⟩
    obtain ⟨hi, rfl⟩ := G.height_eq_odd_iff.1 he
    exact ⟨i, hi, hs, rfl⟩

/-- **The join height is constant on the sheets of either family.** -/
theorem IsGen.jh_eq_of_lab_eq {p q : F.total} (h : G.lab p.1 = G.lab q.1) :
    jh F F' p = jh F F' q := by
  classical
  have hκ : κ q.1.1 = κ p.1.1 := (congrArg Prod.fst h).symm
  have hh : G.height q.1.1 q.1.2 = G.height p.1.1 p.1.2 := (congrArg Prod.snd h).symm
  have hcard : ((jcut F F' p.1.1).filter (· < p.1.2)).card =
      ((jcut F F' q.1.1).filter (· < q.1.2)).card := by
    rw [hG.card_filter_jcut_lt, hG.card_filter_jcut_lt, hκ, hh]
  have hmem : p.1.2 ∈ jcut F F' p.1.1 ↔ q.1.2 ∈ jcut F F' q.1.1 := by
    rw [hG.mem_jcut_iff_height, hG.mem_jcut_iff_height, hκ, hh]
  unfold jh
  rw [hcard]
  congr 1
  exact if_congr hmem rfl rfl

open Classical in
lemma IsGen.jcut_eq (b : B) :
    jcut F F' b = ((Finset.range (G.ncut (κ b))).filter fun i ↦ Good F F' G (κ b) i).image
      fun i ↦ G.cut (κ b) i b := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, hG.mem_jcut_iff]
  exact ⟨fun ⟨i, hi, hs, he⟩ ↦ ⟨i, ⟨hi, hs⟩, he.symm⟩, fun ⟨i, ⟨hi, hs⟩, he⟩ ↦ ⟨i, hi, hs, he.symm⟩⟩

/-- The number of join cuts is constant on the strata of either base. -/
theorem IsGen.card_jcut_eq {b b' : B} (hbb' : κ b' = κ b) :
    (jcut F F' b').card = (jcut F F' b).card := by
  classical
  rw [hG.jcut_eq, hG.jcut_eq, Finset.card_image_of_injOn (injOn_cut _ _),
    Finset.card_image_of_injOn (injOn_cut _ _), hbb']

end Generator

/-! #### Points just outside a join stratum -/

variable (F F') in
/-- The points just below `r` in its fibre lie outside the join stratum `K` of `r`. -/
def LowOut (K : JoinLab (τ₁ F) (τ₂ F F')) (r : F.total) : Prop :=
  T F F' r = K ∧ ∀ᶠ y in 𝓝[<] r.1.2, ∀ h : (r.1.1, y) ∈ F.total, T F F' ⟨(r.1.1, y), h⟩ ≠ K

variable (F F') in
/-- The points just above `r` in its fibre lie outside the join stratum `K` of `r`. -/
def HighOut (K : JoinLab (τ₁ F) (τ₂ F F')) (r : F.total) : Prop :=
  T F F' r = K ∧ ∀ᶠ y in 𝓝[>] r.1.2, ∀ h : (r.1.1, y) ∈ F.total, T F F' ⟨(r.1.1, y), h⟩ ≠ K

section Generator

variable {K : Type*} {κ : B → K} {G : MeshFamily κ} (hG : IsGen F F' G)
include hG

lemma IsGen.mem_supp (p : F.total) : p.1.2 ∈ G.supp p.1.1 := by
  rw [hG.supp_eq]; exact p.2

/-- Away from the cuts of `G`, the join stratum is locally constant in the fibre. -/
lemma IsGen.eventually_T_of_notMem {b : B} {w : ℝ} (hw : (b, w) ∈ F.total)
    (hc : w ∉ G.cutSet b) :
    ∀ᶠ z in 𝓝 w, ∀ h : (b, z) ∈ F.total, T F F' ⟨(b, z), h⟩ = T F F' ⟨(b, w), hw⟩ := by
  filter_upwards [G.eventually_height_of_notMem (hG.mem_supp ⟨_, hw⟩) hc] with z hz h
  exact hG.coarsens _ _ (Prod.ext rfl hz.2)

/-- A point whose fibre neighbours below leave its join stratum is a cut of `G`. -/
lemma IsGen.mem_cutSet_of_lowOut {L : JoinLab (τ₁ F) (τ₂ F F')} {r : F.total}
    (hr : LowOut F F' L r) : r.1.2 ∈ G.cutSet r.1.1 := by
  by_contra hc
  obtain ⟨z, hz, hz'⟩ := (((G.eventually_height_of_notMem (hG.mem_supp r) hc).filter_mono
    nhdsWithin_le_nhds).and hr.2).exists
  exact hz' (hG.mem_total hz.1)
    ((hG.coarsens ⟨(r.1.1, z), hG.mem_total hz.1⟩ r (Prod.ext rfl hz.2)).trans hr.1)

/-- A point whose fibre neighbours above leave its join stratum is a cut of `G`. -/
lemma IsGen.mem_cutSet_of_highOut {L : JoinLab (τ₁ F) (τ₂ F F')} {r : F.total}
    (hr : HighOut F F' L r) : r.1.2 ∈ G.cutSet r.1.1 := by
  by_contra hc
  obtain ⟨z, hz, hz'⟩ := (((G.eventually_height_of_notMem (hG.mem_supp r) hc).filter_mono
    nhdsWithin_le_nhds).and hr.2).exists
  exact hz' (hG.mem_total hz.1)
    ((hG.coarsens ⟨(r.1.1, z), hG.mem_total hz.1⟩ r (Prod.ext rfl hz.2)).trans hr.1)

/-- **Leaving a join stratum downwards is a property of sheets** of either family. -/
theorem IsGen.isSat_lowOut (L : JoinLab (τ₁ F) (τ₂ F F')) :
    IsSat (fun p : F.total ↦ G.lab p.1) {r | LowOut F F' L r} := by
  rintro r r' hrr' ⟨hrK, hev⟩
  have hκ : κ r'.1.1 = κ r.1.1 := (congrArg Prod.fst hrr').symm
  have hh : G.height r'.1.1 r'.1.2 = G.height r.1.1 r.1.2 := (congrArg Prod.snd hrr').symm
  refine ⟨(hG.coarsens r r' hrr').symm.trans hrK, ?_⟩
  have hc := hG.mem_cutSet_of_lowOut ⟨hrK, hev⟩
  obtain ⟨i, hi, hci⟩ := G.mem_cutSet.1 hc
  have hi' : i < G.ncut (κ r'.1.1) := hκ ▸ hi
  have hr'c : r'.1.2 = G.cut (κ r'.1.1) i r'.1.1 := by
    have : G.height r'.1.1 r'.1.2 = 2 * i + 1 := by rw [hh, ← hci, MeshFamily.height_cut hi]
    exact (G.height_eq_odd_iff.1 this).2
  by_cases hlo : i = 0 ∧ G.loClosed (κ r.1.1)
  · -- nothing of the support lies below a closed lower end
    have hlo' : G.cut (κ r'.1.1) i r'.1.1 = G.lo r'.1.1 := by
      rw [hlo.1]; exact (G.lo_cut r'.1.1 (hκ ▸ hlo.2)).2
    filter_upwards [self_mem_nhdsWithin] with z (hz : z < r'.1.2) h
    exact absurd (hG.mem_supp ⟨_, h⟩)
      (MeshFamily.notMem_supp_of_lt_lo (b := r'.1.1) (hz.trans_eq (hr'c.trans hlo')))
  · have hlo' : ¬ (i = 0 ∧ G.loClosed (κ r'.1.1)) := hκ ▸ hlo
    have e := G.eventually_height_below hi hlo
    rw [hci] at e
    obtain ⟨z₀, hz₀, hz₀'⟩ := (hev.and e).exists
    have e' := G.eventually_height_below hi' hlo'
    rw [← hr'c] at e'
    filter_upwards [e'] with z hz h
    have := hG.coarsens ⟨(r'.1.1, z), h⟩ ⟨(r.1.1, z₀), hG.mem_total hz₀'.1⟩
      (Prod.ext hκ (hz.2.trans hz₀'.2.symm))
    rw [this]
    exact hz₀ _

/-- **Leaving a join stratum upwards is a property of sheets** of either family. -/
theorem IsGen.isSat_highOut (L : JoinLab (τ₁ F) (τ₂ F F')) :
    IsSat (fun p : F.total ↦ G.lab p.1) {r | HighOut F F' L r} := by
  rintro r r' hrr' ⟨hrK, hev⟩
  have hκ : κ r'.1.1 = κ r.1.1 := (congrArg Prod.fst hrr').symm
  have hh : G.height r'.1.1 r'.1.2 = G.height r.1.1 r.1.2 := (congrArg Prod.snd hrr').symm
  refine ⟨(hG.coarsens r r' hrr').symm.trans hrK, ?_⟩
  have hc := hG.mem_cutSet_of_highOut ⟨hrK, hev⟩
  obtain ⟨i, hi, hci⟩ := G.mem_cutSet.1 hc
  have hi' : i < G.ncut (κ r'.1.1) := hκ ▸ hi
  have hr'c : r'.1.2 = G.cut (κ r'.1.1) i r'.1.1 := by
    have : G.height r'.1.1 r'.1.2 = 2 * i + 1 := by rw [hh, ← hci, MeshFamily.height_cut hi]
    exact (G.height_eq_odd_iff.1 this).2
  by_cases hhi : i + 1 = G.ncut (κ r.1.1) ∧ G.hiClosed (κ r.1.1)
  · have hhi' : G.cut (κ r'.1.1) i r'.1.1 = G.hi r'.1.1 := by
      have := (G.hi_cut r'.1.1 (hκ ▸ hhi.2)).2
      rwa [show G.ncut (κ r'.1.1) - 1 = i by rw [hκ]; omega] at this
    filter_upwards [self_mem_nhdsWithin] with z (hz : r'.1.2 < z) h
    exact absurd (hG.mem_supp ⟨_, h⟩)
      (MeshFamily.notMem_supp_of_hi_lt (b := r'.1.1) ((hr'c.trans hhi').symm.trans_lt hz))
  · have hhi' : ¬ (i + 1 = G.ncut (κ r'.1.1) ∧ G.hiClosed (κ r'.1.1)) := hκ ▸ hhi
    have e := G.eventually_height_above hi hhi
    rw [hci] at e
    obtain ⟨z₀, hz₀, hz₀'⟩ := (hev.and e).exists
    have e' := G.eventually_height_above hi' hhi'
    rw [← hr'c] at e'
    filter_upwards [e'] with z hz h
    have := hG.coarsens ⟨(r'.1.1, z), h⟩ ⟨(r.1.1, z₀), hG.mem_total hz₀'.1⟩
      (Prod.ext hκ (hz.2.trans hz₀'.2.symm))
    rw [this]
    exact hz₀ _

/-- Below a point of a join stratum `L` that is not singular, the fibre stays in `L`, provided
the join strata leaving downwards are singular. -/
lemma IsGen.eventually_below {b : B} {w : ℝ} (hw : (b, w) ∈ F.total)
    (hno : ¬ LowOut F F' (T F F' ⟨(b, w), hw⟩) ⟨(b, w), hw⟩) :
    ∀ᶠ z in 𝓝[<] w, ∀ h : (b, z) ∈ F.total, T F F' ⟨(b, z), h⟩ = T F F' ⟨(b, w), hw⟩ := by
  by_cases hc : w ∈ G.cutSet b
  · obtain ⟨i, hi, hci⟩ := G.mem_cutSet.1 hc
    by_cases hlo : i = 0 ∧ G.loClosed (κ b)
    · have hlo' : G.cut (κ b) i b = G.lo b := by rw [hlo.1]; exact (G.lo_cut b hlo.2).2
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < w) h
      exact absurd (hG.mem_supp ⟨_, h⟩)
        (MeshFamily.notMem_supp_of_lt_lo (b := b) (hz.trans_eq (hci.symm.trans hlo')))
    · have e := G.eventually_height_below hi hlo
      rw [hci] at e
      obtain ⟨z₀, hz₀⟩ := e.exists
      have hz₀t : (b, z₀) ∈ F.total := hG.mem_total hz₀.1
      have hsame : ∀ᶠ z in 𝓝[<] w, ∀ h : (b, z) ∈ F.total,
          T F F' ⟨(b, z), h⟩ = T F F' ⟨(b, z₀), hz₀t⟩ := by
        filter_upwards [e] with z hz h
        exact hG.coarsens _ _ (Prod.ext rfl (hz.2.trans hz₀.2.symm))
      by_cases heq : T F F' ⟨(b, z₀), hz₀t⟩ = T F F' ⟨(b, w), hw⟩
      · filter_upwards [hsame] with z hz h using (hz h).trans heq
      · exact absurd ⟨rfl, by filter_upwards [hsame] with z hz h using (hz h).trans_ne heq⟩ hno
  · exact nhdsWithin_le_nhds (hG.eventually_T_of_notMem hw hc)

/-- Above a point of a join stratum `L`, the fibre stays in `L` unless `L` leaves upwards. -/
lemma IsGen.eventually_above {b : B} {w : ℝ} (hw : (b, w) ∈ F.total)
    (hno : ¬ HighOut F F' (T F F' ⟨(b, w), hw⟩) ⟨(b, w), hw⟩) :
    ∀ᶠ z in 𝓝[>] w, ∀ h : (b, z) ∈ F.total, T F F' ⟨(b, z), h⟩ = T F F' ⟨(b, w), hw⟩ := by
  by_cases hc : w ∈ G.cutSet b
  · obtain ⟨i, hi, hci⟩ := G.mem_cutSet.1 hc
    by_cases hhi : i + 1 = G.ncut (κ b) ∧ G.hiClosed (κ b)
    · have hhi' : G.cut (κ b) i b = G.hi b := by
        have := (G.hi_cut b hhi.2).2
        rwa [show G.ncut (κ b) - 1 = i by omega] at this
      filter_upwards [self_mem_nhdsWithin] with z (hz : w < z) h
      exact absurd (hG.mem_supp ⟨_, h⟩)
        (MeshFamily.notMem_supp_of_hi_lt (b := b) ((hhi'.symm.trans hci).trans_lt hz))
    · have e := G.eventually_height_above hi hhi
      rw [hci] at e
      obtain ⟨z₀, hz₀⟩ := e.exists
      have hz₀t : (b, z₀) ∈ F.total := hG.mem_total hz₀.1
      have hsame : ∀ᶠ z in 𝓝[>] w, ∀ h : (b, z) ∈ F.total,
          T F F' ⟨(b, z), h⟩ = T F F' ⟨(b, z₀), hz₀t⟩ := by
        filter_upwards [e] with z hz h
        exact hG.coarsens _ _ (Prod.ext rfl (hz.2.trans hz₀.2.symm))
      by_cases heq : T F F' ⟨(b, z₀), hz₀t⟩ = T F F' ⟨(b, w), hw⟩
      · filter_upwards [hsame] with z hz h using (hz h).trans heq
      · exact absurd ⟨rfl, by filter_upwards [hsame] with z hz h using (hz h).trans_ne heq⟩ hno
  · exact nhdsWithin_le_nhds (hG.eventually_T_of_notMem hw hc)

end Generator

/-! #### Within one fibre -/

section Fibre

variable (hs : ∀ b, F'.supp b = F.supp b)
include hs

/-- **A join stratum that leaves downwards somewhere is singular**: the set of its points that
leave downwards is a union of sheets of both families, hence the whole stratum. -/
theorem jsing_of_lowOut {L : JoinLab (τ₁ F) (τ₂ F F')} {r : F.total} (hr : LowOut F F' L r) :
    JSing F F' L := by
  intro r' hr'
  have hall : LowOut F F' L r' :=
    ((isGen_left F F').isSat_lowOut L).mem_of_join_eq ((isGen_right hs).isSat_lowOut L)
      (hr.1.trans hr'.symm) hr
  exact ⟨(isGen_left F F').mem_cutSet_of_lowOut hall, (isGen_right hs).mem_cutSet_of_lowOut hall⟩

/-- **A join stratum that leaves upwards somewhere is singular.** -/
theorem jsing_of_highOut {L : JoinLab (τ₁ F) (τ₂ F F')} {r : F.total} (hr : HighOut F F' L r) :
    JSing F F' L := by
  intro r' hr'
  have hall : HighOut F F' L r' :=
    ((isGen_left F F').isSat_highOut L).mem_of_join_eq ((isGen_right hs).isSat_highOut L)
      (hr.1.trans hr'.symm) hr
  exact ⟨(isGen_left F F').mem_cutSet_of_highOut hall,
    (isGen_right hs).mem_cutSet_of_highOut hall⟩

/-- Near a fibre point whose join stratum is not singular, the fibre stays in that stratum. -/
theorem eventually_T {b : B} {w : ℝ} (hw : (b, w) ∈ F.total)
    (hK : ¬ JSing F F' (T F F' ⟨(b, w), hw⟩)) :
    ∀ᶠ z in 𝓝 w, ∀ h : (b, z) ∈ F.total, T F F' ⟨(b, z), h⟩ = T F F' ⟨(b, w), hw⟩ := by
  have e₁ := (isGen_left F F').eventually_below hw fun h ↦ hK (jsing_of_lowOut hs h)
  have e₂ := (isGen_left F F').eventually_above hw fun h ↦ hK (jsing_of_highOut hs h)
  obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 e₁
  obtain ⟨c, hc, hsub'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e₂
  filter_upwards [Ioo_mem_nhds ha hc] with z hz h
  rcases lt_trichotomy z w with hzw | rfl | hzw
  · exact hsub ⟨hz.1, hzw⟩ h
  · rfl
  · exact hsub' ⟨hzw, hz.2⟩ h

/-- **Between join cuts, a fibre lies in one join stratum.** -/
theorem T_eq_of_fibre {b : B} {y y' : ℝ} (hy : (b, y) ∈ F.total) (hy' : (b, y') ∈ F.total)
    (hyy' : y ≤ y') (hno : ∀ w (hw : (b, w) ∈ F.total), y ≤ w → w ≤ y' →
      ¬ JSing F F' (T F F' ⟨(b, w), hw⟩)) :
    T F F' ⟨(b, y), hy⟩ = T F F' ⟨(b, y'), hy'⟩ := by
  have hconv : ∀ w ∈ Icc y y', (b, w) ∈ F.total := fun w hw ↦
    (F.fib b).ordConnected.out (show y ∈ F.supp b from hy) (show y' ∈ F.supp b from hy') hw
  let f : Icc y y' → JoinLab (τ₁ F) (τ₂ F F') := fun w ↦ T F F' ⟨(b, w), hconv w w.2⟩
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w
    have := eventually_T hs (hconv w w.2) (hno w _ w.2.1 w.2.2)
    filter_upwards [(continuous_subtypeVal.tendsto w).eventually this] with z hz using hz _
  have : PreconnectedSpace (Icc y y') := Subtype.preconnectedSpace isPreconnected_Icc
  exact hf.apply_eq_of_preconnectedSpace ⟨y, left_mem_Icc.2 hyy'⟩ ⟨y', right_mem_Icc.2 hyy'⟩

omit hs in
lemma card_filter_lt_lt {s : Finset ℝ} {a c : ℝ} (ha : a ∈ s) (hac : a < c) :
    (s.filter (· < a)).card < (s.filter (· < c)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hac⟩
  · have := h (Finset.mem_filter.2 ⟨ha, hac⟩)
    simp at this

omit hs in
lemma card_filter_lt_mono {s : Finset ℝ} {a c : ℝ} (hac : a ≤ c) :
    (s.filter (· < a)).card ≤ (s.filter (· < c)).card :=
  Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le hac⟩

/-- **In one fibre, equal join heights give the same join stratum.** -/
theorem T_eq_of_jh_eq {b : B} {y y' : ℝ} (hy : (b, y) ∈ F.total) (hy' : (b, y') ∈ F.total)
    (hj : jh F F' ⟨(b, y), hy⟩ = jh F F' ⟨(b, y'), hy'⟩) :
    T F F' ⟨(b, y), hy⟩ = T F F' ⟨(b, y'), hy'⟩ := by
  classical
  -- equal ranks and equal membership in the join cuts
  have key : (((jcut F F' b).filter (· < y)).card = ((jcut F F' b).filter (· < y')).card) ∧
      (y ∈ jcut F F' b ↔ y' ∈ jcut F F' b) := by
    unfold jh at hj
    simp only at hj
    split_ifs at hj with h₁ h₂ h₂ <;> first | omega | exact ⟨by omega, by tauto⟩
  obtain ⟨hrank, hmem⟩ := key
  -- the general case, for `y ≤ y'`
  have main : ∀ {y y' : ℝ} (hy : (b, y) ∈ F.total) (hy' : (b, y') ∈ F.total), y ≤ y' →
      ((jcut F F' b).filter (· < y)).card = ((jcut F F' b).filter (· < y')).card →
      (y ∈ jcut F F' b ↔ y' ∈ jcut F F' b) → T F F' ⟨(b, y), hy⟩ = T F F' ⟨(b, y'), hy'⟩ := by
    intro y y' hy hy' hyy' hrank hmem
    by_cases hm : y ∈ jcut F F' b
    · rcases hyy'.lt_or_eq with hlt | rfl
      · exact absurd hrank (card_filter_lt_lt hm hlt).ne
      · rfl
    · refine T_eq_of_fibre hs hy hy' hyy' fun w hw hyw hwy' hsing ↦ ?_
      have hwj : w ∈ jcut F F' b := mem_jcut_iff.2 ⟨hw, hsing⟩
      have hyw' : y < w := lt_of_le_of_ne hyw fun h ↦ hm (h ▸ hwj)
      have hwy'' : w < y' := lt_of_le_of_ne hwy' fun h ↦ (hmem.not.1 hm) (h ▸ hwj)
      have := (card_filter_lt_mono (s := jcut F F' b) hyw'.le).trans_lt
        (card_filter_lt_lt hwj hwy'')
      omega
  rcases le_total y y' with h | h
  · exact main hy hy' h hrank hmem
  · exact (main hy' hy h hrank.symm hmem.symm).symm

end Fibre

/-! #### The join strata -/

section Strata

variable (hs : ∀ b, F'.supp b = F.supp b)
include hs

omit hs in
/-- A fibre property transfers along the strata of either base. -/
lemma IsGen.transfer {K : Type*} {κ : B → K} {G : MeshFamily κ} (hG : IsGen F F' G)
    (L : JoinLab (τ₁ F) (τ₂ F F')) (n : ℕ) {b b' : B} (hbb' : κ b' = κ b)
    (hP : ∀ y (h : (b, y) ∈ F.total), jh F F' ⟨(b, y), h⟩ = n → T F F' ⟨(b, y), h⟩ = L) :
    ∀ y (h : (b', y) ∈ F.total), jh F F' ⟨(b', y), h⟩ = n → T F F' ⟨(b', y), h⟩ = L := by
  intro y' h' hn
  obtain ⟨y, hy, hlab⟩ := G.exists_lab_eq hbb'.symm (hG.mem_supp ⟨_, h'⟩)
  have ht : (b, y) ∈ F.total := hG.mem_total hy
  have e₁ := hG.coarsens ⟨(b, y), ht⟩ ⟨(b', y'), h'⟩ hlab
  have e₂ := hG.jh_eq_of_lab_eq (p := ⟨(b, y), ht⟩) (q := ⟨(b', y'), h'⟩) hlab
  rw [← e₁]
  exact hP y ht (e₂.trans hn)

/-- **The join of the total stratifications** (DD Lemma 5.2.14, fibre part): two points lie in
the same join stratum exactly when they lie over the same join stratum of the bases and have the
same join height. -/
theorem T_eq_iff {p q : F.total} :
    T F F' p = T F F' q ↔ join σ σ' p.1.1 = join σ σ' q.1.1 ∧ jh F F' p = jh F F' q := by
  constructor
  · intro h
    have h₁ : Coarsens (fun p : F.total ↦ (join σ σ' p.1.1, jh F F' p)) (τ₁ F) :=
      fun p q hpq ↦ Prod.ext (join_eq_of_left (congrArg Prod.fst hpq))
        ((isGen_left F F').jh_eq_of_lab_eq hpq)
    have h₂ : Coarsens (fun p : F.total ↦ (join σ σ' p.1.1, jh F F' p)) (τ₂ F F') :=
      fun p q hpq ↦ Prod.ext (join_eq_of_right (congrArg Prod.fst hpq))
        ((isGen_right hs).jh_eq_of_lab_eq hpq)
    exact Prod.ext_iff.1 ((h₁.join_le h₂) p q h)
  · rintro ⟨hb, hj⟩
    let P : B → Prop := fun b ↦ ∀ y (h : (b, y) ∈ F.total), jh F F' ⟨(b, y), h⟩ = jh F F' p →
      T F F' ⟨(b, y), h⟩ = T F F' p
    have hp : P p.1.1 := fun y h hn ↦ T_eq_of_jh_eq hs h p.2 hn
    have hq : P q.1.1 := (eq_of_join_eq (P := P)
      (fun x y hxy ↦ ⟨(isGen_left F F').transfer _ _ hxy.symm,
        (isGen_left F F').transfer _ _ hxy⟩)
      (fun x y hxy ↦ ⟨(isGen_right hs).transfer _ _ hxy.symm,
        (isGen_right hs).transfer _ _ hxy⟩) hb).1 hp
    exact (hq q.1.2 q.2 hj.symm).symm

/-- **The number of join cuts is constant on base join strata.** -/
theorem card_jcut_eq {b b' : B} (h : join σ σ' b = join σ σ' b') :
    (jcut F F' b).card = (jcut F F' b').card :=
  Coarsens.join_eq (f := fun b ↦ (jcut F F' b).card)
    (fun x y hxy ↦ (isGen_left F F').card_jcut_eq (b := y) (b' := x) hxy)
    (fun x y hxy ↦ (isGen_right hs).card_jcut_eq (b := y) (b' := x) hxy) h

/-- **Joined strata project onto joined strata** (DD Lemma 5.2.16, for 1-mesh families). -/
theorem image_T_stratum (p : F.total) :
    (fun q : F.total ↦ q.1.1) '' (T F F' ⁻¹' {T F F' p}) = join σ σ' ⁻¹' {join σ σ' p.1.1} :=
  image_join_stratum (σ := σ) (σ' := σ') (π := fun q : F.total ↦ q.1.1)
    (fun _ _ h ↦ congrArg Prod.fst h) (fun _ _ h ↦ congrArg Prod.fst h)
    (fun x b hb ↦ by
      obtain ⟨y, hy, hlab⟩ := F.exists_lab_eq hb (show x.1.2 ∈ F.supp x.1.1 from x.2)
      exact ⟨⟨(b, y), hy⟩, hlab, rfl⟩)
    (fun x b hb ↦ by
      obtain ⟨y, hy, hlab⟩ := F'.exists_lab_eq hb ((isGen_right hs).mem_supp x)
      exact ⟨⟨(b, y), (isGen_right hs).mem_total hy⟩, hlab, rfl⟩) p

end Strata

end MeshJoin

/-! ### Tests -/

namespace Tests

open MeshJoin MeshFamily

/-- Over `ℝ`, open fibres `(-1 - |b|, 1 + |b|)` cut along the diagonal `b`. -/
def crossA : MeshFamily (fun _ : ℝ ↦ ()) where
  lo b := -1 - |b|
  hi b := 1 + |b|
  loClosed _ := False
  hiClosed _ := False
  ncut _ := 1
  cut _ _ b := b
  lo_le_hi b := by linarith [abs_nonneg b]
  closed_of_eq b h := by linarith [abs_nonneg b]
  cut_lt _ _ _ hij hj := absurd hij (by change _ < 1 at hj; omega)
  cut_mem b _ _ := ⟨Or.inl (by linarith [neg_abs_le b]), Or.inl (by linarith [le_abs_self b])⟩
  lo_cut _ h := h.elim
  hi_cut _ h := h.elim
  continuousOn_lo _ := (continuous_const.sub continuous_abs).continuousOn
  continuousOn_hi _ := (continuous_const.add continuous_abs).continuousOn
  continuousOn_cut _ _ _ := continuous_id.continuousOn

/-- The same fibres, cut along the antidiagonal `-b`: the cuts of `crossA` and `crossB` cross
over `b = 0`. -/
def crossB : MeshFamily (fun _ : ℝ ↦ ()) where
  lo b := -1 - |b|
  hi b := 1 + |b|
  loClosed _ := False
  hiClosed _ := False
  ncut _ := 1
  cut _ _ b := -b
  lo_le_hi b := by linarith [abs_nonneg b]
  closed_of_eq b h := by linarith [abs_nonneg b]
  cut_lt _ _ _ hij hj := absurd hij (by change _ < 1 at hj; omega)
  cut_mem b _ _ := ⟨Or.inl (by linarith [le_abs_self b]), Or.inl (by linarith [neg_abs_le b])⟩
  lo_cut _ h := h.elim
  hi_cut _ h := h.elim
  continuousOn_lo _ := (continuous_const.sub continuous_abs).continuousOn
  continuousOn_hi _ := (continuous_const.add continuous_abs).continuousOn
  continuousOn_cut _ _ _ := continuous_neg.continuousOn

lemma supp_cross (b : ℝ) : crossB.supp b = crossA.supp b := rfl

/-- **Crossing cuts leave no join cut**: the sheet of the diagonal cut meets regular points of
`crossB` away from `0`. -/
theorem jcut_cross (b : ℝ) : jcut crossA crossB b = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro hy
  obtain ⟨h, hs⟩ := mem_jcut_iff.1 hy
  obtain ⟨i, hi, hiy⟩ := crossA.mem_cutSet.1 (hs _ rfl).1
  have hiy : b = y := hiy
  subst hiy
  -- the cut over `1` is in the same join stratum, and it is not a cut of `crossB`
  have h1 : ((1 : ℝ), crossA.cut () 0 1) ∈ crossA.total :=
    crossA.cut_mem_supp (b := 1) (i := 0) (by change 0 < 1; omega)
  have hT : T crossA crossB ⟨_, h1⟩ = T crossA crossB ⟨_, h⟩ := by
    refine T_eq_of_τ₁ (Prod.ext rfl ?_)
    change crossA.height 1 (crossA.cut () 0 1) = crossA.height b (crossA.cut () i b)
    rw [height_cut (F := crossA) (b := 1) (i := 0) (by change 0 < 1; omega),
      height_cut (F := crossA) (b := b) hi]
    have : i < 1 := hi
    omega
  obtain ⟨j, hj, hj'⟩ := crossB.mem_cutSet.1 (hs _ hT).2
  change -(1 : ℝ) = 1 at hj'
  norm_num at hj'

/-- **The join of two crossing families has one stratum.** -/
theorem T_cross (p q : crossA.total) : T crossA crossB p = T crossA crossB q := by
  rw [T_eq_iff supp_cross]
  refine ⟨join_eq_of_left rfl, ?_⟩
  simp [jh, jcut_cross]

/-- Over a point, the closed fibre `[0, 2]` cut at its ends. -/
def wide : MeshFamily (fun _ : Unit ↦ ()) where
  lo _ := 0
  hi _ := 2
  loClosed _ := True
  hiClosed _ := True
  ncut _ := 2
  cut _ i _ := 2 * i
  lo_le_hi _ := by norm_num
  closed_of_eq _ h := by norm_num at h
  cut_lt _ _ _ hij _ := by exact_mod_cast (by omega : 2 * _ < 2 * _)
  cut_mem _ i hi := by
    change i < 2 at hi
    interval_cases i <;> norm_num
  lo_cut _ _ := ⟨by norm_num, by norm_num⟩
  hi_cut _ _ := ⟨by norm_num, by norm_num⟩
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

/-- Over a point, the closed fibre `[0, 1]` cut at its ends. -/
def narrow : MeshFamily (fun _ : Unit ↦ ()) where
  lo _ := 0
  hi _ := 1
  loClosed _ := True
  hiClosed _ := True
  ncut _ := 2
  cut _ i _ := i
  lo_le_hi _ := by norm_num
  closed_of_eq _ h := by norm_num at h
  cut_lt _ _ _ hij _ := by exact_mod_cast hij
  cut_mem _ i hi := by
    change i < 2 at hi
    interval_cases i <;> norm_num
  lo_cut _ _ := ⟨by norm_num, by norm_num⟩
  hi_cut _ _ := ⟨by norm_num, by norm_num⟩
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

lemma mem_total_wide {y : ℝ} (h₀ : 0 ≤ y) (h₂ : y ≤ 2) : ((), y) ∈ wide.total := by
  refine ⟨?_, ?_⟩
  · rcases h₀.lt_or_eq with h | h
    exacts [Or.inl h, Or.inr ⟨trivial, h.symm⟩]
  · rcases h₂.lt_or_eq with h | h
    exacts [Or.inl h, Or.inr ⟨trivial, h⟩]

/-- **Unequal supports are rejected**: joining the total stratifications of `[0, 2]` and
`[0, 1]` (the latter read off on `[0, 2]`) puts the closed end `2` in the stratum of the interior
point `1/2`, so the result is not a 1-mesh.  `T_eq_iff` assumes equal supports. -/
theorem join_unequal :
    T wide narrow ⟨((), 1 / 2), mem_total_wide (by norm_num) (by norm_num)⟩ =
      T wide narrow ⟨((), 2), mem_total_wide (by norm_num) (by norm_num)⟩ ∧
    narrow.supp () ≠ wide.supp () := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have e₁ : T wide narrow ⟨((), 1 / 2), mem_total_wide (by norm_num) (by norm_num)⟩ =
        T wide narrow ⟨((), 3 / 2), mem_total_wide (by norm_num) (by norm_num)⟩ :=
      T_eq_of_τ₁ (Prod.ext rfl (by
        change wide.height () (1 / 2) = wide.height () (3 / 2)
        rw [height_eq_of_between (F := wide) (i := 1) (by change 1 ≤ 2; omega)
            (fun j hj ↦ by obtain rfl : j = 0 := by omega
                           change (2 : ℝ) * (0 : ℕ) < 1 / 2; norm_num)
            (fun _ ↦ by change (1 : ℝ) / 2 < 2 * (1 : ℕ); norm_num),
          height_eq_of_between (F := wide) (i := 1) (by change 1 ≤ 2; omega)
            (fun j hj ↦ by obtain rfl : j = 0 := by omega
                           change (2 : ℝ) * (0 : ℕ) < 3 / 2; norm_num)
            (fun _ ↦ by change (3 : ℝ) / 2 < 2 * (1 : ℕ); norm_num)]))
    have e₂ : T wide narrow ⟨((), 3 / 2), mem_total_wide (by norm_num) (by norm_num)⟩ =
        T wide narrow ⟨((), 2), mem_total_wide (by norm_num) (by norm_num)⟩ :=
      T_eq_of_τ₂ (Prod.ext rfl (by
        change narrow.height () (3 / 2) = narrow.height () 2
        rw [height_eq_of_between (F := narrow) (i := 2) le_rfl
            (fun j hj ↦ by obtain rfl : j = 1 := by omega
                           change ((1 : ℕ) : ℝ) < 3 / 2; norm_num)
            (fun h ↦ absurd h (lt_irrefl _)),
          height_eq_of_between (F := narrow) (i := 2) le_rfl
            (fun j hj ↦ by obtain rfl : j = 1 := by omega
                           change ((1 : ℕ) : ℝ) < 2; norm_num)
            (fun h ↦ absurd h (lt_irrefl _))]))
    exact e₁.trans e₂
  · have : (2 : ℝ) ∈ wide.supp () := (mem_total_wide (by norm_num) le_rfl :)
    rw [← h] at this
    have := narrow.le_hi_of_mem this
    change (2 : ℝ) ≤ 1 at this
    norm_num at this

end Tests

end FCT.Mesh
