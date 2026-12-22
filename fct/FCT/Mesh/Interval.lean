module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Finset.Sort

/-!
# Bounded embedded 1-meshes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Def 4.1.9 (general 1-mesh), with
Conv 4.1.13 (linear by default) and Conv 4.1.14 (bounded realizations by default), Term 4.1.11
(closed and open 1-meshes) and Notn 4.1.15 (realization bounds); `docs/ReferenceResults.md`
row F2.

A linear 1-mesh is identified with its realization: a nonempty bounded interval `supp ⊆ ℝ` of
any end type, with a finite stratification whose strata are points and open intervals.  We
record the stratification by its finite set `cut` of point strata.  The interval strata are then
forced: they are the connected components of `supp \ cut`.  A closed end of `supp` cannot lie in
an interval stratum (a stratum must be a manifold without boundary), so every end of `supp` that
belongs to `supp` is a cut point.

## Main declarations

* `FCT.Mesh.Mesh1`: a bounded linear 1-mesh, given by its support and its cut set.
* `Mesh1.lo`, `Mesh1.hi`: the realization bounds `γ⁻ ≤ γ⁺` (Notn 4.1.15), with
  `Ioo_subset_supp` and `supp_subset_Icc`.
* **`Mesh1.connectedComponentIn_eq_Ioo`**: the interval stratum through a point `x` of
  `supp \ cut` is `Ioo (M.below x) (M.above x)`, the open interval between the nearest walls
  (cut points or realization bounds) on either side, and it is nonempty.
* `Mesh1.IsStratum`, `Mesh1.existsUnique_isStratum`: the strata partition the support;
  `Mesh1.isStratum_iff_of_open`: a stratum is a singleton or an open subset of `ℝ`.
* **`Mesh1.eq_of_partition`**: the cut partition is the only finite partition of a bounded
  interval into points and open connected sets with the given points.  So `Mesh1` is exactly
  Def 4.1.9 for supports in `ℝ`, read with "manifold without boundary" as "point or open".
* `Mesh1.ncard_regular_add_one`: the number of interval strata is `|cut| - 1` plus one for each
  open end (for a nondegenerate support); `supp_eq_of_lo_eq_hi` treats the point.
* `Mesh1.IsClosed`, `Mesh1.IsOpen` (Term 4.1.11), characterized by the end types
  (`isClosed_iff`, `isOpen_iff`).
* Checks: the half-open mesh `Tests.halfOpen` (`[0, 1)` cut at `0`, neither closed nor open, one
  interval stratum) and `Tests.not_exists_Icc_uncut` (a closed end must be cut).
-/

@[expose] public section

noncomputable section

open Set

namespace FCT.Mesh

/-- A bounded linear 1-mesh realized in `ℝ` (DD Def 4.1.9 with Conv 4.1.13–4.1.14).  The support
`supp` is a nonempty bounded interval of any end type.  The point strata are the elements of the
finite set `cut ⊆ supp`, and the interval strata are the connected components of `supp \ cut`.
Every end of `supp` that lies in `supp` is a cut point, so that interval strata are open. -/
structure Mesh1 where
  /-- The support, the image of the realization. -/
  supp : Set ℝ
  /-- The point (singular) strata. -/
  cut : Finset ℝ
  ordConnected : supp.OrdConnected
  nonempty : supp.Nonempty
  bddBelow : BddBelow supp
  bddAbove : BddAbove supp
  cut_subset : (cut : Set ℝ) ⊆ supp
  isLeast_mem : ∀ x, IsLeast supp x → x ∈ cut
  isGreatest_mem : ∀ x, IsGreatest supp x → x ∈ cut

namespace Mesh1

variable (M : Mesh1)

/-! ### Realization bounds -/

/-- The lower realization bound `γ⁻` (Notn 4.1.15). -/
def lo : ℝ := sInf M.supp

/-- The upper realization bound `γ⁺` (Notn 4.1.15). -/
def hi : ℝ := sSup M.supp

lemma lo_le {x : ℝ} (hx : x ∈ M.supp) : M.lo ≤ x := csInf_le M.bddBelow hx

lemma le_hi {x : ℝ} (hx : x ∈ M.supp) : x ≤ M.hi := le_csSup M.bddAbove hx

lemma lo_le_hi : M.lo ≤ M.hi :=
  (M.lo_le M.nonempty.some_mem).trans (M.le_hi M.nonempty.some_mem)

lemma supp_subset_Icc : M.supp ⊆ Icc M.lo M.hi := fun _ hx ↦ ⟨M.lo_le hx, M.le_hi hx⟩

lemma Ioo_subset_supp : Ioo M.lo M.hi ⊆ M.supp := by
  intro y ⟨h₁, h₂⟩
  obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt M.nonempty h₁
  obtain ⟨b, hb, hyb⟩ := exists_lt_of_lt_csSup M.nonempty h₂
  exact M.ordConnected.out ha hb ⟨hay.le, hyb.le⟩

lemma isLeast_lo (h : M.lo ∈ M.supp) : IsLeast M.supp M.lo := ⟨h, fun _ ↦ M.lo_le⟩

lemma isGreatest_hi (h : M.hi ∈ M.supp) : IsGreatest M.supp M.hi := ⟨h, fun _ ↦ M.le_hi⟩

lemma lo_mem_cut_iff : M.lo ∈ M.cut ↔ M.lo ∈ M.supp :=
  ⟨fun h ↦ M.cut_subset h, fun h ↦ M.isLeast_mem _ (M.isLeast_lo h)⟩

lemma hi_mem_cut_iff : M.hi ∈ M.cut ↔ M.hi ∈ M.supp :=
  ⟨fun h ↦ M.cut_subset h, fun h ↦ M.isGreatest_mem _ (M.isGreatest_hi h)⟩

/-- A point of `supp \ cut` lies strictly between the realization bounds. -/
lemma lo_lt_of_notMem {x : ℝ} (hx : x ∈ M.supp) (hc : x ∉ M.cut) : M.lo < x := by
  refine (M.lo_le hx).lt_of_ne fun h ↦ hc ?_
  subst h
  exact (M.lo_mem_cut_iff).2 hx

lemma lt_hi_of_notMem {x : ℝ} (hx : x ∈ M.supp) (hc : x ∉ M.cut) : x < M.hi := by
  refine (M.le_hi hx).lt_of_ne fun h ↦ hc ?_
  rw [h]
  exact (M.hi_mem_cut_iff).2 (h ▸ hx)

/-- The supports are exactly the intervals: `supp` is the interval between its bounds with the
end types recorded by membership of the bounds. -/
lemma mem_supp_iff {y : ℝ} :
    y ∈ M.supp ↔ (M.lo < y ∨ (y = M.lo ∧ M.lo ∈ M.supp)) ∧ (y < M.hi ∨ (y = M.hi ∧ M.hi ∈ M.supp)) := by
  constructor
  · intro hy
    refine ⟨?_, ?_⟩
    · rcases (M.lo_le hy).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, h ▸ hy⟩
    · rcases (M.le_hi hy).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, h ▸ hy⟩
  · rintro ⟨h₁ | ⟨e₁, h₁⟩, h₂ | ⟨e₂, h₂⟩⟩
    · exact M.Ioo_subset_supp ⟨h₁, h₂⟩
    · exact e₂ ▸ h₂
    · exact e₁ ▸ h₁
    · exact e₁ ▸ h₁

/-! ### Walls and interval strata -/

/-- The walls: the cut points together with the two realization bounds. -/
def walls : Finset ℝ := insert M.lo (insert M.hi M.cut)

lemma lo_mem_walls : M.lo ∈ M.walls := Finset.mem_insert_self _ _

lemma hi_mem_walls : M.hi ∈ M.walls := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma mem_walls_of_mem_cut {c : ℝ} (hc : c ∈ M.cut) : c ∈ M.walls :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)

lemma mem_walls_iff {w : ℝ} : w ∈ M.walls ↔ w = M.lo ∨ w = M.hi ∨ w ∈ M.cut := by
  simp [walls]

/-- A wall in the support is a cut point. -/
lemma mem_cut_of_mem_walls {w : ℝ} (hw : w ∈ M.walls) (hs : w ∈ M.supp) : w ∈ M.cut := by
  rcases M.mem_walls_iff.1 hw with rfl | rfl | h
  · exact M.lo_mem_cut_iff.2 hs
  · exact M.hi_mem_cut_iff.2 hs
  · exact h

lemma walls_subset_Icc {w : ℝ} (hw : w ∈ M.walls) : w ∈ Icc M.lo M.hi := by
  rcases M.mem_walls_iff.1 hw with rfl | rfl | h
  · exact ⟨le_rfl, M.lo_le_hi⟩
  · exact ⟨M.lo_le_hi, le_rfl⟩
  · exact M.supp_subset_Icc (M.cut_subset h)

/-- The nearest wall below `x` (used for `x` strictly above `lo`). -/
def below (x : ℝ) : ℝ := ((M.walls.filter (· < x)).max).unbotD M.lo

/-- The nearest wall above `x` (used for `x` strictly below `hi`). -/
def above (x : ℝ) : ℝ := ((M.walls.filter (x < ·)).min).untopD M.hi

lemma below_spec {x : ℝ} (hx : M.lo < x) :
    M.below x ∈ M.walls ∧ M.below x < x ∧ ∀ w ∈ M.walls, w < x → w ≤ M.below x := by
  have hne : (M.walls.filter (· < x)).Nonempty := ⟨M.lo, by simp [M.lo_mem_walls, hx]⟩
  have hmax : M.below x = (M.walls.filter (· < x)).max' hne := by
    rw [below, ← Finset.coe_max' hne]; rfl
  have hmem := Finset.max'_mem _ hne
  rw [Finset.mem_filter] at hmem
  refine ⟨hmax ▸ hmem.1, hmax ▸ hmem.2, fun w hw hwx ↦ hmax ▸ Finset.le_max' _ _ ?_⟩
  simp [hw, hwx]

lemma above_spec {x : ℝ} (hx : x < M.hi) :
    M.above x ∈ M.walls ∧ x < M.above x ∧ ∀ w ∈ M.walls, x < w → M.above x ≤ w := by
  have hne : (M.walls.filter (x < ·)).Nonempty := ⟨M.hi, by simp [M.hi_mem_walls, hx]⟩
  have hmin : M.above x = (M.walls.filter (x < ·)).min' hne := by
    rw [above, ← Finset.coe_min' hne]; rfl
  have hmem := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hmem
  refine ⟨hmin ▸ hmem.1, hmin ▸ hmem.2, fun w hw hwx ↦ hmin ▸ Finset.min'_le _ _ ?_⟩
  simp [hw, hwx]

/-- The open interval between two walls with no wall in between lies in `supp \ cut`. -/
lemma Ioo_subset_diff {a b : ℝ} (ha : a ∈ M.walls) (hb : b ∈ M.walls)
    (hab : ∀ w ∈ M.walls, w ∉ Ioo a b) : Ioo a b ⊆ M.supp \ M.cut := by
  intro y hy
  refine ⟨M.Ioo_subset_supp ⟨(M.walls_subset_Icc ha).1.trans_lt hy.1,
    hy.2.trans_le (M.walls_subset_Icc hb).2⟩, fun hc ↦ hab y (M.mem_walls_of_mem_cut hc) hy⟩

/-- **Interval strata are open intervals.**  The connected component of `supp \ cut` through a
point `x` is the open interval between the nearest walls on either side. -/
theorem connectedComponentIn_eq_Ioo {x : ℝ} (hx : x ∈ M.supp) (hc : x ∉ M.cut) :
    connectedComponentIn (M.supp \ M.cut) x = Ioo (M.below x) (M.above x) := by
  obtain ⟨ha, hax, hamax⟩ := M.below_spec (M.lo_lt_of_notMem hx hc)
  obtain ⟨hb, hxb, hbmin⟩ := M.above_spec (M.lt_hi_of_notMem hx hc)
  have hnone : ∀ w ∈ M.walls, w ∉ Ioo (M.below x) (M.above x) := by
    intro w hw ⟨h₁, h₂⟩
    rcases lt_trichotomy w x with h | rfl | h
    · exact (hamax w hw h).not_gt h₁
    · exact hc (M.mem_cut_of_mem_walls hw hx)
    · exact (hbmin w hw h).not_gt h₂
  apply Subset.antisymm
  · intro y hy
    have hC := isPreconnected_connectedComponentIn (x := x) (F := M.supp \ M.cut)
    have hxC := mem_connectedComponentIn (show x ∈ M.supp \ (M.cut : Set ℝ) from ⟨hx, hc⟩)
    have hsub := connectedComponentIn_subset (M.supp \ M.cut) x
    -- a wall in the component is in the support, hence a cut point: impossible
    have hwall : ∀ w ∈ M.walls, w ∉ connectedComponentIn (M.supp \ M.cut) x := fun w hw hwC ↦
      (hsub hwC).2 (M.mem_cut_of_mem_walls hw (hsub hwC).1)
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hwall _ ha (hC.Icc_subset hy hxC ⟨not_lt.1 h, hax.le⟩)
    · by_contra h
      exact hwall _ hb (hC.Icc_subset hxC hy ⟨hxb.le, not_lt.1 h⟩)
  · exact isPreconnected_Ioo.subset_connectedComponentIn ⟨hax, hxb⟩
      (M.Ioo_subset_diff ha hb hnone)

/-- Interval strata are nonempty open intervals. -/
lemma below_lt_above {x : ℝ} (hx : x ∈ M.supp) (hc : x ∉ M.cut) : M.below x < M.above x :=
  (M.below_spec (M.lo_lt_of_notMem hx hc)).2.1.trans (M.above_spec (M.lt_hi_of_notMem hx hc)).2.1

lemma isOpen_connectedComponentIn {x : ℝ} (hx : x ∈ M.supp) (hc : x ∉ M.cut) :
    IsOpen (connectedComponentIn (M.supp \ M.cut) x) := by
  rw [M.connectedComponentIn_eq_Ioo hx hc]; exact isOpen_Ioo

/-! ### Strata -/

/-- The strata of a 1-mesh: the cut points and the connected components of `supp \ cut`. -/
def IsStratum (A : Set ℝ) : Prop :=
  (∃ c ∈ M.cut, A = {c}) ∨ ∃ x ∈ M.supp \ M.cut, A = connectedComponentIn (M.supp \ M.cut) x

/-- The regular (interval) strata. -/
def IsRegular (A : Set ℝ) : Prop :=
  ∃ x ∈ M.supp \ M.cut, A = connectedComponentIn (M.supp \ M.cut) x

lemma IsStratum.subset {A : Set ℝ} (hA : M.IsStratum A) : A ⊆ M.supp := by
  rcases hA with ⟨c, hc, rfl⟩ | ⟨x, -, rfl⟩
  · exact singleton_subset_iff.2 (M.cut_subset hc)
  · exact (connectedComponentIn_subset _ _).trans sdiff_subset

lemma IsStratum.nonempty {A : Set ℝ} (hA : M.IsStratum A) : A.Nonempty := by
  rcases hA with ⟨c, -, rfl⟩ | ⟨x, hx, rfl⟩
  · exact singleton_nonempty c
  · exact ⟨x, mem_connectedComponentIn hx⟩

lemma IsStratum.isPreconnected {A : Set ℝ} (hA : M.IsStratum A) : IsPreconnected A := by
  rcases hA with ⟨c, -, rfl⟩ | ⟨x, -, rfl⟩
  · exact isPreconnected_singleton
  · exact isPreconnected_connectedComponentIn

/-- Every stratum is a point or an open set (a manifold without boundary). -/
lemma isStratum_iff_of_open {A : Set ℝ} (hA : M.IsStratum A) :
    (∃ c, A = {c}) ∨ IsOpen A := by
  rcases hA with ⟨c, -, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr (M.isOpen_connectedComponentIn hx.1 hx.2)

/-- **The strata partition the support**: every point of the support lies in exactly one
stratum. -/
theorem existsUnique_isStratum {y : ℝ} (hy : y ∈ M.supp) : ∃! A, M.IsStratum A ∧ y ∈ A := by
  by_cases hc : y ∈ M.cut
  · refine ⟨{y}, ⟨Or.inl ⟨y, hc, rfl⟩, rfl⟩, ?_⟩
    rintro A ⟨⟨c, -, rfl⟩ | ⟨x, -, rfl⟩, hyA⟩
    · rw [mem_singleton_iff.1 hyA]
    · exact absurd hc (connectedComponentIn_subset _ _ hyA).2
  · refine ⟨connectedComponentIn (M.supp \ M.cut) y,
      ⟨Or.inr ⟨y, ⟨hy, hc⟩, rfl⟩, mem_connectedComponentIn ⟨hy, hc⟩⟩, ?_⟩
    rintro A ⟨⟨c, hc', rfl⟩ | ⟨x, -, rfl⟩, hyA⟩
    · rw [mem_singleton_iff.1 hyA] at hc; exact absurd hc' hc
    · exact connectedComponentIn_eq hyA

/-- **Uniqueness of the cut partition.**  Let `P` be a partition of the support into
nonempty sets, each a point or a connected open set, whose points are exactly the cut points.
Then the parts of `P` are exactly the strata. -/
theorem eq_of_partition (P : Set (Set ℝ))
    (hcover : ∀ y ∈ M.supp, ∃ A ∈ P, y ∈ A) (hsub : ∀ A ∈ P, A ⊆ M.supp)
    (hdisj : P.PairwiseDisjoint id) (hne : ∀ A ∈ P, A.Nonempty)
    (hshape : ∀ A ∈ P, (∃ c, A = {c}) ∨ (IsOpen A ∧ IsPreconnected A))
    (hcut : ∀ c, {c} ∈ P ↔ c ∈ M.cut) :
    ∀ A, A ∈ P ↔ M.IsStratum A := by
  -- an open part avoids the cut points
  have hopen_cut : ∀ A ∈ P, IsOpen A → A ∩ M.cut = ∅ := by
    intro A hA hAo
    refine eq_empty_of_forall_notMem fun c ⟨hcA, hc⟩ ↦ ?_
    have hc' := (hcut c).2 hc
    have hAc : A = {c} := by
      by_contra hne'
      exact (Set.disjoint_left.1 (hdisj hA hc' hne')) hcA rfl
    rw [hAc] at hAo
    exact not_isOpen_singleton c hAo
  -- a point of `supp \ cut` lies in an open part
  have hpart : ∀ y ∈ M.supp \ M.cut, ∃ A ∈ P, y ∈ A ∧ IsOpen A ∧ IsPreconnected A := by
    intro y hy
    obtain ⟨A, hA, hyA⟩ := hcover y hy.1
    rcases hshape A hA with ⟨c, rfl⟩ | hAo
    · rw [mem_singleton_iff.1 hyA] at hy
      exact absurd ((hcut c).1 hA) hy.2
    · exact ⟨A, hA, hyA, hAo⟩
  -- an open part through `y` is the component through `y`
  have hcomp : ∀ A ∈ P, IsOpen A → IsPreconnected A → ∀ y ∈ A,
      A = connectedComponentIn (M.supp \ M.cut) y := by
    intro A hA hAo hAc y hyA
    have hAsub : A ⊆ M.supp \ M.cut := fun z hz ↦
      ⟨hsub A hA hz, fun hc ↦ (eq_empty_iff_forall_notMem.1 (hopen_cut A hA hAo)) z ⟨hz, hc⟩⟩
    apply Subset.antisymm (hAc.subset_connectedComponentIn hyA hAsub)
    -- the component is covered by `A` and the union of the other open parts
    set U := ⋃ B ∈ {B ∈ P | IsOpen B ∧ B ≠ A}, B
    have hUo : IsOpen U := isOpen_biUnion fun B hB ↦ hB.2.1
    have hcov : connectedComponentIn (M.supp \ M.cut) y ⊆ A ∪ U := by
      intro z hz
      obtain ⟨B, hB, hzB, hBo, -⟩ := hpart z (connectedComponentIn_subset _ _ hz)
      by_cases hBA : B = A
      · exact Or.inl (hBA ▸ hzB)
      · exact Or.inr (mem_biUnion (x := B) ⟨hB, hBo, hBA⟩ hzB)
    have hdisjAU : Disjoint A U := by
      refine Set.disjoint_left.2 fun z hzA hzU ↦ ?_
      obtain ⟨B, ⟨hB, -, hBA⟩, hzB⟩ := mem_iUnion₂.1 hzU
      exact Set.disjoint_left.1 (hdisj hB hA hBA) hzB hzA
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hAo hUo hdisjAU
      hcov ⟨y, mem_connectedComponentIn (hAsub hyA), hyA⟩
  intro A
  constructor
  · intro hA
    rcases hshape A hA with ⟨c, rfl⟩ | ⟨hAo, hAc⟩
    · exact Or.inl ⟨c, (hcut c).1 hA, rfl⟩
    · obtain ⟨y, hy⟩ := hne A hA
      have hysd : y ∈ M.supp \ M.cut := ⟨hsub A hA hy, fun hc ↦
        (eq_empty_iff_forall_notMem.1 (hopen_cut A hA hAo)) y ⟨hy, hc⟩⟩
      exact Or.inr ⟨y, hysd, hcomp A hA hAo hAc y hy⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact (hcut c).2 hc
    · obtain ⟨A, hA, hyA, hAo, hAc⟩ := hpart y hy
      rw [← hcomp A hA hAo hAc y hyA]
      exact hA

/-! ### Counting interval strata -/

lemma above_eq {x a : ℝ} (hx : x < M.hi) (ha : a ∈ M.walls) (hxa : x < a)
    (hmin : ∀ w ∈ M.walls, x < w → a ≤ w) : M.above x = a :=
  le_antisymm ((M.above_spec hx).2.2 a ha hxa) (hmin _ (M.above_spec hx).1 (M.above_spec hx).2.1)

lemma below_eq {x a : ℝ} (hx : M.lo < x) (ha : a ∈ M.walls) (hax : a < x)
    (hmax : ∀ w ∈ M.walls, w < x → w ≤ a) : M.below x = a :=
  le_antisymm (hmax _ (M.below_spec hx).1 (M.below_spec hx).2.1) ((M.below_spec hx).2.2 a ha hax)

/-- The regular strata are exactly the open intervals from a wall below `hi` to the next wall. -/
theorem isRegular_iff {A : Set ℝ} :
    M.IsRegular A ↔ ∃ w ∈ M.walls, w < M.hi ∧ A = Ioo w (M.above w) := by
  constructor
  · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
    have hlo := M.lo_lt_of_notMem hx hc
    have hhi := M.lt_hi_of_notMem hx hc
    obtain ⟨hw, hwx, hwmax⟩ := M.below_spec hlo
    obtain ⟨ha, hxa, hamin⟩ := M.above_spec hhi
    refine ⟨M.below x, hw, hwx.trans hhi, ?_⟩
    rw [M.connectedComponentIn_eq_Ioo hx hc, M.above_eq (hwx.trans hhi) ha (hwx.trans hxa)]
    intro w' hw' hxw'
    rcases lt_or_ge x w' with h | h
    · exact hamin w' hw' h
    · rcases h.lt_or_eq with h | rfl
      · exact absurd (hwmax w' hw' h) hxw'.not_ge
      · exact absurd (M.mem_cut_of_mem_walls hw' hx) hc
  · rintro ⟨w, hw, hwhi, rfl⟩
    obtain ⟨ha, hwa, hamin⟩ := M.above_spec hwhi
    have hnone : ∀ v ∈ M.walls, v ∉ Ioo w (M.above w) := fun v hv h ↦
      (hamin v hv h.1).not_gt h.2
    set x := (w + M.above w) / 2
    have hx : x ∈ Ioo w (M.above w) := ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
    have hxd := M.Ioo_subset_diff hw ha hnone hx
    refine ⟨x, hxd, ?_⟩
    have hlo : M.lo < x := (M.walls_subset_Icc hw).1.trans_lt hx.1
    have hhi : x < M.hi := hx.2.trans_le (M.walls_subset_Icc ha).2
    rw [M.connectedComponentIn_eq_Ioo hxd.1 hxd.2,
      M.below_eq hlo hw hx.1 (fun v hv hvx ↦ not_lt.1 fun h ↦ hnone v hv ⟨h, hvx.trans hx.2⟩),
      M.above_eq hhi ha hx.2 (fun v hv hxv ↦ hamin v hv (hx.1.trans hxv))]

/-- **Counting interval strata**: they are in bijection with the walls below `hi`. -/
theorem ncard_regular : {A | M.IsRegular A}.ncard = (M.walls.filter (· < M.hi)).card := by
  have : {A | M.IsRegular A} = (fun w ↦ Ioo w (M.above w)) '' ↑(M.walls.filter (· < M.hi)) := by
    ext A
    simp only [mem_ofPred_eq, M.isRegular_iff, Finset.coe_filter, mem_image]
    constructor
    · rintro ⟨w, hw, hwhi, rfl⟩; exact ⟨w, ⟨hw, hwhi⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwhi⟩, rfl⟩; exact ⟨w, hw, hwhi, rfl⟩
  rw [this, InjOn.ncard_image, ncard_coe_finset]
  intro w hw w' hw' h
  simp only [Finset.coe_filter, mem_ofPred_eq] at hw hw'
  have h₁ := (M.above_spec hw.2).2.1
  have h₂ := (M.above_spec hw'.2).2.1
  have := congrArg sInf h
  simp only at this
  rwa [csInf_Ioo h₁, csInf_Ioo h₂] at this

/-- The count of interval strata in terms of the cut points and the end types: for a
nondegenerate support, one fewer than the cut points, plus one for each open end. -/
theorem ncard_regular_add_one [Decidable (M.lo ∈ M.supp)] [Decidable (M.hi ∈ M.supp)]
    (h : M.lo < M.hi) :
    {A | M.IsRegular A}.ncard + 1 =
      M.cut.card + (if M.lo ∈ M.supp then 0 else 1) + (if M.hi ∈ M.supp then 0 else 1) := by
  rw [ncard_regular]
  have hfilt : M.walls.filter (· < M.hi) = M.walls.erase M.hi := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hw, hlt⟩ ↦ ⟨hlt.ne, hw⟩,
      fun ⟨hne, hw⟩ ↦ ⟨hw, (M.walls_subset_Icc hw).2.lt_of_ne hne⟩⟩
  rw [hfilt, Finset.card_erase_add_one M.hi_mem_walls, walls]
  by_cases h₂ : M.hi ∈ M.cut <;> by_cases h₁ : M.lo ∈ M.cut <;>
    simp [h₁, h₂, M.lo_mem_cut_iff.symm, M.hi_mem_cut_iff.symm, Finset.card_insert_of_notMem,
      h.ne, Finset.mem_insert]

/-- A degenerate support is a point, cut at that point, with no interval stratum. -/
theorem supp_eq_of_lo_eq_hi (h : M.lo = M.hi) :
    M.supp = {M.lo} ∧ M.cut = {M.lo} ∧ {A | M.IsRegular A} = ∅ := by
  have hs : M.supp = {M.lo} := by
    refine eq_singleton_iff_unique_mem.2 ⟨?_, fun x hx ↦ le_antisymm (h ▸ M.le_hi hx) (M.lo_le hx)⟩
    obtain ⟨x, hx⟩ := M.nonempty
    rwa [le_antisymm (h ▸ M.le_hi hx) (M.lo_le hx)] at hx
  have hc : M.cut = {M.lo} := by
    apply Finset.coe_injective
    refine Subset.antisymm (by simpa [hs] using M.cut_subset) ?_
    simpa using M.lo_mem_cut_iff.2 (hs ▸ rfl)
  refine ⟨hs, hc, eq_empty_of_forall_notMem fun A ⟨x, ⟨hx, hxc⟩, _⟩ ↦ hxc ?_⟩
  rw [hs] at hx
  rw [mem_singleton_iff.1 hx]
  simp [hc]

/-! ### Closed, open and half-open 1-meshes -/

/-- A closed 1-mesh (Term 4.1.11): the support is closed in `ℝ`. -/
def IsClosed : Prop := _root_.IsClosed M.supp

/-- An open 1-mesh (Term 4.1.11): the support is open in `ℝ`. -/
def IsOpen : Prop := _root_.IsOpen M.supp

lemma isClosed_iff : M.IsClosed ↔ M.lo ∈ M.supp ∧ M.hi ∈ M.supp := by
  constructor
  · intro h
    exact ⟨h.csInf_mem M.nonempty M.bddBelow, h.csSup_mem M.nonempty M.bddAbove⟩
  · rintro ⟨h₁, h₂⟩
    have : M.supp = Icc M.lo M.hi :=
      Subset.antisymm M.supp_subset_Icc (M.ordConnected.out h₁ h₂)
    rw [IsClosed, this]; exact isClosed_Icc

lemma isOpen_iff : M.IsOpen ↔ M.lo ∉ M.supp ∧ M.hi ∉ M.supp := by
  constructor
  · intro h
    refine ⟨fun hlo ↦ ?_, fun hhi ↦ ?_⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h _ hlo
      have : M.lo - ε / 2 ∈ M.supp := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      linarith [M.lo_le this]
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h _ hhi
      have : M.hi + ε / 2 ∈ M.supp := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      linarith [M.le_hi this]
  · rintro ⟨h₁, h₂⟩
    have : M.supp = Ioo M.lo M.hi := by
      ext y
      rw [M.mem_supp_iff]
      constructor
      · rintro ⟨hl | ⟨-, hl⟩, hh | ⟨-, hh⟩⟩
        exacts [⟨hl, hh⟩, absurd hh h₂, absurd hl h₁, absurd hl h₁]
      · exact fun ⟨hl, hh⟩ ↦ ⟨Or.inl hl, Or.inl hh⟩
    rw [IsOpen, this]; exact isOpen_Ioo

end Mesh1

/-! ### Checks -/

namespace Tests

/-- The half-open mesh `[0, 1)`, cut at its closed end. -/
def halfOpen : Mesh1 where
  supp := Ico 0 1
  cut := {0}
  ordConnected := ordConnected_Ico
  nonempty := ⟨0, by simp⟩
  bddBelow := bddBelow_Ico
  bddAbove := bddAbove_Ico
  cut_subset := by simp
  isLeast_mem x hx := by
    rw [Finset.mem_singleton]; exact hx.unique (isLeast_Ico (by norm_num))
  isGreatest_mem x hx := by
    have h := hx.2 (show (x + 1) / 2 ∈ Ico (0 : ℝ) 1 from ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
    linarith [hx.1.2]

lemma halfOpen_lo : halfOpen.lo = 0 := csInf_Ico (by norm_num)

lemma halfOpen_hi : halfOpen.hi = 1 := csSup_Ico (by norm_num)

/-- `[0, 1)` is neither closed nor open, and has exactly one interval stratum, `(0, 1)`. -/
theorem halfOpen_spec :
    ¬ halfOpen.IsClosed ∧ ¬ halfOpen.IsOpen ∧ {A | halfOpen.IsRegular A} = {Ioo 0 1} := by
  have hlo : halfOpen.lo ∈ halfOpen.supp := by rw [halfOpen_lo]; simp [halfOpen]
  have hhi : halfOpen.hi ∉ halfOpen.supp := by rw [halfOpen_hi]; simp [halfOpen]
  refine ⟨fun h ↦ hhi (halfOpen.isClosed_iff.1 h).2, fun h ↦ (halfOpen.isOpen_iff.1 h).1 hlo, ?_⟩
  ext A
  simp only [mem_ofPred_eq, mem_singleton_iff, halfOpen.isRegular_iff, halfOpen_hi]
  have hw : halfOpen.walls = {0, 1} := by
    rw [Mesh1.walls, halfOpen_lo, halfOpen_hi]
    ext w; simp only [halfOpen, Finset.mem_insert, Finset.mem_singleton]; tauto
  have ha : halfOpen.above 0 = 1 :=
    halfOpen.above_eq (by rw [halfOpen_hi]; norm_num) (by simp [hw]) one_pos
      (fun w hw' h ↦ by simp [hw] at hw'; rcases hw' with rfl | rfl <;> first | exact le_rfl | norm_num at h)
  constructor
  · rintro ⟨w, hw', hw1, rfl⟩
    simp only [hw, Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl
    · rw [ha]
    · norm_num at hw1
  · rintro rfl
    exact ⟨0, by simp [hw], one_pos, by rw [ha]⟩

/-- A closed end must be cut: there is no 1-mesh on `[0, 1]` without cut points. -/
theorem not_exists_Icc_uncut : ¬ ∃ M : Mesh1, M.supp = Icc 0 1 ∧ M.cut = ∅ := by
  rintro ⟨M, hs, hc⟩
  have := M.isLeast_mem 0 (hs ▸ isLeast_Icc zero_le_one)
  simp [hc] at this

end Tests

end FCT.Mesh
