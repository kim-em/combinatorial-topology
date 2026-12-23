module

public import FCT.Mesh.Lifts
public import FCT.Mesh.Cells
public import Mathlib.Order.Category.PartOrd

/-!
# n-Meshes as towers of 1-mesh families, and entrance path posets

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Def 4.46 (n-meshes), Def 4.67
(n-mesh bundles), Term 4.50 (closed and open n-meshes), App. B, Def B.10 (entrance path posets);
`docs/ReferenceResults.md` rows DD6 and DD14.

## Entrance path posets

A stratification `τ : X → I` has the entrance path (pre)order `Entr τ` on its labels.  Its
**entrance path poset** `FPos τ` is the set of labels with nonempty strata, ordered by `Entr τ`.
This is a partial order exactly when `Entr τ` is antisymmetric (`IsEntrAntisymm`), which DD's
stratifications assume.  Strata are indexed by their labels, as a subtype, not by a quotient.

## Towers

An `n`-mesh bundle over `(B, σ)` is a tower of 1-mesh families, each over the total space of the
previous one with its total stratification (`MeshTower`), mirroring `FCT.Truss.Tower`.  Over the
point it is an `n`-mesh (`NMesh n`).  `MeshTower.IsBundleTower` and `MeshTower.IsClosedTower` ask
every stage to be a 1-mesh bundle, resp. a closed one.

## Strata over one base stratum

The analysis of a single base stratum needs no bundle condition.
* **`MeshFamily.tot_nonempty_iff`**: the nonempty heights over a nonempty base stratum `s` are
  exactly the interval `[minH s, maxH s]`, attained over every point of `s`.
* **`MeshFamily.closureMeets_same_iff`**: over one base stratum, a formal entrance path between
  two nonempty sheets goes from an interval sheet to an adjacent cut, or is trivial.
* **`MeshFamily.isEntrAntisymm_tot`**: if the base entrance path order is antisymmetric, so is the
  total one.  Entrance chains between sheets over one stratum stay over it.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

universe u v

/-! ### Entrance path posets -/

section FPos

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The labels of the nonempty strata of `τ`. -/
def FPos (τ : X → I) : Type v := {i : I // (τ ⁻¹' {i}).Nonempty}

/-- The entrance path order of `τ` is antisymmetric (App. B, Def B.10: the stratification is posetal). -/
def IsEntrAntisymm (τ : X → I) : Prop := ∀ ⦃r s : I⦄, Entr τ r s → Entr τ s r → r = s

variable {τ : X → I}

lemma ClosureMeets.nonempty_left {r s : I} (h : ClosureMeets τ r s) : (τ ⁻¹' {r}).Nonempty := by
  obtain ⟨x, hx, -⟩ := h
  by_contra h'
  rw [not_nonempty_iff_eq_empty] at h'
  rw [h', closure_empty] at hx
  exact hx

lemma ClosureMeets.nonempty_right {r s : I} (h : ClosureMeets τ r s) : (τ ⁻¹' {s}).Nonempty := by
  obtain ⟨x, -, hx⟩ := h
  exact ⟨x, hx⟩

/-- A nonempty stratum meets its own closure. -/
lemma closureMeets_self {r : I} (h : (τ ⁻¹' {r}).Nonempty) : ClosureMeets τ r r := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, subset_closure hx, hx⟩

namespace FPos

/-- The entrance path poset, for an antisymmetric entrance path order. -/
@[instance_reducible] def partialOrder (h : IsEntrAntisymm τ) : PartialOrder (FPos τ) where
  le a b := Entr τ a.1 b.1
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ hab hba := Subtype.ext (h hab hba)

/-- The entrance path poset of `τ` as a bundled poset (App. B, Def B.10). -/
def poset (h : IsEntrAntisymm τ) : PartOrd.{v} := @PartOrd.of (FPos τ) (partialOrder h)

variable {h : IsEntrAntisymm τ}

lemma le_iff {a b : poset h} : a ≤ b ↔ Entr τ (show FPos τ from a).1 (show FPos τ from b).1 :=
  Iff.rfl

/-- Chains of formal entrance paths pass through nonempty strata only. -/
lemma reflTransGen_of_entr (a : FPos τ) {c : I} (hac : Entr τ a.1 c)
    (hc : (τ ⁻¹' {c}).Nonempty) :
    Relation.ReflTransGen (fun x y : FPos τ ↦ ClosureMeets τ x.1 y.1) a ⟨c, hc⟩ := by
  revert hc
  induction hac with
  | refl => intro _; exact .refl
  | tail _ hbc ih => intro hc; exact (ih hbc.nonempty_left).tail hbc

end FPos

end FPos

/-! ### Heights over one base stratum -/

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

namespace MeshFamily

variable (F : MeshFamily σ)

open Classical in
/-- The least height of a point over the stratum `s`. -/
def minH (s : S) : ℕ := if F.loClosed s then 1 else 0

open Classical in
/-- The largest height of a point over the stratum `s`. -/
def maxH (s : S) : ℕ := 2 * F.ncut s - if F.hiClosed s then 1 else 0

variable {F}

lemma below_le_ncut (b : B) (y : ℝ) : F.below b y ≤ F.ncut (σ b) :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

lemma two_below_le_height (b : B) (y : ℝ) : 2 * F.below b y ≤ F.height b y := by
  unfold height; omega

lemma height_le_two_ncut (b : B) (y : ℝ) : F.height b y ≤ 2 * F.ncut (σ b) := by
  by_cases hy : y ∈ F.cutSet b
  · obtain ⟨i, hi, rfl⟩ := F.mem_cutSet.1 hy
    rw [(F.height_eq_odd_iff (i := i)).2 ⟨hi, rfl⟩]
    omega
  · rw [F.height_even_of_notMem hy]
    have := below_le_ncut (F := F) b y
    omega

lemma minH_le_height {b : B} {y : ℝ} (hy : y ∈ F.supp b) : F.minH (σ b) ≤ F.height b y := by
  unfold minH
  split_ifs with h
  · obtain ⟨hpos, h0⟩ := F.lo_cut b h
    have := (F.cut_le_iff_height (b := b) (y := y) hpos).1 (by rw [h0]; exact F.lo_le_of_mem hy)
    omega
  · omega

lemma height_le_maxH {b : B} {y : ℝ} (hy : y ∈ F.supp b) : F.height b y ≤ F.maxH (σ b) := by
  unfold maxH
  split_ifs with h
  · obtain ⟨hpos, hl⟩ := F.hi_cut b h
    have := (F.le_cut_iff_height (b := b) (y := y) (j := F.ncut (σ b) - 1) (by omega)).1
      (by rw [hl]; exact F.le_hi_of_mem hy)
    omega
  · have := height_le_two_ncut (F := F) b y
    omega

/-- Heights increase along each fibre. -/
lemma height_mono {b : B} {y y' : ℝ} (h : y ≤ y') : F.height b y ≤ F.height b y' := by
  by_cases hc : y ∈ F.cutSet b
  · obtain ⟨i, hi, rfl⟩ := F.mem_cutSet.1 hc
    rw [(F.height_eq_odd_iff (i := i)).2 ⟨hi, rfl⟩]
    exact (F.cut_le_iff_height hi).1 h
  · rw [F.height_even_of_notMem hc]
    rcases Nat.eq_zero_or_pos (F.below b y) with h0 | hpos
    · rw [h0]; omega
    · have hle := below_le_ncut (F := F) b y
      have hlt : F.cut (σ b) (F.below b y - 1) b < y :=
        (F.cut_lt_iff_below (by omega)).2 (by omega)
      have := (F.cut_lt_iff_below (y := y') (by omega)).1 (hlt.trans_le h)
      have := two_below_le_height (F := F) b y'
      omega

/-- A point of smaller height lies lower in the fibre. -/
lemma lt_of_height_lt {b : B} {y y' : ℝ} (h : F.height b y < F.height b y') : y < y' :=
  not_le.1 fun h' ↦ (height_mono h').not_gt h

/-- **Every height in `[minH, maxH]` occurs over every point of the stratum.** -/
theorem exists_height (b : B) {k : ℕ} (h₁ : F.minH (σ b) ≤ k) (h₂ : k ≤ F.maxH (σ b)) :
    ∃ y ∈ F.supp b, F.height b y = k := by
  have hmax : F.maxH (σ b) ≤ 2 * F.ncut (σ b) := by unfold maxH; omega
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · -- an interval sheet: a midpoint between its walls
    have hin : i ≤ F.ncut (σ b) := by omega
    have hlo : i = 0 → ¬ F.loClosed (σ b) := fun hi hc ↦ by
      simp only [minH, hc, ite_true] at h₁; omega
    have hhi : i = F.ncut (σ b) → ¬ F.hiClosed (σ b) := fun hi hc ↦ by
      have hpos := (F.hi_cut b hc).1
      simp only [maxH, hc, ite_true] at h₂; omega
    -- the walls
    set L : ℝ := if i = 0 then F.lo b else F.cut (σ b) (i - 1) b with hL
    set U : ℝ := if i = F.ncut (σ b) then F.hi b else F.cut (σ b) i b with hU
    have hloL : F.lo b ≤ L := by
      rw [hL]; split_ifs with h
      · exact le_rfl
      · exact F.lo_le_of_mem (F.cut_mem b (i := i - 1) (by omega))
    have hUhi : U ≤ F.hi b := by
      rw [hU]; split_ifs with h
      · exact le_rfl
      · exact F.le_hi_of_mem (F.cut_mem b (i := i) (by omega))
    have hcutL : ∀ j < F.ncut (σ b), j < i → F.cut (σ b) j b ≤ L := fun j hj hji ↦ by
      rw [hL, ite_eq_right (by omega)]; exact F.cut_le (by omega) (by omega)
    have hcutU : ∀ j < F.ncut (σ b), i ≤ j → U ≤ F.cut (σ b) j b := fun j hj hij ↦ by
      rw [hU, ite_eq_right (by omega)]; exact F.cut_le hij hj
    have hLU : L < U := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [hL, ite_eq_left rfl]
        rcases Nat.eq_zero_or_pos (F.ncut (σ b)) with hn | hn
        · rw [hU, ite_eq_left hn.symm]
          refine lt_of_le_of_ne (F.lo_le_hi b) fun he ↦ hlo rfl (F.closed_of_eq b he).1
        · rw [hU, ite_eq_right (by omega)]
          rcases (F.cut_mem b hn).1 with h | ⟨h, -⟩
          exacts [h, absurd h (hlo rfl)]
      · rw [hL, ite_eq_right (by omega)]
        by_cases hn : i = F.ncut (σ b)
        · rw [hU, ite_eq_left hn]
          rcases (F.cut_mem b (i := i - 1) (by omega)).2 with h | ⟨h, -⟩
          exacts [h, absurd h (hhi hn)]
        · rw [hU, ite_eq_right hn]
          exact F.cut_lt b (by omega) (by omega)
    set y := (L + U) / 2
    have hLy : L < y := by simp only [y]; linarith
    have hyU : y < U := by simp only [y]; linarith
    have hy : y ∈ F.supp b := ⟨Or.inl (hloL.trans_lt hLy), Or.inl (hyU.trans_le hUhi)⟩
    have hnot : y ∉ F.cutSet b := by
      intro hc
      obtain ⟨j, hj, he⟩ := F.mem_cutSet.1 hc
      rcases lt_or_ge j i with hji | hij
      · exact absurd (he ▸ hcutL j hj hji) (not_le.2 hLy)
      · exact absurd (he ▸ hcutU j hj hij) (not_le.2 hyU)
    have hbelow : F.below b y = i := by
      unfold below
      have : (Finset.range (F.ncut (σ b))).filter (fun j ↦ F.cut (σ b) j b < y) =
          Finset.range i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hlt⟩
          by_contra h
          exact absurd (hcutU j hj (not_lt.1 h)) (not_le.2 (hlt.trans hyU))
        · intro hj
          exact ⟨by omega, (hcutL j (by omega) hj).trans_lt hLy⟩
      rw [this, Finset.card_range]
    refine ⟨y, hy, ?_⟩
    rw [F.height_even_of_notMem hnot, hbelow]
  · -- a cut sheet
    have hi : i < F.ncut (σ b) := by omega
    exact ⟨F.cut (σ b) i b, F.cut_mem b hi, (F.height_eq_odd_iff (i := i)).2 ⟨hi, rfl⟩⟩

/-- **Nonempty sheets.**  The sheet `(s, k)` is nonempty exactly when the stratum `s` is, and `k`
lies in `[minH s, maxH s]`. -/
theorem tot_nonempty_iff {s : S} {k : ℕ} :
    (F.tot ⁻¹' {(s, k)}).Nonempty ↔
      (σ ⁻¹' {s}).Nonempty ∧ F.minH s ≤ k ∧ k ≤ F.maxH s := by
  constructor
  · rintro ⟨p, hp⟩
    have hp : F.tot p = (s, k) := hp
    have h1 : σ p.1.1 = s := congrArg Prod.fst hp
    have h2 : F.height p.1.1 p.1.2 = k := congrArg Prod.snd hp
    refine ⟨⟨p.1.1, h1⟩, ?_, ?_⟩
    · rw [← h1, ← h2]; exact minH_le_height p.2
    · rw [← h1, ← h2]; exact height_le_maxH p.2
  · rintro ⟨⟨b, hb⟩, h₁, h₂⟩
    have hb : σ b = s := hb
    subst hb
    obtain ⟨y, hy, hk⟩ := exists_height b h₁ h₂
    exact ⟨⟨(b, y), hy⟩, by simp [tot, hk]⟩

lemma tot_fst (p : F.total) : (F.tot p).1 = σ p.1.1 := rfl

/-! ### Closures over one base stratum -/

/-- An inequality with a function continuous on the stratum passes to closure points over it. -/
lemma le_of_mem_closure {s : S} {c : B → ℝ} (hc : ContinuousOn c (σ ⁻¹' {s}))
    {A : Set (B × ℝ)} (hA : A ⊆ {p | σ p.1 = s ∧ c p.1 ≤ p.2}) {q : B × ℝ}
    (hq : q ∈ closure A) (hqs : σ q.1 = s) : c q.1 ≤ q.2 := by
  have hW : ContinuousOn (fun p : B × ℝ ↦ p.2 - c p.1) {p | σ p.1 = s} :=
    continuous_snd.continuousOn.sub (hc.comp continuous_fst.continuousOn fun p hp ↦ hp)
  have := (hW q hqs).mono (fun p hp ↦ (hA hp).1) |>.mem_closure_image hq
  have hsub : (fun p : B × ℝ ↦ p.2 - c p.1) '' A ⊆ Ici 0 := by
    rintro _ ⟨p, hp, rfl⟩
    exact sub_nonneg.2 (hA hp).2
  have := isClosed_Ici.closure_subset_iff.2 hsub this
  exact sub_nonneg.1 this

lemma ge_of_mem_closure {s : S} {c : B → ℝ} (hc : ContinuousOn c (σ ⁻¹' {s}))
    {A : Set (B × ℝ)} (hA : A ⊆ {p | σ p.1 = s ∧ p.2 ≤ c p.1}) {q : B × ℝ}
    (hq : q ∈ closure A) (hqs : σ q.1 = s) : q.2 ≤ c q.1 := by
  have hW : ContinuousOn (fun p : B × ℝ ↦ c p.1 - p.2) {p | σ p.1 = s} :=
    (hc.comp continuous_fst.continuousOn fun p hp ↦ hp).sub continuous_snd.continuousOn
  have := (hW q hqs).mono (fun p hp ↦ (hA hp).1) |>.mem_closure_image hq
  have hsub : (fun p : B × ℝ ↦ c p.1 - p.2) '' A ⊆ Ici 0 := by
    rintro _ ⟨p, hp, rfl⟩
    exact sub_nonneg.2 (hA hp).2
  have := isClosed_Ici.closure_subset_iff.2 hsub this
  exact sub_nonneg.1 this

/-- The relation of formal entrance paths between sheets over one base stratum, on heights:
trivial, or from an interval sheet to an adjacent cut. -/
def FibRel (k k' : ℕ) : Prop := k' = k ∨ (k % 2 = 0 ∧ (k' = k + 1 ∨ k' + 1 = k))

lemma fibRel_trans {k k' k'' : ℕ} (h : FibRel k k') (h' : FibRel k' k'') : FibRel k k'' := by
  unfold FibRel at *; omega

lemma height_of_mem_closure_sheet {s : S} {k : ℕ} {q : F.total}
    (hq : q ∈ closure (F.tot ⁻¹' {(s, k)})) (hqs : σ q.1.1 = s) :
    FibRel k (F.height q.1.1 q.1.2) := by
  rw [closure_subtype] at hq
  set A := ((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {(s, k)})
  have hAs : ∀ p ∈ A, σ p.1 = s ∧ F.height p.1 p.2 = k := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  unfold FibRel
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · -- an interval sheet lies between its walls
    have hlow : 1 ≤ i → i - 1 < F.ncut s → 2 * (i - 1) + 1 ≤ F.height q.1.1 q.1.2 := by
      intro hi hin
      have hcl := le_of_mem_closure (c := F.cut s (i - 1)) (F.continuousOn_cut s _ hin)
        (A := A) (fun p hp ↦ ?_) hq hqs
      · have := (F.cut_le_iff_height (b := q.1.1) (y := q.1.2) (j := i - 1) (hqs ▸ hin)).1
          (by rw [hqs]; exact hcl)
        exact this
      · obtain ⟨h1, h2⟩ := hAs p hp
        refine ⟨h1, ?_⟩
        have hnot : p.2 ∉ F.cutSet p.1 := fun hc ↦ by
          rw [← (F.isSing_tot_iff ⟨p, ?_⟩)] at hc
          · obtain ⟨j, -, hj⟩ := hc
            simp only [tot] at hj; omega
          · obtain ⟨p', -, rfl⟩ := hp; exact p'.2
        have hb : F.below p.1 p.2 = i := by
          have := F.height_even_of_notMem hnot; omega
        have := (F.cut_lt_iff_below (b := p.1) (y := p.2) (j := i - 1) (h1 ▸ hin)).2
          (by omega)
        rw [h1] at this
        exact this.le
    have hup : i < F.ncut s → F.height q.1.1 q.1.2 ≤ 2 * i + 1 := by
      intro hin
      have hcl := ge_of_mem_closure (c := F.cut s i) (F.continuousOn_cut s _ hin)
        (A := A) (fun p hp ↦ ?_) hq hqs
      · exact (F.le_cut_iff_height (b := q.1.1) (y := q.1.2) (j := i) (hqs ▸ hin)).1
          (by rw [hqs]; exact hcl)
      · obtain ⟨h1, h2⟩ := hAs p hp
        refine ⟨h1, ?_⟩
        have := (F.le_cut_iff_height (b := p.1) (y := p.2) (j := i) (h1 ▸ hin)).2 (by omega)
        rw [h1] at this
        exact this
    have hmax := height_le_two_ncut (F := F) q.1.1 q.1.2
    rw [hqs] at hmax
    have hnonneg : 0 < i → i ≤ F.ncut s := by
      intro _
      obtain ⟨p, hp⟩ : A.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        rw [h, closure_empty] at hq
        exact hq
      obtain ⟨h1, h2⟩ := hAs p hp
      have := height_le_two_ncut (F := F) p.1 p.2
      rw [h1] at this
      omega
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hn : 0 < F.ncut s
      · have := hup hn; omega
      · omega
    · have := hlow (by omega) (by have := hnonneg (by omega); omega)
      by_cases hn : i < F.ncut s
      · have := hup hn; omega
      · have := hnonneg (by omega); omega
  · -- a cut sheet is the graph of its cut
    obtain ⟨p, hp⟩ : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at hq
      exact hq
    obtain ⟨h1, h2⟩ := hAs p hp
    have hin : i < F.ncut s := h1 ▸ ((F.height_eq_odd_iff (i := i)).1 h2).1
    have hgraph : ∀ p ∈ A, σ p.1 = s ∧ p.2 = F.cut s i p.1 := fun p hp ↦ by
      obtain ⟨h1, h2⟩ := hAs p hp
      have := ((F.height_eq_odd_iff (i := i)).1 h2).2
      rw [h1] at this
      exact ⟨h1, this⟩
    have e₁ := le_of_mem_closure (c := F.cut s i) (F.continuousOn_cut s _ hin) (A := A)
      (fun p hp ↦ ⟨(hgraph p hp).1, (hgraph p hp).2.ge⟩) hq hqs
    have e₂ := ge_of_mem_closure (c := F.cut s i) (F.continuousOn_cut s _ hin) (A := A)
      (fun p hp ↦ ⟨(hgraph p hp).1, (hgraph p hp).2.le⟩) hq hqs
    have : F.height q.1.1 q.1.2 = 2 * i + 1 :=
      (F.height_eq_odd_iff (i := i)).2 ⟨hqs ▸ hin, by rw [hqs]; linarith⟩
    omega

/-- Formal entrance paths between sheets over one base stratum. -/
lemma fibRel_of_closureMeets {s : S} {k k' : ℕ} (h : ClosureMeets F.tot (s, k) (s, k')) :
    FibRel k k' := by
  obtain ⟨q, hq, hqe⟩ := h
  have hqe : F.tot q = (s, k') := hqe
  have := height_of_mem_closure_sheet hq (congrArg Prod.fst hqe)
  rwa [show F.height q.1.1 q.1.2 = k' from congrArg Prod.snd hqe] at this

/-- A point at the end of a segment of a sheet lies in its closure. -/
lemma mem_closure_of_segment {s : S} {k : ℕ} {b : B} {y₀ c : ℝ}
    (hseg : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ p : F.total, F.tot p = (s, k) ∧
      p.1 = (b, (1 - t) * y₀ + t * c)) (q : F.total) (hq : q.1 = (b, c)) :
    q ∈ closure (F.tot ⁻¹' {(s, k)}) := by
  rw [closure_subtype, hq]
  have hf : Tendsto (fun t : ℝ ↦ (b, (1 - t) * y₀ + t * c)) (𝓝[<] 1) (𝓝 (b, c)) := by
    have : Continuous (fun t : ℝ ↦ (b, (1 - t) * y₀ + t * c)) := by fun_prop
    have h := this.tendsto 1
    simp only [sub_self, zero_mul, one_mul, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  obtain ⟨p, hp, hpe⟩ := hseg t ht
  exact ⟨p, hp, hpe⟩

/-- **Adjacent sheets over one stratum.**  An interval sheet meets, in its closure, each nonempty
adjacent cut sheet over the same base stratum. -/
theorem closureMeets_adj {s : S} {k k' : ℕ} (hk : k % 2 = 0) (hk' : k' = k + 1 ∨ k' + 1 = k)
    (h : (F.tot ⁻¹' {(s, k)}).Nonempty) (h' : (F.tot ⁻¹' {(s, k')}).Nonempty) :
    ClosureMeets F.tot (s, k) (s, k') := by
  obtain ⟨q, hq⟩ := h'
  have hq : F.tot q = (s, k') := hq
  have hqs : σ q.1.1 = s := congrArg Prod.fst hq
  have hqh : F.height q.1.1 q.1.2 = k' := congrArg Prod.snd hq
  obtain ⟨-, h₁, h₂⟩ := tot_nonempty_iff.1 h
  obtain ⟨y₀, hy₀, hy₀k⟩ := exists_height (F := F) q.1.1 (hqs ▸ h₁) (hqs ▸ h₂)
  -- the cut at the end of the segment
  obtain ⟨j, hj⟩ : ∃ j, k' = 2 * j + 1 := ⟨k' / 2, by omega⟩
  have hcut := (F.height_eq_odd_iff (i := j)).1 (hqh.trans hj)
  refine ⟨q, mem_closure_of_segment (y₀ := y₀) (c := q.1.2) (fun t ht ↦ ?_) q rfl, hq⟩
  set z := (1 - t) * y₀ + t * q.1.2
  have hne : y₀ ≠ q.1.2 := fun he ↦ by rw [he, hqh] at hy₀k; omega
  -- `z` lies strictly between `y₀` and the cut
  have hz₁ : min y₀ q.1.2 ≤ z ∧ z ≤ max y₀ q.1.2 := by
    obtain ⟨ht₀, ht₁⟩ := ht
    constructor
    · rcases le_total y₀ q.1.2 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · rcases le_total y₀ q.1.2 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  have hzc : z ≠ q.1.2 := by
    intro he
    have : (1 - t) * (y₀ - q.1.2) = 0 := by simp only [z] at he; linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith [ht.2]
    · exact hne (by linarith)
  have hzs : z ∈ F.supp q.1.1 := by
    have hc := (F.fib q.1.1).ordConnected
    rcases le_total y₀ q.1.2 with h | h
    · exact hc.out hy₀ q.2 ⟨by simpa [min_eq_left h] using hz₁.1,
        by simpa [max_eq_right h] using hz₁.2⟩
    · exact hc.out q.2 hy₀ ⟨by simpa [min_eq_right h] using hz₁.1,
        by simpa [max_eq_left h] using hz₁.2⟩
  have hzh : F.height q.1.1 z = k := by
    have hnot : F.height q.1.1 z ≠ 2 * j + 1 := fun he ↦
      hzc (((F.height_eq_odd_iff (i := j)).1 he).2.trans hcut.2.symm)
    rcases hk' with rfl | hk'
    · have h₁ : y₀ < q.1.2 := lt_of_height_lt (F := F) (b := q.1.1) (by omega)
      have := height_mono (F := F) (b := q.1.1) (show y₀ ≤ z by
        simpa [min_eq_left h₁.le] using hz₁.1)
      have := height_mono (F := F) (b := q.1.1) (show z ≤ q.1.2 by
        simpa [max_eq_right h₁.le] using hz₁.2)
      omega
    · have h₁ : q.1.2 < y₀ := lt_of_height_lt (F := F) (b := q.1.1) (by omega)
      have := height_mono (F := F) (b := q.1.1) (show q.1.2 ≤ z by
        simpa [min_eq_right h₁.le] using hz₁.1)
      have := height_mono (F := F) (b := q.1.1) (show z ≤ y₀ by
        simpa [max_eq_left h₁.le] using hz₁.2)
      omega
  refine ⟨⟨(q.1.1, z), hzs⟩, ?_, rfl⟩
  simp [tot, hqs, hzh]

/-- Formal entrance paths between sheets over one base stratum, both ways. -/
theorem closureMeets_same_iff {s : S} {k k' : ℕ} (h : (F.tot ⁻¹' {(s, k)}).Nonempty)
    (h' : (F.tot ⁻¹' {(s, k')}).Nonempty) :
    ClosureMeets F.tot (s, k) (s, k') ↔ FibRel k k' := by
  refine ⟨fibRel_of_closureMeets, fun hr ↦ ?_⟩
  rcases hr with rfl | ⟨hk, hk'⟩
  · exact closureMeets_self h
  · exact closureMeets_adj hk hk' h h'

/-! ### Antisymmetry of the total entrance path order -/

lemma continuous_base : Continuous fun p : F.total ↦ p.1.1 :=
  continuous_fst.comp continuous_subtypeVal

/-- Total entrance paths project to base entrance paths. -/
lemma entr_fst {t u : S × ℕ} (h : Entr F.tot t u) : Entr σ t.1 u.1 :=
  Entr.map (τ := F.tot) (τ' := σ) (ψ := Prod.fst) continuous_base (fun _ ↦ rfl) h

lemma closureMeets_fst {t u : S × ℕ} (h : ClosureMeets F.tot t u) : ClosureMeets σ t.1 u.1 :=
  ClosureMeets.map (τ := F.tot) (τ' := σ) (ψ := Prod.fst) continuous_base (fun _ ↦ rfl) h

/-- Entrance chains between sheets over one base stratum stay over it, so they are formal
entrance paths over it. -/
lemma fibRel_of_entr (hσ : IsEntrAntisymm σ) {t u : S × ℕ} (h : Entr F.tot t u)
    (hu : Entr σ u.1 t.1) : u.1 = t.1 ∧ FibRel t.2 u.2 := by
  induction h with
  | refl => exact ⟨rfl, Or.inl rfl⟩
  | @tail v w htv hvw ih =>
    have hvw' := Relation.ReflTransGen.single (closureMeets_fst (F := F) hvw)
    have hv : v.1 = t.1 := hσ (hvw'.trans hu) (entr_fst htv)
    obtain ⟨-, h₁⟩ := ih (by rw [hv]; exact .refl)
    have hw : w.1 = t.1 := hσ hu (entr_fst (htv.tail hvw))
    refine ⟨hw, fibRel_trans h₁ ?_⟩
    have : ClosureMeets F.tot (t.1, v.2) (t.1, w.2) := by
      have e₁ : v = (t.1, v.2) := Prod.ext hv rfl
      have e₂ : w = (t.1, w.2) := Prod.ext hw rfl
      rw [← e₁, ← e₂]
      exact hvw
    exact fibRel_of_closureMeets this

/-- **Antisymmetry lifts**: the total entrance path order of a family over a posetal base is
antisymmetric. -/
theorem isEntrAntisymm_tot (hσ : IsEntrAntisymm σ) : IsEntrAntisymm F.tot := by
  intro t u htu hut
  obtain ⟨h₁, h₂⟩ := fibRel_of_entr hσ htu (entr_fst hut)
  obtain ⟨-, h₃⟩ := fibRel_of_entr hσ hut (entr_fst htu)
  unfold FibRel at h₂ h₃
  exact Prod.ext h₁.symm (by omega)

/-- Within one base stratum, the total entrance path order is `FibRel` on nonempty sheets. -/
theorem entr_same_iff (hσ : IsEntrAntisymm σ) {s : S} {k k' : ℕ}
    (h : (F.tot ⁻¹' {(s, k)}).Nonempty) (h' : (F.tot ⁻¹' {(s, k')}).Nonempty) :
    Entr F.tot (s, k) (s, k') ↔ FibRel k k' :=
  ⟨fun he ↦ (fibRel_of_entr hσ he .refl).2,
    fun hr ↦ .single ((closureMeets_same_iff h h').2 hr)⟩

end MeshFamily

/-! ### Towers of 1-mesh families -/

/-- An **`n`-mesh bundle** over `(B, σ)`, as data: a tower of `n` families of 1-meshes, each over
the total space of the previous one with its total stratification (DD Def 4.67, organized like
`FCT.Truss.Tower`: the bottom family first, then a tower over its total space). -/
def MeshTower : ℕ → {B : Type u} → [TopologicalSpace B] → {S : Type v} → (B → S) →
    Type (max u v)
  | 0, _, _, _, _ => PUnit
  | n + 1, _, _, _, σ => Σ F : MeshFamily σ, MeshTower n F.tot

namespace MeshTower

/-- Every stage is a 1-mesh bundle. -/
def IsBundleTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩ => F.IsBundle ∧ IsBundleTower T

/-- A **closed** tower: every stage is a closed 1-mesh bundle (DD Term 4.50). -/
def IsClosedTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩ => F.IsClosedBundle ∧ IsClosedTower T

/-- An **open** tower: every stage is an open 1-mesh bundle (DD Term 4.50). -/
def IsOpenTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩ => F.IsOpenBundle ∧ IsOpenTower T

/-- The top total space of a tower, with its stratification. -/
def Top : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → MeshTower n σ → Σ (X : Type u) (_ : TopologicalSpace X) (I : Type v), X → I
  | 0, B, i, S, σ, _ => ⟨B, i, S, σ⟩
  | _ + 1, _, _, _, _, ⟨_, T⟩ => Top T

end MeshTower

/-- The point, stratified by its single stratum. -/
def pointStrat : PUnit.{u + 1} → PUnit.{v + 1} := fun _ ↦ PUnit.unit

lemma isEntrAntisymm_pointStrat : IsEntrAntisymm pointStrat.{u, v} :=
  fun _ _ _ _ ↦ Subsingleton.elim _ _

/-- An **`n`-mesh** (DD Def 4.46): a tower of `n` families of 1-meshes over the point.  It is
an `n`-mesh when it is moreover a bundle tower (`MeshTower.IsBundleTower`). -/
abbrev NMesh (n : ℕ) : Type := MeshTower.{0, 0} n pointStrat

end FCT.Mesh
