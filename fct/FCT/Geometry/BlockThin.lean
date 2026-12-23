module

public import FCT.Geometry.BlockCells
public import FCT.Geometry.ThinShellable
public import FCT.Tangle.Reflection
public import FCT.Truss.BundleFunctor
public import FCT.Truss.CoarseningTermination

/-!
# Truss blocks are thin (thinness step of DD Lemma 3.27, augmented form)

Björner's recognition of PL spheres (`FCT.Geometry.ThinShellable`) asks that the *augmented*
poset `P̂ = WithBot (WithTop P)` be thin: every interval of rank two has four elements.  For the
boundary `P = Ioi x` of a truss block with initial element `x`, `P̂` is the block with a top
adjoined, `WithTop (Ici x)`.  Dorn–Douglas (arXiv:2112.14700), in the thinness step of the proof of
Lemma 3.27, proves the diamond property of the block itself, which covers the end of the boundary next to `x`; the end at the
top of `P̂` is not argued there.  Both are proved here, for every
fibrewise closed tower over a point, in the form `IsThin (WithTop F)`.

## The two halves of `IsThin (WithTop Q)`

`isThin_withTop_iff`: for a finite poset `Q`, the poset `WithTop Q` is thin exactly when
* `IsThinInterior Q`: every rank-two interval `[a, c]` of `Q` has four elements, and
* `IsThinTop Q`: below a maximal element, every element `w` covered by it has exactly two
  elements above it (the intervals `[w, ⊤]`).

## The bundle step

For a 1-truss bundle `p : Bundle B E` with closed fibres, both halves pass from `B` to `E`
(`Bundle.isThinInterior`, `Bundle.isThinTop`).  The intervals of `E` are counted through the
base:
* a cover of `E` projects to an equality or a cover of `B` (`Bundle.proj_eq_or_covBy`), since
  chains lift through the arrow fibres (`Bundle.exists_between_of_le`);
* if `a` is singular, or `c` is regular, the projection is a bijection `[a, c] → [p a, p c]`
  (`Bundle.ncard_Icc_eq_of`): elements above a singular element, and regular elements below a
  regular one, are unique over each base point;
* if `a` is regular and `c` is singular over a cover `p a ⋖ p c`, the interval `[a, c]` has four
  elements (`Bundle.ncard_Icc_of_reg_sing`).  Besides `a` and `c` it has one element on each frame
  side: on the side of the frame successor `a⁺` of `a` this is `a⁺` if `a⁺ ≤ c`, and otherwise the
  frame successor of `c` (`IsBordism.rel_succ_xor`); the other side is the same statement for the
  frame reflection `Bundle.frameRev`.

The intervals of rank two of `E` are then of two kinds.  Over a cover of the base (the middle
element in the fibre of an end) the interval is of the third kind.  Over an interval of rank two
of the base the ends are both singular or both regular, and the interval is a copy of the base
interval.  At the top, a maximal element is singular over a maximal base point, and an element
covered by it is either regular in the same fibre, with its two frame neighbours above it, or
singular, with one element above it over each base point above its own.

## Main results

* **`STower.isThin_withTop`**: in a fibrewise closed tower over a point, `WithTop F` is thin.
* **`STower.isThin_boundary`** (thinness step of DD Lemma 3.27, both end ranks): for a block with initial
  element `x`, the augmented boundary `WithBot (WithTop (Ioi x))` is thin, in Björner's sense.
* `STower.isRegularCell_block_thin`: the boundary of a closed block is pure, shellable and thin
  (the three steps of the proof of DD Lemma 3.27), and its link is a PL sphere.

## Checks

The closed interval and the closed square: their augmented boundaries are thin.  For the
two-element chain, the unaugmented condition holds but the augmented one fails
(`FCT.Geometry.Tests.not_isThin_fin_two`), so the end-rank clause is a real constraint.
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### Thinness of `WithTop Q` -/

section Poset

variable {Q : Type*} [PartialOrder Q]

/-- The top end of thinness: an element `w` covered by a maximal element has exactly two
elements above it.  These are the intervals `[w, ⊤]` of rank two in `WithTop Q`. -/
def IsThinTop (Q : Type*) [PartialOrder Q] : Prop :=
  ∀ w m : Q, w ⋖ m → IsMax m → (Ioi w).ncard = 2

/-- Four distinct elements make a set of four elements. -/
lemma ncard_four {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Set α).ncard = 4 := by
  rw [ncard_insert_of_notMem (by simp [hab, hac, had]), ncard_insert_of_notMem (by simp [hbc, hbd]),
    ncard_pair hcd]

lemma ncard_Icc_coe (a c : Q) : (Icc (a : WithTop Q) (c : WithTop Q)).ncard = (Icc a c).ncard := by
  rw [← WithTop.image_coe_Icc, ncard_image_of_injective _ WithTop.coe_injective]

lemma ncard_Icc_coe_top [Finite Q] (w : Q) :
    (Icc (w : WithTop Q) ⊤).ncard = (Ioi w).ncard + 2 := by
  have h1 : Icc (w : WithTop Q) ⊤ = insert ⊤ (insert (w : WithTop Q) ((↑) '' Ioi w)) := by
    ext z
    induction z with
    | top => simp
    | coe z =>
      simp only [mem_Icc, le_top, and_true, WithTop.coe_le_coe, mem_insert_iff,
        WithTop.coe_ne_top, false_or, WithTop.coe_eq_coe, mem_image, mem_Ioi]
      constructor
      · intro h
        rcases h.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨z, h, rfl⟩
      · rintro (rfl | ⟨y, hy, hyz⟩)
        · exact le_rfl
        · exact hyz ▸ hy.le
  rw [h1, ncard_insert_of_notMem (by simp), ncard_insert_of_notMem (by simp),
    ncard_image_of_injective _ WithTop.coe_injective]

/-- **Thinness of `WithTop Q`** splits into the interior diamonds of `Q` and the top end. -/
theorem isThin_withTop_iff [Finite Q] : IsThin (WithTop Q) ↔ IsThinInterior Q ∧ IsThinTop Q := by
  constructor
  · intro h
    refine ⟨fun a c ⟨b, hab, hbc⟩ => ?_, fun w m hwm hm => ?_⟩
    · have := h a c ⟨b, WithTop.coe_covBy_coe.2 hab, WithTop.coe_covBy_coe.2 hbc⟩
      rwa [Nat.card_coe_set_eq, ncard_Icc_coe, ← Nat.card_coe_set_eq] at this
    · have := h w ⊤ ⟨m, WithTop.coe_covBy_coe.2 hwm, WithTop.coe_covBy_top.2 hm⟩
      rw [Nat.card_coe_set_eq, ncard_Icc_coe_top] at this
      omega
  · rintro ⟨hI, hT⟩ x z ⟨y, hxy, hyz⟩
    rw [Nat.card_coe_set_eq]
    induction x with
    | top => exact absurd hxy.lt not_top_lt
    | coe a =>
      induction y with
      | top => exact absurd hyz.lt not_top_lt
      | coe b =>
        induction z with
        | top =>
          rw [ncard_Icc_coe_top, hT a b (WithTop.coe_covBy_coe.1 hxy)
            (WithTop.coe_covBy_top.1 hyz)]
        | coe c =>
          rw [ncard_Icc_coe, ← Nat.card_coe_set_eq]
          exact hI a c ⟨b, WithTop.coe_covBy_coe.1 hxy, WithTop.coe_covBy_coe.1 hyz⟩

/-- Thinness is invariant under order isomorphisms. -/
theorem IsThin.of_orderIso {Q' : Type*} [PartialOrder Q'] (h : IsThin Q) (e : Q ≃o Q') :
    IsThin Q' := by
  rintro x z ⟨y, hxy, hyz⟩
  have := h (e.symm x) (e.symm z) ⟨e.symm y, (apply_covBy_apply_iff e.symm).2 hxy,
    (apply_covBy_apply_iff e.symm).2 hyz⟩
  rw [Nat.card_coe_set_eq] at this ⊢
  rw [← this, ← e.symm.image_Icc, ncard_image_of_injective _ e.symm.injective]

open Classical in
/-- For a least element `x`, the augmented boundary `WithBot (WithTop (Ioi x))` is the poset with
a top adjoined. -/
noncomputable def augmentedIoiIso {x : Q} (hx : ∀ y, x ≤ y) :
    WithBot (WithTop (Ioi x)) ≃o WithTop Q where
  toFun z := match z with
    | ⊥ => (x : WithTop Q)
    | (⊤ : WithTop (Ioi x)) => ⊤
    | ((y : Ioi x) : WithTop (Ioi x)) => ((y : Q) : WithTop Q)
  invFun z := match z with
    | ⊤ => ((⊤ : WithTop (Ioi x)) : WithBot (WithTop (Ioi x)))
    | (y : Q) => if h : x < y then (((⟨y, h⟩ : Ioi x) : WithTop (Ioi x)) :
        WithBot (WithTop (Ioi x))) else ⊥
  left_inv z := by
    match z with
    | ⊥ => simp
    | (⊤ : WithTop (Ioi x)) => rfl
    | ((y : Ioi x) : WithTop (Ioi x)) => simp [show x < (y : Q) from y.2]
  right_inv z := by
    match z with
    | ⊤ => rfl
    | (y : Q) =>
      by_cases h : x < y
      · simp [h]
      · obtain rfl : x = y := (hx y).eq_or_lt.resolve_right h
        simp
  map_rel_iff' {z z'} := by
    match z, z' with
    | ⊥, ⊥ => simp
    | ⊥, (⊤ : WithTop (Ioi x)) => simp
    | ⊥, ((y : Ioi x) : WithTop (Ioi x)) => simp [hx]
    | (⊤ : WithTop (Ioi x)), ⊥ => simp
    | ((y : Ioi x) : WithTop (Ioi x)), ⊥ =>
      simpa using not_le_of_gt (show x < (y : Q) from y.2)
    | (⊤ : WithTop (Ioi x)), (⊤ : WithTop (Ioi x)) => simp
    | (⊤ : WithTop (Ioi x)), ((y : Ioi x) : WithTop (Ioi x)) => simp
    | ((y : Ioi x) : WithTop (Ioi x)), (⊤ : WithTop (Ioi x)) => simp
    | ((y : Ioi x) : WithTop (Ioi x)), ((y' : Ioi x) : WithTop (Ioi x)) => simp

end Poset

end FCT.Geometry

namespace FCT.Truss

open OneTrussStr FCT.Geometry

/-! ### One frame side of a closed bordism -/

namespace IsBordism

variable {T : Type*} [PartialOrder T] {S : Type*} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

/-- **One frame side of a regular-to-singular relation.**  Let `R a b` with `b` singular, and let
`c` be the singular frame successor of `a`.  Either `b` has a frame successor `r`, which is
regular, and exactly one of `R c b` and `R a r` holds; or `b` is frame-last and `R c b`. -/
theorem rel_succ_xor (h : IsBordism X Y R) {a c : T} {b : S} (hab : R a b) (hac : X.FCov a c)
    (hc : X.dim c = 0) (hb : Y.dim b = 0) :
    (∃ r, Y.FCov b r ∧ Y.dim r = 1 ∧ (R c b ∨ R a r) ∧ ¬ (R c b ∧ R a r)) ∨
      ((∀ y, Y.FLE y b) ∧ R c b) := by
  by_cases hmax : ∀ y, Y.FLE y b
  · exact Or.inr ⟨hmax, h.rel_succ_left_of_max hab (X.fLT_of_fCov hac) hc hmax⟩
  push Not at hmax
  obtain ⟨y, hy⟩ := hmax
  have hby : Y.FLT b y := by
    rcases Y.fLT_or_fLE b y with h' | h'
    · exact h'
    · exact absurd h' hy
  obtain ⟨r, hbr, -⟩ := Y.exists_fCov_of_fLT hby
  have hr : Y.dim r = 1 := by
    have := Y.dim_ne_of_fAdj (Or.inl hbr)
    rw [hb] at this
    rcases fin2_eq_zero_or_one (Y.dim r) with h0 | h1
    · exact absurd h0.symm this
    · exact h1
  exact Or.inl ⟨r, hbr, hr, h.rel_succ_or hab hac hc hbr hr,
    fun ⟨h₁, h₂⟩ => h.bimono (X.fLT_of_fCov hac) (Y.fLT_of_fCov hbr) h₂ h₁⟩

end IsBordism

lemma OneTrussStr.frameRev_fCov {T : Type*} [PartialOrder T] {X : OneTrussStr T} {a b : T} :
    X.frameRev.FCov a b ↔ X.FCov b a :=
  toDual_covBy_toDual_iff (α := X.Fr)

lemma OneTrussStr.IsClosed.frameRev {T : Type*} [PartialOrder T] {X : OneTrussStr T}
    (h : X.IsClosed) : X.frameRev.IsClosed := fun a ha => ⟨(h a ha).2, (h a ha).1⟩

namespace Bundle

universe u

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}

/-! ### Lifting chains and covers -/

/-- A cover of the total poset projects to an equality or a cover of the base. -/
lemma proj_eq_or_covBy {e e' : E} (h : e ⋖ e') : p.proj e = p.proj e' ∨ p.proj e ⋖ p.proj e' := by
  rcases (p.proj.monotone h.le).eq_or_lt with h' | h'
  · exact Or.inl h'
  refine Or.inr ⟨h', fun y h₁ h₂ => ?_⟩
  obtain ⟨w, hw, h₃, h₄⟩ := p.exists_between_of_le h.le h₁.le h₂.le
  exact h.2 (lt_of_le_of_ne h₃ fun he => h₁.ne (he ▸ hw))
    (lt_of_le_of_ne h₄ fun he => h₂.ne (he ▸ hw.symm))

/-! ### Intervals copied from the base -/

/-- If `a` is singular or `c` is regular, the projection is a bijection `[a, c] → [p a, p c]`. -/
theorem ncard_Icc_eq_of (hc : ∀ y, (p.fibre y).IsClosed) {a c : E} (hac : a ≤ c)
    (h : p.dim a = 0 ∨ p.dim c = 1) : (Icc a c).ncard = (Icc (p.proj a) (p.proj c)).ncard := by
  have himg : p.proj '' Icc a c = Icc (p.proj a) (p.proj c) := by
    ext y
    constructor
    · rintro ⟨e, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨p.proj.monotone h₁, p.proj.monotone h₂⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨w, hw, h₃, h₄⟩ := p.exists_between_of_le hac h₁ h₂
      exact ⟨w, ⟨h₃, h₄⟩, hw⟩
  rw [← himg, InjOn.ncard_image]
  rintro e ⟨he₁, he₂⟩ e' ⟨he₁', he₂'⟩ hee
  rcases h with h | h
  · exact (existsUnique_up hc h (p.proj.monotone he₁)).unique ⟨rfl, he₁⟩ ⟨hee.symm, he₁'⟩
  · have hd : p.dim e = 1 := p.dim_eq_one_of_le he₂ h
    have hd' : (p.fibre (p.proj e)).dim ⟨e', hee.symm⟩ = 1 := by
      rw [← dim_mk]
      exact p.dim_eq_one_of_le he₂' h
    exact congrArg Subtype.val ((p.arrow (p.proj.monotone he₂)).reg_unique ⟨e, rfl⟩
      ⟨e', hee.symm⟩ ⟨c, rfl⟩ hd hd' he₂ he₂' h)

/-! ### A regular element below a singular one over a cover -/

/-- `w` is on the **successor side** of the pair `a ≤ c`: the frame successor of `a` in its
fibre, or the frame successor of `c` in its fibre. -/
def SuccSide (p : Bundle B E) (a c w : E) : Prop :=
  (∃ h : p.proj w = p.proj a, (p.fibre (p.proj a)).FCov ⟨a, rfl⟩ ⟨w, h⟩) ∨
    (∃ h : p.proj w = p.proj c, (p.fibre (p.proj c)).FCov ⟨c, rfl⟩ ⟨w, h⟩)

/-- `w` is on the **predecessor side**: the successor side for the frame reflection. -/
def PredSide (p : Bundle B E) (a c w : E) : Prop := p.frameRev.SuccSide a c w

lemma predSide_iff {a c w : E} : p.PredSide a c w ↔
    (∃ h : p.proj w = p.proj a, (p.fibre (p.proj a)).FCov ⟨w, h⟩ ⟨a, rfl⟩) ∨
      (∃ h : p.proj w = p.proj c, (p.fibre (p.proj c)).FCov ⟨w, h⟩ ⟨c, rfl⟩) := by
  unfold PredSide SuccSide
  exact Iff.or (exists_congr fun _ => frameRev_fCov) (exists_congr fun _ => frameRev_fCov)

lemma isClosed_frameRev (hc : ∀ y, (p.fibre y).IsClosed) (y : B) : (p.frameRev.fibre y).IsClosed :=
  (hc y).frameRev

/-- There is an element of `(a, c)` on the successor side. -/
lemma exists_succSide (hc : ∀ y, (p.fibre y).IsClosed) {a c : E} (ha : p.dim a = 1)
    (hcs : p.dim c = 0) (hlt : p.proj a < p.proj c) (hac : a ≤ c) :
    ∃ w, a < w ∧ w < c ∧ p.SuccSide a c w := by
  obtain ⟨-, s, -, hs, -, has, -, hsd⟩ := exists_neighbours (hc (p.proj a)) (a := ⟨a, rfl⟩) ha
  have hsc : ∀ (h : s.1 ≤ c), a < s.1 ∧ s.1 < c ∧ p.SuccSide a c s.1 := fun h =>
    ⟨has, lt_of_le_of_ne h fun e => hlt.ne (by rw [← s.2, e]), Or.inl ⟨s.2, hs⟩⟩
  rcases (p.arrow hlt.le).rel_succ_xor (a := ⟨a, rfl⟩) (b := ⟨c, rfl⟩) hac hs hsd hcs with
    ⟨r, hcr, hr, hor, -⟩ | ⟨-, hsc'⟩
  · rcases hor with h | h
    · exact ⟨s.1, hsc h⟩
    · refine ⟨r.1, lt_of_le_of_ne h fun e => hlt.ne (by rw [← r.2, ← e]), ?_, Or.inr ⟨r.2, hcr⟩⟩
      exact ((p.fibre (p.proj c)).lt_iff (a := r) (b := ⟨c, rfl⟩)).2 ⟨Or.inr hcr, hr⟩
  · exact ⟨s.1, hsc hsc'⟩

/-- There is an element of `(a, c)` on the predecessor side. -/
lemma exists_predSide (hc : ∀ y, (p.fibre y).IsClosed) {a c : E} (ha : p.dim a = 1)
    (hcs : p.dim c = 0) (hlt : p.proj a < p.proj c) (hac : a ≤ c) :
    ∃ w, a < w ∧ w < c ∧ p.PredSide a c w :=
  exists_succSide (p := p.frameRev) (isClosed_frameRev hc) ha hcs hlt hac

/-- At most one element of `(a, c)` is on the successor side. -/
lemma succSide_unique {a c : E} (hlt : p.proj a < p.proj c) {w w' : E}
    (hw : a < w ∧ w < c ∧ p.SuccSide a c w) (hw' : a < w' ∧ w' < c ∧ p.SuccSide a c w') :
    w = w' := by
  obtain ⟨hw₁, hw₂, ⟨h, f⟩ | ⟨h, f⟩⟩ := hw <;> obtain ⟨hw₁', hw₂', ⟨h', f'⟩ | ⟨h', f'⟩⟩ := hw'
  · exact congrArg Subtype.val (CovBy.unique_right (α := (p.fibre _).Fr) f f')
  · exact ((p.arrow hlt.le).bimono (a := ⟨a, rfl⟩) (a' := ⟨w, h⟩) (b := ⟨c, rfl⟩)
      (b' := ⟨w', h'⟩) ((p.fibre _).fLT_of_fCov f) ((p.fibre _).fLT_of_fCov f') hw₁'.le
      hw₂.le).elim
  · exact ((p.arrow hlt.le).bimono (a := ⟨a, rfl⟩) (a' := ⟨w', h'⟩) (b := ⟨c, rfl⟩)
      (b' := ⟨w, h⟩) ((p.fibre _).fLT_of_fCov f') ((p.fibre _).fLT_of_fCov f) hw₁.le
      hw₂'.le).elim
  · exact congrArg Subtype.val (CovBy.unique_right (α := (p.fibre _).Fr) f f')

/-- At most one element of `(a, c)` is on the predecessor side. -/
lemma predSide_unique {a c : E} (hlt : p.proj a < p.proj c) {w w' : E}
    (hw : a < w ∧ w < c ∧ p.PredSide a c w) (hw' : a < w' ∧ w' < c ∧ p.PredSide a c w') :
    w = w' :=
  succSide_unique (p := p.frameRev) hlt hw hw'

/-- No element is on both sides. -/
lemma not_succSide_and_predSide {a c : E} (hlt : p.proj a < p.proj c) {w : E}
    (hs : p.SuccSide a c w) (hp : p.PredSide a c w) : False := by
  rw [predSide_iff] at hp
  obtain ⟨h, f⟩ | ⟨h, f⟩ := hs <;> obtain ⟨h', f'⟩ | ⟨h', f'⟩ := hp
  · exact lt_asymm (α := (p.fibre _).Fr) ((p.fibre _).fLT_of_fCov f)
      ((p.fibre _).fLT_of_fCov f')
  · exact hlt.ne (h.symm.trans h')
  · exact hlt.ne (h'.symm.trans h)
  · exact lt_asymm (α := (p.fibre _).Fr) ((p.fibre _).fLT_of_fCov f)
      ((p.fibre _).fLT_of_fCov f')

/-- Over a cover, every element of `(a, c)` is on one of the two sides. -/
lemma succSide_or_predSide {a c : E} (hcov : p.proj a ⋖ p.proj c) {w : E} (h₁ : a < w)
    (h₂ : w < c) : p.SuccSide a c w ∨ p.PredSide a c w := by
  rw [predSide_iff]
  rcases hcov.eq_or_eq (p.proj.monotone h₁.le) (p.proj.monotone h₂.le) with hw | hw
  · have := ((p.fibre (p.proj a)).lt_iff (a := ⟨a, rfl⟩) (b := ⟨w, hw⟩)).1
      (show (⟨a, rfl⟩ : {e // p.proj e = p.proj a}) < ⟨w, hw⟩ from h₁)
    rcases this.1 with f | f
    · exact Or.inl (Or.inl ⟨hw, f⟩)
    · exact Or.inr (Or.inl ⟨hw, f⟩)
  · have := ((p.fibre (p.proj c)).lt_iff (a := ⟨w, hw⟩) (b := ⟨c, rfl⟩)).1
      (show (⟨w, hw⟩ : {e // p.proj e = p.proj c}) < ⟨c, rfl⟩ from h₂)
    rcases this.1 with f | f
    · exact Or.inr (Or.inr ⟨hw, f⟩)
    · exact Or.inl (Or.inr ⟨hw, f⟩)

/-- **A regular element below a singular one over a cover spans a diamond**: `[a, c]` has four
elements, `a`, `c` and one on each frame side. -/
theorem ncard_Icc_of_reg_sing (hc : ∀ y, (p.fibre y).IsClosed) {a c : E} (ha : p.dim a = 1)
    (hcs : p.dim c = 0) (hac : a ≤ c) (hcov : p.proj a ⋖ p.proj c) : (Icc a c).ncard = 4 := by
  have hlt := hcov.lt
  obtain ⟨u, hu₁, hu₂, hu⟩ := exists_succSide hc ha hcs hlt hac
  obtain ⟨v, hv₁, hv₂, hv⟩ := exists_predSide hc ha hcs hlt hac
  have hIcc : Icc a c = {a, u, v, c} := by
    ext e
    simp only [mem_Icc, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases h₁.eq_or_lt with rfl | h₁
      · exact Or.inl rfl
      rcases h₂.eq_or_lt with rfl | h₂
      · exact Or.inr (Or.inr (Or.inr rfl))
      rcases succSide_or_predSide hcov h₁ h₂ with h | h
      · exact Or.inr (Or.inl (succSide_unique hlt ⟨h₁, h₂, h⟩ ⟨hu₁, hu₂, hu⟩))
      · exact Or.inr (Or.inr (Or.inl (predSide_unique hlt ⟨h₁, h₂, h⟩ ⟨hv₁, hv₂, hv⟩)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨le_rfl, hac⟩
      · exact ⟨hu₁.le, hu₂.le⟩
      · exact ⟨hv₁.le, hv₂.le⟩
      · exact ⟨hac, le_rfl⟩
  rw [hIcc]
  exact ncard_four hu₁.ne hv₁.ne (hu₁.trans hu₂).ne
    (fun e => not_succSide_and_predSide hlt hu (e ▸ hv)) hu₂.ne hv₂.ne

/-! ### The bundle step -/

lemma ncard_Icc_of_covBy {e e' : E} (h : e ⋖ e') : (Icc e e').ncard = 2 := by
  rw [h.Icc_eq, ncard_pair h.ne]

variable (hc : ∀ y, (p.fibre y).IsClosed)
include hc

/-- **Interior diamonds lift** along a bundle with closed fibres. -/
theorem isThinInterior (hB : IsThinInterior B) : IsThinInterior E := by
  rintro a c ⟨b, hab, hbc⟩
  rw [Nat.card_coe_set_eq]
  rcases proj_eq_or_covBy (p := p) hab with h₁ | h₁ <;> rcases proj_eq_or_covBy (p := p) hbc with h₂ | h₂
  · have := (p.dim_of_lt_of_proj_eq hab.lt h₁).2
    rw [(p.dim_of_lt_of_proj_eq hbc.lt h₂).1] at this
    exact absurd this (by decide)
  · obtain ⟨ha, hb⟩ := p.dim_of_lt_of_proj_eq hab.lt h₁
    exact ncard_Icc_of_reg_sing hc ha (dim_eq_zero_of_le hc hb hbc.le) (hab.le.trans hbc.le)
      (by rw [h₁]; exact h₂)
  · obtain ⟨hb, hcs⟩ := p.dim_of_lt_of_proj_eq hbc.lt h₂
    exact ncard_Icc_of_reg_sing hc (p.dim_eq_one_of_le hab.le hb) hcs (hab.le.trans hbc.le)
      (by rw [← h₂]; exact h₁)
  · have key : p.dim a = 0 ∨ p.dim c = 1 := by
      rcases fin2_eq_zero_or_one (p.dim a) with ha | ha
      · exact Or.inl ha
      have hb : p.dim b = 1 := by
        rcases fin2_eq_zero_or_one (p.dim b) with hb | hb
        · have := ncard_Icc_of_reg_sing hc ha hb hab.le h₁
          rw [ncard_Icc_of_covBy hab] at this
          exact absurd this (by decide)
        · exact hb
      rcases fin2_eq_zero_or_one (p.dim c) with hc' | hc'
      · have := ncard_Icc_of_reg_sing hc hb hc' hbc.le h₂
        rw [ncard_Icc_of_covBy hbc] at this
        exact absurd this (by decide)
      · exact Or.inr hc'
    rw [ncard_Icc_eq_of hc (hab.le.trans hbc.le) key, ← Nat.card_coe_set_eq]
    exact hB _ _ ⟨_, h₁, h₂⟩

/-- **The top end lifts** along a bundle with closed fibres. -/
theorem isThinTop (hB : IsThinTop B) : IsThinTop E := by
  intro w m hwm hm
  have hms : p.dim m = 0 := by
    rcases fin2_eq_zero_or_one (p.dim m) with h | h
    · exact h
    obtain ⟨-, s, -, -, -, hs, -, -⟩ := exists_neighbours (hc _) (a := ⟨m, rfl⟩) h
    exact absurd (hm (show m ≤ s.1 from hs.le)) (not_le_of_gt hs)
  have hpm : IsMax (p.proj m) := by
    intro y hy
    obtain ⟨he, hme⟩ := up_spec hc hms hy
    have := p.proj.monotone (hm hme)
    rwa [he] at this
  rcases proj_eq_or_covBy (p := p) hwm with h₁ | h₁
  · obtain ⟨hw, -⟩ := p.dim_of_lt_of_proj_eq hwm.lt h₁
    have hpw : IsMax (p.proj w) := h₁ ▸ hpm
    obtain ⟨s, s', hs, hs', hws, hws', -, -⟩ :=
      exists_neighbours (hc (p.proj w)) (a := ⟨w, rfl⟩) hw
    have hIoi : Ioi w = {s.1, s'.1} := by
      ext e
      simp only [mem_Ioi, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro he
        have hpe : p.proj e = p.proj w := le_antisymm (hpw (p.proj.monotone he.le))
          (p.proj.monotone he.le)
        rcases (((p.fibre (p.proj w)).lt_iff (a := ⟨w, rfl⟩) (b := ⟨e, hpe⟩)).1 he).1 with f | f
        · exact Or.inr (congrArg Subtype.val (CovBy.unique_right (α := (p.fibre _).Fr) f hs'))
        · exact Or.inl (congrArg Subtype.val (CovBy.unique_left (α := (p.fibre _).Fr) f hs))
      · rintro (rfl | rfl)
        · exact hws
        · exact hws'
    rw [hIoi, ncard_pair]
    intro e
    have := (p.fibre _).fLT_trans ((p.fibre _).fLT_of_fCov hs) ((p.fibre _).fLT_of_fCov hs')
    rw [Subtype.ext e] at this
    exact lt_irrefl (α := (p.fibre _).Fr) _ this
  · have hws : p.dim w = 0 := by
      rcases fin2_eq_zero_or_one (p.dim w) with h | h
      · exact h
      have := ncard_Icc_of_reg_sing hc h hms hwm.le h₁
      rw [ncard_Icc_of_covBy hwm] at this
      exact absurd this (by decide)
    have himg : p.proj '' Ioi w = Ioi (p.proj w) := by
      ext y
      constructor
      · rintro ⟨e, he, rfl⟩
        exact lt_of_le_of_ne (p.proj.monotone he.le) fun heq => he.ne
          ((existsUnique_up hc hws le_rfl).unique ⟨rfl, le_rfl⟩ ⟨heq.symm, he.le⟩)
      · intro hy
        obtain ⟨he, hwe⟩ := up_spec hc hws hy.le
        exact ⟨_, lt_of_le_of_ne hwe fun e => hy.ne (by rw [← he, ← e]), he⟩
    have hinj : InjOn p.proj (Ioi w) := by
      rintro e he e' he' hee
      exact (existsUnique_up hc hws (p.proj.monotone (le_of_lt he))).unique ⟨rfl, le_of_lt he⟩
        ⟨hee.symm, le_of_lt he'⟩
    rw [← hinj.ncard_image, himg]
    exact hB _ _ h₁ hpm

end Bundle

/-! ### Towers and blocks -/

namespace STower

universe v

open TauCeti.AbstractSimplicialComplex

variable {B : PartOrd.{v}}

/-- **Fibrewise closed towers over a point are thin with a top adjoined.** -/
theorem isThin_withTop [Finite B] [Subsingleton B] : {n : ℕ} → {F : PartOrd.{v}} →
    (T : STower B n F) → T.IsFibClosed → IsThin (WithTop F)
  | 0, _, base, _ => by
    refine isThin_withTop_iff.2 ⟨fun a c ⟨b, hab, _⟩ => ?_, fun w m hwm _ => ?_⟩
    · exact absurd hab.lt (by rw [Subsingleton.elim a b]; exact lt_irrefl _)
    · exact absurd hwm.lt (by rw [Subsingleton.elim w m]; exact lt_irrefl _)
  | _ + 1, _, snoc T p, hT => by
    have := T.finite_top
    have := (snoc T p).finite_top
    obtain ⟨hI, hT'⟩ := isThin_withTop_iff.1 (isThin_withTop T hT.1)
    exact isThin_withTop_iff.2 ⟨Bundle.isThinInterior hT.2 hI, Bundle.isThinTop hT.2 hT'⟩

/-- **Truss blocks are thin** (thinness step of DD Lemma 3.27, in Björner's augmented form): for a
fibrewise closed tower over a point with initial element `x`, the augmented boundary
`WithBot (WithTop (Ioi x))` is thin.  This includes the intervals of rank two at both end
ranks. -/
theorem isThin_boundary [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{v}}
    (T : STower B n F) (hT : T.IsFibClosed) {x : F} (hx : ∀ y, x ≤ y) :
    IsThin (WithBot (WithTop (Ioi x))) :=
  (isThin_withTop T hT).of_orderIso (augmentedIoiIso hx).symm

/-- **The boundary of a closed block is pure, shellable and thin** (the three steps of the proof of DD Lemma 3.27),
and its link is a PL sphere (DD Lemma 3.27). -/
theorem isRegularCell_block_thin [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{v}}
    (T : STower B n F) [DecidableEq F] (hT : T.IsFibClosed) {x : F} (hx : ∀ y, x ≤ y) {d : ℕ}
    (hd : totalDim (T.dimSig x) = d + 1) :
    (PreAbstractSimplicialComplex.IsPure
        (orderComplex (Ioi x)).toPreAbstractSimplicialComplex d ∧
      IsShellable
        (orderComplex (Ioi x)).toPreAbstractSimplicialComplex d ∧
      IsThin (WithBot (WithTop (Ioi x)))) ∧
      StandardSpherePair (spanned (Ioi x)) ∅ (d + 1) 0 :=
  have h := isRegularCell_block T hT hx hd
  ⟨⟨h.1.1, h.1.2, isThin_boundary T hT hx⟩, h.2⟩

/-! ### Checks -/

open FCT.Truss.Coord FCT.Truss.LSTower FCT.Truss.OneTrussStr FCT.Truss.Bundle

/-- **The closed interval**: its augmented boundary, `⊥ < s, s < ⊤`, is thin. -/
example : IsThin (WithBot (WithTop (Ioi (⟨1⟩ : PartOrd.of (Coord 3 0))))) :=
  isThin_boundary intervalTower intervalTower_isFibClosed mid_le

/-- **The closed square**: its augmented boundary, the face poset of a square, is thin. -/
example : IsThin (WithBot (WithTop (Ioi (squareCentre : PartOrd.of (PullTotal
    (pointBundle (str 3 0)) (OrderHom.const (Coord 3 0) PUnit.unit)))))) :=
  isThin_boundary squareTower squareTower_isFibClosed fun z => ⟨mid_le z.1.1, mid_le z.1.2⟩

end STower

end FCT.Truss
