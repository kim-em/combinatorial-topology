module

public import FCT.Tangle.TorusBirthCMD

/-!
# Point towers

The tower of `k` points in `n + 1` dimensions over the point (the tower half of W's
`FramingExistence.zero_dimensional`; W builds it with prescribed positions,
`PointTangleConstruction.pointTower`).

* `Zig.PtData`: a category with an empty object `e` and a terminal object `V`.  The next level is
  `Ends e e`, with the stationary zigzag at `e` as its empty object and the double cone
  `cone e e V` as its terminal object (`PtData.next`, `PtData.iter`).
* `Zig.ptTower n d X`: the tower of height `n + 1` whose first level is the zigzag `X` of the
  `n`-th level, totalised one level at a time, top layer first.  A zigzag is standard
  (`PtData.Std`) when its singular heights carry `V` and its regular ones `e`; `Zig.pts d k` is the
  standard zigzag `cone ⋯ cone`, the join of `k` double cones, with `k` singular heights.
* For a standard first level, **a cell carries `V` exactly when it is singular at every level**
  (`Zig.label_ptTower`).  Hence the cut-change criterion gives **normality**
  (`Zig.isNormal_ptTower`), and the cells singular at every level are counted by the singular
  heights of the first level (`Zig.ncard_allSing_ptTower`).
* A join of first levels is covered by the lower embeddings of its two factors
  (`Zig.exists_lowerEmb_ptTower_join`).  In the tower of a single cone the marked cells are
  greatest (`Zig.isTop_of_allSing_cone`), so by normality their transverse signature is zero.
  Hence **the point tower `Zig.pointTower n k` is a normal `0`-CMD** (`Zig.isNormal_pointTower`,
  `Zig.isCMDmn_pointTower`) with exactly `k` marked cells (`Zig.ncard_marked_pointTower`).

Row GE19 of `docs/ReferenceResults.md`.
-/

@[expose] public section

namespace FCT.Truss.Zig

open CategoryTheory CategoryTheory.Limits Coord LSTower Torus STower.Completion

/-- **Data of a level of a point tower**: a category with an empty object and a terminal
object. -/
structure PtData where
  /-- The category of the level. -/
  C : Cat.{0, 0}
  /-- The empty object. -/
  e : C
  /-- The terminal object, the point. -/
  V : C
  /-- The point is terminal. -/
  hV : IsTerminal V

namespace PtData

/-- The next level: zigzags from `e` to `e`, with the stationary zigzag as the empty object and
the double cone as the point. -/
noncomputable def next (d : PtData) : PtData :=
  ⟨Cat.of (Ends d.e d.e), Ends.stationary d.e, cone d.e d.e d.hV, isTerminalCone d.e d.e d.hV⟩

/-- The `n`-th level after `d`. -/
noncomputable def iter : ℕ → PtData → PtData
  | 0, d => d
  | n + 1, d => iter n d.next

/-- Booleans: `false` is empty and `true` is the point. -/
def bool : PtData := ⟨Cat.of Bool, false, true, Boundary.isTerminalTrue⟩

/-- A zigzag from `e` to `e` is **standard** if its singular heights carry the point and its
regular heights the empty object. -/
def Std (d : PtData) (X : Ends d.e d.e) : Prop :=
  ∀ c : Open X.zig.len, (c.dim = 0 → X.zig.label.obj c = d.V) ∧ (c.dim = 1 → X.zig.label.obj c = d.e)

end PtData

/-- **The point tower** of height `n + 1` with first level `X`. -/
noncomputable def ptTower : (n : ℕ) → (d : PtData) → Ends (d.iter n).e (d.iter n).e →
    LSTower pointPoset.{0} (n + 1) d.C
  | 0, _, X => timeTower X
  | n + 1, d, X => unLast ((ptTower n d.next X).mapLabel (Ends.forget d.e d.e))

/-- The standard zigzag with `k` singular heights. -/
noncomputable def pts (d : PtData) : ℕ → Ends d.e d.e
  | 0 => Ends.stationary d.e
  | k + 1 => (pts d k).join (cone d.e d.e d.hV)

/-- A cell **singular at every level**. -/
def AllSing {B : PartOrd.{0}} {n : ℕ} {C : Type*} [Category C] (A : LSTower B n C) (x : A.top) :
    Prop :=
  ∀ i, A.tower.dimSig x i = 0

lemma allSing_unLast {B : PartOrd.{0}} {n : ℕ} {C : Type*} [Category C] (A : LSTower B n (Zig C))
    (y : A.top) (a : Open (A.label.obj y).len) :
    AllSing (unLast A) (Bundle.Total.mk y a) ↔ AllSing A y ∧ a.dim = 0 := by
  unfold AllSing
  rw [Fin.forall_fin_succ']
  simp only [dimSig_unLast, Fin.snoc_castSucc, Fin.snoc_last]

lemma Open.dim_eq_one_of_len_zero {k : ℕ} (hk : k = 0) (a : Open k) : a.dim = 1 := by
  subst hk
  have : a.idx.val = 0 := by have := a.idx.isLt; omega
  rw [Coord.dim_eq_one_iff]
  change (1 + a.idx.val) % 2 = 1
  omega

namespace PtData

variable (d : PtData)

lemma std_stationary : d.Std (Ends.stationary d.e) := fun c => by
  refine ⟨fun h => ?_, fun _ => rfl⟩
  have h' : (1 + c.idx.val) % 2 = 0 := congrArg Fin.val h
  have := c.idx.isLt
  change _ < 2 * 0 + 1 at this
  omega

lemma std_cone : d.Std (cone d.e d.e d.hV) := fun c => by
  have := c.idx.isLt
  change _ < 2 * 1 + 1 at this
  constructor
  · intro h
    have h' : (1 + c.idx.val) % 2 = 0 := congrArg Fin.val h
    change coneObj d.e d.e d.V c = d.V
    exact coneObj_apex (by omega)
  · intro h
    have h' : (1 + c.idx.val) % 2 = 1 := congrArg Fin.val h
    change coneObj d.e d.e d.V c = d.e
    unfold coneObj
    split_ifs <;> first | rfl | omega

end PtData

theorem isFibOpen_ptTower : ∀ (n : ℕ) (d : PtData) (X : Ends (d.iter n).e (d.iter n).e),
    (ptTower n d X).tower.IsFibOpen
  | 0, _, _ => isFibOpen_unLast trivial
  | n + 1, d, X => isFibOpen_unLast (isFibOpen_ptTower n d.next X)

/-- **For a standard first level, a cell carries the point exactly when it is singular at every
level.** -/
theorem label_ptTower : ∀ (n : ℕ) (d : PtData) (X : Ends (d.iter n).e (d.iter n).e),
    (d.iter n).Std X → ∀ x, (AllSing (ptTower n d X) x → (ptTower n d X).label.obj x = d.V) ∧
      (¬ AllSing (ptTower n d X) x → (ptTower n d X).label.obj x = d.e)
  | 0, d, X, hX, ⟨u, a⟩ => by
    have hall : AllSing (ptTower 0 d X) ⟨u, a⟩ ↔ a.dim = 0 := by
      refine (allSing_unLast _ u a).trans ⟨fun h => h.2, fun h => ⟨fun i => i.elim0, h⟩⟩
    change (_ → X.zig.label.obj a = d.V) ∧ (_ → X.zig.label.obj a = d.e)
    rw [hall]
    refine ⟨(hX a).1, fun h => (hX a).2 ?_⟩
    rcases Fin.exists_fin_two.1 ⟨a.dim, rfl⟩ with h' | h'
    · exact absurd h' h
    · exact h'
  | n + 1, d, X, hX, ⟨y, a⟩ => by
    have ih := label_ptTower n d.next X hX
    have hstd : d.Std ((ptTower n d.next X).label.obj y) := by
      by_cases h : AllSing (ptTower n d.next X) y
      · rw [(ih y).1 h]; exact d.std_cone
      · rw [(ih y).2 h]; exact d.std_stationary
    have hall := allSing_unLast ((ptTower n d.next X).mapLabel (Ends.forget d.e d.e)) y a
    change (_ → ((ptTower n d.next X).label.obj y).zig.label.obj a = d.V) ∧
      (_ → ((ptTower n d.next X).label.obj y).zig.label.obj a = d.e)
    refine ⟨fun h => (hstd a).1 (hall.1 h).2, fun h => (hstd a).2 ?_⟩
    by_cases hy : AllSing (ptTower n d.next X) y
    · rcases Fin.exists_fin_two.1 ⟨a.dim, rfl⟩ with h' | h'
      · exact absurd (hall.2 ⟨hy, h'⟩) h
      · exact h'
    · have hl : ((ptTower n d.next X).label.obj y).zig.len = 0 := by rw [(ih y).2 hy]; rfl
      exact Open.dim_eq_one_of_len_zero hl a

lemma Open.dim_pred {k : ℕ} {a b : Open k} (ha : a.dim = 0) (h : b.idx.val + 1 = a.idx.val) :
    b.dim = 1 := by
  have h' : (1 + a.idx.val) % 2 = 0 := congrArg Fin.val ha
  refine Fin.ext ?_
  change (1 + b.idx.val) % 2 = 1
  omega

/-- **The cuts of a point tower change the label**, for any relation separating the empty object
from the point. -/
theorem lowerCuts_ptTower : ∀ (n : ℕ) (d : PtData) (X : Ends (d.iter n).e (d.iter n).e),
    (d.iter n).Std X → ∀ R : (ptTower n d X).top → (ptTower n d X).top → Prop,
    (∀ a b, (ptTower n d X).label.obj a = d.e → (ptTower n d X).label.obj b = d.V → ¬ R a b) →
      (ptTower n d X).tower.LowerCuts R
  | 0, d, X, hX, R, hR =>
    lowerCuts_unLast _ R (fun x a ha => by
      obtain ⟨b, hb, hba⟩ := Open.exists_pred a ha
      exact ⟨b, hb, hR _ _ ((hX b).2 (Open.dim_pred ha hba)) ((hX a).1 ha)⟩) trivial
  | n + 1, d, X, hX, R, hR => by
    have ih := label_ptTower n d.next X hX
    refine lowerCuts_unLast _ R (fun y a ha => ?_) ?_
    · have hy : AllSing (ptTower n d.next X) y := by
        by_contra hy
        have hl : ((ptTower n d.next X).label.obj y).zig.len = 0 := by rw [(ih y).2 hy]; rfl
        exact absurd ((Open.dim_eq_one_of_len_zero hl a).symm.trans ha) (by decide)
      have hstd : d.Std ((ptTower n d.next X).label.obj y) := by
        rw [(ih y).1 hy]; exact d.std_cone
      obtain ⟨b, hb, hba⟩ := Open.exists_pred a ha
      exact ⟨b, hb, hR _ _ ((hstd b).2 (Open.dim_pred ha hba)) ((hstd a).1 ha)⟩
    · refine lowerCuts_ptTower n d.next X hX _ fun a b ha hb h => ?_
      change ((ptTower n d.next X).label.obj a).zig.len =
        ((ptTower n d.next X).label.obj b).zig.len at h
      rw [ha, hb] at h
      exact absurd h (by change (0 : ℕ) ≠ 1; decide)

/-- **Point towers with a standard first level are normal**, when the empty object is not the
point. -/
theorem isNormal_ptTower (n : ℕ) (d : PtData) (hd : d.e ≠ d.V) (X : Ends (d.iter n).e (d.iter n).e)
    (hX : (d.iter n).Std X) : (ptTower n d X).IsNormal :=
  isNormal_of_lowerCuts _ (lowerCuts_ptTower n d X hX _ fun _ _ ha hb h =>
    hd (ha.symm.trans (h.trans hb)))

/-- An open `1`-truss of length `k` has `k` singular heights. -/
theorem Open.ncard_sing (k : ℕ) : {a : Open k | a.dim = 0}.ncard = k := by
  have h : {a : Open k | a.dim = 0} = Set.range (Open.sing (k := k)) := by
    ext a
    refine ⟨fun ha => ?_, ?_⟩
    · have h' : (1 + a.idx.val) % 2 = 0 := congrArg Fin.val ha
      have := a.idx.isLt
      refine ⟨⟨a.idx.val / 2, by omega⟩, Open.ext_iff'.2 ?_⟩
      change 2 * (a.idx.val / 2) + 1 = a.idx.val
      omega
    · rintro ⟨j, rfl⟩
      exact Open.sing_dim j
  rw [h, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro i j hij
  have := congrArg (fun a : Open k => a.idx.val) hij
  simp only [Open.sing] at this
  exact Fin.ext (by omega)

/-- **The cells singular at every level are counted by the singular heights of the first
level.** -/
theorem ncard_allSing_ptTower : ∀ (n : ℕ) (d : PtData) (X : Ends (d.iter n).e (d.iter n).e),
    (d.iter n).Std X → {x | AllSing (ptTower n d X) x}.ncard = X.zig.len
  | 0, d, X, _ => by
    have h : {x | AllSing (ptTower 0 d X) x} =
        (fun a => (Bundle.Total.mk PUnit.unit a : (ptTower 0 d X).top)) ''
          {a : Open X.zig.len | a.dim = 0} := by
      ext ⟨u, a⟩
      refine ⟨fun h => ⟨a, ((allSing_unLast _ u a).1 h).2, rfl⟩, ?_⟩
      rintro ⟨b, hb, he⟩
      cases he
      exact (allSing_unLast _ _ b).2 ⟨fun i => i.elim0, hb⟩
    rw [h]
    exact (Set.ncard_image_of_injective _ fun a b h => (Bundle.Total.mk.inj h).2.eq).trans
      (Open.ncard_sing _)
  | n + 1, d, X, hX => by
    have ih := label_ptTower n d.next X hX
    have hlen : ∀ y, AllSing (ptTower n d.next X) y →
        ((ptTower n d.next X).label.obj y).zig.len = 1 := fun y hy => by
      rw [(ih y).1 hy]; rfl
    have himg : (fun x : (ptTower (n + 1) d X).top => x.base) ''
        {x | AllSing (ptTower (n + 1) d X) x} = {y | AllSing (ptTower n d.next X) y} := by
      ext y
      refine ⟨?_, fun hy => ?_⟩
      · rintro ⟨⟨y', a⟩, h, rfl⟩
        exact ((allSing_unLast _ y' a).1 h).1
      · have hl := hlen y hy
        let a : Open ((ptTower n d.next X).label.obj y).zig.len := ⟨⟨1, by rw [hl]; omega⟩⟩
        exact ⟨⟨y, a⟩, (allSing_unLast _ y a).2 ⟨hy, Fin.ext (by change (1 + 1) % 2 = 0; rfl)⟩,
          rfl⟩
    have hinj : Set.InjOn (fun x : (ptTower (n + 1) d X).top => x.base)
        {x | AllSing (ptTower (n + 1) d X) x} := by
      rintro ⟨y, a⟩ ha ⟨y', a'⟩ ha' (h : y = y')
      subst h
      have h₁ := (allSing_unLast _ y a).1 ha
      have h₂ := (allSing_unLast _ y a').1 ha'
      have hl := hlen y h₁.1
      have e₁ : (1 + a.idx.val) % 2 = 0 := congrArg Fin.val h₁.2
      have e₂ : (1 + a'.idx.val) % 2 = 0 := congrArg Fin.val h₂.2
      have l₁ := a.idx.isLt
      have l₂ := a'.idx.isLt
      change _ < 2 * ((ptTower n d.next X).label.obj y).zig.len + 1 at l₁ l₂
      rw [hl] at l₁ l₂
      exact congrArg (Bundle.Total.mk y) (Open.ext_iff'.2 (by omega))
    rw [← hinj.ncard_image, himg]
    exact ncard_allSing_ptTower n d.next X hX

namespace PtData

variable (d : PtData)

/-- **Joins of standard zigzags are standard.** -/
lemma Std.join {X Y : Ends d.e d.e} (hX : d.Std X) (hY : d.Std Y) : d.Std (X.join Y) := fun c => by
  by_cases h : c.idx.val ≤ 2 * X.zig.len
  · rw [Ends.join_label_obj_left X Y c h]
    have e : (leftPos c h).dim = c.dim := Fin.ext rfl
    rw [← e]
    exact hX _
  · rw [Ends.join_label_obj_right X Y c (by omega)]
    have e : (rightPos c (by omega) : Open Y.zig.len).dim = c.dim := by
      refine Fin.ext ?_
      change (1 + (c.idx.val - 2 * X.zig.len)) % 2 = (1 + c.idx.val) % 2
      omega
    rw [← e]
    exact hY _

/-- The zigzag `pts d k` is standard. -/
lemma std_pts : ∀ k, d.Std (pts d k)
  | 0 => d.std_stationary
  | k + 1 => (std_pts k).join d (d.std_cone)

end PtData

lemma len_pts (d : PtData) : ∀ k, (pts d k).zig.len = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (len_pts d k)

/-- **A join of first levels is covered by the lower embeddings of its factors.** -/
theorem exists_lowerEmb_ptTower_join : ∀ (n : ℕ) (d : PtData)
    (X Y : Ends (d.iter n).e (d.iter n).e),
    ∃ (ql : LowerEmb (ptTower n d X) (ptTower n d (X.join Y)))
      (qr : LowerEmb (ptTower n d Y) (ptTower n d (X.join Y))),
      ∀ w, w ∈ Set.range ql.toFun ∨ w ∈ Set.range qr.toFun
  | 0, _, X, Y => by
    obtain ⟨ql, hl⟩ := exists_lowerEmb_joinLeft X Y
    obtain ⟨qr, hr⟩ := exists_lowerEmb_joinRight X Y
    refine ⟨ql, qr, fun w => ?_⟩
    by_cases h : w.pt.idx.val ≤ 2 * X.zig.len
    · obtain ⟨y, hy, -⟩ := hl w h
      exact Or.inl ⟨y, hy⟩
    · obtain ⟨y, hy, -⟩ := hr w (by omega)
      exact Or.inr ⟨y, hy⟩
  | n + 1, d, X, Y => by
    obtain ⟨ql, qr, hcov⟩ := exists_lowerEmb_ptTower_join n d.next X Y
    obtain ⟨ql', hl⟩ := (ql.mapLabel (Ends.forget d.e d.e)).exists_unLast
    obtain ⟨qr', hr⟩ := (qr.mapLabel (Ends.forget d.e d.e)).exists_unLast
    exact ⟨ql', qr', fun w => (hcov w.base).imp (hl w) (hr w)⟩

lemma Open.le_of_len_one {k : ℕ} (hk : k = 1) {a : Open k} (ha : a.dim = 0) (b : Open k) :
    b ≤ a := by
  subst hk
  have h' : (1 + a.idx.val) % 2 = 0 := congrArg Fin.val ha
  have := a.idx.isLt
  obtain rfl : a = Open.sing 0 := Open.ext_iff'.2 (by change _ = 2 * 0 + 1; omega)
  exact Open.le_apex b

/-- **In the tower of a single cone, the cells singular at every level are greatest.** -/
theorem isTop_of_allSing_cone : ∀ (n : ℕ) (d : PtData)
    (x : (ptTower n d (cone (d.iter n).e (d.iter n).e (d.iter n).hV)).top),
    AllSing _ x → IsTop x
  | 0, d, ⟨u, a⟩, hx => by
    refine isTop_unLast _ ?_ a (Open.le_of_len_one rfl ((allSing_unLast _ u a).1 hx).2)
    intro z
    exact le_of_eq (Subsingleton.elim (α := PUnit) _ _)
  | n + 1, d, ⟨y, a⟩, hx => by
    have h := (allSing_unLast _ y a).1 hx
    have ih := isTop_of_allSing_cone n d.next y h.1
    have hl : ((ptTower n d.next _).label.obj y).zig.len = 1 := by
      rw [(label_ptTower n d.next _ ((d.iter (n + 1)).std_cone) y).1 h.1]; rfl
    exact isTop_unLast ((ptTower n d.next _).mapLabel (Ends.forget d.e d.e)) ih a
      (Open.le_of_len_one hl h.2)

/-! ### The point tower -/

/-- **The tower of `k` points** in dimension `n + 1`. -/
noncomputable abbrev pointTower (n k : ℕ) : LSTower pointPoset.{0} (n + 1) Bool :=
  ptTower n PtData.bool (pts (PtData.bool.iter n) k)

lemma isFibOpen_pointTower (n k : ℕ) : (pointTower n k).tower.IsFibOpen :=
  isFibOpen_ptTower _ _ _

/-- **The point tower is normal.** -/
theorem isNormal_pointTower (n k : ℕ) : (pointTower n k).IsNormal :=
  isNormal_ptTower n PtData.bool Bool.false_ne_true _ (PtData.std_pts _ k)

/-- The marked cells of the point tower are the cells singular at every level. -/
theorem marked_pointTower (n k : ℕ) :
    marked (pointTower n k).label = {x | AllSing (pointTower n k) x} := by
  ext x
  have h := label_ptTower n PtData.bool _ (PtData.std_pts _ k) x
  change (pointTower n k).label.obj x = true ↔ _
  by_cases hx : AllSing (pointTower n k) x
  · exact ⟨fun _ => hx, fun _ => h.1 hx⟩
  · exact ⟨fun e => absurd ((h.2 hx).symm.trans e) Bool.false_ne_true, fun e => absurd e hx⟩

/-- **The point tower has `k` marked cells.** -/
theorem ncard_marked_pointTower (n k : ℕ) : (marked (pointTower n k).label).ncard = k := by
  rw [marked_pointTower]
  exact (ncard_allSing_ptTower n PtData.bool _ (PtData.std_pts _ k)).trans (len_pts _ k)

/-- **The tower of a single cone is a `0`-CMD**: its marked cells are greatest, and the tower is
normal, so their transverse signature is their dimension signature, zero. -/
theorem isCMDmn_cone (n : ℕ) :
    (ptTower n PtData.bool (cone (PtData.bool.iter n).e (PtData.bool.iter n).e
      (PtData.bool.iter n).hV)).IsCMDmn 0 := by
  have hN := isNormal_ptTower n PtData.bool Bool.false_ne_true _ (PtData.std_cone _)
  refine (isCMDmn_iff_cellGood 0 _).2 ⟨Nat.succ_pos n, fun x => ?_⟩
  have h := label_ptTower n PtData.bool _ (PtData.std_cone _) x
  by_cases hx : AllSing _ x
  · exact cellGood_of_tdimSig _ ((tdimSig_eq_of_isNormal _ hN
      (isTop_of_allSing_cone n PtData.bool x hx)).trans (funext hx)) isTransversal_zero
      totalDim_zero.le
  · exact cellGood_of_unmarked _ (h.2 hx)

/-- **The point tower is a `0`-CMD**: it is covered by the lower embeddings of the towers of its
cones. -/
theorem isCMDmn_pointTower (n : ℕ) : ∀ k, (pointTower n k).IsCMDmn 0
  | 0 => by
    have := (pointTower n 0).tower.finite_top
    have he : {x | AllSing (pointTower n 0) x} = ∅ :=
      (Set.ncard_eq_zero).1 (ncard_allSing_ptTower n PtData.bool _ (PtData.std_pts _ 0))
    refine (isCMDmn_iff_cellGood 0 _).2 ⟨Nat.succ_pos n, fun x => cellGood_of_unmarked _ ?_⟩
    refine (label_ptTower n PtData.bool _ (PtData.std_pts _ 0) x).2 fun hx => ?_
    have : x ∈ {x | AllSing (pointTower n 0) x} := hx
    rw [he] at this
    exact this
  | k + 1 => by
    obtain ⟨ql, qr, hcov⟩ := exists_lowerEmb_ptTower_join n PtData.bool
      (pts (PtData.bool.iter n) k) (cone _ _ (PtData.bool.iter n).hV)
    refine (isCMDmn_iff_cellGood 0 _).2 ⟨Nat.succ_pos n, fun x => ?_⟩
    rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact (ql.cellGood_iff y).2 ((isCMDmn_pointTower n k).cellGood y)
    · exact (qr.cellGood_iff y).2 ((isCMDmn_cone n).cellGood y)

end FCT.Truss.Zig
