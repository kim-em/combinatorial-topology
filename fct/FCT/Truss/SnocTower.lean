module

public import FCT.Truss.Tower

/-!
# Snoc towers: a top bundle over the total poset of a lower tower

`Tower (n + 1) B` (`FCT.Truss.Tower`) puts the bundle over `B` first and recurses on its total
poset (DD's upper truncation, Constr. 2.3.42).  The normalisation chapter of Wei's transfer thesis
(Construction 2.41 to Thm. 2.45; `docs/ReferenceResults.md` row CN6) splits a tower the other way:
a lower tower `T_(≤m)` together with a top bundle over its total poset `T_m` (DD's lower
truncation, Constr. 2.3.43).  This file sets up that form natively and proves it equivalent to
`Tower`.

## Main declarations

* `STower B n F`: an `n`-truss bundle over `B` with top total poset `F`, as an inductive family
  indexed by the height and the top total poset.  `STower.base : STower B 0 B`, and
  `STower.snoc T p : STower B (n + 1) F` appends a bundle `p : Bundle E F` to `T : STower B n E`.
  Because the top total poset is an index, no mutual or package recursion is needed (compare
  Wei's `nTowerPkg`).
* `STower.cons`, `STower.uncons`, `STower.uncons_cons`, `STower.cons_uncons`: putting a bundle
  under a snoc tower and splitting off the bottom bundle (the regrouping of DD Constr. 2.3.43; Wei
  `NTruss/Regroup.lean` `towerRegroupEquiv`).
* `Tower.toSnoc t : STower B n t.top`, `STower.toTower`, `STower.top_toTower`, and
  **`Tower.snocEquiv : Tower n B ≃ Σ F, STower B n F`**, whose first component is the top total
  poset (`Tower.snocEquiv_fst`).
* Total poset API: `STower.unsnoc` and `STower.snoc_unsnoc` (lower tower and top bundle of a
  positive-height tower), `STower.lower`, `STower.lowerTop`, `STower.topBundle`; the composite
  projection `STower.proj : F →o B` with `STower.proj_surjective`; the total posets of all levels
  `STower.level` with `level_zero` and `level_last`.
* `LSTower B n C`: a snoc tower with a `C`-labelling of its top total poset, and
  `LTower.snocEquiv : LTower n B C ≃ LSTower B n C`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Snoc towers -/

/-- An **`n`-truss bundle in snoc form** over `B` with top total poset `F`: for `n = 0` the base
itself (`F = B`), and for `n + 1` an `n`-truss bundle over `B` with top total poset `E` followed
by a 1-truss bundle `E ← F` (DD Def. 2.3.27, organized by lower truncation, Constr. 2.3.43). -/
inductive STower (B : PartOrd.{u}) : ℕ → PartOrd.{u} → Type (u + 1)
  /-- The tower of height zero. -/
  | base : STower B 0 B
  /-- Append a top bundle over the top total poset. -/
  | snoc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) : STower B (n + 1) F

namespace STower

variable {B : PartOrd.{u}}

/-! ### Lower tower and top bundle -/

/-- Split a positive-height snoc tower into its lower tower and its top bundle. -/
def unsnoc : {n : ℕ} → {F : PartOrd.{u}} → STower B (n + 1) F →
    Σ E : PartOrd.{u}, STower B n E × Bundle E F
  | _, _, snoc T p => ⟨_, T, p⟩

@[simp] lemma unsnoc_snoc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) :
    (snoc T p).unsnoc = ⟨E, T, p⟩ := rfl

lemma snoc_unsnoc {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) :
    snoc T.unsnoc.2.1 T.unsnoc.2.2 = T := by
  cases T; rfl

/-- The total poset of the level below the top. -/
abbrev lowerTop {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) : PartOrd.{u} := T.unsnoc.1

/-- The lower tower `T_(≤n)` of a tower of height `n + 1`. -/
abbrev lower {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) : STower B n T.lowerTop :=
  T.unsnoc.2.1

/-- The top bundle of a tower of height `n + 1`. -/
abbrev topBundle {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) : Bundle T.lowerTop F :=
  T.unsnoc.2.2

/-- **Induction on positive-height towers** by their lower tower and top bundle. -/
@[elab_as_elim]
lemma snoc_cases {n : ℕ} {motive : ∀ {F : PartOrd.{u}}, STower B (n + 1) F → Prop}
    (h : ∀ {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F), motive (snoc T p))
    {F : PartOrd.{u}} (T : STower B (n + 1) F) : motive T := by
  cases T; exact h _ _

/-! ### Projections and levels -/

/-- The composite projection from the top total poset to the base. -/
def proj : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → (F →o B)
  | _, _, base => OrderHom.id
  | _, _, snoc T p => T.proj.comp p.proj

@[simp] lemma proj_base : (base : STower B 0 B).proj = OrderHom.id := rfl

@[simp] lemma proj_snoc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) :
    (snoc T p).proj = T.proj.comp p.proj := rfl

/-- The projection of a bundle is surjective: fibres of 1-truss bundles are nonempty. -/
lemma _root_.FCT.Truss.Bundle.proj_surjective {X : Type u} [PartialOrder X] {Y : Type u}
    [PartialOrder Y] (p : Bundle X Y) : Function.Surjective p.proj := by
  intro x
  obtain ⟨⟨e, he⟩⟩ := (p.fibre x).nonempty
  exact ⟨e, he⟩

lemma proj_surjective {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    Function.Surjective T.proj := by
  induction T with
  | base => exact Function.surjective_id
  | snoc T p ih => exact ih.comp p.proj_surjective

/-- The total posets of all levels: `level T 0 = B` and `level T n = F`. -/
def level : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → Fin (n + 1) → PartOrd.{u}
  | 0, _, _, _ => B
  | n + 1, F, snoc T _, k => if h : k.val ≤ n then level T ⟨k.val, Nat.lt_succ_of_le h⟩ else F

@[simp] lemma level_zero {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) : T.level 0 = B := by
  induction T with
  | base => rfl
  | snoc T p ih => simp only [level, Fin.val_zero, Nat.zero_le]; exact ih

@[simp] lemma level_last {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.level (Fin.last n) = F := by
  cases T with
  | base => rfl
  | snoc T p => simp [level]

/-! ### Regrouping: the bottom bundle -/

/-- Put a bundle `p : Bundle B E` underneath a snoc tower over `E`. -/
def cons {E : PartOrd.{u}} (p : Bundle B E) : {n : ℕ} → {F : PartOrd.{u}} → STower E n F →
    STower B (n + 1) F
  | _, _, base => snoc base p
  | _, _, snoc T q => snoc (cons p T) q

/-- Split off the bottom bundle of a positive-height snoc tower. -/
def uncons : {n : ℕ} → {F : PartOrd.{u}} → STower B (n + 1) F →
    Σ E : PartOrd.{u}, Bundle B E × STower E n F
  | 0, _, snoc base p => ⟨_, p, base⟩
  | _ + 1, _, snoc T q => ⟨(uncons T).1, (uncons T).2.1, snoc (uncons T).2.2 q⟩

@[simp] lemma uncons_cons {E : PartOrd.{u}} (p : Bundle B E) {n : ℕ} {F : PartOrd.{u}}
    (T : STower E n F) : (cons p T).uncons = ⟨E, p, T⟩ := by
  induction T with
  | base => rfl
  | snoc T q ih => simp only [cons, uncons]; rw [ih]

lemma cons_uncons {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) :
    cons T.uncons.2.1 T.uncons.2.2 = T := by
  induction n generalizing F with
  | zero =>
    cases T with
    | snoc T p => cases T; rfl
  | succ n ih =>
    cases T with
    | snoc T q =>
      show snoc (cons T.uncons.2.1 T.uncons.2.2) q = snoc T q
      rw [ih]

/-! ### Comparison with `Tower` -/

/-- Read a snoc tower top-down. -/
def toTower : {n : ℕ} → {B F : PartOrd.{u}} → STower B n F → Tower n B
  | 0, _, _, _ => PUnit.unit
  | _ + 1, _, _, T => ⟨T.uncons.1, T.uncons.2.1, toTower T.uncons.2.2⟩

lemma toTower_succ {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) :
    T.toTower = ⟨T.uncons.1, T.uncons.2.1, T.uncons.2.2.toTower⟩ := rfl

lemma toTower_cons {E : PartOrd.{u}} (p : Bundle B E) {n : ℕ} {F : PartOrd.{u}}
    (T : STower E n F) : (cons p T).toTower = ⟨E, p, T.toTower⟩ := by
  rw [toTower_succ, uncons_cons]

/-- The top total poset is preserved. -/
@[simp] lemma top_toTower {n : ℕ} {B F : PartOrd.{u}} (T : STower B n F) : T.toTower.top = F := by
  induction n generalizing B F with
  | zero => cases T; rfl
  | succ n ih => rw [toTower_succ]; exact ih _

end STower

namespace Tower

/-- Read a tower bottom-up; the top total poset is an index, preserved definitionally. -/
def toSnoc : {n : ℕ} → {B : PartOrd.{u}} → (t : Tower n B) → STower B n t.top
  | 0, _, _ => .base
  | _ + 1, _, ⟨_, p, t⟩ => STower.cons p (toSnoc t)

@[simp] lemma toSnoc_toTower {n : ℕ} {B : PartOrd.{u}} (t : Tower n B) : t.toSnoc.toTower = t := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    obtain ⟨E, p, t⟩ := t
    show (STower.cons p t.toSnoc).toTower = _
    rw [STower.toTower_cons, ih]

lemma toTower_toSnoc {n : ℕ} {B F : PartOrd.{u}} (T : STower B n F) :
    (⟨T.toTower.top, T.toTower.toSnoc⟩ : Σ F, STower B n F) = ⟨F, T⟩ := by
  induction n generalizing B F with
  | zero => cases T; rfl
  | succ n ih =>
    have h := congrArg (fun y : Σ F, STower T.uncons.1 n F =>
      (⟨y.1, STower.cons T.uncons.2.1 y.2⟩ : Σ F, STower B (n + 1) F)) (ih T.uncons.2.2)
    simp only at h
    rw [STower.cons_uncons] at h
    exact h

/-- **Towers and snoc towers are equivalent**, preserving the top total poset
(`snocEquiv_fst`). -/
def snocEquiv (n : ℕ) (B : PartOrd.{u}) : Tower n B ≃ Σ F : PartOrd.{u}, STower B n F where
  toFun t := ⟨t.top, t.toSnoc⟩
  invFun T := T.2.toTower
  left_inv := toSnoc_toTower
  right_inv T := toTower_toSnoc T.2

@[simp] lemma snocEquiv_fst {n : ℕ} {B : PartOrd.{u}} (t : Tower n B) :
    (snocEquiv n B t).1 = t.top := rfl

@[simp] lemma snocEquiv_snd {n : ℕ} {B : PartOrd.{u}} (t : Tower n B) :
    (snocEquiv n B t).2 = t.toSnoc := rfl

lemma toSnoc_ofBundle {B E : PartOrd.{u}} (p : Bundle B E) :
    (ofBundle p).toSnoc = .snoc .base p := rfl

end Tower

/-! ### Labelled snoc towers -/

/-- A **`C`-labelled snoc tower**: a snoc tower with a labelling of its top total poset. -/
structure LSTower (B : PartOrd.{u}) (n : ℕ) (C : Type u₁) [Category.{v₁} C] where
  /-- The top total poset. -/
  top : PartOrd.{u}
  /-- The underlying snoc tower. -/
  tower : STower B n top
  /-- The labelling of the top total poset. -/
  label : top ⥤ C

/-- **Labelled towers and labelled snoc towers are equivalent.** -/
def LTower.snocEquiv (n : ℕ) (B : PartOrd.{u}) (C : Type u₁) [Category.{v₁} C] :
    LTower n B C ≃ LSTower B n C :=
  calc LTower n B C ≃ Σ t : Tower n B, t.top ⥤ C :=
        { toFun := fun A => ⟨A.tower, A.label⟩
          invFun := fun A => ⟨A.1, A.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    _ ≃ Σ T : (Σ F : PartOrd.{u}, STower B n F), T.1 ⥤ C :=
        Equiv.sigmaCongrLeft (β := fun T : (Σ F : PartOrd.{u}, STower B n F) => T.1 ⥤ C)
          (Tower.snocEquiv n B)
    _ ≃ LSTower B n C :=
        { toFun := fun A => ⟨A.1.1, A.1.2, A.2⟩
          invFun := fun A => ⟨⟨A.top, A.tower⟩, A.label⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

@[simp] lemma LTower.snocEquiv_top {n : ℕ} {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]
    (A : LTower n B C) : (LTower.snocEquiv n B C A).top = A.tower.top := rfl

@[simp] lemma LTower.snocEquiv_tower {n : ℕ} {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]
    (A : LTower n B C) : (LTower.snocEquiv n B C A).tower = A.tower.toSnoc := rfl

@[simp] lemma LTower.snocEquiv_label {n : ℕ} {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]
    (A : LTower n B C) : (LTower.snocEquiv n B C A).label = A.label := rfl

/-! ### Checks -/

section Checks

/-- The snoc form of `pointAppearsTower` is the collage bundle appended to the base. -/
example : pointAppearsTower.toSnoc =
    .snoc .base (Coord.collageBundle pointAppears) := rfl

/-- A height-two tower over `Fin 2`, built top-down, has the expected snoc form. -/
example {E F : PartOrd.{0}} (p : Bundle (PartOrd.of (Fin 2)) E) (q : Bundle E F) :
    Tower.toSnoc (n := 2) (B := PartOrd.of (Fin 2)) ⟨E, p, Tower.ofBundle q⟩ =
      .snoc (.snoc .base p) q := rfl

/-- The lower tower and top bundle of a snoc tower of height two. -/
example {E F : PartOrd.{0}} (p : Bundle (PartOrd.of (Fin 2)) E) (q : Bundle E F) :
    (STower.snoc (.snoc .base p) q).lower = .snoc .base p ∧
      (STower.snoc (.snoc .base p) q).topBundle = q := ⟨rfl, rfl⟩

/-- Splitting off the bottom bundle of a height-two snoc tower. -/
example {E F : PartOrd.{0}} (p : Bundle (PartOrd.of (Fin 2)) E) (q : Bundle E F) :
    (STower.snoc (.snoc .base p) q).uncons = ⟨E, p, .snoc .base q⟩ := rfl

end Checks

end FCT.Truss
