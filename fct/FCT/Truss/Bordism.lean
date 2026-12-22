module

public import FCT.Truss.Interval
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Data.Fintype.Sum

/-!
# Bordisms of 1-trusses

A *bordism* `R : T ⇸ S` of 1-trusses (Dorn–Douglas, *Framed combinatorial topology*, Def. 2.1.33;
`docs/ReferenceResults.md` rows `B1`–`B6`) is a nonempty relation that is a
Boolean profunctor for the face orders, bifunctional and bimonotone.

## Conventions

* **Variance.** `R a b` with `a' ⊴ a` and `b ⊴ b'` implies `R a' b'` (field `mono`):
  contravariant in the source, covariant in the target.  In the total poset (the *collage*)
  `inl a ≤ inr b` iff `R a b`, so the arrow `a → b` goes from the source fibre to the target fibre
  and, like the face order, from the generic to the special element.
* **Bifunctionality.** On singular elements `R` is the graph of a function `sing T → sing S`
  (`sing_exists`, `sing_unique`); on regular elements it is the converse of the graph of a
  function `reg S → reg T` (`reg_exists`, `reg_unique`).  The `∃`/`∀` form, rather than `∃!`,
  keeps every field decidable on finite carriers.
* **Bimonotonicity.** No `a ≺ a'`, `b ≺ b'` with `R a b'` and `R a' b`.

The composition of bordisms is in `FCT.Truss.Composition` and singular determination (DD
Lemma 2.1.53) in `FCT.Truss.Determination`.  This file proves the identity bordism on the coordinate
model, constructs the collage partial order of any bordism (its total poset over the two-element
chain), and defines labelled bordisms with strict boundary labels.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v w u₁ v₁

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]

/-- The bordism axioms for a relation `R` between 1-trusses `X` and `Y`. -/
structure IsBordism (X : OneTrussStr T) (Y : OneTrussStr S) (R : T → S → Prop) : Prop where
  nonempty : ∃ a b, R a b
  mono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, a' ≤ a → b ≤ b' → R a b → R a' b'
  sing_exists : ∀ a, X.dim a = 0 → ∃ b, Y.dim b = 0 ∧ R a b
  sing_unique : ∀ a b b', Y.dim b = 0 → Y.dim b' = 0 → R a b → R a b' → X.dim a = 0 → b = b'
  reg_exists : ∀ b, Y.dim b = 1 → ∃ a, X.dim a = 1 ∧ R a b
  reg_unique : ∀ a a' b, X.dim a = 1 → X.dim a' = 1 → R a b → R a' b → Y.dim b = 1 → a = a'
  bimono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, X.FLT a a' → Y.FLT b b' → R a b' → R a' b → False

/-- A bordism `X ⇸ Y` of 1-trusses, with its singular map `sing X → sing Y` and its regular map
`reg Y → reg X` stored as data.  Both are determined by `rel` (`Bordism.ext`), so the data only
makes them computable; DD Lemma 2.1.53 (`FCT.Truss.Determination`) shows that `sing` in turn
determines `rel`. -/
structure Bordism (X : OneTrussStr T) (Y : OneTrussStr S) where
  /-- The underlying relation. -/
  rel : T → S → Prop
  isBordism : IsBordism X Y rel
  /-- The singular map. -/
  sing : {a // X.dim a = 0} → {b // Y.dim b = 0}
  rel_sing : ∀ a, rel a.1 (sing a).1
  /-- The regular map, contravariant. -/
  reg : {b // Y.dim b = 1} → {a // X.dim a = 1}
  rel_reg : ∀ b, rel (reg b).1 b.1

namespace IsBordism

variable {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

lemma iff (X : OneTrussStr T) (Y : OneTrussStr S) (R : T → S → Prop) :
    IsBordism X Y R ↔
      (∃ a b, R a b) ∧
      (∀ a a' b b', a' ≤ a → b ≤ b' → R a b → R a' b') ∧
      (∀ a, X.dim a = 0 → ∃ b, Y.dim b = 0 ∧ R a b) ∧
      (∀ a b b', Y.dim b = 0 → Y.dim b' = 0 → R a b → R a b' → X.dim a = 0 → b = b') ∧
      (∀ b, Y.dim b = 1 → ∃ a, X.dim a = 1 ∧ R a b) ∧
      (∀ a a' b, X.dim a = 1 → X.dim a' = 1 → R a b → R a' b → Y.dim b = 1 → a = a') ∧
      (∀ a a' b b', X.FLT a a' → Y.FLT b b' → R a b' → R a' b → False) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, fun _ _ _ _ => @h2 _ _ _ _, h3, h4, h5, h6, fun _ _ _ _ => @h7 _ _ _ _⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, fun _ _ _ _ => h2 _ _ _ _, h3, h4, h5, h6, fun _ _ _ _ => h7 _ _ _ _⟩

end IsBordism

namespace Bordism

variable {X : OneTrussStr T} {Y : OneTrussStr S}

/-- A bordism with its singular and regular maps chosen. -/
noncomputable def ofIsBordism {R : T → S → Prop} (h : IsBordism X Y R) : Bordism X Y where
  rel := R
  isBordism := h
  sing a := ⟨(h.sing_exists a.1 a.2).choose, (h.sing_exists a.1 a.2).choose_spec.1⟩
  rel_sing a := (h.sing_exists a.1 a.2).choose_spec.2
  reg b := ⟨(h.reg_exists b.1 b.2).choose, (h.reg_exists b.1 b.2).choose_spec.1⟩
  rel_reg b := (h.reg_exists b.1 b.2).choose_spec.2

@[simp] lemma ofIsBordism_rel {R : T → S → Prop} (h : IsBordism X Y R) :
    (ofIsBordism h).rel = R := rfl

/-- `sing a` is the unique singular element related to `a`. -/
lemma sing_eq (B : Bordism X Y) {a : T} (ha : X.dim a = 0) {b : S} (hb : Y.dim b = 0)
    (h : B.rel a b) : (B.sing ⟨a, ha⟩).1 = b :=
  B.isBordism.sing_unique a _ b (B.sing ⟨a, ha⟩).2 hb (B.rel_sing ⟨a, ha⟩) h ha

/-- `reg b` is the unique regular element related to `b`. -/
lemma reg_eq (B : Bordism X Y) {b : S} (hb : Y.dim b = 1) {a : T} (ha : X.dim a = 1)
    (h : B.rel a b) : (B.reg ⟨b, hb⟩).1 = a :=
  B.isBordism.reg_unique _ a b (B.reg ⟨b, hb⟩).2 ha (B.rel_reg ⟨b, hb⟩) h hb

/-- A bordism is determined by its relation. -/
@[ext] theorem ext {B B' : Bordism X Y} (h : B.rel = B'.rel) : B = B' := by
  obtain ⟨R, hR, s, hs, r, hr⟩ := B
  obtain ⟨R', hR', s', hs', r', hr'⟩ := B'
  subst h
  have h1 : s = s' := funext fun a =>
    Subtype.ext (hR.sing_unique a.1 _ _ (s a).2 (s' a).2 (hs a) (hs' a) a.2)
  have h2 : r = r' := funext fun b =>
    Subtype.ext (hR.reg_unique _ _ b.1 (r b).2 (r' b).2 (hr b) (hr' b) b.2)
  subst h1 h2
  rfl

end Bordism

-- The seven-fold conjunction exceeds the default instance-size bound.
set_option synthInstance.maxSize 4096 in
/-- On the coordinate model every bordism condition is decidable, so small bordisms are checked
by `decide`. -/
instance {n m : ℕ} [NeZero n] [NeZero m] {d e : Fin 2} (R : Coord n d → Coord m e → Prop)
    [DecidableRel R] : Decidable (IsBordism (Coord.str n d) (Coord.str m e) R) :=
  decidable_of_iff _ (IsBordism.iff (Coord.str n d) (Coord.str m e) R).symm

/-! ### The identity bordism -/

namespace Coord

variable {n : ℕ} [NeZero n] {d : Fin 2}

/-- **The face order of a coordinate 1-truss is a bordism**, the identity bordism. -/
theorem isBordism_le : IsBordism (str n d) (str n d) (· ≤ ·) where
  nonempty := ⟨⟨0⟩, ⟨0⟩, le_rfl⟩
  mono := fun _ _ _ _ ha hb h => ha.trans (h.trans hb)
  sing_exists := fun a ha => ⟨a, ha, le_rfl⟩
  sing_unique := fun a b b' _ _ hb hb' ha =>
    ((str n d).eq_of_le_of_dim_eq_zero hb ha).symm.trans
      ((str n d).eq_of_le_of_dim_eq_zero hb' ha)
  reg_exists := fun b hb => ⟨b, hb, le_rfl⟩
  reg_unique := fun a a' b _ _ ha ha' hb =>
    ((str n d).eq_of_le_of_dim_eq_one ha hb).trans
      ((str n d).eq_of_le_of_dim_eq_one ha' hb).symm
  bimono := by
    intro a a' b b' haa hbb h1 h2
    rw [str_fLT] at haa hbb
    rw [le_def] at h1 h2
    rcases h1 with rfl | ⟨h1r, h1a⟩ <;> rcases h2 with rfl | ⟨h2r, h2a⟩
    · omega
    · unfold Adj at h2a; omega
    · unfold Adj at h1a; omega
    · unfold IsReg at h1r h2r; unfold Adj at h1a h2a; omega

/-- The identity bordism of a coordinate 1-truss: its face order. -/
def idBordism (n : ℕ) [NeZero n] (d : Fin 2) : Bordism (str n d) (str n d) where
  rel := (· ≤ ·)
  isBordism := isBordism_le
  sing := id
  rel_sing _ := le_rfl
  reg := id
  rel_reg _ := le_rfl

end Coord

/-! ### The collage: the total poset of a bordism over the two-element chain -/

variable {X : OneTrussStr T} {Y : OneTrussStr S}

/-- The collage `T ⊕_R S` of a bordism, the total poset of `R` viewed as a 1-truss bundle over the
two-element chain `0 < 1` (DD Constr. 2.1.93 at the base `[1]`). -/
def Collage (_B : Bordism X Y) : Type (max u v) := T ⊕ S

namespace Collage

variable (B : Bordism X Y)

/-- The source fibre. -/
def inl (a : T) : Collage B := Sum.inl a

/-- The target fibre. -/
def inr (b : S) : Collage B := Sum.inr b

/-- The collage order: the face orders on the fibres, `inl a ≤ inr b` iff `R a b`, and nothing
from the target fibre to the source fibre. -/
protected def le : T ⊕ S → T ⊕ S → Prop
  | .inl a, .inl a' => a ≤ a'
  | .inl a, .inr b => B.rel a b
  | .inr _, .inl _ => False
  | .inr b, .inr b' => b ≤ b'

instance : PartialOrder (Collage B) where
  le := Collage.le B
  le_refl := by rintro (a | b) <;> exact le_rfl
  le_trans := by
    rintro (a | b) (a' | b') (a'' | b'') h₁ h₂ <;>
      simp only [Collage.le] at h₁ h₂ ⊢
    · exact h₁.trans h₂
    · exact B.isBordism.mono h₁ le_rfl h₂
    · exact B.isBordism.mono le_rfl h₂ h₁
    · exact h₁.trans h₂
  le_antisymm := by
    rintro (a | b) (a' | b') h₁ h₂ <;> simp only [Collage.le] at h₁ h₂
    · exact congrArg Sum.inl (le_antisymm h₁ h₂)
    · exact congrArg Sum.inr (le_antisymm h₁ h₂)

@[simp] lemma inl_le_inl {a a' : T} : inl B a ≤ inl B a' ↔ a ≤ a' := Iff.rfl
@[simp] lemma inl_le_inr {a : T} {b : S} : inl B a ≤ inr B b ↔ B.rel a b := Iff.rfl
@[simp] lemma not_inr_le_inl {a : T} {b : S} : ¬ inr B b ≤ inl B a := id
@[simp] lemma inr_le_inr {b b' : S} : inr B b ≤ inr B b' ↔ b ≤ b' := Iff.rfl

/-- The inclusion of the source fibre. -/
def inlHom : T →o Collage B := ⟨inl B, fun _ _ h => h⟩

/-- The inclusion of the target fibre. -/
def inrHom : S →o Collage B := ⟨inr B, fun _ _ h => h⟩

/-- The bundle projection to the two-element chain. -/
def proj : Collage B →o Fin 2 where
  toFun := fun x => match x with
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  monotone' := by
    rintro (a | b) (a' | b') h
    · exact le_rfl
    · show (0 : Fin 2) ≤ 1; decide
    · exact absurd h id
    · exact le_rfl

instance [Fintype T] [Fintype S] : Fintype (Collage B) := inferInstanceAs (Fintype (T ⊕ S))

end Collage

/-! ### Labelled bordisms -/

section Labelled

variable {C : Type u₁} [Category.{v₁} C]

/-- A **labelled bordism** `(T, L) ⇸ (S, L')` over a bordism `B` (DD Def. 2.2.40): a labelling of
the collage that restricts to `L` and `L'` *strictly*, as equalities of functors. -/
structure LBordism (B : Bordism X Y) (L : T ⥤ C) (L' : S ⥤ C) where
  /-- The labelling of the collage. -/
  label : Collage B ⥤ C
  inl_comp : (Collage.inlHom B).monotone.functor ⋙ label = L
  inr_comp : (Collage.inrHom B).monotone.functor ⋙ label = L'

namespace LBordism

variable {B : Bordism X Y} {L : T ⥤ C} {L' : S ⥤ C} (F : LBordism B L L')

lemma obj_inl (a : T) : F.label.obj (Collage.inl B a) = L.obj a :=
  Functor.congr_obj F.inl_comp a

lemma obj_inr (b : S) : F.label.obj (Collage.inr B b) = L'.obj b :=
  Functor.congr_obj F.inr_comp b

/-- The *cross label* `L a ⟶ L' b` of a related pair: a singular slice when both are singular, a
regular slice when both are regular. -/
def crossLabel {a : T} {b : S} (h : B.rel a b) : L.obj a ⟶ L'.obj b :=
  eqToHom (F.obj_inl a).symm ≫
    F.label.map (homOfLE (show Collage.inl B a ≤ Collage.inr B b from h)) ≫
    eqToHom (F.obj_inr b)

end LBordism

end Labelled

/-! ### Checks: bordisms over the two-element chain -/

section Checks

open Coord

/-- From the open 1-truss of length `0` to that of length `1` the relation relating `r₀` to all
three elements is a bordism (it is the unique one, DD Lemma 2.1.53 with the empty singular map). -/
theorem isBordism_point_appears :
    IsBordism (str 1 1) (str 3 1) (fun _ _ => True) := by decide

/-- The bordism of a point appearing, `𝕋(1, 1) ⇸ 𝕋(3, 1)`. -/
def pointAppears : Bordism (str 1 1) (str 3 1) where
  rel _ _ := True
  isBordism := isBordism_point_appears
  sing a := absurd a.2 ((by decide : ∀ a : Coord 1 1, (str 1 1).dim a ≠ 0) a.1)
  rel_sing _ := trivial
  reg _ := ⟨⟨0⟩, rfl⟩
  rel_reg _ := trivial

/-- Its total poset over the two-element chain has four elements. -/
example : Fintype.card (Collage pointAppears) = 4 := rfl

/-- There is no bordism from the open 1-truss of length `1` to that of length `0`: the singular
element has nowhere to go. -/
theorem not_isBordism_point_disappears (R : Coord 3 1 → Coord 1 1 → Prop) :
    ¬ IsBordism (str 3 1) (str 1 1) R := by
  intro h
  obtain ⟨b, hb, -⟩ := h.sing_exists ⟨1⟩ rfl
  exact absurd hb (by revert b; decide)

/-- A nonconstant family over the two-element chain: two points merging, `𝕋(5, 1) ⇸ 𝕋(3, 1)`, the
bordism of the unique map `Fin 2 → Fin 1` of the augmented simplex category. -/
def mergeRel (a : Coord 5 1) (b : Coord 3 1) : Prop :=
  if a.idx.val = 0 then b.idx.val ≤ 1
  else if a.idx.val = 4 then 1 ≤ b.idx.val
  else b.idx.val = 1

instance : DecidableRel mergeRel := fun a b => by
  unfold mergeRel; infer_instance

theorem isBordism_merge : IsBordism (str 5 1) (str 3 1) mergeRel := by decide

/-- The relation `{(s₀, s₁), (s₁, s₀)}` on the singular elements of `𝕋(5, 0)`, closed under the
profunctor condition, is functional on singular elements but not bimonotone. -/
def swapRel (a b : Coord 5 0) : Prop :=
  (a.idx.val = 0 ∧ b.idx.val = 4) ∨ (a.idx.val = 4 ∧ b.idx.val = 0) ∨ (a.idx.val = 2 ∧ b.idx.val = 2)
    ∨ (a.idx.val % 2 = 1)

instance : DecidableRel swapRel := fun a b => by unfold swapRel; infer_instance

theorem not_isBordism_swap : ¬ IsBordism (str 5 0) (str 5 0) swapRel := by decide

/-! #### A labelled bordism with a nonidentity regular slice

Labels in the walking arrow `Fin 2` (the poset `0 < 1` as a category).  The identity bordism of
the trivial open 1-truss, labelled `0` at the source and `1` at the target, has the regular slice
`0 ⟶ 1`.  With the labels exchanged there is no labelled bordism: the slice would be `1 ⟶ 0`. -/

/-- The constant labelling of a 1-truss by `i : Fin 2`. -/
def constLabel {T : Type u} [Preorder T] (i : Fin 2) : T ⥤ Fin 2 :=
  (show Monotone (fun _ : T => i) from fun _ _ _ => le_rfl).functor

/-- The labelling of the collage of `B` by `0` on the source and `1` on the target. -/
def stepLabel {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
    {X : OneTrussStr T} {Y : OneTrussStr S} (B : Bordism X Y) : Collage B ⥤ Fin 2 :=
  (Collage.proj B).monotone.functor

/-- The labelled identity bordism of the trivial open 1-truss with regular slice `0 ⟶ 1`. -/
def regularStep : LBordism (idBordism 1 1) (constLabel 0) (constLabel 1) where
  label := stepLabel (idBordism 1 1)
  inl_comp := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  inr_comp := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The regular slice of `regularStep` is not an identity: its source and target differ. -/
example : (constLabel (T := Coord 1 1) 0).obj ⟨0⟩ ≠ (constLabel (T := Coord 1 1) 1).obj ⟨0⟩ := by
  decide

/-- Exchanging the labels leaves no labelled bordism. -/
theorem isEmpty_regularStep_swapped :
    IsEmpty (LBordism (idBordism 1 1) (constLabel (T := Coord 1 1) 1) (constLabel 0)) := by
  refine ⟨fun F => ?_⟩
  have h := (F.crossLabel (a := ⟨0⟩) (b := ⟨0⟩) (le_refl (α := Coord 1 1) _)).le
  exact absurd h (by decide)

end Checks

end FCT.Truss
