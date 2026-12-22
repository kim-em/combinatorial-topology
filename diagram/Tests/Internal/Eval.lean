import Diagram.Internal.Eval
import Diagram.Tactic.Internal
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Evaluation of internal diagrams in stated models (K1-eval)

* **The internal monoid in a monad.** `Mon` (a monoid in a one-object 2-category, with the
  associator and unitors as 3-cells) is evaluated in the endofunctors of a category, a Mathlib
  monoidal category viewed as a strict one-object 2-category (`MonoidalSingleObj`), at a
  monoid object `T` (`MonObj T`).  `monModel` is a `Model2`: its three 3-cell obligations are
  proved from `MonObj.mul_assoc`, `one_mul` and `mul_one`.
* **Eckmann–Hilton.** The scalars `a b : id x ⇒ id x` are evaluated in any strict 2-category;
  the composites `a ; b` and `b ; a` have equal values (`eh`), although their codes differ.
* **Resolution.** Checked cells resolve to their events, by kernel `decide`.
* **Negative test.** A model that omits a 3-cell proof does not typecheck.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory MonoidalCategory

namespace K1EvalMonTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m
  cell lunit : (e f) ; m => f
  cell runit : (f e) ; m => f

universe v u
variable (C : Type u) [Category.{v} C]

attribute [local instance] endofunctorMonoidalCategory

/-- Endofunctors form a strict one-object 2-category. -/
instance : Bicategory.Strict (MonoidalSingleObj (C ⥤ C)) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := by ext; simp; rfl
  rightUnitor_eqToIso _ := by ext; simp; rfl
  associator_eqToIso _ _ _ := by ext; simp; rfl

variable {C}
variable (T : C ⥤ C) [MonObj T]

/-- Points and the wire `f ↦ T`. -/
def G1 : Gens1 Mon (MonoidalSingleObj (C ⥤ C)) where
  obj _ := MonoidalSingleObj.star _
  hom i _ _ _ := if i = 1 then (T : C ⥤ C) else 𝟙_ (C ⥤ C)

example : (G1 T).evalW 0 (diagram% Mon (f f)).cospans 0 (by decide) = (T ⊗ T : C ⥤ C) := rfl
example : (G1 T).evalW 0 Mon.f.cospans 0 (by decide) = (T : C ⥤ C) := rfl
example : (G1 T).evalW 0 (diagram% Mon (id x)).cospans 0 (by decide) = 𝟙_ (C ⥤ C) := rfl


/-! ## Resolution of checked cells -/

example : taggedB Mon = true := by decide

/-- `m ; m` (left bracketing) as a checked cell resolves to its two events. -/
def mm : Cell Mon 2 (diagram% Mon (f f f)) Mon.f := ⟨diagram% Mon ((m f) ; m), by decide, by decide⟩

example : (resolve Mon 0 0 (diagram% Mon (f f f)).cospans mm.code.cospans) = some [(0, 2), (0, 2)] := by
  decide

example : (Cell.resolve? mm).map (·.es) = some [(0, 2), (0, 2)] := by decide

/-- The side-by-side `f m` whiskering has its event at offset `1`. -/
example : resolve Mon 0 0 (diagram% Mon (f f f)).cospans (diagram% Mon ((f m) ; m)).cospans =
    some [(1, 2), (0, 2)] := by decide

/-- A code that is not one event per height does not resolve (here: the unit inserted
twice at one height is not a code of `Mon`'s events). -/
example : resolve Mon 0 0 [] [⟨[], []⟩] = none := by decide

theorem mon_bd2 {i : Nat} {s t : Diag 1} (h : bd2 Mon .cell i = some (s, t)) :
    (i = 2 ∧ s = diagram% Mon (f f) ∧ t = Mon.f) ∨ (i = 3 ∧ s = diagram% Mon (id x) ∧ t = Mon.f) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · simp [show bd2 Mon .cell 0 = none from by decide] at h
  · simp [show bd2 Mon .cell 1 = none from by decide] at h
  · rw [show bd2 Mon .cell 2 = some (diagram% Mon (f f), Mon.f) from by decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inl ⟨rfl, rfl, rfl⟩
  · rw [show bd2 Mon .cell 3 = some (diagram% Mon (id x), Mon.f) from by decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨rfl, rfl, rfl⟩
  · simp [show bd2 Mon .cell 4 = none from by decide] at h
  · simp [show bd2 Mon .cell 5 = none from by decide] at h
  · simp [show bd2 Mon .cell 6 = none from by decide] at h
  · rw [bd2_none Mon (by show 7 ≤ _; omega)] at h; exact absurd h (by simp)

/-- The multiplication and the unit. -/
def hom2 (i : Nat) (s t : Diag 1) (hst : bd2 Mon .cell i = some (s, t)) (a b : Nat)
    (ha : s.src.gen.id = a) (hs : wEnd Mon a s.cospans = some b) (ht : wEnd Mon a t.cospans = some b) :
    (G1 T).evalW a s.cospans b hs ⟶ (G1 T).evalW a t.cospans b ht :=
  if h2 : i = 2 then
    eqToHom (by
      obtain ⟨-, rfl, rfl⟩ | ⟨h, -⟩ := mon_bd2 hst
      · obtain rfl : a = 0 := ha.symm.trans (by decide)
        obtain rfl : b = 0 := Option.some.inj (hs.symm.trans (by decide))
        rfl
      · omega) ≫ (MonObj.mul : T ⊗ T ⟶ T) ≫ eqToHom (by
      obtain ⟨-, rfl, rfl⟩ | ⟨h, -⟩ := mon_bd2 hst
      · obtain rfl : a = 0 := ha.symm.trans (by decide)
        obtain rfl : b = 0 := Option.some.inj (hs.symm.trans (by decide))
        rfl
      · omega)
  else if h3 : i = 3 then
    eqToHom (by
      obtain ⟨h, -⟩ | ⟨-, rfl, rfl⟩ := mon_bd2 hst
      · omega
      · obtain rfl : a = 0 := ha.symm.trans (by decide)
        obtain rfl : b = 0 := Option.some.inj (hs.symm.trans (by decide))
        rfl) ≫ (MonObj.one : 𝟙_ (C ⥤ C) ⟶ T) ≫ eqToHom (by
      obtain ⟨h, -⟩ | ⟨-, rfl, rfl⟩ := mon_bd2 hst
      · omega
      · obtain rfl : a = 0 := ha.symm.trans (by decide)
        obtain rfl : b = 0 := Option.some.inj (hs.symm.trans (by decide))
        rfl)
  else False.elim (by rcases mon_bd2 hst with h | h <;> omega)

def G2 : Gens2 Mon (MonoidalSingleObj (C ⥤ C)) := { G1 T with hom2 := hom2 T }

local notation "⋆" => MonoidalSingleObj.star (C ⥤ C)

omit [MonObj T] in
theorem msoAssoc (F G H : (⋆ : MonoidalSingleObj (C ⥤ C)) ⟶ ⋆) :
    (F ≫ G) ≫ H = F ≫ G ≫ H := rfl

def F1 : (⋆ : MonoidalSingleObj (C ⥤ C)) ⟶ ⋆ := T
def μ1 : F1 T ≫ F1 T ⟶ F1 T := (MonObj.mul : T ⊗ T ⟶ T)

theorem assoc_key :
    ((𝟙 _ ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (𝟙 ⋆) (𝟙 _ ≫ μ1 T ≫ 𝟙 _)) (F1 T) ≫ 𝟙 _) ≫
      (𝟙 _ ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (𝟙 ⋆) (𝟙 _ ≫ μ1 T ≫ 𝟙 _)) (𝟙 ⋆) ≫ 𝟙 _) ≫
        𝟙 _) ≫ 𝟙 _ =
      (𝟙 _ ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (F1 T) (𝟙 _ ≫ μ1 T ≫ 𝟙 _)) (𝟙 ⋆) ≫ 𝟙 _) ≫
        (𝟙 _ ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (𝟙 ⋆) (𝟙 _ ≫ μ1 T ≫ 𝟙 _)) (𝟙 ⋆) ≫ 𝟙 _) ≫
        𝟙 _ := by
  have hA : Bicategory.whiskerRight (μ1 T) (F1 T) ≫ μ1 T =
      (Bicategory.associator (F1 T) (F1 T) (F1 T)).hom ≫ Bicategory.whiskerLeft (F1 T) (μ1 T) ≫ μ1 T :=
    MonObj.mul_assoc T
  simp only [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp] at hA ⊢
  rw [hA]

theorem assoc_val :
    (G2 T).evalSeq 0 0 (diagram% Mon (f f f)).cospans [(0,2),(0,2)] (by decide) ≫ eqToHom rfl =
    (G2 T).evalSeq 0 0 (diagram% Mon (f f f)).cospans [(1,2),(0,2)] (by decide) := by
  simp only [Gens2.evalSeq]
  have r0 := Gens2.evalEv_eq (G2 T) (s := diagram% Mon (f f)) (t := Mon.f) (x := 0) (y := 0)
    (a := 0) (b := 0) (w := (diagram% Mon (f f f)).cospans) (h := by decide) (e := (0, 2)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have r1 := Gens2.evalEv_eq (G2 T) (s := diagram% Mon (f f)) (t := Mon.f) (x := 0) (y := 0)
    (a := 0) (b := 0) (w := (evApply Mon (diagram% Mon (f f f)).cospans (0, 2))) (h := by decide) (e := (0, 2)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have r2 := Gens2.evalEv_eq (G2 T) (s := diagram% Mon (f f)) (t := Mon.f) (x := 0) (y := 0)
    (a := 0) (b := 0) (w := (diagram% Mon (f f f)).cospans) (h := by decide) (e := (1, 2)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have r3 := Gens2.evalEv_eq (G2 T) (s := diagram% Mon (f f)) (t := Mon.f) (x := 0) (y := 0)
    (a := 0) (b := 0) (w := (evApply Mon (diagram% Mon (f f f)).cospans (1, 2))) (h := by decide) (e := (0, 2)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [r0, r1, r2, r3]
  dsimp only [G2, hom2]
  simp only [dite_true, reduceCtorEq]
  exact assoc_key T


def η1 : 𝟙 ⋆ ⟶ F1 T := (MonObj.one : 𝟙_ (C ⥤ C) ⟶ T)

theorem lunit_key :
    ((𝟙 _ ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (𝟙 ⋆) (𝟙 _ ≫ η1 T ≫ 𝟙 _)) (F1 T) ≫ 𝟙 _) ≫
      (𝟙 _ ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (𝟙 ⋆) (𝟙 _ ≫ μ1 T ≫ 𝟙 _)) (𝟙 ⋆) ≫ 𝟙 _) ≫
        𝟙 _) ≫ 𝟙 _ = 𝟙 ((𝟙 ⋆ ≫ 𝟙 ⋆) ≫ F1 T) := by
  have hL : Bicategory.whiskerRight (η1 T) (F1 T) ≫ μ1 T = (Bicategory.leftUnitor (F1 T)).hom :=
    MonObj.one_mul T
  simp only [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp] at hL ⊢
  rw [hL]
  rfl

theorem runit_key :
    ((𝟙 _ ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (F1 T) (𝟙 _ ≫ η1 T ≫ 𝟙 _)) (𝟙 ⋆) ≫ 𝟙 _) ≫
      (𝟙 _ ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (𝟙 ⋆) (𝟙 _ ≫ μ1 T ≫ 𝟙 _)) (𝟙 ⋆) ≫ 𝟙 _) ≫
        𝟙 _) ≫ 𝟙 _ = 𝟙 ((F1 T ≫ 𝟙 ⋆) ≫ 𝟙 ⋆) := by
  have hR : Bicategory.whiskerLeft (F1 T) (η1 T) ≫ μ1 T = (Bicategory.rightUnitor (F1 T)).hom :=
    MonObj.mul_one T
  simp only [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp] at hR ⊢
  rw [hR]
  rfl

theorem lunit_val :
    (G2 T).evalSeq 0 0 Mon.f.cospans [(0,3),(0,2)] (by decide) ≫ eqToHom rfl =
    (G2 T).evalSeq 0 0 Mon.f.cospans [] (by decide) := by
  simp only [Gens2.evalSeq]
  have r0 := Gens2.evalEv_eq (G2 T) (s := diagram% Mon (id x)) (t := Mon.f) (x := 0) (y := 0)
    (a := 0) (b := 0) (w := Mon.f.cospans) (h := by decide) (e := (0, 3)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have r1 := Gens2.evalEv_eq (G2 T) (s := diagram% Mon (f f)) (t := Mon.f) (x := 0) (y := 0)
    (a := 0) (b := 0) (w := (evApply Mon Mon.f.cospans (0, 3))) (h := by decide) (e := (0, 2)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [r0, r1]
  dsimp only [G2, hom2]
  simp only [dite_true, reduceCtorEq]
  exact lunit_key T

theorem runit_val :
    (G2 T).evalSeq 0 0 Mon.f.cospans [(1,3),(0,2)] (by decide) ≫ eqToHom rfl =
    (G2 T).evalSeq 0 0 Mon.f.cospans [] (by decide) := by
  simp only [Gens2.evalSeq]
  have r0 := Gens2.evalEv_eq (G2 T) (s := diagram% Mon (id x)) (t := Mon.f) (x := 0) (y := 0)
    (a := 0) (b := 0) (w := Mon.f.cospans) (h := by decide) (e := (1, 3)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have r1 := Gens2.evalEv_eq (G2 T) (s := diagram% Mon (f f)) (t := Mon.f) (x := 0) (y := 0)
    (a := 0) (b := 0) (w := (evApply Mon Mon.f.cospans (1, 3))) (h := by decide) (e := (0, 2)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [r0, r1]
  dsimp only [G2, hom2]
  simp only [dite_true, reduceCtorEq]
  exact runit_key T

theorem mon_bd3 {k : GenKind} {i : Nat} {s t : Diag 2} (h : bd3 Mon k i = some (s, t)) :
    (i = 4 ∧ s = diagram% Mon ((m f) ; m) ∧ t = diagram% Mon ((f m) ; m)) ∨
    (i = 5 ∧ s = diagram% Mon ((e f) ; m) ∧ t = diagram% Mon (id f)) ∨
    (i = 6 ∧ s = diagram% Mon ((f e) ; m) ∧ t = diagram% Mon (id f)) := by
  have hc : ∀ i < 7, i ≠ 4 → i ≠ 5 → i ≠ 6 → bd3 Mon .cell i = none := by decide
  have hr : ∀ i < 7, bd3 Mon .relation i = none := by decide
  have hn : ∀ k, 7 ≤ i → bd3 Mon k i = none := fun k hi => bd3_none Mon (by show 7 ≤ _; omega)
  by_cases hi : 7 ≤ i
  · rw [hn k hi] at h; exact absurd h (by simp)
  cases k
  case relation => rw [hr i (by omega)] at h; exact absurd h (by simp)
  by_cases h4 : i = 4
  · subst h4
    rw [show bd3 Mon .cell 4 = some (diagram% Mon ((m f) ; m), diagram% Mon ((f m) ; m)) from by
      decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inl ⟨rfl, rfl, rfl⟩
  by_cases h5 : i = 5
  · subst h5
    rw [show bd3 Mon .cell 5 = some (diagram% Mon ((e f) ; m), diagram% Mon (id f)) from by
      decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  by_cases h6 : i = 6
  · subst h6
    rw [show bd3 Mon .cell 6 = some (diagram% Mon ((f e) ; m), diagram% Mon (id f)) from by
      decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  rw [hc i (by omega) h4 h5 h6] at h; exact absurd h (by simp)

theorem mon_tagged : Tagged Mon := tagged_of_taggedB Mon (by decide)

/-- The internal monoid, evaluated in the endofunctor 2-category at a monoid object `T`
(a monad).  The three 3-cells are the monoid laws of `T`. -/
def monModel : Model2 Mon (MonoidalSingleObj (C ⥤ C)) where
  toGens2 := G2 T
  rel1 i a b h := absurd h (by
    have hr : ∀ i < 7, bd1 Mon .relation i = none := by decide
    by_cases hi : 7 ≤ i
    · rw [bd1_none Mon (by show 7 ≤ _; omega)]; simp
    · rw [hr i (by omega)]; simp)
  rel2 i s t h := absurd h (by
    have hr : ∀ i < 7, bd2 Mon .relation i = none := by decide
    by_cases hi : 7 ≤ i
    · rw [bd2_none Mon (by show 7 ≤ _; omega)]; simp
    · rw [hr i (by omega)]; simp)
  eq3 := by
    intro k i s t hst a b hs hs' h h' ha hes hes' hw
    rcases mon_bd3 hst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain rfl : a = 0 := ha.symm.trans (by decide)
      obtain rfl := heightsCode_inj mon_tagged hes
        (show heightsCode Mon [[(0, 2)], [(0, 2)]] = some _ by decide)
      obtain rfl := heightsCode_inj mon_tagged hes'
        (show heightsCode Mon [[(1, 2)], [(0, 2)]] = some _ by decide)
      obtain rfl : b = 0 := Option.some.inj ((seqOK.src_end Mon h).symm.trans (by decide))
      exact assoc_val T
    · obtain rfl : a = 0 := ha.symm.trans (by decide)
      obtain rfl := heightsCode_inj mon_tagged hes
        (show heightsCode Mon [[(0, 3)], [(0, 2)]] = some _ by decide)
      obtain rfl := heightsCode_inj mon_tagged hes'
        (show heightsCode Mon [] = some _ by decide)
      obtain rfl : b = 0 := Option.some.inj ((seqOK.src_end Mon h).symm.trans (by decide))
      exact lunit_val T
    · obtain rfl : a = 0 := ha.symm.trans (by decide)
      obtain rfl := heightsCode_inj mon_tagged hes
        (show heightsCode Mon [[(1, 3)], [(0, 2)]] = some _ by decide)
      obtain rfl := heightsCode_inj mon_tagged hes'
        (show heightsCode Mon [] = some _ by decide)
      obtain rfl : b = 0 := Option.some.inj ((seqOK.src_end Mon h).symm.trans (by decide))
      exact runit_val T


/-! ## A model must prove its relations -/

/-- error: Fields missing: `eq3` -/
#guard_msgs in
example {C : Type} [Category C] (T : C ⥤ C) [MonObj T] :
    Model2 Mon (MonoidalSingleObj (C ⥤ C)) where
  toGens2 := G2 T
  rel1 i a b h := absurd h (by
    have hr : ∀ i < 7, bd1 Mon .relation i = none := by decide
    by_cases hi : 7 ≤ i
    · rw [bd1_none Mon (by show 7 ≤ _; omega)]; simp
    · rw [hr i (by omega)]; simp)
  rel2 i s t h := absurd h (by
    have hr : ∀ i < 7, bd2 Mon .relation i = none := by decide
    by_cases hi : 7 ≤ i
    · rw [bd2_none Mon (by show 7 ≤ _; omega)]; simp
    · rw [hr i (by omega)]; simp)

end K1EvalMonTest

namespace K1EvalEHTest

diagram_signature EH where
  object x
  cell a b : id x => id x

universe w₂ v₂ u₂
variable {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B] (o : B) (α β : 𝟙 o ⟶ 𝟙 o)

omit [Bicategory.Strict B] in
theorem scalar_comm (α β : 𝟙 o ⟶ 𝟙 o) : α ≫ β = β ≫ α := by
  have h := Bicategory.whisker_exchange (f := 𝟙 o) (g := 𝟙 o) (h := 𝟙 o) (i := 𝟙 o) α β
  simp only [List.drop_nil, Gens1.evalW_nil, Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Bicategory.unitors_equal, Bicategory.unitors_inv_equal, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left, cancel_mono] at h
  simpa only [← Category.assoc, cancel_mono] using h.symm

theorem eh_bd2 {i : Nat} {s t : Diag 1} (h : bd2 EH .cell i = some (s, t)) :
    (i = 1 ∨ i = 2) ∧ s = diagram% EH (id x) ∧ t = diagram% EH (id x) := by
  rcases i with _ | _ | _ | i
  · simp [show bd2 EH .cell 0 = none from by decide] at h
  · rw [show bd2 EH .cell 1 = some (diagram% EH (id x), diagram% EH (id x)) from by decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨.inl rfl, rfl, rfl⟩
  · rw [show bd2 EH .cell 2 = some (diagram% EH (id x), diagram% EH (id x)) from by decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨.inr rfl, rfl, rfl⟩
  · rw [bd2_none EH (by show 3 ≤ _; omega)] at h; exact absurd h (by simp)

def G1 : Gens1 EH B where
  obj _ := o
  hom _ _ _ _ := 𝟙 o

theorem G1_nil {a b : Nat} (s : Diag 1) (hs : wEnd EH a s.cospans = some b)
    (h : s = diagram% EH (id x)) : (G1 o).evalW a s.cospans b hs = 𝟙 o := by
  subst h
  obtain rfl : b = a := Option.some.inj hs.symm
  rfl

def G2 : Gens2 EH B where
  toGens1 := G1 o
  hom2 i s t hst a b _ hs ht :=
    eqToHom (G1_nil o s hs (eh_bd2 hst).2.1) ≫ (match i with | 1 => α | _ => β) ≫
      eqToHom (G1_nil o t ht (eh_bd2 hst).2.2).symm

theorem eA1 : evApply EH [] (0, 1) = [] := rfl
theorem eA2 : evApply EH [] (0, 2) = [] := rfl

theorem eh :
    (G2 o α β).evalSeq 0 0 [] [(0, 1), (0, 2)] (by decide) =
    (G2 o α β).evalSeq 0 0 [] [(0, 2), (0, 1)] (by decide) := by
  simp only [Gens2.evalSeq]
  have r0 := Gens2.evalEv_eq (G2 o α β) (s := diagram% EH (id x)) (t := diagram% EH (id x)) (x := 0) (y := 0) (a := 0) (b := 0) (w := []) (h := by decide) (e := (0, 1)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := Gens2.evalEv_eq (G2 o α β) (s := diagram% EH (id x)) (t := diagram% EH (id x)) (x := 0) (y := 0) (a := 0) (b := 0) (w := (evApply EH [] (0, 1))) (h := by decide) (e := (0, 2)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := Gens2.evalEv_eq (G2 o α β) (s := diagram% EH (id x)) (t := diagram% EH (id x)) (x := 0) (y := 0) (a := 0) (b := 0) (w := []) (h := by decide) (e := (0, 2)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := Gens2.evalEv_eq (G2 o α β) (s := diagram% EH (id x)) (t := diagram% EH (id x)) (x := 0) (y := 0) (a := 0) (b := 0) (w := (evApply EH [] (0, 2))) (h := by decide) (e := (0, 1)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [r0, r1, r2, r3]
  have e1 : 𝟙 o = (𝟙 o ≫ 𝟙 o) ≫ 𝟙 o := by rw [Bicategory.Strict.id_comp, Bicategory.Strict.id_comp]
  have key : ∀ γ δ : 𝟙 o ⟶ 𝟙 o,
      (eqToHom e1 ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (𝟙 o) (eqToHom rfl ≫ γ ≫ eqToHom rfl)) (𝟙 o) ≫
        eqToHom e1.symm) ≫
        (eqToHom e1 ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (𝟙 o) (eqToHom rfl ≫ δ ≫ eqToHom rfl)) (𝟙 o) ≫
        eqToHom e1.symm) ≫
          𝟙 (𝟙 o) = γ ≫ δ := by
    intro γ δ
    simp only [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Bicategory.eqToHom_whiskerRight]
  exact (key α β).trans ((scalar_comm o α β).trans (key β α).symm)

end K1EvalEHTest
