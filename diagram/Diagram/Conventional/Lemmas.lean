module

public import Mathlib.Tactic.CategoryTheory.MonoidalComp
public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Object-level lemmas for the conventional (Mathlib) adapter

These are the congruence lemmas used by the proof-producing reifier in
`Diagram.Conventional.Layered`.  The reifier first *splits* every `f ⊗ₘ g` occurring in the
structural skeleton of a morphism (composition, whiskering, `⊗≫`) into `f ▷ _ ≫ _ ◁ g`, without
touching the inside of atoms.  The result has one non-structural atom per layer, which is the
"generic position" string diagram that selections and exchanges index into.
-/

@[expose] public section

namespace Diagram.Conventional

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C]

theorem split_comp {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') :
    f ≫ g = f' ≫ g' := by
  subst hf hg; rfl

theorem split_monoidalComp {W X Y Z : C} [MonoidalCoherence X Y] {f f' : W ⟶ X} {g g' : Y ⟶ Z}
    (hf : f = f') (hg : g = g') : f ⊗≫ g = f' ⊗≫ g' := by
  subst hf hg; rfl

/-! Congruence and reassociation steps for windowed rewriting (`Layered.lean`, local steps). -/

theorem chain_congr_left {X Y Z : C} (f : X ⟶ Y) {g g' : Y ⟶ Z} (h : g = g') :
    f ≫ g = f ≫ g' := by
  subst h; rfl

theorem chain_congr_right {X Y Z : C} {f f' : X ⟶ Y} (h : f = f') (g : Y ⟶ Z) :
    f ≫ g = f' ≫ g := by
  subst h; rfl

theorem chain_assoc_step {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) {k : X ⟶ Z}
    (e : g ≫ h = k) : (f ≫ g) ≫ h = f ≫ k := by
  rw [Category.assoc, e]

variable [MonoidalCategory C]

theorem split_whiskerLeft (W : C) {X Y : C} {f f' : X ⟶ Y} (hf : f = f') :
    W ◁ f = W ◁ f' := by
  subst hf; rfl

theorem split_whiskerRight {X Y : C} {f f' : X ⟶ Y} (hf : f = f') (W : C) :
    f ▷ W = f' ▷ W := by
  subst hf; rfl

theorem split_tensorHom {X Y X' Y' : C} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    (hf : f = f') (hg : g = g') : f ⊗ₘ g = f' ▷ X' ≫ Y ◁ g' := by
  subst hf hg; exact tensorHom_def _ _

/-- Exchange of two layers when the second atom lies to the right of the first one
(`whisker_exchange`, read right to left). -/
theorem exchange_right {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    f ▷ Y ≫ X ◁ g = W ◁ g ≫ f ▷ Z :=
  (whisker_exchange f g).symm

/-- Exchange of two layers when the second atom lies to the left of the first one. -/
theorem exchange_left {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    W ◁ g ≫ f ▷ Z = f ▷ Y ≫ X ◁ g :=
  whisker_exchange f g

section Bicategory

open Bicategory

universe w' v' u'

variable {B : Type u'} [Bicategory.{w', v'} B] {a b c : B}

/-- `exchange_right` for 2-cells of a bicategory. -/
theorem bicat_exchange_right {f g : a ⟶ b} {h i : b ⟶ c} (η : f ⟶ g) (θ : h ⟶ i) :
    η ▷ h ≫ g ◁ θ = f ◁ θ ≫ η ▷ i :=
  (Bicategory.whisker_exchange η θ).symm

/-- `exchange_left` for 2-cells of a bicategory. -/
theorem bicat_exchange_left {f g : a ⟶ b} {h i : b ⟶ c} (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ :=
  Bicategory.whisker_exchange η θ

end Bicategory

end Diagram.Conventional
