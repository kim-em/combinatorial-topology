import Diagram.Tactic.Select
import Diagram.Tactic.Template.Breadth
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# T1 re-proofs: duals in a rigid category (cups, caps and snakes)

Mathlib `Mathlib/CategoryTheory/Monoidal/Rigid/Basic.lean` (pin `3b556f815b81`):

* `comp_rightAdjointMate` (lines 340–357: `rw`, three `simp only`/`congr` normalisations and a
  4-step `calc`, 16 nonblank proof lines);
* `comp_leftAdjointMate` (361–378, the mirror image, 16 lines);
* `rightAdjointMate_comp` (316–325, a 2-step `calc`, 5 lines).

The mate `fᘁ` is the box `f` with a cup on one side and a cap on the other.  For
`(f ≫ g)ᘁ = gᘁ ≫ fᘁ` the right-hand side contains one snake (the cup of `Y` and the cap of `Y`)
interleaved with four unrelated layers; `diagram_rw rhs [RigidPairing.snake_left]` finds it,
exposes it by proved interchanges and straightens it, and `diagram_close` finishes.
-/

open CategoryTheory MonoidalCategory
open ExactPairing HasRightDual HasLeftDual
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Reproofs.T1Rigid

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

theorem comp_rightAdjointMate {X Y Z : C} [HasRightDual X] [HasRightDual Y] [HasRightDual Z]
    {f : X ⟶ Y} {g : Y ⟶ Z} : (f ≫ g)ᘁ = gᘁ ≫ fᘁ := by
  dsimp only [rightAdjointMate]
  diagram_rw rhs [RigidPairing.snake_left]   -- the snake of `Y`, between `f` and `g`
  diagram_close

theorem comp_leftAdjointMate {X Y Z : C} [HasLeftDual X] [HasLeftDual Y] [HasLeftDual Z]
    {f : X ⟶ Y} {g : Y ⟶ Z} : (ᘁf ≫ g) = (ᘁg) ≫ ᘁf := by
  dsimp only [leftAdjointMate]
  diagram_rw rhs [RigidPairing.snake_right]
  diagram_close

theorem rightAdjointMate_comp {X Y Z : C} [HasRightDual X] [HasRightDual Y] {f : X ⟶ Y}
    {g : Xᘁ ⟶ Z} :
    fᘁ ≫ g =
      (ρ_ (Yᘁ)).inv ≫
        _ ◁ η_ X (Xᘁ) ≫ _ ◁ (f ⊗ₘ g) ≫ (α_ (Yᘁ) Y Z).inv ≫ ε_ Y (Yᘁ) ▷ _ ≫ (λ_ Z).hom := by
  dsimp only [rightAdjointMate]
  diagram_close                               -- `g` slides past the cap: interchange only

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement comp_rightAdjointMate CategoryTheory.comp_rightAdjointMate

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement comp_leftAdjointMate CategoryTheory.comp_leftAdjointMate

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement rightAdjointMate_comp CategoryTheory.rightAdjointMate_comp

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden comp_rightAdjointMate [CategoryTheory.comp_rightAdjointMate,
  CategoryTheory.rightAdjointMate_comp]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden comp_leftAdjointMate [CategoryTheory.comp_leftAdjointMate,
  CategoryTheory.leftAdjointMate_comp]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden rightAdjointMate_comp [CategoryTheory.rightAdjointMate_comp]

/--
info: 'Diagram.Reproofs.T1Rigid.comp_rightAdjointMate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms comp_rightAdjointMate

/-! ## Negative tests -/

/-- A snake of the wrong pairing does not straighten: `Y` and `Y'` are both right duals of `X`,
but the cup of one and the cap of the other do not form a snake. -/
example (X Y Y' : C) [ExactPairing X Y] [ExactPairing X Y'] (h : Y ≅ Y') :
    η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ (h.hom ▷ X ≫ ε_ X Y') =
      η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ (h.hom ▷ X ≫ ε_ X Y') := by
  fail_if_success diagram_rw lhs [RigidPairing.snake_left]
  rfl

/-- The pairing `(Xᘁ, Xᘁᘁ)` straightens the strand `Xᘁ` by its own snake, and only by the snake of
the matching orientation.  Nothing identifies `Xᘁᘁ` with `X` in the rigid-only profile (there is
no pivotal structure), so no move relates this diagram to one on the strand `X`. -/
example (X : C) [HasRightDual X] [HasRightDual (Xᘁ : C)] :
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ▷ (Xᘁ : C) ≫ (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  fail_if_success diagram_rw lhs [RigidPairing.snake_right]
  diagram_rw lhs [RigidPairing.snake_left]
  diagram_close

end Diagram.Reproofs.T1Rigid
