import Diagram.Tactic.Template.Mathlib
import Diagram.Tactic.Template.Palette
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The extension contract (PLAN §8.1 "Extension acceptance test")

Two plugins declared in a downstream module, with no change to the core, the tactics or the
existing templates:

* `Duality` — an exact pairing `[ExactPairing X Y]` (rigid categories), with an explicit
  telescope, declared cup/cap generators and the two snake equations as laws;
* `CommMonoidObject` — a commutative monoid object, extracted from `IsCommMonObj`, extending
  `MonoidObject` explicitly (its `[MonObj X]` is an instance parameter, not a structure parent).

Both are used together in one goal with `diagram_rw`, and appear in the palette.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj
open Diagram.Templates

universe v u

namespace Diagram.Tests.Template.Plugin

/-- Exact pairings: a cup `η_ X Y` and a cap `ε_ X Y`, with the snake equations. -/
diagram_template Duality {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C)
    [ExactPairing X Y] where
  generator coevaluation := η_ X Y
  generator evaluation := ε_ X Y
  law snake_right := ExactPairing.coevaluation_evaluation X Y
  law snake_left := ExactPairing.evaluation_coevaluation X Y
  glyph coevaluation "cup"
  glyph evaluation "cap"

/-- Commutative monoid objects (in a braided category). -/
diagram_template CommMonoidObject from CategoryTheory.IsCommMonObj where
  extends MonoidObject X

/--
info: template Diagram.Tests.Template.Plugin.CommMonoidObject (schema 1, version 1)
binding: some (CategoryTheory.IsCommMonObj)
parents: [Diagram.Templates.MonoidObject]
uses: [Diagram.Templates.BraidedMonoidal, Diagram.Templates.MonoidObject]
telescope:
  (C : Type u₁) — category
  (inst✝³ : Category.{v₁, u₁} C) — instance
  (inst✝² : MonoidalCategory C) — instance
  (inst✝¹ : BraidedCategory C) — instance
  (X : C) — object
  (inst✝ : MonObj X) — instance
  (self : IsCommMonObj X) — instance
generators:
  one : [] → [X] [unit] (from Diagram.Templates.MonoidObject)
  mul : [X, X] → [X] [merge] (from Diagram.Templates.MonoidObject)
laws:
  mul_comm ↔ : [braiding, mul] ⟶ [mul]
  one_mul ↔ : [one, mul] ⟶ [] (from Diagram.Templates.MonoidObject)
  mul_one ↔ : [one, mul] ⟶ [] (from Diagram.Templates.MonoidObject)
  mul_assoc ↔ : [mul] ⟶ [mul] (from Diagram.Templates.MonoidObject)
  mul_assoc_flip ↔ : [mul] ⟶ [mul] (from Diagram.Templates.MonoidObject)
-/
#guard_msgs in
#diagram_template CommMonoidObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Both plugins in one goal. -/
example (X Y A : C) [ExactPairing X Y] [MonObj A] [IsCommMonObj A] :
    (Y ⊗ 𝟙_ C) ◁ ((β_ A A).hom ≫ μ) ≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ▷ A =
      (Y ⊗ 𝟙_ C) ◁ μ ≫ ((ρ_ Y).hom ≫ (λ_ Y).inv) ▷ A := by
  diagram_rw lhs [CommMonoidObject.mul_comm] at 1 2
  diagram_rw lhs [Duality.snake_right] at 2 3
  diagram_close

/-- Without the commutativity hypothesis, the commutativity move is not available. -/
example (A : C) [MonObj A] : (β_ A A).hom ≫ μ = (β_ A A).hom ≫ μ[A] := by
  fail_if_success diagram_rw lhs [CommMonoidObject.mul_comm] at 1 2
  rfl

set_option linter.unusedTactic false in
/-- The palette sees the plugin law at the snake. -/
example (X Y : C) [ExactPairing X Y] :
    Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  run_tac do
    let p ← Diagram.Tactic.Template.paletteAt (← Lean.Elab.Tactic.getMainGoal) false 1 2
    unless p.entries.any (·.decl == `Diagram.Tests.Template.Plugin.Duality.snake_right) do
      throwError "palette misses the plugin law"
  diagram_rw lhs [Duality.snake_right] at 1 2
  diagram_close

end Diagram.Tests.Template.Plugin
