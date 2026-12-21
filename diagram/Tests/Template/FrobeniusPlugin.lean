import Diagram.Tactic.Select
import Diagram.Tactic.Template.Mathlib
import Diagram.Tactic.Template.Palette

/-!
# A downstream plugin: Frobenius monoids (PLAN §8.1 extension contract, §10.2 M2)

This module plays the role of a downstream library.  It defines a *new* structure that is not in
Mathlib — a Frobenius monoid object, a monoid and comonoid on the same object satisfying the two
Frobenius laws — registers it as a template with one `diagram_template … from` line, adds a
derived law with `@[diagram_law]`, defines a child structure (special Frobenius monoids), and
proves genuine consequences diagrammatically:

* **self-duality** (the "Frobenius snake"): the cup `η ≫ Δ` and the cap `μ ≫ ε` satisfy the snake
  equation, so a Frobenius monoid is its own dual;
* **spider fusion**: two spiders `μ ≫ Δ` connected by one leg fuse into one;
* the bubble contraction of a *special* Frobenius monoid (a child template).

Nothing in the core, the tactics or the existing templates is changed; the plugin inherits the
monoid and comonoid laws (from `extends`) and the palette sees its laws.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open Diagram.Templates

universe v u

namespace Diagram.Tests.Template.Frobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A Frobenius monoid object: a monoid and a comonoid satisfying the two Frobenius laws. -/
class FrobObj (X : C) extends MonObj X, ComonObj X where
  frobenius_left (X) : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] = μ[X] ≫ Δ[X] := by cat_disch
  frobenius_right (X) : X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X = μ[X] ≫ Δ[X] := by cat_disch

/-- A special Frobenius monoid: `Δ ≫ μ = 𝟙`. -/
class SpecialFrobObj (X : C) extends FrobObj X where
  special (X) : Δ[X] ≫ μ[X] = 𝟙 X := by cat_disch

/-- The plugin template: parents `MonoidObject`, `ComonoidObject` come from `extends`. -/
diagram_template FrobeniusMonoid from FrobObj

/-- A derived law, registered downstream: the two Frobenius forms agree. -/
@[diagram_law FrobeniusMonoid]
theorem frobenius_flip (X : C) [FrobObj X] :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] = X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  rw [FrobObj.frobenius_left, FrobObj.frobenius_right]

/-- The child template inherits everything from `FrobeniusMonoid`. -/
diagram_template SpecialFrobenius from SpecialFrobObj

/-! ## Consequences, proved diagrammatically -/

/-- Self-duality: the snake made of the cup `η ≫ Δ` and the cap `μ ≫ ε` is straight. -/
theorem frobenius_snake (X : C) [FrobObj X] :
    (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) = (λ_ X).hom ≫ (ρ_ X).inv := by
  diagram_rw lhs [FrobeniusMonoid.frobenius_left]   -- η ▷ X, μ, Δ, X ◁ ε
  diagram_rw lhs [FrobeniusMonoid.one_mul]          -- Δ, X ◁ ε
  diagram_rw lhs [FrobeniusMonoid.comul_counit]
  diagram_close

/-- The other snake. -/
theorem frobenius_snake' (X : C) [FrobObj X] :
    X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  diagram_rw lhs [FrobeniusMonoid.frobenius_right]
  diagram_rw lhs [FrobeniusMonoid.mul_one]
  diagram_rw lhs [FrobeniusMonoid.counit_comul]
  diagram_close

/-- Spider fusion: two spiders `μ ≫ Δ` joined along one leg fuse into the spider with three
inputs and three outputs. -/
theorem spider_fusion (X : C) [FrobObj X] :
    (μ[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ Δ[X]) =
      (α_ X X X).hom ≫ X ◁ μ[X] ≫ μ[X] ≫ Δ[X] ≫ X ◁ Δ[X] := by
  diagram_rw lhs [FrobeniusMonoid.frobenius_left]    -- μ ▷ X, μ, Δ, X ◁ Δ
  diagram_rw lhs [FrobeniusMonoid.mul_assoc]         -- X ◁ μ, μ, Δ, X ◁ Δ
  diagram_close

/-- The special law contracts a bubble. -/
example (X : C) [SpecialFrobObj X] : μ[X] ≫ Δ[X] ≫ μ[X] ≫ Δ[X] = μ[X] ≫ Δ[X] := by
  diagram_rw lhs [SpecialFrobenius.special]
  diagram_close

/-! ## Negative tests and the palette -/

/-- A plain Frobenius monoid has no bubble contraction. -/
example (X : C) [FrobObj X] : Δ[X] ≫ μ[X] = Δ[X] ≫ μ[X] := by
  fail_if_success diagram_rw lhs [SpecialFrobenius.special]
  rfl

/-- A monoid and a comonoid on the same object that are not declared Frobenius do not get the
Frobenius move. -/
example (X : C) [MonObj X] [ComonObj X] :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] := by
  fail_if_success diagram_rw lhs [FrobeniusMonoid.frobenius_left]
  rfl

set_option linter.unusedTactic false in
/-- The palette offers the plugin laws (declared, derived and inherited) at the selection. -/
example (X : C) [FrobObj X] :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] = μ[X] ≫ Δ[X] := by
  run_tac do
    let p ← Diagram.Tactic.Template.paletteAt (← Lean.Elab.Tactic.getMainGoal) false 1 2
    for d in [``FrobeniusMonoid.frobenius_left, ``FrobeniusMonoid.frobenius_flip] do
      unless p.entries.any (·.decl == d) do throwError "palette misses {d}"
  diagram_rw lhs [FrobeniusMonoid.frobenius_left] at 1 2
  diagram_close

end Diagram.Tests.Template.Frobenius
