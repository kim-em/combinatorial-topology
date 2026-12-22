import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Diagram.Tactic.Bicategory

/-!
# `normalize <profile>` in conventional blocks (`docs/Syntax.md`, PLAN §8.2 C3)

Each conventional profile names the relation its normal form answers and the theorem behind it
(`Diagram.Tactic.Profile`):

* `monoidal` (and `bicategory` for 2-cells): equal up to structural isomorphisms, by Mathlib's
  coherence; a residual that needs an interchange is refused, with a hint;
* `planar`: also interchange of independent layers (proved `whisker_exchange` steps);
* `braided`: also permutation braids of the same permutation (proved Yang–Baxter moves);
* a side form `lhs normalize planar` rewrites one side to its exchange normal form.

`internal` belongs to internal blocks, and `decide` (which decides `Equiv internal`) is refused.
-/

open CategoryTheory
open Diagram.Templates

universe v u

namespace Diagram.Tests.Normalize

section Monoidal

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X X' Y Y' Z : C} (f : X ⟶ X') (g : Y ⟶ Y')

/-- Structural isomorphisms only. -/
example : (λ_ X).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ X').hom = f := by
  diagram conventional using BraidedMonoidal
    normalize monoidal

/-- An interchange: `planar` closes it. -/
example : f ⊗ₘ g = X ◁ g ≫ f ▷ Y' := by
  diagram conventional using BraidedMonoidal
    normalize planar

/-- … and `monoidal` refuses it, saying which profile would do. -/
example : f ⊗ₘ g = X ◁ g ≫ f ▷ Y' := by
  fail_if_success
    diagram conventional using BraidedMonoidal
      normalize monoidal
  diagram conventional using BraidedMonoidal
    normalize planar

/-- The side form: the left side is put in exchange normal form, after which the two sides have
the same layers. -/
example : X ◁ g ≫ f ▷ Y' = f ▷ Y ≫ X' ◁ g := by
  diagram conventional using BraidedMonoidal
    lhs normalize planar
    normalize monoidal

/-- Yang–Baxter: two reduced words of one permutation braid. -/
example : (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
    Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
      (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom := by
  fail_if_success
    diagram conventional using BraidedMonoidal
      normalize planar
  diagram conventional using BraidedMonoidal
    normalize braided

/-- A rewrite, then `normalize` instead of `close`. -/
example : (β_ X Y).hom ≫ (β_ X Y).inv ≫ (f ⊗ₘ g) = X ◁ g ≫ f ▷ Y' := by
  diagram conventional using BraidedMonoidal
    lhs apply (Iso.hom_inv_id (β_ X Y))
    normalize planar

/-! ### Errors -/

/-- error: diagram [unsupported/profile]: `internal` is the profile of internal blocks (`diagram internal using P`); a conventional goal is an equation in a Lean category, normalised with one of: monoidal, bicategory, planar, braided, action -/
#guard_msgs in
example : f = f := by
  diagram conventional using BraidedMonoidal
    normalize internal

/-- error: diagram [unsupported/profile]: `strict` is not a normalization profile; conventional mode has: monoidal, bicategory, planar, braided, action -/
#guard_msgs in
example : f = f := by
  diagram conventional using BraidedMonoidal
    normalize strict

/-- error: diagram [unsupported/profile]: `normalize bicategory` does not apply: the goal is not an equation of 2-cells of a bicategory; use `normalize monoidal` -/
#guard_msgs in
example : f = f := by
  diagram conventional using BraidedMonoidal
    normalize bicategory

/-- error: diagram [unsupported/profile]: `normalize action` does not apply: the goal has no monoidal action -/
#guard_msgs in
example : f = f := by
  diagram conventional using BraidedMonoidal
    normalize action

/-- error: diagram [unsupported/decide]: `decide` decides `Equiv internal` between codes of an internal presentation (`diagram internal using P`); a conventional goal is an equation in a Lean category, which no normal form decides. Use `normalize <profile>` or `close` -/
#guard_msgs in
example : f = f := by
  diagram conventional using BraidedMonoidal
    decide
    close

/-- error: diagram [unsupported/open-block]: `normalize planar` without a side closes the goal, so it must be the last step -/
#guard_msgs in
example : f = f := by
  diagram conventional using BraidedMonoidal
    normalize planar
    close

/-- error: diagram [unsupported/profile]: `lhs normalize braided` is not supported: a side is normalised in the profiles `monoidal`, `bicategory` and `planar`; `normalize braided` without a side closes the goal -/
#guard_msgs in
example : f = f := by
  diagram conventional using BraidedMonoidal
    lhs normalize braided
    close

end Monoidal

section Bicategory

open Bicategory

variable {B : Type u} [Bicategory.{v} B] {a b : B} {f g : a ⟶ b} (η : f ⟶ g)

/-- 2-cells: the profile is `bicategory`. -/
example : (λ_ f).inv ≫ 𝟙 a ◁ η ≫ (λ_ g).hom = η := by
  diagram conventional using BraidedMonoidal
    normalize bicategory

/-- error: diagram [unsupported/profile]: `normalize monoidal` does not apply: the goal is an equation of 2-cells of a bicategory; use `normalize bicategory` -/
#guard_msgs in
example : (λ_ f).inv ≫ 𝟙 a ◁ η ≫ (λ_ g).hom = η := by
  diagram conventional using BraidedMonoidal
    normalize monoidal

end Bicategory

end Diagram.Tests.Normalize
