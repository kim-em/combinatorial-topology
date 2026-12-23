import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib

/-!
# `side normalize action` (`docs/Syntax.md`)

In action mode, `lhs normalize action` rewrites the side to its layered display (the layers of
`action_show`), proved by the reification of the action fragment.  The R4 unit law, with the
left side displayed first.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped ModObj
open Diagram.Templates

universe v₁ v₂ u₁ u₂

namespace Diagram.Tests.NormalizeAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

example (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    lhs normalize action
    lhs collect scalars
    lhs apply (IsMonHom.one_hom f) under action
    lhs apply (ModObj.one_smul M)
    normalize action

/-- error: diagram [unsupported/decide]: `decide` is not available in action mode: equality up to action coherence is not decided; use `normalize action` -/
#guard_msgs in
example (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    decide

/-- error: diagram [unsupported/decide]: `lhs via` closes its side condition by `decide braided`, which is not available in action mode -/
#guard_msgs in
example (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    lhs via ((η[A] ≫ f) ⊵ₗ M ≫ γ[B,M])
    close

end Diagram.Tests.NormalizeAction
