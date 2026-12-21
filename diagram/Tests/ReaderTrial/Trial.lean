import Diagram.Widget
import Diagram.Tactic.Select
import Diagram.Tactic.Action
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Mod
import Tests.Reproofs.R2BimonCompatibility

/-!
# Reader trial file (M4, PLAN §11.1 item 6, §11.3)

Open this file in VS Code with the Lean extension, put the cursor inside a proof, and read the
proof from the **Diagram reader** panel in the InfoView. The instructions, questions, rubric and
answer key are in `docs/reader-trial/`.

The proofs are copies of `Tests/Reproofs/R6MulAntipode.lean` (`mul_antipode₂`) and
`Tests/Reproofs/R4ScalarRestriction.lean` (`one_smul`, `mul_smul`). The explanatory comments
are removed so that the reader works from the diagrams alone. Do not edit them during the trial.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open DiagramTests.Reproofs (R2.compatibility)

show_panel_widgets [Diagram.Widget.DiagramReader]

universe v₁ v₂ u₁ u₂

namespace Diagram.ReaderTrial

section Part1

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- Part 1. -/
theorem part1 (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫
      (α_ A A (A ⊗ A)).hom ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫
      (α_ A A A).inv ▷ A ≫
      μ[A] ▷ A ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ (β_ A A).hom ≫
      A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫
      A ◁ μ[A] ≫ μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  diagram_rw lhs [MonObj.mul_assoc_flip A]
  diagram_rw lhs [MonObj.mul_assoc A] including μ[A] ▷ A ▷ A
  diagram_rw lhs [← BraidedCategory.hexagon_forward A A A]
  diagram_rw lhs [BraidedCategory.braiding_naturality_right]
  diagram_contract_antipode
  diagram_rw lhs [MonObj.mul_one]
  diagram_rw lhs [← BraidedCategory.braiding_naturality_right]
  diagram_rw lhs [braiding_tensorUnit_right]
  diagram_contract_antipode
  diagram_close

end Part1

section Part2

open MonoidalLeftAction MonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- Part 2a. -/
theorem part2a (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  action_collect lhs at 1 2
  action_scalar_rw lhs [IsMonHom.one_hom f] at 1 1 2
  action_rw lhs [ModObj.one_smul M] at 1 2
  action_close

/-- Part 2b. -/
theorem part2b (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  action_exchange rhs at 3
  action_rw rhs [ModObj.assoc_flip M] at 4 5
  action_collect lhs at 1 2
  action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2
  action_scalar_exchange lhs at 1 1
  action_close

end Part2

end Diagram.ReaderTrial
