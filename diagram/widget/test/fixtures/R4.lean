import Diagram.Tactic.Action
import Mathlib.CategoryTheory.Monoidal.Mod
import Diagram.Widget -- editor only

/-!
# Replay: R4 `mul_smul` of `Mod.scalarRestriction`, built in the diagram editor

Every step was inserted by the editor panel, including the two edits inside the scalar region
(selected in its nested sub-diagram).  Source: Mathlib
`Mathlib/CategoryTheory/Monoidal/Mod.lean`, `Mod.scalarRestriction` (Kim Morrison, Paul Lezeau,
Robin Carlier).
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace Diagram.Tests.Widget.ReplayR4

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalLeftAction C D] {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

theorem mul_smul (M : D) [ModObj B M] :
    μ ⊵ₗ M ≫ f ⊵ₗ M ≫ γ = (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ f ⊵ₗ M ≫ γ[B,M] := by
  diagram? [ModObj.assoc_flip M, IsMonHom.mul_hom f]

/-- info: 'Diagram.Tests.Widget.ReplayR4.mul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_smul

end Diagram.Tests.Widget.ReplayR4
