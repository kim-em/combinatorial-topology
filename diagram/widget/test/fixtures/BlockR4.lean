import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Mod
import Diagram.Widget -- editor only

/-!
# Replay: R4 (`Mod.scalarRestriction`) as conventional blocks in action mode, built in the editor

Each block was started with the editor marker as its only step.  The marker is a step of a block
over a monoidal left action, so the editor inserted action-mode block steps (`exchange … past`,
`collect scalars`, `apply … under action`, `exchange under action`, `apply`), each checked as a
step of the block through the action reifier.  When a block's goal was coherent its marker line
was deleted, and the block's `close` checks.  Source: Mathlib
`Mathlib/CategoryTheory/Monoidal/Mod.lean`, `Mod.scalarRestriction` and
`Mod.scalarRestriction_hom` (Kim Morrison, Paul Lezeau, Robin Carlier).
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open Diagram.Templates

namespace Diagram.Tests.Widget.ReplayBlockR4

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalLeftAction C D] {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

theorem one_smul (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    diagram? [IsMonHom.one_hom f, ModObj.one_smul M]
    close

theorem mul_smul (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  diagram conventional using ModuleObject
    diagram? [ModObj.assoc_flip M, IsMonHom.mul_hom f]
    close

/-- `Mod.scalarRestriction`, rebuilt from the two laws. -/
@[instance_reducible]
def scalarRestriction (M : D) [ModObj B M] : ModObj A M where
  smul := f ⊵ₗ M ≫ γ[B,M]
  one_smul := one_smul f M
  mul_smul := mul_smul f M

lemma scalarRestriction_hom
    (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := Mod.scalarRestriction f M
    letI := Mod.scalarRestriction f N
    IsModHom A g :=
  letI := Mod.scalarRestriction f M
  letI := Mod.scalarRestriction f N
  { smul_hom := by
      diagram conventional using ModuleObject
        diagram? [IsModHom.smul_hom (A := B) (f := g)]
        close }

/-- The rebuilt structure is Mathlib's. -/
example (M : D) [ModObj B M] : scalarRestriction f M = Mod.scalarRestriction f M := rfl

/-- info: 'Diagram.Tests.Widget.ReplayBlockR4.scalarRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalarRestriction

/-- info: 'Diagram.Tests.Widget.ReplayBlockR4.scalarRestriction_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalarRestriction_hom

end Diagram.Tests.Widget.ReplayBlockR4
