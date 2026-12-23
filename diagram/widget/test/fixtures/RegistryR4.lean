import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Mod
import Diagram.Widget -- editor only

/-!
# R4 `mul_smul` from the template registry alone (harness fixture)

The marker has no rules, so every step the editor offers is a registered law or a structural
move, found by T0's palette.  `widget/test/protocol.mjs` (part `registryR4`) inserts them one by
one while the block's `close` still fails: the palette's trial rewrites run without auxiliary
coherence lemmas (`Diagram.Widget.withCheckOptions`), so the law under the action is offered
whatever the rest of the document holds.  Source: Mathlib
`Mathlib/CategoryTheory/Monoidal/Mod.lean`, `Mod.scalarRestriction`.

This file does not elaborate as it stands: the block's `close` fails until the steps are in.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open Diagram.Templates

namespace Diagram.Tests.Widget.RegistryR4

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalLeftAction C D] {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

theorem mul_smul (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  diagram conventional using ModuleObject
    diagram?
    close

end Diagram.Tests.Widget.RegistryR4
