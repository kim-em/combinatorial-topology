import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Diagram.Widget -- editor only

/-!
# Replay: R3 left branch (`HopfObj.hom_antipode`) as a conventional block, built in the editor

The editor marker is a step of the block, so the editor inserted block steps
(`EditAction.toBlockStep`): one readable line per accepted edit, with no layer numbers for a
named pattern.  The marker line was then deleted, and the block's `close` checks.  Source statement: Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`,
`HopfObj.hom_antipode` (Kim Morrison, Mathlib PR #13317).
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

namespace Diagram.Tests.Widget.ReplayBlockR3

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

theorem hom_antipode_left {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram conventional using HopfMonoid
    diagram? [IsComonHom.hom_comul f, HopfObj.antipode_left B, IsComonHom.hom_counit f]
    close

/-- info: 'Diagram.Tests.Widget.ReplayBlockR3.hom_antipode_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hom_antipode_left

end Diagram.Tests.Widget.ReplayBlockR3
