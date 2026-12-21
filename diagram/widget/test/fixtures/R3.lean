import Diagram.Tactic.Conventional
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Diagram.Widget -- editor only

/-!
# U0 replay: R3 left branch (`HopfObj.hom_antipode`), built in the diagram editor

Every step below the statement was inserted by the editor panel from a selection and a palette
rule.  Source statement: Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`,
`HopfObj.hom_antipode` (Kim Morrison, Mathlib PR #13317).
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace Diagram.Tests.Widget.ReplayR3

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

theorem hom_antipode_left {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram? [IsComonHom.hom_comul f, HopfObj.antipode_left B, IsComonHom.hom_counit f]

/-- info: 'Diagram.Tests.Widget.ReplayR3.hom_antipode_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hom_antipode_left

end Diagram.Tests.Widget.ReplayR3
