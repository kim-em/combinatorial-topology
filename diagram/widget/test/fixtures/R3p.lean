import Diagram.Tactic.Select
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Diagram.Widget -- editor only

/-!
# Replay: R3 left branch (`HopfObj.hom_antipode`) by named patterns

Every step below the statement was inserted by the editor panel from a clicked selection and a
palette rule, choosing the *named pattern* form each time: the script names rules, never layer
numbers (PLAN §11.1, "no hand-maintained numeric slice ranges").  Source statement: Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`,
`HopfObj.hom_antipode` (Kim Morrison, Mathlib PR #13317).
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace Diagram.Tests.Widget.ReplayR3p

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

theorem hom_antipode_left {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram? [IsComonHom.hom_comul f, HopfObj.antipode_left B, IsComonHom.hom_counit f]

/-- info: 'Diagram.Tests.Widget.ReplayR3p.hom_antipode_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hom_antipode_left

end Diagram.Tests.Widget.ReplayR3p
