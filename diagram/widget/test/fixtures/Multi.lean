import Diagram.Tactic.Conventional
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Diagram.Widget -- editor only

/-! Editor fixture: two goals in parallel panes (a conjunction of two diagram equations). -/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace Diagram.Tests.Widget.Multi

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    (Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η) ∧ (f ≫ Δ = Δ ≫ (f ⊗ₘ f)) := by
  refine ⟨?_, ?_⟩
  diagram? [IsComonHom.hom_comul f]
  all_goals sorry

end Diagram.Tests.Widget.Multi
