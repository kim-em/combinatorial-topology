import Diagram.Tactic.Select
import Diagram.Tactic.Convolution
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Regression tests for pattern-directed selection (`Diagram.Tactic.Select`)

PLAN §8.4 "Selection under whiskering": identical antipodes on different branches, a unit with an
empty port list, a selection under whiskers, a dependency-cutting selection, and explicit
occurrence choice.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v₁ u₁

namespace Diagram.Tests.Select

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- Identical antipode patterns on two parallel branches: the move is ambiguous and says so;
`occ n` picks one. -/
example (A : C) [HopfObj A] :
    (Δ ≫ A ◁ 𝒮 ≫ μ) ⊗ₘ (Δ ≫ A ◁ 𝒮 ≫ μ) = (ε ≫ η) ⊗ₘ (ε[A] ≫ η[A]) := by
  fail_if_success diagram_contract_antipode
  fail_if_success diagram_rw lhs [HopfObj.antipode_right A]
  diagram_rw lhs [HopfObj.antipode_right A] occ 2
  diagram_contract_antipode
  diagram_close

-- The ambiguity is reported with the layer sets.
/--
error: diagram: 2 occurrences of
  Δ ≫ A ◁ 𝒮 ≫ μ
at layers [[1, 2, 3], [4, 5, 6]]; choose one with `occ n`
-/
#guard_msgs in
example (A : C) [HopfObj A] :
    (Δ ≫ A ◁ 𝒮 ≫ μ) ⊗ₘ (Δ ≫ A ◁ 𝒮 ≫ μ) = (ε ≫ η) ⊗ₘ (ε[A] ≫ η[A]) := by
  diagram_rw lhs [HopfObj.antipode_right A]

/-- A unit with an empty port list: `η` crossing a strand, under a whisker. -/
example (A X : C) [HopfObj A] :
    X ◁ (η[A] ▷ A ≫ (β_ A A).hom ≫ A ◁ 𝒮[A]) = X ◁ ((λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η[A]) := by
  diagram_rw lhs [BraidedCategory.braiding_naturality_left]
  diagram_rw lhs [braiding_tensorUnit_left]
  diagram_rw lhs [HopfObj.one_antipode A]
  diagram_close

/-- Insertion of a structural identity, then its removal: `diagram_insert` on an empty
selection (`(ρ_ A).inv = Δ ≫ A ◁ ε`). -/
example (A : C) [HopfObj A] : 𝒮[A] = 𝒮[A] := by
  diagram_insert lhs [← ComonObj.comul_counit A] at 1 wire 0
  diagram_rw lhs [ComonObj.comul_counit A]
  diagram_close

/-- A selection that would cut a dependency is refused, with the goal unchanged. -/
example (A : C) [HopfObj A] :
    Δ[A] ≫ 𝒮[A] ▷ A ≫ A ◁ 𝒮[A] ≫ μ[A] = Δ[A] ≫ (𝒮[A] ⊗ₘ 𝒮[A]) ≫ μ[A] := by
  -- `Δ ≫ X ◁ 𝒮 ≫ μ` is present as atoms, but `𝒮 ▷ A` sits on `Δ`'s other output in between
  -- and cannot be moved past `Δ` or `μ`.
  fail_if_success diagram_contract_antipode
  diagram_close

/-- `diagram_exact` closes a goal from a hypothesis up to coherence. -/
example (A : C) [HopfObj A] (h : Δ[A] ≫ (𝒮[A] ⊗ₘ 𝟙 A) ≫ μ[A] = ε[A] ≫ η[A]) :
    Δ[A] ≫ 𝒮[A] ▷ A ≫ μ[A] = ε[A] ≫ (λ_ _).inv ≫ (λ_ _).hom ≫ η[A] := by
  diagram_exact h

end Diagram.Tests.Select
