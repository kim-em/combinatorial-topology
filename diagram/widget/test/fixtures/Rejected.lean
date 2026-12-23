import Diagram.Tactic.Select
import Diagram.Tactic.Action
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Diagram.Widget -- editor only

/-!
# Rejected moves: the panel explains them (PLAN §11.1 item 4)

Three invalid edits, each at a marker whose rules include the wrong one.  The panel lists the
rule among the rejected candidates, greyed out, with the error code of the first thing that fails
(`docs/Syntax.md` §4) and offers no Insert for it; the source stays as it is.  Each goal is closed
by its own proof below the marker, so the file elaborates without errors.

* R6 (`HopfObj.mul_antipode₂`, the goal at the second antipode contraction): `antipode_left` on
  `Δ, A ◁ 𝒮, μ` has the antipode on the wrong port (`type/port`).
* R1 (the braided setting of `braiding_leftUnitor_aux₂`): erasing the double braid
  `β_{X,𝟙} ≫ β_{𝟙,X}` by `SymmetricCategory.symmetry` needs a symmetry (`rule/unlicensed`).
* R4 (`mul_smul` of `Mod.scalarRestriction`): `ModObj.assoc_flip M` on `A ⊴ₗ γ ≫ f ⊵ₗ M` meets
  the inner action on the strand `A`, where the law needs `B` (`select/no-match`).

Sources: Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`, `Braided/Basic.lean` and
`Mod.lean`.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonObj ComonObj HopfObj

namespace Diagram.Tests.Widget.Rejected

section R6
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

example (A : C) [HopfObj A] :
    Δ[A] ▷ A ⊗≫ A ◁ A ◁ ε[A] ⊗≫ A ◁ 𝒮[A] ≫ μ[A] = (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  diagram? [HopfObj.antipode_left A, HopfObj.antipode_right A] -- R6
  diagram_rw lhs [HopfObj.antipode_right A]
  diagram_close
end R6

section R1
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

example (X : C) : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 _ := by
  diagram? [SymmetricCategory.symmetry X (𝟙_ C)] -- R1
  simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
end R1

section R4
variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalLeftAction C D] {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

example (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ f ⊵ₗ M ≫ γ[B,M] = (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ f ⊵ₗ M ≫ γ[B,M] := by
  diagram? [ModObj.assoc_flip M] -- R4
  action_exchange rhs at 3
  action_rw rhs [ModObj.assoc_flip M] at 4 5
  action_collect lhs at 1 2
  action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2
  action_scalar_exchange lhs at 1 1
  action_close
end R4

end Diagram.Tests.Widget.Rejected
