/-
Edit demo (PLAN §11.1 item 4, Tests/Demos/README.md): the saved R3 re-proof with the editor
marker `diagram? […]` (a no-op) before the step to be changed.
-/
import Diagram.Tactic.Select
import Diagram.Tactic.Convolution
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Diagram.Widget -- editor panel only

/-!
# R3 re-proof: `HopfObj.hom_antipode` with diagram moves

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:84–114` (plan pin 87–117), Kim Morrison
(#13317), Yaël Dillies (#29660), David Loeffler (#47012), Yuma Mizuno (#24646).  Baseline:
`Tests/MathlibProofs/R3HomAntipode.lean`.

Convolution with `f`: in the left branch slide `f` through `Δ`, contract the antipode, preserve
`ε`; in the right branch slide `f` through `μ`, contract the antipode, preserve `η`.  No layer
numbers: each `diagram_rw` finds its unique occurrence and exposes it by interchanges.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v₁ u₁

namespace Diagram.Demos.EditR3

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

theorem hom_antipode {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  diagram_convolution around f
  case left =>                                  -- Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η
    diagram_rw lhs [← IsComonHom.hom_comul f]   -- f ≫ Δ ≫ 𝒮 ▷ B ≫ μ
    diagram? [HopfObj.antipode_left B, HopfObj.antipode_right B, IsComonHom.hom_counit f]  -- EDIT
    diagram_contract_antipode                   -- f ≫ ε ≫ η
    diagram_rw lhs [IsComonHom.hom_counit f]
    diagram_close
  case right =>                                 -- Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η
    diagram_rw lhs [← IsMonHom.mul_hom f]       -- Δ ≫ A ◁ 𝒮 ≫ μ ≫ f
    diagram_contract_antipode                   -- ε ≫ η ≫ f
    diagram_rw lhs [IsMonHom.one_hom f]
    diagram_close

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement hom_antipode CategoryTheory.HopfObj.hom_antipode

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden hom_antipode [CategoryTheory.HopfObj.hom_antipode, DiagramTests.MathlibProofs.R3]

/-- info: 'Diagram.Demos.EditR3.hom_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hom_antipode

/-! ## Negative tests: the wrong antipode port, and a non-occurrence -/

example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  diagram_rw lhs [← IsMonHom.mul_hom f]
  -- `antipode_left` needs `𝒮` on the left port of `Δ`; here it is on the right one.
  fail_if_success diagram_rw lhs [HopfObj.antipode_left A]
  -- `f` has already been moved through `μ`; it can no longer be moved through `Δ`.
  fail_if_success diagram_rw lhs [← IsComonHom.hom_comul f]
  diagram_rw lhs [HopfObj.antipode_right A]
  diagram_rw lhs [IsMonHom.one_hom f]
  diagram_close

end Diagram.Demos.EditR3
