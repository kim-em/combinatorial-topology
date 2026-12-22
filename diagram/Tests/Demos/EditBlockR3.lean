/-
Edit demo (PLAN §11.1 item 4, docs/ClickThrough.md): the readable R3 script `Tests/Demos/R3.lean`
with the editor marker `diagram? […]` as a step of the left branch's block.  The marker is a
no-op step, so the proof checks as it stands; at the marker the editor inserts block steps.
-/
import Diagram.Tactic.Block
import Diagram.Tactic.Convolution
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Diagram.Widget -- editor panel only

/-!
# R3 script: `HopfObj.hom_antipode` as `diagram conventional` blocks, with the editor marker

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:84–114` (plan pin 87–117), Kim Morrison
(#13317), Yaël Dillies (#29660), David Loeffler (#47012), Yuma Mizuno (#24646).  The script is
`Tests/Demos/R3.lean`; the marker sits where the antipode is contracted in the left branch.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Demos.EditBlockR3

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

theorem hom_antipode {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  diagram_convolution around f
  case left =>                                      -- Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η
    diagram conventional using HopfMonoid
      lhs apply ← (IsComonHom.hom_comul f)          -- f ≫ Δ ≫ 𝒮 ▷ B ≫ μ
      diagram? [HopfObj.antipode_left B, HopfObj.antipode_right B, IsComonHom.hom_counit f]  -- EDIT
      lhs apply (HopfObj.antipode_left B)           -- f ≫ ε ≫ η
      lhs apply (IsComonHom.hom_counit f)           -- ε ≫ η
      close
  case right =>                                     -- Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η
    diagram conventional using HopfMonoid
      lhs apply ← (IsMonHom.mul_hom f)              -- Δ ≫ A ◁ 𝒮 ≫ μ ≫ f
      lhs apply (HopfObj.antipode_right A)          -- ε ≫ η ≫ f
      lhs apply (IsMonHom.one_hom f)                -- ε ≫ η
      close

/-! ## Checks: the same statement and audit as the script -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement hom_antipode CategoryTheory.HopfObj.hom_antipode

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden hom_antipode [CategoryTheory.HopfObj.hom_antipode, DiagramTests.MathlibProofs.R3,
  Diagram.Reproofs.R3]

/-- info: 'Diagram.Demos.EditBlockR3.hom_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hom_antipode

end Diagram.Demos.EditBlockR3
