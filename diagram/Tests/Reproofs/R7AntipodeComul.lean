import Diagram.Tactic.Select
import Diagram.Tactic.Convolution
import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Tests.Reproofs.R2BimonCompatibility

/-!
# R7 re-proof: `HopfObj.antipode_comul₁`, `antipode_comul₂`, `antipode_comul`

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:140–270` (plan pin 143–273), Kim Morrison
(#13317), Yuma Mizuno (#24646, #26705, #16852), Robin Carlier (#25922), David Loeffler (#47012),
Yaël Dillies (#28406, #29641, #29660), Ruben Van de Velde (#20154), Joël Riou (#17904), Joachim
Breitner (#26430).  Baseline: `Tests/MathlibProofs/R7AntipodeComul.lean`.

The source asks (`Hopf_.lean:200`) for "a version of `slice_lhs` that zooms through
whiskerings": here every move names its law and its occurrence is found, under whatever
whiskers, and exposed by interchanges of independent layers.  In `antipode_comul₂` the purely
braided runs are `via` steps that state the picture they reach, checked by `decide braided`
(`docs/Syntax.md`, "`side via (t)`").  The bimonoid law is used through the
reconstructed R2 theorem `DiagramTests.Reproofs.R2.compatibility`, not through
`Bimon.compatibility`, which is denylisted.

Strands: `Δ x = p ⊗ q`, `Δ p = p₁ ⊗ p₂`, `Δ q = q₁ ⊗ q₂`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open DiagramTests.Reproofs (R2.compatibility)
open Diagram.Conventional (tensorμ_unfold)
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Reproofs.R7

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- `Δ(S p) · Δ q = Δ(S p · q)`: fold the bimonoid law, contract, push `η` through `Δ`. -/
theorem antipode_comul₁ (A : C) [HopfObj A] :
    Δ[A] ≫
      𝒮[A] ▷ A ≫
      Δ[A] ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ A ◁ Δ[A] ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      A ◁ (α_ A A A).hom ≫
      (α_ A A (A ⊗ A)).inv ≫
      (μ[A] ⊗ₘ μ[A]) =
    ε[A] ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
  diagram_rw lhs [R2.compatibility A]  -- the shuffle is `μ ≫ Δ`
  diagram_contract_antipode            -- `Δ ≫ 𝒮 ▷ A ≫ μ` is `ε ≫ η`
  diagram_rw lhs [BimonObj.one_comul A]
  diagram_rw lhs [MonObj.tensorObj.one_def]
  diagram_close

/-- `(p₁ S q₂) ⊗ (p₂ S q₁) = ε ⊗ ε`: redraw the two crossings as one crossing of `q₂` with
`p₂ · S q₁` (`via`, checked by `decide braided`: naturality, the reverse hexagon read backwards,
naturality), regroup the comultiplications so that `p₂ ⊗ q₁` is one `Δ`, contract `p₂ S q₁`,
let its unit absorb the crossing, push its counit into `Δ`, and contract `p₁ S q₂`. -/
theorem antipode_comul₂ (A : C) [HopfObj A] :
    Δ[A] ≫
      Δ[A] ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ A ◁ Δ[A] ≫
      A ◁ A ◁ (β_ A A).hom ≫
      A ◁ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      A ◁ (α_ A A A).hom ≫
      (α_ A A (A ⊗ A)).inv ≫
      (μ[A] ⊗ₘ μ[A]) =
    ε[A] ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
  diagram conventional using HopfMonoid
    lhs via (Δ[A] ≫ Δ[A] ▷ A ⊗≫ A ◁ A ◁ Δ[A] ≫ A ◁ A ◁ 𝒮[A] ▷ A ≫  -- q₂ crosses p₂ · S q₁
      A ◁ A ◁ A ◁ 𝒮[A] ⊗≫ A ◁ μ[A] ▷ A ≫ A ◁ (β_ A A).hom ⊗≫ μ[A] ▷ A)
    lhs apply ← (ComonObj.comul_assoc A)                       -- x ↦ p₁ ⊗ (p₂ ⊗ q)
    lhs apply (ComonObj.comul_assoc A) at (Δ[A] ≫ A ◁ Δ[A]) #2  -- p₂ ⊗ q ↦ (p₂ ⊗ q₁) ⊗ q₂
    lhs apply (HopfObj.antipode_right A)                       -- p₂ S q₁ = ε · 1
    lhs via (Δ[A] ≫ A ◁ Δ[A] ≫ A ◁ A ◁ 𝒮[A] ≫ A ◁ ε[A] ▷ A ⊗≫  -- the unit absorbs the crossing
      A ◁ A ◁ η[A] ⊗≫ μ[A] ▷ A)
    lhs apply (ComonObj.counit_comul A)                        -- ε absorbed by its Δ
    lhs apply (HopfObj.antipode_right A)                       -- p₁ S q₂ = ε · 1
    close                                                      -- ε, η, η commute

/-- `𝒮 ≫ Δ = Δ ≫ β ≫ (𝒮 ⊗ 𝒮)`: both sides are the convolution inverse of `Δ` in
`Conv A (A ⊗ A)`. -/
theorem antipode_comul (A : C) [HopfObj A] :
    𝒮[A] ≫ Δ[A] = Δ[A] ≫ (β_ _ _).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A]) := by
  diagram_convolution around Δ[A]
  all_goals
    diagram_rw lhs [MonObj.tensorObj.mul_def]
    diagram_rw lhs [tensorμ_unfold]
    diagram_rw rhs [MonObj.tensorObj.one_def]
  case left => diagram_exact antipode_comul₁ A
  case right => diagram_exact antipode_comul₂ A

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul₁ CategoryTheory.HopfObj.antipode_comul₁

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul₂ CategoryTheory.HopfObj.antipode_comul₂

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul CategoryTheory.HopfObj.antipode_comul

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul₁ [CategoryTheory.HopfObj.antipode_comul₁, CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul, CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R7, DiagramTests.MathlibProofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul₂ [CategoryTheory.HopfObj.antipode_comul₁, CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul, CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R7, DiagramTests.MathlibProofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul [CategoryTheory.HopfObj.antipode_comul₁, CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul, CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R7, DiagramTests.MathlibProofs.R2]

/-- info: 'Diagram.Reproofs.R7.antipode_comul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms antipode_comul

/-! ## Negative tests: a dual-looking diagram must still check the direction

The two crossings of `antipode_comul₂` come right-then-left, so only the *reverse* hexagon fuses
them; and `p₂ S q₁` has the antipode on the right port, so only `antipode_right` contracts it. -/

example (A : C) [HopfObj A] :
    Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ A ◁ Δ[A] ≫ A ◁ A ◁ (β_ A A).hom ≫
      A ◁ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫ A ◁ (α_ A A A).inv ≫ A ◁ (β_ A A).hom ▷ A ≫
      A ◁ (α_ A A A).hom ≫ (α_ A A (A ⊗ A)).inv ≫ (μ[A] ⊗ₘ μ[A]) =
    ε[A] ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
  diagram_rw lhs [← BraidedCategory.braiding_naturality]
  fail_if_success diagram_rw lhs [← BraidedCategory.hexagon_forward A A A]
  diagram_rw lhs [← BraidedCategory.hexagon_reverse A A A]
  diagram_rw lhs [← BraidedCategory.braiding_naturality_left]
  diagram_rw lhs [← ComonObj.comul_assoc A]
  diagram_rw lhs [ComonObj.comul_assoc A] including A ◁ A ◁ Δ[A]
  fail_if_success diagram_rw lhs [HopfObj.antipode_left A]
  diagram_rw lhs [HopfObj.antipode_right A]
  diagram_rw lhs [BraidedCategory.braiding_naturality_left]
  diagram_rw lhs [braiding_tensorUnit_left]
  diagram_rw lhs [ComonObj.counit_comul A]
  diagram_rw lhs [HopfObj.antipode_right A]
  diagram_close

end Diagram.Reproofs.R7
