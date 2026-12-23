import Diagram.Tactic.Select
import Diagram.Tactic.Convolution
import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Tests.Reproofs.R2BimonCompatibility

/-!
# R6 re-proof: `HopfObj.mul_antipode₁`, `mul_antipode₂`, `mul_antipode`

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:272–431` (plan pin 275–434), Kim Morrison
(#13317), Yuma Mizuno (#24646, #26705, #16852), Robin Carlier (#25922), David Loeffler (#47012),
Yaël Dillies (#28406, #29660, #29641), Ruben Van de Velde (#20154), Joël Riou (#17904).
Baseline: `Tests/MathlibProofs/R6MulAntipode.lean`.

Strands: the inputs are `x ⊗ y`, `Δ x = x₁ ⊗ x₂`, `Δ y = y₁ ⊗ y₂`.  No layer numbers: every move
names its law, and the occurrence is found and exposed by interchanges of independent layers.
In `mul_antipode₂` the purely braided runs are `via` steps that state the picture they reach,
checked by `decide braided` (`docs/Syntax.md`, "`side via (t)`").
`Comon.tensorObj_comul`/`tensorObj_counit` are the allowed expandable inputs (PLAN §8.4); the
bimonoid law is the reconstructed R2 theorem `DiagramTests.Reproofs.R2.compatibility`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open DiagramTests.Reproofs (R2.compatibility)
open Diagram.Conventional (tensorμ_unfold)
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Reproofs.R6

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- `S(x y) ⋆ (x y) = ε`, in `Conv (A ⊗ A) A`: fold the bimonoid law, contract, split `ε`. -/
theorem mul_antipode₁ (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫
      (α_ A A (A ⊗ A)).hom ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫
      (α_ A A A).inv ▷ A ≫
      μ[A] ▷ A ▷ A ≫
      𝒮[A] ▷ A ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ μ[A] ≫
      μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  diagram_rw lhs [R2.compatibility A]  -- the shuffle `Δ ⊗ Δ ≫ β ≫ μ ⊗ μ` is `μ ≫ Δ`
  diagram_contract_antipode            -- `Δ ≫ 𝒮 ▷ A ≫ μ` is `ε ≫ η`
  diagram_rw lhs [BimonObj.mul_counit A]
  diagram_rw lhs [Comon.tensorObj_counit]
  diagram_close

/-- `(x y) ⋆ S(y) S(x) = ε`: regroup the multiplications, redraw the two crossings as one
crossing of `x₂` with `y` before `Δ y` (`via`, checked by `decide braided`: the forward hexagon
read backwards and naturality), contract `y₁ S(y₂)`, clear its unit, let the counit `ε y` absorb
the crossing, and contract `x₁ S(x₂)`. -/
theorem mul_antipode₂ (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫
      (α_ A A (A ⊗ A)).hom ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫
      (α_ A A A).inv ▷ A ≫
      μ[A] ▷ A ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ (β_ A A).hom ≫
      A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫
      A ◁ μ[A] ≫ μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  diagram conventional using HopfMonoid
    lhs apply (MonObj.mul_assoc_flip A)                    -- (x₁y₁ · S y₂) · S x₂
    lhs apply (MonObj.mul_assoc A) #1                      -- (x₁ · y₁ S y₂) · S x₂
    lhs via (Δ[A] ▷ A ⊗≫ A ◁ (β_ A A).hom ≫ A ◁ Δ[A] ▷ A ⊗≫  -- x₂ crosses y before Δ y
      A ◁ A ◁ 𝒮[A] ▷ A ≫ A ◁ A ◁ A ◁ 𝒮[A] ⊗≫ A ◁ μ[A] ▷ A ⊗≫ μ[A] ▷ A ≫ μ[A])
    lhs apply (HopfObj.antipode_right A)                   -- y₁ S y₂ = ε y · 1
    lhs apply (MonObj.mul_one A)                           -- x₁ · 1 = x₁
    lhs via (Δ[A] ▷ A ⊗≫ A ◁ A ◁ ε[A] ⊗≫ A ◁ 𝒮[A] ≫ μ[A])  -- ε y absorbs the crossing
    lhs apply (HopfObj.antipode_right A)                   -- x₁ S x₂ = ε x · 1
    close                                                  -- the two counits commute

/-- `μ ≫ 𝒮 = (𝒮 ⊗ 𝒮) ≫ β ≫ μ`: both sides are the convolution inverse of `μ`. -/
theorem mul_antipode (A : C) [HopfObj A] :
    μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ _ _).hom ≫ μ[A] := by
  diagram_convolution around μ[A]
  all_goals
    diagram_rw lhs [Comon.tensorObj_comul]
    diagram_rw lhs [tensorμ_unfold]
    diagram_rw rhs [Comon.tensorObj_counit]
  case left => diagram_exact mul_antipode₁ A
  case right =>
    diagram_rw lhs [BraidedCategory.braiding_naturality]   -- 𝒮 ⊗ 𝒮 up through the crossing
    diagram_exact mul_antipode₂ A

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode₁ CategoryTheory.HopfObj.mul_antipode₁

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode₂ CategoryTheory.HopfObj.mul_antipode₂

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode CategoryTheory.HopfObj.mul_antipode

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode₁ [CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode, CategoryTheory.HopfObj.antipode_antipode, DiagramTests.MathlibProofs.R6]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode₂ [CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode, CategoryTheory.HopfObj.antipode_antipode, DiagramTests.MathlibProofs.R6]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode [CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode, CategoryTheory.HopfObj.antipode_antipode, DiagramTests.MathlibProofs.R6]

/-- info: 'Diagram.Reproofs.R6.mul_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_antipode

end Diagram.Reproofs.R6
