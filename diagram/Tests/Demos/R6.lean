module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Convolution
public import Diagram.Tactic.Template.Mathlib
public import Tests.Demos.R2
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R6 judging demo: `HopfObj.mul_antipode₁`, `mul_antipode₂`, `mul_antipode` as scripts

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:272–431` (plan pin 275–434), Kim Morrison
(#13317), Yuma Mizuno (#24646, #26705, #16852), Robin Carlier (#25922), David Loeffler (#47012),
Yaël Dillies (#28406, #29660, #29641), Ruben Van de Velde (#20154), Joël Riou (#17904).
Baseline: `Tests/MathlibProofs/R6MulAntipode.lean`; layer-tactic re-proof:
`Tests/Reproofs/R6MulAntipode.lean`.

PLAN §8.4 R6: in `Conv (A ⊗ A) A` around `μ`, use the reconstructed R2 law
(`Diagram.Demos.R2.compatibility`), associativity, the forward hexagon and the antipode laws, and
expose the order in `μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ A A).hom ≫ μ[A]`.  Every `apply` names
its law; the occurrence is found under whiskers and exposed by proved interchanges.  The one
tie-break is `#1` in the associativity step: `μ ▷ A ≫ μ` occurs at layers `{4, 8}` (exposable by
interchanges) and at `8..9`, and the first is meant.

Strands: the inputs are `x ⊗ y`, `Δ x = x₁ ⊗ x₂`, `Δ y = y₁ ⊗ y₂`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates
open Diagram.Demos (R2.compatibility R2.mul_counit)
open Diagram.Conventional (tensorμ_unfold)

universe v₁ u₁

namespace Diagram.Demos.R6

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- `S(x y) ⋆ (x y) = ε`: fold the bimonoid law, contract, split `ε`. -/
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
  diagram conventional using HopfMonoid
    lhs apply (R2.compatibility A)                -- the shuffle is `μ ≫ Δ`
    lhs apply (HopfObj.antipode_left A)           -- `Δ ≫ 𝒮 ▷ A ≫ μ` is `ε ≫ η`
    lhs apply (R2.mul_counit A)                   -- `μ ≫ ε` is `ε ⊗ ε`
    close

/-- `(x y) ⋆ S(y) S(x) = ε`. -/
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
    lhs apply ← (BraidedCategory.hexagon_forward A A A)    -- x₂ crosses y₁ ⊗ y₂ at once
    lhs apply (BraidedCategory.braiding_naturality_right)  -- … so x₂ crosses y before Δ
    lhs apply (HopfObj.antipode_right A)                   -- y₁ S y₂ = ε y · 1
    lhs apply (MonObj.mul_one A)                           -- x₁ · 1 = x₁
    lhs apply ← (BraidedCategory.braiding_naturality_right)  -- ε y before the crossing
    lhs apply braiding_tensorUnit_right                    -- crossing the unit is trivial
    lhs apply (HopfObj.antipode_right A)                   -- x₁ S x₂ = ε x · 1
    close                                                  -- the two counits commute

/-- `μ ≫ 𝒮 = (𝒮 ⊗ 𝒮) ≫ β ≫ μ`: both sides are the convolution inverse of `μ` in
`Conv (A ⊗ A) A`. -/
theorem mul_antipode (A : C) [HopfObj A] :
    μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ _ _).hom ≫ μ[A] := by
  diagram_convolution around μ[A]
  case left =>                                    -- 𝒮 ⋆ μ = 1
    diagram conventional using HopfMonoid
      lhs apply (Comon.tensorObj_comul)           -- Δ[A ⊗ A] is (Δ ⊗ Δ) ≫ tensorμ
      lhs apply tensorμ_unfold                    -- … with its middle crossing
      rhs apply (Comon.tensorObj_counit)          -- ε[A ⊗ A] is ε ⊗ ε
      lhs apply (mul_antipode₁ A)
      close
  case right =>                                   -- μ ⋆ (𝒮 ⊗ 𝒮 ≫ β ≫ μ) = 1
    diagram conventional using HopfMonoid
      lhs apply (Comon.tensorObj_comul)
      lhs apply tensorμ_unfold
      rhs apply (Comon.tensorObj_counit)
      lhs apply (BraidedCategory.braiding_naturality)  -- 𝒮 ⊗ 𝒮 up through the crossing
      lhs apply (mul_antipode₂ A)
      close

/-! ## Checks: the same statements and audits as the re-proof -/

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
#audit_forbidden mul_antipode₁ [CategoryTheory.HopfObj.mul_antipode₁,
  CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode,
  CategoryTheory.HopfObj.antipode_antipode, CategoryTheory.Bimon.compatibility,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R6, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R6, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode₂ [CategoryTheory.HopfObj.mul_antipode₁,
  CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode,
  CategoryTheory.HopfObj.antipode_antipode, CategoryTheory.Bimon.compatibility,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R6, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R6, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode [CategoryTheory.HopfObj.mul_antipode₁,
  CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode,
  CategoryTheory.HopfObj.antipode_antipode, CategoryTheory.Bimon.compatibility,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R6, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R6, DiagramTests.Reproofs.R2]

/-- info: 'Diagram.Demos.R6.mul_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_antipode

/-! ## Invalid edits: the antipode port and the occurrence are checked

`y₁ S y₂` has the antipode on the right port, so only `antipode_right` contracts it; and `#2`
names the other occurrence of `μ ▷ A ≫ μ`, which undoes the first move.  Each wrong script is
rejected and leaves the goal unchanged. -/

example (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫ (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv ≫ A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫ (α_ A A A).inv ▷ A ≫ μ[A] ▷ A ▷ A ≫ (α_ A A A).hom ≫
      A ◁ (β_ A A).hom ≫ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫ A ◁ μ[A] ≫ μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  fail_if_success
    diagram conventional using HopfMonoid
      lhs apply (MonObj.mul_assoc_flip A)
      lhs apply (MonObj.mul_assoc A) #1
      lhs apply ← (BraidedCategory.hexagon_forward A A A)
      lhs apply (BraidedCategory.braiding_naturality_right)
      lhs apply (HopfObj.antipode_left A)
      close
  fail_if_success
    diagram conventional using HopfMonoid
      lhs apply (MonObj.mul_assoc_flip A)
      lhs apply (MonObj.mul_assoc A) #2
      lhs apply ← (BraidedCategory.hexagon_forward A A A)
      close
  exact mul_antipode₂ A

end Diagram.Demos.R6
