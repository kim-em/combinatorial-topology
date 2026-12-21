module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Template.Mathlib
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R2 judging demo: `Bimon.one_comul`, `Bimon.mul_counit`, `Bimon.compatibility` as scripts

Mathlib `Mathlib/CategoryTheory/Monoidal/Bimon_.lean:279–298` (plan pin 282–301), Kim Morrison
(#13317), Yaël Dillies (#28406), Yuma Mizuno (#24646), Robin Carlier (#25922).  Baseline:
`Tests/MathlibProofs/R2BimonCompatibility.lean`; layer-tactic re-proof:
`Tests/Reproofs/R2BimonCompatibility.lean`.

PLAN §8.4 R2: derive the three statements from the class laws.  In `compatibility`, select the
middle crossing of the four-strand shuffle (the pattern `(β_ M M).hom`), fold it into
`tensorμ M M M M`, and fold the five layers into `μ ≫ Δ` by `BimonObj.mul_comul`, keeping the
ordered leaves.  Only the frozen grammar of `docs/Syntax.md` §1 is used, with no layer numbers.

The readable scripts of R6 and R7 (`Tests.Demos.R6`, `Tests.Demos.R7`) use these theorems as the
reconstructed bimonoid law.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open Diagram.Templates
open Diagram.Conventional (tensorμ_unfold)

universe v₁ u₁

namespace Diagram.Demos.R2

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

@[reassoc]
theorem one_comul (M : C) [BimonObj M] :
    η[M] ≫ Δ[M] = (λ_ _).inv ≫ (η[M] ⊗ₘ η[M]) := by
  diagram conventional using Bimonoid
    lhs apply (BimonObj.one_comul M)            -- η[M ⊗ M]
    lhs apply (MonObj.tensorObj.one_def)        -- η, η
    close

@[reassoc]
theorem mul_counit (M : C) [BimonObj M] :
    μ[M] ≫ ε[M] = (ε[M] ⊗ₘ ε[M]) ≫ (λ_ _).hom := by
  diagram conventional using Bimonoid
    lhs apply (BimonObj.mul_counit M)           -- ε[M ⊗ M]
    lhs apply (Comon.tensorObj_counit)          -- ε, ε
    close

/-- Compatibility of the monoid and comonoid structures, in terms of morphisms in `C`. -/
@[reassoc]
theorem compatibility (M : C) [BimonObj M] :
    (Δ[M] ⊗ₘ Δ[M]) ≫
      (α_ _ _ (M ⊗ M)).hom ≫ M ◁ (α_ _ _ _).inv ≫
      M ◁ (β_ M M).hom ▷ M ≫
      M ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      (μ[M] ⊗ₘ μ[M]) =
    μ[M] ≫ Δ[M] := by
  diagram conventional using Bimonoid           -- Δ, Δ, β_MM (middle crossing), μ, μ
    lhs apply ← tensorμ_unfold at ((β_ M M).hom)  -- Δ, Δ, tensorμ M M M M, μ, μ
    lhs apply ← (BimonObj.mul_comul M)          -- μ, Δ
    close

/-! ## Checks: the same statements and audits as the re-proof -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement one_comul CategoryTheory.Bimon.one_comul

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_counit CategoryTheory.Bimon.mul_counit

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement compatibility CategoryTheory.Bimon.compatibility

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement compatibility_assoc CategoryTheory.Bimon.compatibility_assoc

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_comul [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit,
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_counit [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit,
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden compatibility [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit,
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden compatibility_assoc [CategoryTheory.Bimon.one_comul,
  CategoryTheory.Bimon.mul_counit, CategoryTheory.Bimon.compatibility,
  DiagramTests.MathlibProofs.R2, DiagramTests.Reproofs.R2]

/-- info: 'Diagram.Demos.R2.compatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatibility

end Diagram.Demos.R2
