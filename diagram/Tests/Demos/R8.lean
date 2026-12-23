module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Convolution
public import Diagram.Tactic.Template.Mathlib
public import Tests.Demos.R6
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R8 judging demo: `HopfObj.antipode_antipode` as a script

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:433–447` (plan pin 436–450), Kim Morrison
(#13317), David Loeffler (#47012), Yuma Mizuno (#24646), Yaël Dillies (#29641).  Baseline:
`Tests/MathlibProofs/R8AntipodeAntipode.lean`; layer-tactic re-proof:
`Tests/Reproofs/R8AntipodeAntipode.lean`.

PLAN §8.4 R8: both sides are convolution inverses of `𝒮`.  In the left branch the local
commutativity hypothesis `comm` inserts a crossing before `μ` (the commutativity move), the
reconstructed R6 theorem `Diagram.Demos.R6.mul_antipode` folds `(𝒮 ⊗ 𝒮) ≫ β ≫ μ` into `μ ≫ 𝒮`,
and the antipode law and `𝒮 ≫ η = η` finish.  The right branch is the left antipode law.
Without the hypothesis the commutativity move disappears and the script fails at the R6 fold
(the negative control at the end).  Every step names its law or hypothesis.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Demos.R8

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

theorem antipode_antipode (A : C) [HopfObj A] (comm : (β_ _ _).hom ≫ μ[A] = μ[A]) :
    𝒮[A] ≫ 𝒮[A] = 𝟙 A := by
  diagram_convolution around 𝒮[A]
  case left =>                                    -- Δ ≫ (𝒮 ≫ 𝒮) ▷ A ≫ A ◁ 𝒮 ≫ μ
    diagram conventional using HopfMonoid
      lhs apply ← comm                            -- the commutativity move: μ is β ≫ μ
      lhs apply ← (R6.mul_antipode A)             -- (𝒮 ⊗ 𝒮) ≫ β ≫ μ is μ ≫ 𝒮
      lhs apply (HopfObj.antipode_left A)         -- Δ ≫ 𝒮 ▷ A ≫ μ is ε ≫ η
      lhs apply (HopfObj.one_antipode A)          -- η ≫ 𝒮 is η
      close
  case right =>                                   -- Δ ≫ 𝒮 ▷ A ≫ A ◁ 𝟙 ≫ μ
    diagram conventional using HopfMonoid
      lhs apply (HopfObj.antipode_left A)
      close

/-! ## Checks: the same statement and audit as the re-proof -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_antipode CategoryTheory.HopfObj.antipode_antipode

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_antipode [CategoryTheory.HopfObj.antipode_antipode,
  CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂,
  CategoryTheory.HopfObj.mul_antipode, DiagramTests.MathlibProofs.R8,
  DiagramTests.MathlibProofs.R6, Diagram.Reproofs.R8, Diagram.Reproofs.R6]

/-- info: 'Diagram.Demos.R8.antipode_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms antipode_antipode

/-! ## Negative control (PLAN §8.4 R8)

Without the commutativity hypothesis the commutativity move disappears, and the script fails
exactly at the next step: there is no crossing before `μ` to fold. -/

/--
error: diagram [select/no-match]: no occurrence of the target of (R6.mul_antipode A) on lhs
diagram: no occurrence of
  (𝒮 ⊗ₘ 𝒮) ≫ (β_ A A).hom ≫ μ
that can be exposed by exchanges of independent layers
-/
#guard_msgs in
example (A : C) [HopfObj A] : 𝒮[A] ≫ 𝒮[A] = 𝟙 A := by
  diagram_convolution around 𝒮[A]
  case left =>
    diagram conventional using HopfMonoid
      lhs apply ← (R6.mul_antipode A)
      lhs apply (HopfObj.antipode_left A)
      lhs apply (HopfObj.one_antipode A)
      close
  case right =>
    diagram conventional using HopfMonoid
      lhs apply (HopfObj.antipode_left A)
      close

end Diagram.Demos.R8
