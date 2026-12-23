module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Convolution
public import Diagram.Tactic.Template.Mathlib
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R3 judging demo: `HopfObj.hom_antipode` as a readable script

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:84–114` (plan pin 87–117), Kim Morrison
(#13317), Yaël Dillies (#29660), David Loeffler (#47012), Yuma Mizuno (#24646).  Baseline:
`Tests/MathlibProofs/R3HomAntipode.lean`; layer-tactic re-proof: `Tests/Reproofs/R3HomAntipode.lean`.

PLAN §8.4 R3: convolution with `f`.  In the left branch slide `f` through `Δ`, eliminate by the
left antipode law, then preserve `ε`.  In the right branch slide `f` through `μ`, use the right
law, then preserve `η`.

The script is the interface example of PLAN §8.4 for R3: one block whose step `convolution
inverses around f` splits the goal into the two convolution branches, `case left` and `case
right` (`docs/Syntax.md`, "Block commands").  No step names a layer: every `apply` and `fold` is
pattern-directed, so the elaborator finds the unique occurrence of the rule's source (its target,
for `fold`) and exposes it by proved interchanges (the selection under whiskering of §8.4).  Each
rule is the Mathlib theorem in its own direction; `fold r` rewrites by `r` from right to left.
The sketch's header `using HopfMonoid A, HopfMonoid B` is `using HopfMonoid`: a block names one
template, whose laws are instantiated by unification.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Demos.R3

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

theorem hom_antipode {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  diagram conventional using HopfMonoid
    convolution inverses around f
    case left =>                                    -- Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η
      lhs fold (IsComonHom.hom_comul f)             -- f ≫ Δ ≫ 𝒮 ▷ B ≫ μ
      lhs apply (HopfObj.antipode_left B)           -- f ≫ ε ≫ η
      lhs apply (IsComonHom.hom_counit f)           -- ε ≫ η
      close
    case right =>                                   -- Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η
      lhs fold (IsMonHom.mul_hom f)                 -- Δ ≫ A ◁ 𝒮 ≫ μ ≫ f
      lhs apply (HopfObj.antipode_right A)          -- ε ≫ η ≫ f
      lhs apply (IsMonHom.one_hom f)                -- ε ≫ η
      close

/-! ## Checks: the same statement and the same audit as the re-proof -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement hom_antipode CategoryTheory.HopfObj.hom_antipode

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden hom_antipode [CategoryTheory.HopfObj.hom_antipode, DiagramTests.MathlibProofs.R3,
  Diagram.Reproofs.R3]

/-- info: 'Diagram.Demos.R3.hom_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hom_antipode

end Diagram.Demos.R3
