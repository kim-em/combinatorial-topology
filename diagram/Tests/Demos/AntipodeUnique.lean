module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Braided
public import Diagram.Tactic.Convolution
public import Diagram.Tactic.Template.Mathlib
import Tests.MathlibProofs.DerivedAntipodeUnique
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# Antipode uniqueness judging demo (PLAN §8.4, "Antipode uniqueness")

Baseline `Tests/MathlibProofs/DerivedAntipodeUnique.lean` (`Conv` from
`Mathlib/CategoryTheory/Monoidal/Conv.lean:31–65`, Kim Morrison #13313, David Loeffler #47012,
Yaël Dillies #28406); layer-tactic re-proof: `Tests/Reproofs/DerivedAntipodeUnique.lean`.  A
single `[BimonObj A]`, a left antipode equation for `S` and a right one for `T`; no chosen
antipode.

`S = S ⋆ (1 ⋆ T) = (S ⋆ 1) ⋆ T = T`, drawn: insert a counit and a unit next to `S`, replace the
pair `ε ≫ η` by `1 ⋆ T` using the hypothesis `hT`, regroup by coassociativity and associativity,
contract `S ⋆ 1` using the hypothesis `hS`, and remove the counit and the unit.  The convolution
form unfolds `Conv.mk` and uses the raw form.

The two insertions are the steps outside the block: a conventional block has no step that
inserts a rule whose source has no layers (`apply ← (ComonObj.comul_counit A)` is refused with
`select/no-match`, "has no non-structural layers").  They are `diagram_insert`, placed by the
named pattern `S`, with no layer number.  Every block step names its law or hypothesis.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Demos.AntipodeUnique

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

theorem antipode_unique {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Δ[A] ≫ S ▷ A ≫ μ[A] = ε[A] ≫ η[A]) (hT : Δ[A] ≫ A ◁ T ≫ μ[A] = ε[A] ≫ η[A]) :
    S = T := by
  diagram_insert lhs [← ComonObj.comul_counit A] above S  -- Δ ≫ A ◁ ε ≫ S
  diagram_insert lhs [← MonObj.mul_one A] below S         -- … ≫ A ◁ η ≫ μ
  diagram conventional using Bimonoid
    lhs apply ← hT                                        -- ε ≫ η is 1 ⋆ T
    lhs apply (ComonObj.comul_assoc A)
    lhs apply (MonObj.mul_assoc_flip A)
    lhs apply hS                                          -- S ⋆ 1 is ε ≫ η
    lhs apply (ComonObj.counit_comul A)
    lhs apply (MonObj.one_mul A)
    close

theorem antipode_unique_conv {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Conv.mk S * Conv.mk (𝟙 A) = 1) (hT : Conv.mk (𝟙 A) * Conv.mk T = 1) : S = T := by
  rw [Diagram.Conventional.conv_mul_eq_one_iff] at hS hT
  refine antipode_unique S T ?_ ?_
  · diagram conventional using Bimonoid
      lhs apply hS
      close
  · diagram conventional using Bimonoid
      lhs apply hT
      close

/-! ## Checks: the same statements and audits as the re-proof -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_unique DiagramTests.MathlibProofs.DerivedAntipodeUnique.antipode_unique

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_unique_conv DiagramTests.MathlibProofs.DerivedAntipodeUnique.antipode_unique_conv

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_unique [CategoryTheory.HopfObj, CategoryTheory.Hopf,
  DiagramTests.MathlibProofs.DerivedAntipodeUnique, Diagram.Reproofs.DerivedAntipodeUnique]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_unique_conv [CategoryTheory.HopfObj, CategoryTheory.Hopf,
  DiagramTests.MathlibProofs.DerivedAntipodeUnique, Diagram.Reproofs.DerivedAntipodeUnique]

/-- info: 'Diagram.Demos.AntipodeUnique.antipode_unique_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms antipode_unique_conv

/-! ## Negative test: a selection that cuts a dependency is refused

Before regrouping, `Δ ≫ S ▷ A ≫ μ` appears only with the inner `1 ⋆ T` interleaved, and that
cannot be moved out of the way (it consumes an output of the outer `Δ` and feeds the outer `μ`). -/

example {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Δ[A] ≫ S ▷ A ≫ μ[A] = ε[A] ≫ η[A]) (hT : Δ[A] ≫ A ◁ T ≫ μ[A] = ε[A] ≫ η[A]) :
    S = T := by
  diagram_insert lhs [← ComonObj.comul_counit A] above S
  diagram_insert lhs [← MonObj.mul_one A] below S
  fail_if_success
    diagram conventional using Bimonoid
      lhs apply ← hT
      lhs apply hS
      close
  diagram conventional using Bimonoid
    lhs apply ← hT
    lhs apply (ComonObj.comul_assoc A)
    lhs apply (MonObj.mul_assoc_flip A)
    lhs apply hS
    lhs apply (ComonObj.counit_comul A)
    lhs apply (MonObj.one_mul A)
    close

end Diagram.Demos.AntipodeUnique
