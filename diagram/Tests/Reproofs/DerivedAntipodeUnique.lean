import Diagram.Tactic.Select
import Diagram.Tactic.Convolution
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Tests.MathlibProofs.DerivedAntipodeUnique

/-!
# Derived test: uniqueness of antipodes, by hypothesis-driven diagram edits

PLAN §8.4 "Antipode uniqueness"; baseline `Tests/MathlibProofs/DerivedAntipodeUnique.lean`
(`Conv` from `Mathlib/CategoryTheory/Monoidal/Conv.lean:31–65`, Kim Morrison #13313, David
Loeffler #47012, Yaël Dillies #28406).  A single `[BimonObj A]`; no chosen antipode.

The raw proof is `S = S ⋆ (1 ⋆ T) = (S ⋆ 1) ⋆ T = T` drawn as a string diagram: insert a
counit/unit pair next to `S`, replace it by `1 ⋆ T` using the hypothesis `hT`, regroup by
(co)associativity, contract `S ⋆ 1` using the hypothesis `hS`, and remove the unit and counit.
The convolution form unfolds `Conv.mk` and reuses the raw proof.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

universe v₁ u₁

namespace Diagram.Reproofs.DerivedAntipodeUnique

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- Uniqueness from the raw antipode equations (the `HopfObj` field shapes). -/
theorem antipode_unique {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Δ[A] ≫ S ▷ A ≫ μ[A] = ε[A] ≫ η[A]) (hT : Δ[A] ≫ A ◁ T ≫ μ[A] = ε[A] ≫ η[A]) :
    S = T := by
  diagram_insert lhs [← ComonObj.comul_counit A] at 0 wire 0  -- Δ ≫ A ◁ ε ≫ S
  diagram_insert lhs [← MonObj.mul_one A] at 3 wire 0         -- … ≫ A ◁ η ≫ μ
  diagram_rw lhs [← hT]                                  -- ε ≫ η = 1 ⋆ T
  diagram_rw lhs [ComonObj.comul_assoc A]
  diagram_rw lhs [MonObj.mul_assoc_flip A]
  diagram_rw lhs [hS]                                    -- S ⋆ 1 = ε ≫ η
  diagram_rw lhs [ComonObj.counit_comul A]
  diagram_rw lhs [MonObj.one_mul A]
  diagram_close

/-- Uniqueness in the convolution monoid. -/
theorem antipode_unique_conv {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Conv.mk S * Conv.mk (𝟙 A) = 1) (hT : Conv.mk (𝟙 A) * Conv.mk T = 1) : S = T := by
  rw [Diagram.Conventional.conv_mul_eq_one_iff] at hS hT
  exact antipode_unique S T (by diagram_exact hS) (by diagram_exact hT)

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_unique DiagramTests.MathlibProofs.DerivedAntipodeUnique.antipode_unique

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_unique_conv DiagramTests.MathlibProofs.DerivedAntipodeUnique.antipode_unique_conv

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_unique [CategoryTheory.HopfObj, CategoryTheory.Hopf, DiagramTests.MathlibProofs.DerivedAntipodeUnique]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_unique_conv [CategoryTheory.HopfObj, CategoryTheory.Hopf, DiagramTests.MathlibProofs.DerivedAntipodeUnique]

/-- info: 'Diagram.Reproofs.DerivedAntipodeUnique.antipode_unique_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms antipode_unique_conv

/-! ## Negative test: a selection that cuts a dependency is refused

Before regrouping, `Δ ≫ S ▷ A ≫ μ` appears only with the inner `1 ⋆ T` interleaved, and that
cannot be moved out of the way (it consumes an output of the outer `Δ` and feeds the outer `μ`). -/

example {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Δ[A] ≫ S ▷ A ≫ μ[A] = ε[A] ≫ η[A]) (hT : Δ[A] ≫ A ◁ T ≫ μ[A] = ε[A] ≫ η[A]) :
    S = T := by
  diagram_insert lhs [← ComonObj.comul_counit A] at 0 wire 0
  diagram_insert lhs [← MonObj.mul_one A] at 3 wire 0
  diagram_rw lhs [← hT]
  fail_if_success diagram_rw lhs [hS]
  diagram_rw lhs [ComonObj.comul_assoc A]
  diagram_rw lhs [MonObj.mul_assoc_flip A]
  diagram_rw lhs [hS]
  diagram_rw lhs [ComonObj.counit_comul A]
  diagram_rw lhs [MonObj.one_mul A]
  diagram_close

end Diagram.Reproofs.DerivedAntipodeUnique
