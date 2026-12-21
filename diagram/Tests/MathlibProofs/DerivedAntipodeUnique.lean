/-
Derived antipode uniqueness test (PLAN.md §8.4, "Antipode uniqueness").

Mathlib (at 3b556f815b81, as at the plan pin) has no standalone `HopfObj.antipode_unique`;
`Hopf_.lean` uses `left_inv_eq_right_inv` inline. The statement here is constructed from the
plan: a single `[BimonObj A]`, `S T : A ⟶ A`, a left antipode equation for `S` and a right one for
`T`, packaged in the convolution monoid of `Mathlib/CategoryTheory/Monoidal/Conv.lean` (lines
31–65 at our pin; 34–68 at the plan pin, where the plan's 34–65 stops before the final `simp`
of `mul_assoc`). Conv.lean: Copyright (c) 2024 Lean FRO LLC; Authors: Kim Morrison; line blame
Kim Morrison (#13313, 40b32a68892), David Loeffler (#47012), Yaël Dillies (#28406).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Conv

import Tests.MathlibProofs.Audit

@[expose] public section

universe v₁ u₁

namespace DiagramTests.MathlibProofs.DerivedAntipodeUnique

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- Uniqueness in the convolution monoid. -/
theorem antipode_unique_conv {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Conv.mk S * Conv.mk (𝟙 A) = 1) (hT : Conv.mk (𝟙 A) * Conv.mk T = 1) : S = T :=
  congr(Conv.hom $(left_inv_eq_right_inv hS hT))

/-- Uniqueness from the raw antipode equations (the `HopfObj` field shapes). -/
theorem antipode_unique {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Δ[A] ≫ S ▷ A ≫ μ[A] = ε[A] ≫ η[A]) (hT : Δ[A] ≫ A ◁ T ≫ μ[A] = ε[A] ≫ η[A]) :
    S = T := by
  apply antipode_unique_conv
  · ext; simpa using hS
  · ext; simpa using hT

/-- The hypotheses have exactly the shape of the `HopfObj` fields. -/
example {A : C} [HopfObj A] : HopfObj.antipode (X := A) = HopfObj.antipode (X := A) :=
  antipode_unique _ _ (HopfObj.antipode_left A) (HopfObj.antipode_right A)


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `HopfObj`, `Hopf`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_unique_conv [CategoryTheory.HopfObj, CategoryTheory.Hopf]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_unique [CategoryTheory.HopfObj, CategoryTheory.Hopf]

end DiagramTests.MathlibProofs.DerivedAntipodeUnique

end
