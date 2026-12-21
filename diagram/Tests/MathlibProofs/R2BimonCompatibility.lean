/-
R2 (M1): `Bimon.one_comul`, `Bimon.mul_counit`, `Bimon.compatibility` (PLAN.md §8.4).

Baseline copied from Mathlib `Mathlib/CategoryTheory/Monoidal/Bimon_.lean`,
lines 279–298 at revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0
(lines 282–301 at the plan pin 59eeb892af; plan cites 284–301, which omits the
`attribute [local simp]` and `@[reassoc]` lines).
File header: Copyright (c) 2024 Lean FRO LLC; Authors: Kim Morrison.
Line blame of the range: Kim Morrison (Hopf monoids, #13317, a7e0ad18e89), Yaël Dillies (#28406),
Yuma Mizuno (#24646), Robin Carlier (#25922).
Released under Apache 2.0 license as described in Mathlib's LICENSE.

The re-proof must derive these from the `BimonObj` class laws (`BimonObj.mul_comul`,
`BimonObj.one_comul`, `BimonObj.mul_counit`) and the definition of `tensorμ`.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimon_
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

set_option backward.defeqAttrib.useBackward true

@[expose] public section

universe v₁ u₁

namespace DiagramTests.MathlibProofs.R2

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

-- Mathlib Bimon_.lean:279–283 (the `@[reassoc]` attribute is dropped here).
attribute [local simp] MonObj.tensorObj.one_def in
theorem one_comul (M : C) [BimonObj M] :
    η[M] ≫ Δ[M] = (λ_ _).inv ≫ (η[M] ⊗ₘ η[M]) := by
  simp

-- Mathlib Bimon_.lean:285–288
theorem mul_counit (M : C) [BimonObj M] :
    μ[M] ≫ ε[M] = (ε[M] ⊗ₘ ε[M]) ≫ (λ_ _).hom := by
  simp

-- Mathlib Bimon_.lean:290–298 (the `@[reassoc (attr := simp)]` attribute is dropped here).
/-- Compatibility of the monoid and comonoid structures, in terms of morphisms in `C`. -/
theorem compatibility (M : C) [BimonObj M] :
    (Δ[M] ⊗ₘ Δ[M]) ≫
      (α_ _ _ (M ⊗ M)).hom ≫ M ◁ (α_ _ _ _).inv ≫
      M ◁ (β_ M M).hom ▷ M ≫
      M ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      (μ[M] ⊗ₘ μ[M]) =
    μ[M] ≫ Δ[M] := by
  simp only [BimonObj.mul_comul, tensorμ, Category.assoc]

/-! Statement checks against the Mathlib declarations. -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement one_comul CategoryTheory.Bimon.one_comul

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_counit CategoryTheory.Bimon.mul_counit

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement compatibility CategoryTheory.Bimon.compatibility

example (M : C) [BimonObj M] : η[M] ≫ Δ[M] = (λ_ _).inv ≫ (η[M] ⊗ₘ η[M]) :=
  CategoryTheory.Bimon.one_comul M

example (M : C) [BimonObj M] : μ[M] ≫ ε[M] = (ε[M] ⊗ₘ ε[M]) ≫ (λ_ _).hom :=
  CategoryTheory.Bimon.mul_counit M


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `Bimon.one_comul`, `Bimon.mul_counit`, `Bimon.compatibility`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_comul [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit, CategoryTheory.Bimon.compatibility]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_counit [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit, CategoryTheory.Bimon.compatibility]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden compatibility [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit, CategoryTheory.Bimon.compatibility]

end DiagramTests.MathlibProofs.R2

end
