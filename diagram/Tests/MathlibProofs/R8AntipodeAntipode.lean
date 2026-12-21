/-
R8 (M2): `HopfObj.antipode_antipode` (PLAN.md §8.4).

Baseline copied from Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`,
lines 433–447 at revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0
(lines 436–450 at the plan pin 59eeb892af; the only drift is three removed `set_option` lines).
File header: Copyright (c) 2024 Lean FRO LLC; Authors: Kim Morrison.
Line blame of the range: Kim Morrison (Hopf monoids, #13317, a7e0ad18e89), David Loeffler (#47012),
Yuma Mizuno (#24646), Yaël Dillies (#29641).
Released under Apache 2.0 license as described in Mathlib's LICENSE.

The reference to `mul_antipode` is redirected to the local R6 copy.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Conv
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
public import Tests.MathlibProofs.R6MulAntipode

@[expose] public section

universe v₁ u₁

namespace DiagramTests.MathlibProofs.R8

open CategoryTheory MonoidalCategory HopfObj
open scoped MonObj ComonObj HopfObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

-- Mathlib Hopf_.lean:433–447
/--
In a commutative Hopf algebra, the antipode squares to the identity.
-/
theorem antipode_antipode (A : C) [HopfObj A] (comm : (β_ _ _).hom ≫ μ[A] = μ[A]) :
    𝒮[A] ≫ 𝒮[A] = 𝟙 A := by
  -- Again, it is a "left inverse equals right inverse" argument in the convolution monoid.
  suffices h : Conv.mk (𝒮[A] ≫ 𝒮[A]) = Conv.mk (𝟙 A) from congr(Conv.hom $h)
  apply left_inv_eq_right_inv (a := .mk 𝒮[A]) <;>
    ext <;> simp only [Conv.mul_hom, Conv.one_hom]
  · -- Unfold the algebra structure in the convolution monoid,
    -- then `simp?`.
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comm, ← tensorHom_def_assoc, ← DiagramTests.MathlibProofs.R6.mul_antipode]
    simp
  · simp

/-! Statement checks against the Mathlib declarations. -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_antipode CategoryTheory.HopfObj.antipode_antipode

example (A : C) [HopfObj A] (comm : (β_ _ _).hom ≫ μ[A] = μ[A]) : 𝒮[A] ≫ 𝒮[A] = 𝟙 A :=
  CategoryTheory.HopfObj.antipode_antipode A comm

-- Negative control (PLAN.md §8.4 R8): with the commutativity hypothesis removed, the baseline
-- script (minus the `← comm` rewrite) fails exactly at the step that needed it.
/--
error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  (𝒮 ⊗ₘ 𝒮) ≫ (β_ ?A ?A).hom ≫ μ
in the target expression
  Δ ≫ 𝒮 ▷ A ≫ (𝒮 ⊗ₘ 𝒮) ≫ μ = ε ≫ η

case hba
C : Type u₁
inst✝³ : Category.{v₁, u₁} C
inst✝² : MonoidalCategory C
inst✝¹ : BraidedCategory C
A : C
inst✝ : HopfObj A
⊢ Δ ≫ 𝒮 ▷ A ≫ (𝒮 ⊗ₘ 𝒮) ≫ μ = ε ≫ η
-/
#guard_msgs in
example (A : C) [HopfObj A] : 𝒮[A] ≫ 𝒮[A] = 𝟙 A := by
  suffices h : Conv.mk (𝒮[A] ≫ 𝒮[A]) = Conv.mk (𝟙 A) from congr(Conv.hom $h)
  apply left_inv_eq_right_inv (a := .mk 𝒮[A]) <;>
    ext <;> simp only [Conv.mul_hom, Conv.one_hom]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [← tensorHom_def_assoc, ← DiagramTests.MathlibProofs.R6.mul_antipode]
    simp
  · simp


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `HopfObj.antipode_antipode`, `HopfObj.mul_antipode₁`, `HopfObj.mul_antipode₂`, `HopfObj.mul_antipode`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_antipode [CategoryTheory.HopfObj.antipode_antipode, CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode]

end DiagramTests.MathlibProofs.R8

end
