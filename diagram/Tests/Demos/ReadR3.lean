/-
Reading copy for the judging demo (PLAN §11.1 item 1, Tests/Demos/README.md): the Mathlib proofs
of `Tests/MathlibProofs/R3HomAntipode.lean`, verbatim, with the proof reader panel switched on. Not a module: the
widget panel instance needs the widget's (meta) declarations.
Do not edit the proofs; the edit demos are in `Tests/Demos/EditR3.lean`.

Original header:

R3 (M1): `HopfObj.hom_antipode` (PLAN.md §8.4).

Baseline copied from Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`,
lines 84–114 at revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0
(lines 87–117 at the plan pin 59eeb892af; the only drift is three removed `set_option` lines).
File header: Copyright (c) 2024 Lean FRO LLC; Authors: Kim Morrison.
Line blame of the range: Kim Morrison (Hopf monoids, #13317, a7e0ad18e89), Yaël Dillies (#29660),
David Loeffler (Conv as a one-field structure, #47012), Yuma Mizuno (#24646).
Released under Apache 2.0 license as described in Mathlib's LICENSE.
-/

import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Conv
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Diagram.Widget

section

-- The proof reader panel follows the cursor in every proof below (Tests/Demos/README.md).
show_panel_widgets [Diagram.Widget.DiagramReader]

universe v₁ u₁

namespace Diagram.Demos.ReadR3

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

open HopfObj in
-- Mathlib Hopf_.lean:84–114
/-- Morphisms of Hopf monoids intertwine the antipodes. -/
theorem hom_antipode {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  -- We show these elements are equal by exhibiting an element in the convolution algebra
  -- between `A` (as a comonoid) and `B` (as a monoid),
  -- such that the LHS is a left inverse, and the RHS is a right inverse.
  suffices h : Conv.mk (f ≫ 𝒮) = Conv.mk (𝒮 ≫ f) from congr(Conv.hom $h)
  apply left_inv_eq_right_inv (a := .mk f) <;>
    ext <;> simp only [Conv.mul_hom, Conv.one_hom]
  · simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 3 4 =>
      rw [← whisker_exchange]
    slice_lhs 2 3 =>
      rw [← tensorHom_def]
    slice_lhs 1 2 =>
      rw [← IsComonHom.hom_comul f]
    slice_lhs 2 4 =>
      rw [antipode_left]
    slice_lhs 1 2 =>
      rw [IsComonHom.hom_counit]
  · simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 2 3 =>
      rw [← whisker_exchange]
    slice_lhs 3 4 =>
      rw [← tensorHom_def]
    slice_lhs 3 4 =>
      rw [← IsMonHom.mul_hom]
    slice_lhs 1 3 =>
      rw [antipode_right]
    slice_lhs 2 3 =>
      rw [IsMonHom.one_hom]

/-! Statement checks against the Mathlib declarations. -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement hom_antipode CategoryTheory.HopfObj.hom_antipode

example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] : f ≫ 𝒮 = 𝒮 ≫ f :=
  CategoryTheory.HopfObj.hom_antipode f


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `HopfObj.hom_antipode`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden hom_antipode [CategoryTheory.HopfObj.hom_antipode]

/-- Audit control: a "proof" that invokes the original theorem. -/
theorem hom_antipode_cheat {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f :=
  CategoryTheory.HopfObj.hom_antipode f

/-- info: forbidden: CategoryTheory.HopfObj.hom_antipode via [] -/
#guard_msgs in
#audit_forbidden hom_antipode_cheat [CategoryTheory.HopfObj.hom_antipode]

end Diagram.Demos.ReadR3

end
