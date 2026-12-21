/-
R1 (M1): `braiding_leftUnitor_aux₂` and `braiding_leftUnitor` (PLAN.md §8.4).

Baseline copied from Mathlib `Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean`,
lines 278–297 at revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0
(lines 281–300 at the plan pin 59eeb892af; the only drift is three removed `set_option` lines).
File header: Copyright (c) 2020 Kim Morrison; Authors: Kim Morrison.
Line blame of the range: Scott Morrison (port, #4560, b265a524c4b), Yuma Mizuno (#10078, #10912,
#16852), grunweg (#13419), Kim Morrison (#20484), euprunin (#28114).
Released under Apache 2.0 license as described in Mathlib's LICENSE.

Allowed structural input: `braiding_leftUnitor_aux₁` (used from Mathlib).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

@[expose] public section

universe v₁ u₁

namespace DiagramTests.MathlibProofs.R1

open CategoryTheory Category MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

-- Mathlib Braided/Basic.lean:278–293
theorem braiding_leftUnitor_aux₂ (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C :=
  calc
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) =
      ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ ((λ_ X).hom ▷ 𝟙_ C) := by
      simp
    _ = ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ (α_ _ _ _).hom ≫ (_ ◁ (β_ X _).hom) ≫
          (_ ◁ (β_ X _).inv) ≫ (α_ _ _ _).inv ≫ ((λ_ X).hom ▷ 𝟙_ C) := by simp
    _ = (α_ _ _ _).hom ≫ (β_ _ _).hom ≫ (α_ _ _ _).hom ≫ (_ ◁ (β_ X _).inv) ≫ (α_ _ _ _).inv ≫
          ((λ_ X).hom ▷ 𝟙_ C) := by simp
    _ = (α_ _ _ _).hom ≫ (β_ _ _).hom ≫ ((λ_ _).hom ▷ X) ≫ (β_ X _).inv := by
      rw [braiding_leftUnitor_aux₁]
    _ = (α_ _ _ _).hom ≫ (_ ◁ (λ_ _).hom) ≫ (β_ _ _).hom ≫ (β_ X _).inv := by
      (slice_lhs 2 3 => rw [← BraidedCategory.braiding_naturality_right]); simp only [assoc]
    _ = (α_ _ _ _).hom ≫ (_ ◁ (λ_ _).hom) := by rw [Iso.hom_inv_id, comp_id]
    _ = (ρ_ X).hom ▷ 𝟙_ C := by rw [triangle]

-- Mathlib Braided/Basic.lean:295–297 (the `@[reassoc]` attribute is dropped here).
theorem braiding_leftUnitor (X : C) : (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom := by
  rw [← whiskerRight_iff, comp_whiskerRight, braiding_leftUnitor_aux₂]

/-! Statement checks against the Mathlib declarations. -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement braiding_leftUnitor_aux₂ CategoryTheory.braiding_leftUnitor_aux₂

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement braiding_leftUnitor CategoryTheory.braiding_leftUnitor

-- Negative control: the check rejects a different statement.
/--
error: statements differ:
  ∀ {C : Type u₁} [inst : Category.{v₁, u₁} C] [inst_1 : MonoidalCategory C] [inst_2 : BraidedCategory C] (X : C),
    (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom
vs
  ∀ {C : Type u₁} [inst : Category.{v₁, u₁} C] [inst_1 : MonoidalCategory C] [inst_2 : BraidedCategory C] (X : C),
    (β_ (𝟙_ C) X).hom ≫ (ρ_ X).hom = (λ_ X).hom
-/
#guard_msgs in
#assert_same_statement braiding_leftUnitor CategoryTheory.braiding_rightUnitor

example (X : C) : ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C :=
  CategoryTheory.braiding_leftUnitor_aux₂ X

example (X : C) : (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom :=
  CategoryTheory.braiding_leftUnitor X


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `braiding_leftUnitor_aux₂`, `braiding_leftUnitor`, `braiding_rightUnitor_aux₂`, `braiding_rightUnitor`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden braiding_leftUnitor_aux₂ [CategoryTheory.braiding_leftUnitor_aux₂, CategoryTheory.braiding_leftUnitor, CategoryTheory.braiding_rightUnitor_aux₂, CategoryTheory.braiding_rightUnitor]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden braiding_leftUnitor [CategoryTheory.braiding_leftUnitor_aux₂, CategoryTheory.braiding_leftUnitor, CategoryTheory.braiding_rightUnitor_aux₂, CategoryTheory.braiding_rightUnitor]

end DiagramTests.MathlibProofs.R1

end
