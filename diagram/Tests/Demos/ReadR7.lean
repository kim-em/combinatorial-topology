/-
Reading copy for the judging demo (PLAN §11.1 item 1, docs/ClickThrough.md): the Mathlib proofs
of `Tests/MathlibProofs/R7AntipodeComul.lean`, verbatim, with the proof reader panel switched on. Not a module: the
widget panel instance needs the widget's (meta) declarations.
Do not edit the proofs; the edit demo is in `Tests/Demos/EditR7.lean`.

Original header:

R7 (M2): `HopfObj.antipode_comul₁`, `antipode_comul₂` and `antipode_comul` (PLAN.md §8.4).

Baseline copied from Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`,
lines 140–270 at revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0
(lines 143–273 at the plan pin 59eeb892af; the only drift is three removed `set_option` lines).
File header: Copyright (c) 2024 Lean FRO LLC; Authors: Kim Morrison.
Line blame of the range: Kim Morrison (Hopf monoids, #13317, a7e0ad18e89), Yuma Mizuno (#26705,
#24646, #16852), Yaël Dillies (#28406, #29641, #29660), Robin Carlier (#25922),
David Loeffler (#47012), Ruben Van de Velde (#20154), Joël Riou (#17904),
Joachim Breitner (#26430).
Released under Apache 2.0 license as described in Mathlib's LICENSE.

References to the auxiliaries and to `Bimon.compatibility` (R2) are redirected to the local copies.
-/

import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Conv
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Tests.MathlibProofs.R2BimonCompatibility
import Diagram.Widget

section

-- The proof reader panel follows the cursor in every proof below (docs/ClickThrough.md).
show_panel_widgets [Diagram.Widget.DiagramReader]

universe v₁ u₁

namespace Diagram.Demos.ReadR7

open CategoryTheory MonoidalCategory HopfObj
open scoped MonObj ComonObj HopfObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

-- Mathlib Hopf_.lean:140–158 (uses the local R2 copy of `Bimon.compatibility`)
theorem antipode_comul₁ (A : C) [HopfObj A] :
    Δ[A] ≫
      𝒮[A] ▷ A ≫
      Δ[A] ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ A ◁ Δ[A] ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      A ◁ (α_ A A A).hom ≫
      (α_ A A (A ⊗ A)).inv ≫
      (μ[A] ⊗ₘ μ[A]) =
    ε[A] ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
  slice_lhs 3 5 =>
    rw [← associator_naturality_right, ← Category.assoc, ← tensorHom_def]
  slice_lhs 3 9 =>
    rw [DiagramTests.MathlibProofs.R2.compatibility]
  slice_lhs 1 3 =>
    rw [antipode_left]
  simp [MonObj.tensorObj.one_def]

-- Mathlib Hopf_.lean:160–252
/--
Auxiliary calculation for `antipode_comul`.
This calculation calls for some ASCII art out of This Week's Finds.

```
   |   |
   n   n
  | \ / |
  |  /  |
  | / \ |
  | | S S
  | | \ /
  | |  /
  | | / \
  \ / \ /
   v   v
    \ /
     v
     |
```

We move the left antipode up through the crossing,
the right antipode down through the crossing,
the right multiplication down across the strand,
reassociate the comultiplications,
then use `antipode_right` then `antipode_left` to simplify.
-/
theorem antipode_comul₂ (A : C) [HopfObj A] :
    Δ[A] ≫
      Δ[A] ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ A ◁ Δ[A] ≫
      A ◁ A ◁ (β_ A A).hom ≫
      A ◁ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      A ◁ (α_ A A A).hom ≫
      (α_ A A (A ⊗ A)).inv ≫
      (μ[A] ⊗ₘ μ[A]) =
    ε[A] ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
  -- We should write a version of `slice_lhs` that zooms through whiskerings.
  slice_lhs 6 6 =>
    simp only [tensorHom_def', whiskerLeft_comp]
  slice_lhs 7 8 =>
    rw [← whiskerLeft_comp, associator_inv_naturality_middle, whiskerLeft_comp]
  slice_lhs 8 9 =>
    rw [← whiskerLeft_comp, ← comp_whiskerRight, BraidedCategory.braiding_naturality_right,
      comp_whiskerRight, whiskerLeft_comp]
  slice_lhs 9 10 =>
    rw [← whiskerLeft_comp, associator_naturality_left, whiskerLeft_comp]
  slice_lhs 5 6 =>
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← BraidedCategory.braiding_naturality_left,
      whiskerLeft_comp, whiskerLeft_comp]
  slice_lhs 11 12 =>
    rw [tensorHom_def', ← Category.assoc, ← associator_inv_naturality_right]
  slice_lhs 10 11 =>
    rw [← whiskerLeft_comp, ← whisker_exchange, whiskerLeft_comp]
  slice_lhs 6 10 =>
    simp only [← whiskerLeft_comp]
    rw [← BraidedCategory.hexagon_reverse_assoc, Iso.inv_hom_id_assoc,
      ← BraidedCategory.braiding_naturality_left]
    simp only [whiskerLeft_comp]
  rw [ComonObj.comul_assoc_flip_assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 =>
    simp only [← whiskerLeft_comp]
    rw [ComonObj.comul_assoc]
    simp only [whiskerLeft_comp]
  slice_lhs 3 7 =>
    simp only [← whiskerLeft_comp]
    rw [← associator_naturality_middle_assoc, Iso.hom_inv_id_assoc]
    simp only [← comp_whiskerRight]
    rw [antipode_right]
    simp only [comp_whiskerRight]
    simp only [whiskerLeft_comp]
  slice_lhs 2 3 =>
    simp only [← whiskerLeft_comp]
    rw [ComonObj.counit_comul]
  slice_lhs 3 4 =>
    simp only [← whiskerLeft_comp]
    rw [BraidedCategory.braiding_naturality_left]
    simp only [whiskerLeft_comp]
  slice_lhs 4 5 =>
    simp only [← whiskerLeft_comp]
    rw [whisker_exchange]
    simp only [whiskerLeft_comp]
  slice_lhs 5 7 =>
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [braiding_tensorUnit_left,
    whiskerLeft_comp, whiskerLeft_rightUnitor_inv,
    whiskerRight_id, whiskerLeft_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, antipode_right_assoc]
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def]
  monoidal

-- Mathlib Hopf_.lean:254–270 (uses the local auxiliaries)
theorem antipode_comul (A : C) [HopfObj A] :
    𝒮[A] ≫ Δ[A] = Δ[A] ≫ (β_ _ _).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A]) := by
  -- Again, it is a "left inverse equals right inverse" argument in the convolution monoid.
  suffices h : Conv.mk (𝒮[A] ≫ Δ[A]) = Conv.mk (Δ[A] ≫ (β_ _ _).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A])) from
    congr(Conv.hom $h)
  apply left_inv_eq_right_inv (a := .mk Δ[A]) <;>
    ext <;> simp only [Conv.mul_hom, Conv.one_hom]
  · simp only [comp_whiskerRight, tensor_whiskerLeft, MonObj.tensorObj.mul_def, Category.assoc,
      MonObj.tensorObj.one_def]
    simp only [tensorμ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact Diagram.Demos.ReadR7.antipode_comul₁ A
  · simp only [whiskerLeft_comp, tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc,
      MonObj.tensorObj.mul_def, MonObj.tensorObj.one_def]
    simp only [tensorμ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact Diagram.Demos.ReadR7.antipode_comul₂ A

/-! Statement checks against the Mathlib declarations. -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul₁ CategoryTheory.HopfObj.antipode_comul₁

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul₂ CategoryTheory.HopfObj.antipode_comul₂

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul CategoryTheory.HopfObj.antipode_comul

example (A : C) [HopfObj A] : 𝒮[A] ≫ Δ[A] = Δ[A] ≫ (β_ _ _).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A]) :=
  CategoryTheory.HopfObj.antipode_comul A


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `HopfObj.antipode_comul₁`, `HopfObj.antipode_comul₂`, `HopfObj.antipode_comul`, `Bimon.compatibility`, `Bimon.one_comul`, `Bimon.mul_counit`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul₁ [CategoryTheory.HopfObj.antipode_comul₁, CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul, CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul₂ [CategoryTheory.HopfObj.antipode_comul₁, CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul, CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul [CategoryTheory.HopfObj.antipode_comul₁, CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul, CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit]

end Diagram.Demos.ReadR7

end
