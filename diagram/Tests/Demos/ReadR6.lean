/-
Reading copy for the judging demo (PLAN §11.1 item 1, Tests/Demos/README.md): the Mathlib proofs
of `Tests/MathlibProofs/R6MulAntipode.lean`, verbatim, with the proof reader panel switched on. Not a module: the
widget panel instance needs the widget's (meta) declarations.
Do not edit the proofs; the edit demos are in `Tests/Demos/EditR6.lean`.

Original header:

R6 (M2): `HopfObj.mul_antipode₁`, `mul_antipode₂` and `mul_antipode` (PLAN.md §8.4).

Baseline copied from Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`,
lines 272–431 at revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0
(lines 275–434 at the plan pin 59eeb892af; the only drift is three removed `set_option` lines).
File header: Copyright (c) 2024 Lean FRO LLC; Authors: Kim Morrison.
Line blame of the range: Kim Morrison (Hopf monoids, #13317, a7e0ad18e89), Yuma Mizuno (#24646,
#26705, #16852), Robin Carlier (#25922), David Loeffler (#47012), Yaël Dillies (#28406, #29660,
#29641), Ruben Van de Velde (#20154), Joël Riou (#17904).
Released under Apache 2.0 license as described in Mathlib's LICENSE.

References to the auxiliaries are redirected to the local copies. `Comon.tensorObj_comul`
(Comon_.lean:374–377) is an allowed, expandable input; see `AuxInputs.lean`.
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

namespace Diagram.Demos.ReadR6

open CategoryTheory MonoidalCategory HopfObj
open scoped MonObj ComonObj HopfObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

-- Mathlib Hopf_.lean:272–293
theorem mul_antipode₁ (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫
      (α_ A A (A ⊗ A)).hom ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫
      (α_ A A A).inv ▷ A ≫
      μ[A] ▷ A ▷ A ≫
      𝒮[A] ▷ A ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ μ[A] ≫
      μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  slice_lhs 8 9 =>
    rw [associator_naturality_left]
  slice_lhs 9 10 =>
    rw [← whisker_exchange]
  slice_lhs 7 8 =>
    rw [associator_naturality_left]
  slice_lhs 8 9 =>
    rw [← tensorHom_def]
  simp

-- Mathlib Hopf_.lean:295–410
/--
Auxiliary calculation for `mul_antipode`.

```
       |
       n
      /  \
     |   n
     |  / \
     |  S S
     |  \ /
     n   /
    / \ / \
    |  /  |
    \ / \ /
     v   v
     |   |
```

We move the leftmost multiplication up, so we can reassociate.
We then move the rightmost comultiplication under the strand,
and simplify using `antipode_right`.
-/
theorem mul_antipode₂ (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫
      (α_ A A (A ⊗ A)).hom ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫
      (α_ A A A).inv ▷ A ≫
      μ[A] ▷ A ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ (β_ A A).hom ≫
      A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫
      A ◁ μ[A] ≫ μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  slice_lhs 7 8 =>
    rw [associator_naturality_left]
  slice_lhs 8 9 =>
    rw [← whisker_exchange]
  slice_lhs 9 10 =>
    rw [← whisker_exchange]
  slice_lhs 11 12 =>
    rw [MonObj.mul_assoc_flip]
  slice_lhs 10 11 =>
    rw [associator_inv_naturality_left]
  slice_lhs 11 12 =>
    simp only [← comp_whiskerRight]
    rw [MonObj.mul_assoc]
    simp only [comp_whiskerRight]
  rw [tensorHom_def]
  rw [tensor_whiskerLeft _ _ (β_ A A).hom]
  rw [pentagon_inv_inv_hom_hom_inv_assoc]
  slice_lhs 7 8 =>
    rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 5 7 =>
    simp only [← whiskerLeft_comp]
    rw [← BraidedCategory.hexagon_forward]
    simp only [whiskerLeft_comp]
  simp only [tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, pentagon_inv_inv_hom_inv_inv,
    whisker_assoc, MonObj.mul_assoc, whiskerLeft_inv_hom_assoc]
  slice_lhs 3 4 =>
    simp only [← whiskerLeft_comp]
    rw [BraidedCategory.braiding_naturality_right]
    simp only [whiskerLeft_comp]
  rw [tensorHom_def']
  simp only [whiskerLeft_comp]
  slice_lhs 5 6 =>
    simp only [← whiskerLeft_comp]
    rw [← associator_naturality_right]
    simp only [whiskerLeft_comp]
  slice_lhs 4 5 =>
    simp only [← whiskerLeft_comp]
    rw [← whisker_exchange]
    simp only [whiskerLeft_comp]
  slice_lhs 5 9 =>
    simp only [← whiskerLeft_comp]
    rw [associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]
    simp only [← comp_whiskerRight]
    rw [antipode_right]
    simp only [comp_whiskerRight]
    simp only [whiskerLeft_comp]
  slice_lhs 6 7 =>
    simp only [← whiskerLeft_comp]
    rw [MonObj.one_mul]
  slice_lhs 3 4 =>
    simp only [← whiskerLeft_comp]
    rw [← BraidedCategory.braiding_naturality_left]
    simp only [whiskerLeft_comp]
  slice_lhs 4 5 =>
    simp only [← whiskerLeft_comp]
    rw [← BraidedCategory.braiding_naturality_right]
    simp only [whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc]
  simp only [braiding_tensorUnit_right, whiskerLeft_comp]
  slice_lhs 6 7 =>
    simp only [← whiskerLeft_comp]
    rw [Iso.inv_hom_id]
  simp only [whiskerLeft_id, Category.id_comp]
  slice_lhs 5 6 =>
    rw [whiskerLeft_rightUnitor, Category.assoc, ← rightUnitor_naturality]
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc]
  slice_lhs 3 4 =>
    rw [whisker_exchange]
  slice_lhs 1 3 =>
    simp only [← comp_whiskerRight]
    rw [antipode_right]
    simp only [comp_whiskerRight]
  slice_lhs 2 3 =>
    rw [← whisker_exchange]
  slice_lhs 1 2 =>
    rw [← tensorHom_def]
  slice_lhs 2 3 =>
    rw [rightUnitor_naturality]
  monoidal

-- Mathlib Hopf_.lean:412–431 (uses the local auxiliaries)
theorem mul_antipode (A : C) [HopfObj A] :
    μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ _ _).hom ≫ μ[A] := by
  -- Again, it is a "left inverse equals right inverse" argument in the convolution monoid.
  suffices h : (⟨μ[A] ≫ 𝒮[A]⟩ : Conv (A ⊗ A) A) =
      ⟨(𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ _ _).hom ≫ μ[A]⟩ from congr(Conv.hom $h)
  apply left_inv_eq_right_inv (a := ⟨μ[A]⟩) <;>
    ext <;> simp only [Conv.mul_hom, Conv.one_hom]
  · -- Unfold the algebra structure in the convolution monoid,
    -- then `simp?, simp only [tensor_μ], simp?`.
    simp only [Comon.tensorObj_comul, whiskerRight_tensor, comp_whiskerRight, Category.assoc,
      Comon.tensorObj_counit]
    simp only [tensorμ]
    simp only [Category.assoc, pentagon_hom_inv_inv_inv_inv_assoc]
    exact Diagram.Demos.ReadR6.mul_antipode₁ A
  · simp only [Comon.tensorObj_comul, whiskerRight_tensor,
      BraidedCategory.braiding_naturality_assoc, whiskerLeft_comp, Category.assoc,
      Comon.tensorObj_counit]
    simp only [tensorμ]
    simp only [Category.assoc, pentagon_hom_inv_inv_inv_inv_assoc]
    exact Diagram.Demos.ReadR6.mul_antipode₂ A

/-! Statement checks against the Mathlib declarations. -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode₁ CategoryTheory.HopfObj.mul_antipode₁

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode₂ CategoryTheory.HopfObj.mul_antipode₂

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode CategoryTheory.HopfObj.mul_antipode

example (A : C) [HopfObj A] : μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ A A).hom ≫ μ[A] :=
  CategoryTheory.HopfObj.mul_antipode A


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `HopfObj.mul_antipode₁`, `HopfObj.mul_antipode₂`, `HopfObj.mul_antipode`, `HopfObj.antipode_antipode`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode₁ [CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode, CategoryTheory.HopfObj.antipode_antipode]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode₂ [CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode, CategoryTheory.HopfObj.antipode_antipode]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode [CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode, CategoryTheory.HopfObj.antipode_antipode]

/-- Audit control: a "proof" that reaches the original theorem through `simp`. -/
theorem mul_antipode_cheat (A : C) [HopfObj A] :
    μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ _ _).hom ≫ μ[A] := by
  simp [CategoryTheory.HopfObj.mul_antipode]

/-- info: forbidden: CategoryTheory.HopfObj.mul_antipode via [] -/
#guard_msgs in
#audit_forbidden mul_antipode_cheat [CategoryTheory.HopfObj.mul_antipode]

end Diagram.Demos.ReadR6

end
