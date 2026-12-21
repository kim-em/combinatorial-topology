/-
R5 (M2): `MonoidalCategory.tensor_associativity`, `MonObj.Mon_tensor_mul_assoc`, and the
multiplication field of the instance `IsMonHom (f ⊗ₘ g)` (PLAN.md §8.4).

Baselines copied from Mathlib at revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0:
* `Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean` lines 697–709 (`tensor_associativity`;
  700–712 at the plan pin 59eeb892af). File header: Copyright (c) 2020 Kim Morrison;
  Authors: Kim Morrison. Line blame: Scott Morrison (port, #4560, b265a524c4b), Yuma Mizuno
  (#10078, #16852), Joël Riou (#17904), Yaël Dillies (#26256), Robin Carlier (#25922).
* `Mathlib/CategoryTheory/Monoidal/Mon.lean` lines 383–396 (`Mon_tensor_mul_assoc`; 386–399 at
  the plan pin) and 452–461 (the anonymous instance `MonObj.instIsMonHomTensorHom`; 455–464 at the
  plan pin). File header: Copyright (c) 2020 Kim Morrison; Authors: Kim Morrison.
  Line blame (`git blame -w -M -C -C`): Scott Morrison (port of `Mon_`, #4763, e95a13633fc),
  Robin Carlier (#25922), Yuma Mizuno (#10078, #24597, #26705), Yaël Dillies (#30157 reorder,
  #26448, #25601, #29660), Joël Riou (#17904, #37167).
Released under Apache 2.0 license as described in Mathlib's LICENSE.

`Mon_tensor_mul_assoc` below uses the local copy of `tensor_associativity`. The morphism law is
stated first with explicit maps (PLAN.md §11.1 item 3: "check the underlying multiplication
equality with explicit maps before invoking typeclass search"), then in instance form.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

@[expose] public section

universe v₁ u₁

namespace DiagramTests.MathlibProofs.R5

open CategoryTheory Category MonoidalCategory BraidedCategory
open scoped MonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

-- Mathlib Braided/Basic.lean:697–709 (the `@[reassoc]` attribute is dropped here).
theorem tensor_associativity (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C) :
    (tensorμ X₁ X₂ Y₁ Y₂ ▷ (Z₁ ⊗ Z₂)) ≫
        tensorμ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) Z₁ Z₂ ≫ ((α_ X₁ Y₁ Z₁).hom ⊗ₘ (α_ X₂ Y₂ Z₂).hom) =
      (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) (Z₁ ⊗ Z₂)).hom ≫
        ((X₁ ⊗ X₂) ◁ tensorμ Y₁ Y₂ Z₁ Z₂) ≫ tensorμ X₁ X₂ (Y₁ ⊗ Z₁) (Y₂ ⊗ Z₂) := by
  dsimp only [tensor_obj, prodMonoidal_tensorObj, tensorμ]
  simp only [braiding_tensor_left_hom, braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫
      X₁ ◁ ((β_ X₂ Y₁).hom ▷ (Y₂ ⊗ Z₁) ≫ (Y₁ ⊗ X₂) ◁ (β_ Y₂ Z₁).hom) ▷ Z₂ ⊗≫
        X₁ ◁ Y₁ ◁ (β_ X₂ Z₁).hom ▷ Y₂ ▷ Z₂ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

open MonObj in
-- Mathlib Mon.lean:383–396 (`@[to_additive]` dropped; uses the local `tensor_associativity`).
theorem Mon_tensor_mul_assoc (M N : C) [MonObj M] [MonObj N] :
    ((tensorμ M N M N ≫ (μ ⊗ₘ μ)) ▷ (M ⊗ N)) ≫
        tensorμ M N M N ≫ (μ ⊗ₘ μ) =
      (α_ (M ⊗ N : C) (M ⊗ N) (M ⊗ N)).hom ≫
        ((M ⊗ N : C) ◁ (tensorμ M N M N ≫ (μ ⊗ₘ μ))) ≫
          tensorμ M N M N ≫ (μ ⊗ₘ μ) := by
  simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
  slice_lhs 2 3 => rw [tensorμ_natural_left]
  slice_lhs 3 4 => rw [tensorHom_comp_tensorHom, mul_assoc, mul_assoc, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom]
  slice_lhs 1 3 => rw [DiagramTests.MathlibProofs.R5.tensor_associativity]
  slice_lhs 3 4 => rw [← tensorμ_natural_right]
  simp

section MorphismField

open MonObj IsMonHom

/- Instance choice. Mathlib has two reducibly-defeq instances `MonObj (M ⊗ N)`:
`MonObj.tensorObj.instTensorObj` (Mon.lean:439) and `Mon.instMonObjTensorObj` (Mon.lean:717).
At Mon.lean:453 only the first exists, so Mathlib's instance statement uses it; any file importing
all of `Mon.lean` (including this one and `Hopf_.lean`) synthesizes the second. To reproduce
Mathlib's local instance choice exactly we raise the priority of the first in this section. -/
attribute [local instance 2000] MonObj.tensorObj.instTensorObj

variable {X Y Z W : C} [MonObj X] [MonObj Y] [MonObj Z] [MonObj W]

/-- The `mul_hom` field of `IsMonHom (f ⊗ₘ g)` with the tensor multiplication written out.
Proof: Mathlib Mon.lean:457–461, without the initial `dsimp [tensorObj.mul_def]`. -/
theorem tensorHom_mul_hom_explicit (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    (tensorμ X Z X Z ≫ (μ[X] ⊗ₘ μ[Z])) ≫ (f ⊗ₘ g) =
      ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ Y W Y W ≫ (μ[Y] ⊗ₘ μ[W]) := by
  slice_rhs 1 2 => rw [tensorμ_natural]
  slice_lhs 2 3 => rw [tensorHom_comp_tensorHom, mul_hom, mul_hom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

/-- The `mul_hom` field of `IsMonHom (f ⊗ₘ g)`, as stated by the instance.
Proof: Mathlib Mon.lean:457–461 (copied verbatim). -/
theorem tensorHom_mul_hom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    μ ≫ (f ⊗ₘ g) = ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ μ := by
  dsimp [tensorObj.mul_def]
  slice_rhs 1 2 => rw [tensorμ_natural]
  slice_lhs 2 3 => rw [tensorHom_comp_tensorHom, mul_hom, mul_hom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

/-- The `one_hom` field of `IsMonHom (f ⊗ₘ g)`. Proof: Mathlib Mon.lean:454–456. -/
theorem tensorHom_one_hom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    η ≫ (f ⊗ₘ g) = η := by
  dsimp [tensorObj.one_def]
  slice_lhs 2 3 => rw [tensorHom_comp_tensorHom, one_hom, one_hom]

/-- The instance, rebuilt from the two fields above (not registered as an instance). -/
theorem isMonHom_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    IsMonHom (f ⊗ₘ g) :=
  ⟨tensorHom_one_hom f g, tensorHom_mul_hom f g⟩

end MorphismField

/-- The same statement under the default instance choice (`Mon.instMonObjTensorObj`). -/
theorem isMonHom_tensorHom' {X Y Z W : C} [MonObj X] [MonObj Y] [MonObj Z] [MonObj W]
    (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] : IsMonHom (f ⊗ₘ g) :=
  isMonHom_tensorHom f g

/-! Statement checks against the Mathlib declarations. -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement tensor_associativity CategoryTheory.MonoidalCategory.tensor_associativity

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement Mon_tensor_mul_assoc CategoryTheory.MonObj.Mon_tensor_mul_assoc

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement isMonHom_tensorHom CategoryTheory.MonObj.instIsMonHomTensorHom

/--
info: defeq statement (reducible), not syntactically identical
first difference:
  @Mon.instMonObjTensorObj
vs
  @MonObj.tensorObj.instTensorObj
-/
#guard_msgs in
#assert_same_statement isMonHom_tensorHom' CategoryTheory.MonObj.instIsMonHomTensorHom

section

open MonObj

attribute [local instance 2000] MonObj.tensorObj.instTensorObj

variable {X Y Z W : C} [MonObj X] [MonObj Y] [MonObj Z] [MonObj W]
  (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g]

/-- Mathlib's field proves the instance-form statement, syntactically. -/
example : μ ≫ (f ⊗ₘ g) = ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ μ := by
  with_reducible exact (MonObj.instIsMonHomTensorHom (f := f) (g := g)).mul_hom

/-- The explicit form is the instance form with `μ` of the tensor product unfolded. -/
example : (tensorμ X Z X Z ≫ (μ[X] ⊗ₘ μ[Z])) ≫ (f ⊗ₘ g) =
    ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ Y W Y W ≫ (μ[Y] ⊗ₘ μ[W]) :=
  (MonObj.instIsMonHomTensorHom (f := f) (g := g)).mul_hom

end


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `MonoidalCategory.tensor_associativity`, `MonoidalCategory.tensorMonoidal`, `MonObj.Mon_tensor_mul_assoc`, `AddMonObj.AddMon_tensor_add_assoc`, `MonObj.tensorObj.instTensorObj`, `Mon.instMonObjTensorObj`, `Mon.monMonoidal`, `MonObj.instIsMonHomTensorHom`, `AddMonObj.instIsAddMonHomTensorHom`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensor_associativity [CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj, CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden Mon_tensor_mul_assoc [CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj, CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_mul_hom_explicit [CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj, CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_mul_hom [CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj, CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_one_hom [CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj, CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden isMonHom_tensorHom [CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj, CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom]

end DiagramTests.MathlibProofs.R5

end
