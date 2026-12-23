module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Template.Mathlib
public import Mathlib.CategoryTheory.Monoidal.Mon
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R5 judging demo: `tensor_associativity`, `Mon_tensor_mul_assoc`, `IsMonHom (f ⊗ₘ g)` as scripts

Mathlib `Braided/Basic.lean:697–709` and `Mon.lean:383–396, 452–461` (plan pin 700–712, 386–399,
455–464), Scott Morrison / Kim Morrison, Yuma Mizuno, Joël Riou, Robin Carlier, Yaël Dillies (see
`Tests/MathlibProofs/MANIFEST.md`).  Baseline: `Tests/MathlibProofs/R5TensorAssociativity.lean`;
layer-tactic re-proof: `Tests/Reproofs/R5TensorAssociativity.lean`.

PLAN §8.4 R5.
* `tensor_associativity`: unfold each `tensorμ` into its middle crossing (`tensorμ_unfold`, with
  the strands named) and expand the crossings of compound strands by the hexagons; both sides
  are then three elementary crossings on six strands, and `close` identifies them up to the
  exchange of the two disjoint ones.
* `Mon_tensor_mul_assoc`: move the multiplications through the shuffle by `tensorμ` naturality,
  apply associativity of `M` and of `N`, then the `tensor_associativity` above.
* `IsMonHom (f ⊗ₘ g)`: its two laws are first proved with the unit and multiplication of the
  tensor product written out (`…_explicit`, which mention no tensor instance), and then
  repackaged.  Expand the crossing of the multiplication of `X ⊗ Z` on both sides, slide
  `f` and then `g` through it by braiding naturality, and apply the multiplicativity of `f` and
  of `g`.  This proof uses the crossing itself, not `tensorμ_natural`; the braided module demo
  (`Tests.Demos.BraidedModule`) uses the explicit laws, and its denylist forbids
  `tensorμ_natural` and the tensor instances' `Mon_tensor_mul_assoc`.

Every step names its law, with no layer number and no tie-break.
-/

@[expose] public section

open CategoryTheory Category MonoidalCategory BraidedCategory
open scoped MonObj
open Diagram.Templates
open Diagram.Conventional (tensorμ_unfold)

universe v₁ u₁

namespace Diagram.Demos.R5

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

@[reassoc]
theorem tensor_associativity (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C) :
    (tensorμ X₁ X₂ Y₁ Y₂ ▷ (Z₁ ⊗ Z₂)) ≫
        tensorμ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) Z₁ Z₂ ≫ ((α_ X₁ Y₁ Z₁).hom ⊗ₘ (α_ X₂ Y₂ Z₂).hom) =
      (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) (Z₁ ⊗ Z₂)).hom ≫
        ((X₁ ⊗ X₂) ◁ tensorμ Y₁ Y₂ Z₁ Z₂) ≫ tensorμ X₁ X₂ (Y₁ ⊗ Z₁) (Y₂ ⊗ Z₂) := by
  diagram conventional using BraidedMonoidal
    lhs apply (tensorμ_unfold X₁ X₂ Y₁ Y₂)                   -- β_X₂Y₁
    lhs apply (tensorμ_unfold (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) Z₁ Z₂)     -- … and β_(X₂⊗Y₂)Z₁
    lhs apply braiding_tensor_left_hom                       -- = β_Y₂Z₁ then β_X₂Z₁
    rhs apply (tensorμ_unfold Y₁ Y₂ Z₁ Z₂)                   -- β_Y₂Z₁
    rhs apply (tensorμ_unfold X₁ X₂ (Y₁ ⊗ Z₁) (Y₂ ⊗ Z₂))     -- … and β_X₂(Y₁⊗Z₁)
    rhs apply braiding_tensor_right_hom                      -- = β_X₂Y₁ then β_X₂Z₁
    close                                                    -- up to exchanging the disjoint two

open MonObj in
theorem Mon_tensor_mul_assoc (M N : C) [MonObj M] [MonObj N] :
    ((tensorμ M N M N ≫ (μ ⊗ₘ μ)) ▷ (M ⊗ N)) ≫
        tensorμ M N M N ≫ (μ ⊗ₘ μ) =
      (α_ (M ⊗ N : C) (M ⊗ N) (M ⊗ N)).hom ≫
        ((M ⊗ N : C) ◁ (tensorμ M N M N ≫ (μ ⊗ₘ μ))) ≫
          tensorμ M N M N ≫ (μ ⊗ₘ μ) := by
  diagram conventional using BraidedMonoidal          -- lhs: tμ, μ_M, μ_N, tμ, μ_M, μ_N
    lhs apply tensorμ_natural_left                     -- the first μ's pass the second shuffle
    lhs apply (MonObj.mul_assoc M)
    lhs apply (MonObj.mul_assoc N)
    lhs apply tensor_associativity                     -- the two shuffles, regrouped
    lhs apply ← tensorμ_natural_right                  -- the μ's back through the shuffle
    close

section MorphismField

open MonObj IsMonHom

/- Mathlib's local instance choice for `MonObj (M ⊗ N)`, see `Tests/MathlibProofs/R5…`. -/
attribute [local instance 2000] MonObj.tensorObj.instTensorObj

variable {X Y Z W : C} [MonObj X] [MonObj Y] [MonObj Z] [MonObj W]

/-- The `mul_hom` field of `IsMonHom (f ⊗ₘ g)` with the tensor multiplication written out. The
four strands are `X Z X Z`; the crossing is `β_ Z X`. -/
theorem tensorHom_mul_hom_explicit (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    (tensorμ X Z X Z ≫ (μ[X] ⊗ₘ μ[Z])) ≫ (f ⊗ₘ g) =
      ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ Y W Y W ≫ (μ[Y] ⊗ₘ μ[W]) := by
  diagram conventional using MonHom                   -- rhs: f, g, f, g, tμ, μ, μ
    lhs apply tensorμ_unfold                           -- the crossing β_ Z X
    rhs apply tensorμ_unfold                           -- the crossing β_ W Y
    rhs apply braiding_naturality_right                -- f slides up through the crossing
    rhs apply braiding_naturality_left                 -- g slides up: f, g, β_ Z X, g, f, μ, μ
    rhs apply ← (IsMonHom.mul_hom f)                   -- μ ≫ f
    rhs apply ← (IsMonHom.mul_hom g)                   -- μ ≫ g
    close

/-- The `mul_hom` field, as stated by the instance. -/
theorem tensorHom_mul_hom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    μ ≫ (f ⊗ₘ g) = ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ μ :=
  tensorHom_mul_hom_explicit f g

omit [BraidedCategory C] in
/-- The `one_hom` field of `IsMonHom (f ⊗ₘ g)` with the tensor unit written out. The units have
empty input ports. -/
theorem tensorHom_one_hom_explicit (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[Z])) ≫ (f ⊗ₘ g) = (λ_ (𝟙_ C)).inv ≫ (η[Y] ⊗ₘ η[W]) := by
  diagram conventional using MonHom                   -- lhs: η, η, f, g
    lhs apply (IsMonHom.one_hom f)                     -- `η ≫ f` exposed by an exchange
    lhs apply (IsMonHom.one_hom g)
    close

/-- The `one_hom` field, as stated by the instance. -/
theorem tensorHom_one_hom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    η ≫ (f ⊗ₘ g) = η :=
  tensorHom_one_hom_explicit f g

/-- The instance, rebuilt from the two fields above (not registered as an instance). -/
theorem isMonHom_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    IsMonHom (f ⊗ₘ g) :=
  ⟨tensorHom_one_hom f g, tensorHom_mul_hom f g⟩

end MorphismField

/-! ## Invalid edits

The two copies of `f` are separated by the crossing until `f` has slid through it, so
multiplicativity of `f` has no occurrence before the slide. -/

open MonObj in
example {X Y Z W : C} [MonObj X] [MonObj Y] [MonObj Z] [MonObj W] (f : X ⟶ Y) (g : Z ⟶ W)
    [IsMonHom f] [IsMonHom g] :
    (tensorμ X Z X Z ≫ (μ[X] ⊗ₘ μ[Z])) ≫ (f ⊗ₘ g) =
      ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ Y W Y W ≫ (μ[Y] ⊗ₘ μ[W]) := by
  fail_if_success
    diagram conventional using MonHom
      lhs apply tensorμ_unfold
      rhs apply tensorμ_unfold
      rhs apply ← (IsMonHom.mul_hom f)
      close
  exact tensorHom_mul_hom_explicit f g

/-! ## Checks: the same statements and audits as the re-proof -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement tensor_associativity CategoryTheory.MonoidalCategory.tensor_associativity

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement Mon_tensor_mul_assoc CategoryTheory.MonObj.Mon_tensor_mul_assoc

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement isMonHom_tensorHom CategoryTheory.MonObj.instIsMonHomTensorHom

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensor_associativity [CategoryTheory.MonoidalCategory.tensor_associativity,
  CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc,
  CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal,
  CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom,
  DiagramTests.MathlibProofs.R5, DiagramTests.Reproofs.R5]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden Mon_tensor_mul_assoc [CategoryTheory.MonoidalCategory.tensor_associativity,
  CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc,
  CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal,
  CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom,
  DiagramTests.MathlibProofs.R5, DiagramTests.Reproofs.R5]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_mul_hom_explicit [CategoryTheory.MonoidalCategory.tensor_associativity,
  CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc,
  CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal,
  CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom,
  DiagramTests.MathlibProofs.R5, DiagramTests.Reproofs.R5]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden isMonHom_tensorHom [CategoryTheory.MonoidalCategory.tensor_associativity,
  CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc,
  CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal,
  CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom,
  DiagramTests.MathlibProofs.R5, DiagramTests.Reproofs.R5]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_one_hom_explicit [CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.MonObj.instIsMonHomTensorHom]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_mul_hom_explicit [CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.MonoidalCategory.tensorμ_natural,
  CategoryTheory.MonoidalCategory.tensorμ_natural_left,
  CategoryTheory.MonoidalCategory.tensorμ_natural_right, CategoryTheory.MonObj.instIsMonHomTensorHom]

end Diagram.Demos.R5

/-- info: 'Diagram.Demos.R5.Mon_tensor_mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Demos.R5.Mon_tensor_mul_assoc

/-- info: 'Diagram.Demos.R5.isMonHom_tensorHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Demos.R5.isMonHom_tensorHom
