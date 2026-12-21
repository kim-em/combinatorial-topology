import Diagram.Tactic.Braided
import Mathlib.CategoryTheory.Monoidal.Mon
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R5 re-proved with diagram moves: `tensor_associativity`, `Mon_tensor_mul_assoc`, `IsMonHom (f ⊗ₘ g)`

Mathlib `Braided/Basic.lean:697–709` and `Mon.lean:383–396, 452–461` (plan pin 700–712, 386–399,
455–464); original authors Scott Morrison / Kim Morrison, Yuma Mizuno, Joël Riou, Robin Carlier,
Yaël Dillies (see `Tests/MathlibProofs/MANIFEST.md`).

* `tensor_associativity`: unfold the four `tensorμ`s and expand the crossings of compound strands
  (hexagons); both sides become three elementary crossings on six strands, which agree after
  exchanging the two disjoint ones.
* `Mon_tensor_mul_assoc`: move the multiplications through the shuffles by `tensorμ` naturality,
  apply associativity of `M` and of `N`, then the (re-proved) `tensor_associativity`.  A second
  proof works entirely with elementary crossings: slide each multiplication through a crossing
  (braiding naturality), expand, and apply associativity; the crossing words agree by interchange.
* `IsMonHom (f ⊗ₘ g)`: move `f ⊗ₘ g` through the middle braid by `tensorμ_natural`, then apply
  multiplicativity of `f` and of `g` (each selection is gathered by exchanges).
-/

open CategoryTheory Category MonoidalCategory BraidedCategory
open scoped MonObj

universe v₁ u₁

namespace DiagramTests.Reproofs.R5

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

@[reassoc]
theorem tensor_associativity (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C) :
    (tensorμ X₁ X₂ Y₁ Y₂ ▷ (Z₁ ⊗ Z₂)) ≫
        tensorμ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) Z₁ Z₂ ≫ ((α_ X₁ Y₁ Z₁).hom ⊗ₘ (α_ X₂ Y₂ Z₂).hom) =
      (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) (Z₁ ⊗ Z₂)).hom ≫
        ((X₁ ⊗ X₂) ◁ tensorμ Y₁ Y₂ Z₁ Z₂) ≫ tensorμ X₁ X₂ (Y₁ ⊗ Z₁) (Y₂ ⊗ Z₂) := by
  diagram_expand lhs           -- β_X₂Y₁ @1, β_Y₂Z₁ @3, β_X₂Z₁ @2
  diagram_expand rhs           -- β_Y₂Z₁ @3, β_X₂Y₁ @1, β_X₂Z₁ @2
  diagram_exchange lhs at 1    -- the two disjoint crossings
  diagram_close

open MonObj in
theorem Mon_tensor_mul_assoc (M N : C) [MonObj M] [MonObj N] :
    ((tensorμ M N M N ≫ (μ ⊗ₘ μ)) ▷ (M ⊗ N)) ≫
        tensorμ M N M N ≫ (μ ⊗ₘ μ) =
      (α_ (M ⊗ N : C) (M ⊗ N) (M ⊗ N)).hom ≫
        ((M ⊗ N : C) ◁ (tensorμ M N M N ≫ (μ ⊗ₘ μ))) ≫
          tensorμ M N M N ≫ (μ ⊗ₘ μ) := by
  -- lhs: tμ, μ_M, μ_N, tμ, μ_M, μ_N
  diagram_rw lhs [tensorμ_natural_left] at 2 4    -- tμ, tμ', μ_M ▷, μ_N ▷, μ_M, μ_N
  diagram_rw lhs [mul_assoc] at {3, 5}            -- M: (μ ▷ M) ≫ μ ↦ (M ◁ μ) ≫ μ
  diagram_rw lhs [mul_assoc] at {3, 6}            -- N: likewise
  diagram_rw lhs [tensor_associativity] at 1 2
  diagram_rw lhs [← tensorμ_natural_right] at {2, 3, 5}
  diagram_close

open MonObj in
/-- `Mon_tensor_mul_assoc` with elementary crossings only (no `tensor_associativity`). -/
example (M N : C) [MonObj M] [MonObj N] :
    ((tensorμ M N M N ≫ (μ ⊗ₘ μ)) ▷ (M ⊗ N)) ≫
        tensorμ M N M N ≫ (μ ⊗ₘ μ) =
      (α_ (M ⊗ N : C) (M ⊗ N) (M ⊗ N)).hom ≫
        ((M ⊗ N : C) ◁ (tensorμ M N M N ≫ (μ ⊗ₘ μ))) ≫
          tensorμ M N M N ≫ (μ ⊗ₘ μ) := by
  diagram_expand lhs           -- β, μ_M, μ_N, β, μ_M, μ_N
  diagram_expand rhs
  diagram_slide lhs at 3       -- μ_N slides through the second crossing …
  diagram_expand lhs at 3      -- … which now crosses two strands: expand it
  diagram_exchange rhs at 2
  diagram_slide rhs at 3       -- μ_M slides through the second crossing
  diagram_expand rhs at 3
  diagram_rw lhs [mul_assoc] at {2, 6}
  diagram_rw lhs [mul_assoc] at {4, 7}
  diagram_close                -- crossing words agree up to interchange

section MorphismField

open MonObj IsMonHom

/- Mathlib's local instance choice for `MonObj (M ⊗ N)`, see `Tests/MathlibProofs/R5…`. -/
attribute [local instance 2000] MonObj.tensorObj.instTensorObj

variable {X Y Z W : C} [MonObj X] [MonObj Y] [MonObj Z] [MonObj W]

/-- The `mul_hom` field of `IsMonHom (f ⊗ₘ g)` with the tensor multiplication written out. -/
theorem tensorHom_mul_hom_explicit (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    (tensorμ X Z X Z ≫ (μ[X] ⊗ₘ μ[Z])) ≫ (f ⊗ₘ g) =
      ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ Y W Y W ≫ (μ[Y] ⊗ₘ μ[W]) := by
  -- rhs: f, g, f, g, tμ, μ, μ
  diagram_rw rhs [tensorμ_natural] at 1 5         -- tμ, f, f, g, g, μ, μ
  diagram_rw rhs [← mul_hom f] at {2, 3, 6}       -- tμ, g, g, μ, f, μ
  diagram_rw rhs [← mul_hom g] at {2, 3, 6}       -- tμ, μ, f, μ, g
  diagram_close

/-- The `mul_hom` field, as stated by the instance. -/
theorem tensorHom_mul_hom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    μ ≫ (f ⊗ₘ g) = ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ μ :=
  tensorHom_mul_hom_explicit f g

/-- The `one_hom` field of `IsMonHom (f ⊗ₘ g)`. -/
theorem tensorHom_one_hom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    η ≫ (f ⊗ₘ g) = η := by
  diagram_rw lhs [tensorObj.one_def] at 1 1       -- η, η, f, g
  diagram_rw rhs [tensorObj.one_def] at 1 1       -- η, η
  diagram_rw lhs [one_hom f] at {1, 3}
  diagram_rw lhs [one_hom g] at {1, 3}
  diagram_close

/-- The instance, rebuilt from the two fields above (not registered as an instance). -/
theorem isMonHom_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    IsMonHom (f ⊗ₘ g) :=
  ⟨tensorHom_one_hom f g, tensorHom_mul_hom f g⟩

end MorphismField

/-! ## Invalid edits -/

example (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C) :
    (tensorμ X₁ X₂ Y₁ Y₂ ▷ (Z₁ ⊗ Z₂)) ≫
        tensorμ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) Z₁ Z₂ ≫ ((α_ X₁ Y₁ Z₁).hom ⊗ₘ (α_ X₂ Y₂ Z₂).hom) =
      (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) (Z₁ ⊗ Z₂)).hom ≫
        ((X₁ ⊗ X₂) ◁ tensorμ Y₁ Y₂ Z₁ Z₂) ≫ tensorμ X₁ X₂ (Y₁ ⊗ Z₁) (Y₂ ⊗ Z₂) := by
  diagram_expand lhs
  diagram_expand rhs
  -- Crossings sharing a strand do not commute, and a crossing is not a morphism of one strand.
  fail_if_success diagram_exchange lhs at 2
  fail_if_success diagram_slide lhs at 2
  diagram_close

/-! ## Statement checks and dependency audit (PLAN §11.1 item 3) -/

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
  DiagramTests.MathlibProofs.R5]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden Mon_tensor_mul_assoc [CategoryTheory.MonoidalCategory.tensor_associativity,
  CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc,
  CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal,
  CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom,
  DiagramTests.MathlibProofs.R5]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_mul_hom_explicit [CategoryTheory.MonoidalCategory.tensor_associativity,
  CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc,
  CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal,
  CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom,
  DiagramTests.MathlibProofs.R5]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden isMonHom_tensorHom [CategoryTheory.MonoidalCategory.tensor_associativity,
  CategoryTheory.MonoidalCategory.tensorMonoidal, CategoryTheory.MonObj.Mon_tensor_mul_assoc,
  CategoryTheory.AddMonObj.AddMon_tensor_add_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj,
  CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal,
  CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.AddMonObj.instIsAddMonHomTensorHom,
  DiagramTests.MathlibProofs.R5]

end DiagramTests.Reproofs.R5

/-- info: 'DiagramTests.Reproofs.R5.Mon_tensor_mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagramTests.Reproofs.R5.Mon_tensor_mul_assoc

/-- info: 'DiagramTests.Reproofs.R5.isMonHom_tensorHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagramTests.Reproofs.R5.isMonHom_tensorHom
