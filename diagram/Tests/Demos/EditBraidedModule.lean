/-
Edit demo (PLAN §8.4 braided module test, §11.1 item 4; docs/ClickThrough.md): the braided module
script `Tests/Demos/BraidedModule.lean` with the R5 morphism law of `Tests/Demos/R5.lean` copied
in, and two editor markers `diagram? […]`: one in the R5 law, before the naturality step that
slides `f` through the crossing of `B` with `A`, and one in the action equation. The markers are
no-op steps, so every proof checks as it stands.
-/
import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Tests.Demos.R4
import Tests.Demos.R5
import Tests.MathlibProofs.DerivedBraidedModule
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Diagram.Widget -- editor panel only

/-!
# Braided module script, with the R5 morphism law and the editor markers

The script is `Tests/Demos/BraidedModule.lean`, and `R5_tensorHom_mul_hom_explicit` is
`Diagram.Demos.R5.tensorHom_mul_hom_explicit` (`Tests/Demos/R5.lean`), so that both panes are in
one file.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonoidalLeftAction MonObj
open scoped ModObj
open Diagram.Templates
open Diagram.Conventional (tensorμ_unfold)

universe v₁ u₁

namespace Diagram.Demos.EditBraidedModule

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
  {A B A' B' : C} [MonObj A] [MonObj B] [MonObj A'] [MonObj B']
  (f : A ⟶ A') (g : B ⟶ B') [IsMonHom f] [IsMonHom g] (X : C) [ModObj (A' ⊗ B') X]

/-- The `mul_hom` field of `IsMonHom (f ⊗ₘ g)` with the tensor multiplication written out. The
four strands are `X Z X Z`; the crossing is `β_ Z X`. -/
theorem R5_tensorHom_mul_hom_explicit {X Y Z W : C} [MonObj X] [MonObj Y] [MonObj Z] [MonObj W]
    (f : X ⟶ Y) (g : Z ⟶ W) [IsMonHom f] [IsMonHom g] :
    (tensorμ X Z X Z ≫ (μ[X] ⊗ₘ μ[Z])) ≫ (f ⊗ₘ g) =
      ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ Y W Y W ≫ (μ[Y] ⊗ₘ μ[W]) := by
  diagram conventional using MonHom                   -- rhs: f, g, f, g, tμ, μ, μ
    lhs apply tensorμ_unfold                           -- the crossing β_ Z X
    rhs apply tensorμ_unfold                           -- the crossing β_ W Y
    diagram? [braiding_naturality_right, braiding_naturality_left]  -- EDIT (the R5 pane)
    rhs apply braiding_naturality_right                -- f slides up through the crossing
    rhs apply braiding_naturality_left                 -- g slides up: f, g, β_ Z X, g, f, μ, μ
    rhs apply ← (IsMonHom.mul_hom f)                   -- μ ≫ f
    rhs apply ← (IsMonHom.mul_hom g)                   -- μ ≫ g
    close

/-- The unit of `M ⊗ N`, for the instance this statement synthesizes, written out (by definition).
Mathlib's `MonObj.tensorObj.one_def` is stated for the other tensor instance, whose closure contains
the denylisted `Mon_tensor_mul_assoc`. -/
theorem tensor_one_def (M N : C) [MonObj M] [MonObj N] :
    η[M ⊗ N] = (λ_ (𝟙_ C)).inv ≫ (η[M] ⊗ₘ η[N]) := rfl

/-- The multiplication of `M ⊗ N`: the shuffle `tensorμ`, whose middle crossing is `β_ N M`, then
`μ ⊗ μ` (by definition, as `tensor_one_def`). -/
theorem tensor_mul_def (M N : C) [MonObj M] [MonObj N] :
    μ[M ⊗ N] = tensorμ M N M N ≫ (μ[M] ⊗ₘ μ[N]) := rfl

/-- The action of `A ⊗ B` on `X` restricted along `h = f ⊗ₘ g`. -/
abbrev ρ : (A ⊗ B) ⊗ X ⟶ X := (f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]

/-- The action equation, edited from the right side under the action. -/
theorem mul_smul :
    (μ[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) =
      (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X])) ≫
        ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) := by
  show μ[A ⊗ B] ⊵ₗ X ≫ ((f ⊗ₘ g) ⊵ₗ X ≫ γ[A' ⊗ B', X]) =
    (αₗ (A ⊗ B) (A ⊗ B) X).hom ≫ (A ⊗ B) ⊴ₗ ((f ⊗ₘ g) ⊵ₗ X ≫ γ[A' ⊗ B', X]) ≫
      ((f ⊗ₘ g) ⊵ₗ X ≫ γ[A' ⊗ B', X])
  diagram conventional using ModuleObject
    rhs exchange f g past ((A ⊗ B) ⊴ₗ γ[A' ⊗ B', X])    -- h past the inner action
    diagram? [ModObj.assoc_flip X]                        -- EDIT (the action pane)
    rhs apply (ModObj.assoc_flip X)                       -- … ≫ (αₗ _ _ X).inv ≫ μ ⊵ₗ X ≫ γ
    rhs collect scalars                                   -- ((A ⊗ B) ◁ h ≫ h ▷ _ ≫ μ) ⊵ₗ X ≫ γ
    rhs apply (tensor_mul_def A' B') under action     -- μ[A' ⊗ B'] is tensorμ ≫ (μ ⊗ μ)
    rhs apply ← (R5_tensorHom_mul_hom_explicit f g) under action  -- h through the crossing
    rhs apply ← (tensor_mul_def A B) under action     -- (μ[A ⊗ B] ≫ f ▷ B ≫ A' ◁ g) ⊵ₗ X ≫ γ
    lhs collect scalars                                   -- (μ[A ⊗ B] ≫ h) ⊵ₗ X ≫ γ
    lhs apply (tensorHom_def f g) under action            -- h is f, then g
    close

/-- The unit equation. -/
theorem one_smul : (η[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) = (λ_ X).hom := by
  show η[A ⊗ B] ⊵ₗ X ≫ ((f ⊗ₘ g) ⊵ₗ X ≫ γ[A' ⊗ B', X]) = (λₗ X).hom
  diagram conventional using ModuleObject
    lhs collect scalars                                   -- (η ≫ h) ⊵ₗ X ≫ γ
    lhs apply (tensor_one_def A B) under action           -- η[A ⊗ B] is η ⊗ η
    lhs apply (R5.tensorHom_one_hom_explicit f g) under action  -- f and g preserve the units
    lhs apply ← (tensor_one_def A' B') under action       -- η[A' ⊗ B'] ⊵ₗ X ≫ γ
    lhs apply (ModObj.one_smul X)
    close

/-- The module on `X` over `A ⊗ B`. -/
abbrev braidedModule : ModObj (A ⊗ B) X where
  smul := ρ f g X
  one_smul := one_smul f g X
  mul_smul := mul_smul f g X

/-- The restriction calculation: the generic R4 law at the self-action of `C` and `h`, with the
R5 morphism law supplied explicitly as the `IsMonHom h` argument. -/
theorem restriction_mul_smul :
    (μ[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) =
      (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X])) ≫
        ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) :=
  @R4.mul_smul C _ _ C _ _ _ _ _ _ (f ⊗ₘ g)
    ⟨R5.tensorHom_one_hom_explicit f g, R5.tensorHom_mul_hom_explicit f g⟩ X _

/-! ## Checks: the same statements and audits as the re-proof -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_smul DiagramTests.MathlibProofs.DerivedBraidedModule.mul_smul

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement one_smul DiagramTests.MathlibProofs.DerivedBraidedModule.one_smul

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement restriction_mul_smul DiagramTests.MathlibProofs.DerivedBraidedModule.mul_smul

/-- The equation in the notation of the plan. -/
example : (μ[A ⊗ B] ▷ X) ≫ ρ f g X = (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ρ f g X) ≫ ρ f g X :=
  mul_smul f g X

/-- The module is Mathlib's restriction of scalars along `f ⊗ₘ g` (statement check only). -/
example : braidedModule f g X = Mod.scalarRestriction (f ⊗ₘ g) X := rfl

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.MonoidalCategory.tensorμ_natural, DiagramTests.MathlibProofs, DiagramTests.Reproofs, Diagram.Reproofs]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.MonoidalCategory.tensorμ_natural, DiagramTests.MathlibProofs, DiagramTests.Reproofs, Diagram.Reproofs]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden restriction_mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.MonoidalCategory.tensorμ_natural, DiagramTests.MathlibProofs, DiagramTests.Reproofs, Diagram.Reproofs]

/-- Audit control: the shortcut through Mathlib's tensor instance is caught. -/
theorem mul_smul_cheat :
    (μ[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) =
      (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X])) ≫
        ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) :=
  R4.mul_smul (f ⊗ₘ g) X

/-- info: forbidden: CategoryTheory.MonObj.instIsMonHomTensorHom via [] -/
#guard_msgs in
#audit_forbidden mul_smul_cheat [CategoryTheory.MonObj.instIsMonHomTensorHom]

end Diagram.Demos.EditBraidedModule

/-- info: 'Diagram.Demos.EditBraidedModule.mul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Demos.EditBraidedModule.mul_smul
