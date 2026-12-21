import Diagram.Tactic.Conventional
import Tests.Reproofs.R4ScalarRestriction
import Tests.MathlibProofs.DerivedBraidedModule
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# Derived braided module test, re-proved (PLAN §8.4, "Braided module test derived from R4 and R5")

A braided `C` acts on itself; `f : A ⟶ A'`, `g : B ⟶ B'` are monoid morphisms, `h = f ⊗ₘ g`,
`[ModObj (A' ⊗ B') X]` and `ρ = h ▷ X ≫ γ[A' ⊗ B', X]`. We prove

  `(μ[A ⊗ B] ▷ X) ≫ ρ = (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ρ) ≫ ρ`

in two steps.

1. **The morphism law of `h`** (the `IsMonHom (f ⊗ₘ g)` multiplication field of R5), with the
   multiplication of `A ⊗ B` written out and its crossing `β_ B A` expanded. The proof slides `f`
   and `g` through the crossing by braiding naturality and then applies `IsMonHom.mul_hom` to `f`
   and to `g`. The braiding is used. No symmetry or commutativity is assumed.
2. **The restriction calculation.** The re-proved generic R4 law `Diagram.Reproofs.R4.mul_smul`,
   instantiated at the self-action of `C` and `h`. The morphism law from step 1 is supplied
   explicitly as the `IsMonHom h` argument. Mathlib's `IsMonHom (f ⊗ₘ g)` instance is not used.

Until a re-proof of R5 lands on `main`, the morphism law is proved here. Replace it with that
re-proof once it does.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open scoped ModObj

universe v₁ u₁

namespace Diagram.Reproofs.DerivedBraidedModule

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
  {A B A' B' : C} [MonObj A] [MonObj B] [MonObj A'] [MonObj B']
  (f : A ⟶ A') (g : B ⟶ B') [IsMonHom f] [IsMonHom g] (X : C) [ModObj (A' ⊗ B') X]

/-! ## Step 1: the morphism law of `f ⊗ₘ g`, through the crossing -/

/-- Multiplicativity of `f ⊗ₘ g`. Both multiplications are written out, and the crossing is
expanded (`unfold tensorμ`). The four strands are `A B A B`. -/
theorem tensorHom_mul_hom :
    (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ≫ (f ⊗ₘ g) =
      ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ A' B' A' B' ≫ (μ[A'] ⊗ₘ μ[B']) := by
  unfold tensorμ
  -- lhs: β_ B A, μ, μ, f, g      rhs: f, g, f, g, β_ B' A', μ, μ
  diagram_exchange rhs at 4                           -- f, g, f, β_ B' A', g, μ, μ
  diagram_rw rhs [braiding_naturality_right] at 3 4   -- f slides through: f, g, β_ B' A, f, …
  diagram_rw rhs [braiding_naturality_left] at 2 3    -- g slides through: f, β_ B A, g, f, …
  diagram_exchange rhs at 1                           -- β_ B A, f, g, f, g, μ, μ
  diagram_exchange rhs at 3                           -- β_ B A, f, f, g, g, μ, μ
  diagram_exchange rhs at 5                           -- β_ B A, f, f, g, μ, g, μ
  diagram_exchange rhs at 4                           -- β_ B A, f, f, μ, g, g, μ
  diagram_rw rhs [← IsMonHom.mul_hom f] at 2 4        -- β_ B A, μ, f, g, g, μ
  diagram_rw rhs [← IsMonHom.mul_hom g] at 4 6        -- β_ B A, μ, f, μ, g
  diagram_exchange rhs at 3                           -- β_ B A, μ, μ, f, g
  diagram_close

omit [BraidedCategory C] in
/-- The unit law of `f ⊗ₘ g`, with the unit of `A ⊗ B` written out. The units have empty input
ports. -/
theorem tensorHom_one_hom :
    ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ≫ (f ⊗ₘ g) = (λ_ (𝟙_ C)).inv ≫ (η[A'] ⊗ₘ η[B']) := by
  -- lhs: η, η, f, g
  diagram_exchange lhs at 2                           -- η, f, η, g
  diagram_rw lhs [IsMonHom.one_hom f] at 1 2          -- η, η, g
  diagram_rw lhs [IsMonHom.one_hom g] at 2 3          -- η, η
  diagram_close

/-- `f ⊗ₘ g` is a monoid morphism, for the tensor-product monoid structures that are synthesized
in the statement. Not registered as an instance. -/
theorem isMonHom_tensorHom : IsMonHom (f ⊗ₘ g) :=
  ⟨tensorHom_one_hom f g, tensorHom_mul_hom f g⟩

/-! ## Step 2: the restriction calculation -/

/-- The action of `A ⊗ B` on `X` restricted along `h = f ⊗ₘ g`. -/
abbrev ρ : (A ⊗ B) ⊗ X ⟶ X := (f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]

/-- The action equation: the generic R4 calculation, specialised to the self-action of `C`, with
the morphism law supplied explicitly. -/
theorem mul_smul :
    (μ[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) =
      (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X])) ≫
        ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) :=
  @R4.mul_smul C _ _ C _ _ _ _ _ _ (f ⊗ₘ g) (isMonHom_tensorHom f g) X _

/-- The unit equation. -/
theorem one_smul : (η[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) = (λ_ X).hom :=
  @R4.one_smul C _ _ C _ _ _ _ _ _ (f ⊗ₘ g) (isMonHom_tensorHom f g) X _

/-- The module on `X` over `A ⊗ B`. -/
abbrev braidedModule : ModObj (A ⊗ B) X where
  smul := ρ f g X
  one_smul := one_smul f g X
  mul_smul := mul_smul f g X

/-! ## Statement checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_smul DiagramTests.MathlibProofs.DerivedBraidedModule.mul_smul

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement one_smul DiagramTests.MathlibProofs.DerivedBraidedModule.one_smul

/-- The equation in the notation of the plan. -/
example : (μ[A ⊗ B] ▷ X) ≫ ρ f g X = (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ρ f g X) ≫ ρ f g X :=
  mul_smul f g X

/-- The module is Mathlib's restriction of scalars along `f ⊗ₘ g`. -/
example : braidedModule f g X = Mod.scalarRestriction (f ⊗ₘ g) X := rfl

/-- The morphism law is Mathlib's `mul_hom` field (statement check only). -/
example : (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ≫ (f ⊗ₘ g) =
    ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ A' B' A' B' ≫ (μ[A'] ⊗ₘ μ[B']) :=
  (MonObj.instIsMonHomTensorHom (f := f) (g := g)).mul_hom

/-! ## Dependency audit

The denylist is `DerivedBraidedModule` from `Tests/MathlibProofs/MANIFEST.md`. It also covers R5's
tensor instances and every baseline namespace. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_mul_hom [CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonObj.Mon_tensor_mul_assoc, CategoryTheory.MonObj.tensorObj.instTensorObj, CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal, CategoryTheory.MonoidalCategory.tensorμ_natural, DiagramTests.MathlibProofs]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorHom_one_hom [CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonObj.tensorObj.instTensorObj, CategoryTheory.Mon.instMonObjTensorObj, CategoryTheory.Mon.monMonoidal, DiagramTests.MathlibProofs]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonObj.Mon_tensor_mul_assoc, DiagramTests.MathlibProofs]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonObj.Mon_tensor_mul_assoc, DiagramTests.MathlibProofs]

/-- Audit control: the shortcut through Mathlib's tensor instance is caught. -/
theorem mul_smul_cheat :
    (μ[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) =
      (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X])) ≫
        ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) :=
  R4.mul_smul (f ⊗ₘ g) X

/-- info: forbidden: CategoryTheory.MonObj.instIsMonHomTensorHom via [] -/
#guard_msgs in
#audit_forbidden mul_smul_cheat [CategoryTheory.MonObj.instIsMonHomTensorHom]

end Diagram.Reproofs.DerivedBraidedModule

/-- info: 'Diagram.Reproofs.DerivedBraidedModule.mul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Reproofs.DerivedBraidedModule.mul_smul
