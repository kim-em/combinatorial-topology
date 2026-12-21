/-
Derived braided module test (PLAN.md §8.4, "Braided module test derived from R4 and R5").

No Mathlib declaration states this. The statement is constructed from the plan: in a braided `C`
acting on itself, monoid objects `A B A' B'`, monoid morphisms `f : A ⟶ A'`, `g : B ⟶ B'`,
`[ModObj (A' ⊗ B') X]`, `h = f ⊗ₘ g` and `ρ = (h ▷ X) ≫ γ[A' ⊗ B', X]`:

  (μ[A ⊗ B] ▷ X) ≫ ρ = (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ρ) ≫ ρ

The baseline proof explicitly supplies the reconstructed R5 morphism law
(`R5.isMonHom_tensorHom'`, built from `R5.tensorHom_mul_hom`) to the reconstructed R4
calculation (`R4.mul_smul`). It does not use Mathlib's `MonObj.instIsMonHomTensorHom` or
`Mod.scalarRestriction`; those appear only in the statement check at the end.
-/
module

public import Tests.MathlibProofs.R4ScalarRestriction
public import Tests.MathlibProofs.R5TensorAssociativity
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

@[expose] public section

universe v₁ u₁

namespace DiagramTests.MathlibProofs.DerivedBraidedModule

open CategoryTheory MonoidalCategory MonObj
open scoped ModObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
  {A B A' B' : C} [MonObj A] [MonObj B] [MonObj A'] [MonObj B']
  (f : A ⟶ A') (g : B ⟶ B') [IsMonHom f] [IsMonHom g] (X : C) [ModObj (A' ⊗ B') X]

/-- The action of `A ⊗ B` on `X` obtained by restricting along `h = f ⊗ₘ g`. -/
abbrev ρ : (A ⊗ B) ⊗ X ⟶ X := (f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]

/-- The action equation, with `ρ` written out. -/
theorem mul_smul :
    (μ[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) =
      (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X])) ≫
        ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) :=
  @DiagramTests.MathlibProofs.R4.mul_smul C _ _ C _ _ _ _ _ _ (f ⊗ₘ g)
    (DiagramTests.MathlibProofs.R5.isMonHom_tensorHom' f g) X _

/-- The unit equation. -/
theorem one_smul : (η[A ⊗ B] ▷ X) ≫ ((f ⊗ₘ g) ▷ X ≫ γ[A' ⊗ B', X]) = (λ_ X).hom :=
  @DiagramTests.MathlibProofs.R4.one_smul C _ _ C _ _ _ _ _ _ (f ⊗ₘ g)
    (DiagramTests.MathlibProofs.R5.isMonHom_tensorHom' f g) X _

/-- The module on `X` over `A ⊗ B`. -/
abbrev braidedModule : ModObj (A ⊗ B) X where
  smul := ρ f g X
  one_smul := one_smul f g X
  mul_smul := mul_smul f g X

/-! Statement checks (these use Mathlib's packaged instance, which the re-proof may not). -/

example : (μ[A ⊗ B] ▷ X) ≫ ρ f g X = (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ρ f g X) ≫ ρ f g X :=
  mul_smul f g X

example : braidedModule f g X = Mod.scalarRestriction (f ⊗ₘ g) X := rfl

example : (μ[A ⊗ B] ▷ X) ≫ ρ f g X = (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ρ f g X) ≫ ρ f g X :=
  (Mod.scalarRestriction (f ⊗ₘ g) X).mul_smul


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `Mod.scalarRestriction`, `Mod.scalarRestriction_smul`, `Mod.scalarRestriction_hom`, `Mod.comap`, `MonObj.instIsMonHomTensorHom`, `MonObj.instIsMonHomWhiskerLeft`, `MonObj.instIsMonHomWhiskerRight`, `MonoidalCategory.tensor_associativity`, `MonObj.Mon_tensor_mul_assoc`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonObj.Mon_tensor_mul_assoc]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.MonObj.instIsMonHomTensorHom, CategoryTheory.MonObj.instIsMonHomWhiskerLeft, CategoryTheory.MonObj.instIsMonHomWhiskerRight, CategoryTheory.MonoidalCategory.tensor_associativity, CategoryTheory.MonObj.Mon_tensor_mul_assoc]

end DiagramTests.MathlibProofs.DerivedBraidedModule

end
