module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Template.Mathlib
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R4 judging demo: `Mod.scalarRestriction` and `Mod.scalarRestriction_hom` as scripts

Mathlib `Mathlib/CategoryTheory/Monoidal/Mod.lean:342–382` (plan pin 345–385), Kim Morrison, Paul
Lezeau, Robin Carlier (`MonoidalLeftAction` refactor #25762, from `Mod_.comap`), Christian Merten,
Yaël Dillies.  Baseline: `Tests/MathlibProofs/R4ScalarRestriction.lean`; layer-tactic re-proof:
`Tests/Reproofs/R4ScalarRestriction.lean`.

PLAN §8.4 R4, in the generality of the pinned statement: `C` monoidal acting on an arbitrary `D`.
The restricted action is `f ⊵ₗ M ≫ γ[B,M]`.  In `mul_smul` the right side is edited under the
action, as in the interface example of PLAN §8.4 for R4: `f` is exchanged past the inner action,
the side is reassociated, `ModObj.assoc_flip` regroups the two actions and the scalars carrying
the two copies of `f` are collected; on the left `IsMonHom.mul_hom` is applied under the action,
and `close` identifies the two scalars up to interchange.  The raw laws are proved first, then
packaged (PLAN §11.1 item 3).  The block is in action mode (`docs/Syntax.md`, "Conventional mode
over an action"); no step names a layer.  The sketch's `(action B M)` is written `(A ⊴ₗ γ[B,M])`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped ModObj
open Diagram.Templates

universe v₁ v₂ u₁ u₂

namespace Diagram.Demos.R4

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- The unit law of the restricted action. -/
theorem one_smul (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    lhs collect scalars                              -- (η ≫ f) ⊵ₗ M ≫ γ
    lhs apply (IsMonHom.one_hom f) under action      -- η ⊵ₗ M ≫ γ
    lhs apply (ModObj.one_smul M)                    -- (λₗ M).hom
    close

/-- The multiplication law of the restricted action, edited from the right side. -/
theorem mul_smul (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  diagram conventional using ModuleObject
    rhs exchange f past (A ⊴ₗ γ[B,M])               -- f past the inner action
    rhs reassociate action                           -- the canonical display of the side
    rhs apply (ModObj.assoc_flip M)                  -- … ≫ (αₗ B B M).inv ≫ μ ⊵ₗ M ≫ γ
    rhs collect scalars f f                          -- (A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M ≫ γ
    lhs apply (IsMonHom.mul_hom f) under action      -- (f ▷ A ≫ B ◁ f ≫ μ) ⊵ₗ M ≫ γ
    close                                            -- the scalars agree up to interchange

/-- `Mod.scalarRestriction`, rebuilt from the two laws. -/
@[instance_reducible]
def scalarRestriction (M : D) [ModObj B M] : ModObj A M where
  smul := f ⊵ₗ M ≫ γ[B,M]
  one_smul := one_smul f M
  mul_smul := mul_smul f M

/-- `Mod.scalarRestriction_hom`, with Mathlib's statement. -/
lemma scalarRestriction_hom
    (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := Mod.scalarRestriction f M
    letI := Mod.scalarRestriction f N
    IsModHom A g :=
  letI := Mod.scalarRestriction f M
  letI := Mod.scalarRestriction f N
  { smul_hom := by
      diagram conventional using ModuleObject
        rhs exchange f past (A ⊴ₗ g)                 -- f ⊵ₗ M ≫ B ⊴ₗ g ≫ γ
        rhs apply ← (IsModHom.smul_hom (A := B) (f := g))
        close }

/-! ## Checks: the same statements and audits as the re-proof -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement scalarRestriction CategoryTheory.Mod.scalarRestriction

/-- The rebuilt structure is Mathlib's. -/
example (M : D) [ModObj B M] : scalarRestriction f M = Mod.scalarRestriction f M := rfl

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement scalarRestriction_hom CategoryTheory.Mod.scalarRestriction_hom

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction_hom [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4]

end Diagram.Demos.R4

/-- info: 'Diagram.Demos.R4.scalarRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Demos.R4.scalarRestriction
