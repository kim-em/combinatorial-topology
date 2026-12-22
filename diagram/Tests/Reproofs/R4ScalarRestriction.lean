import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Mod
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R4 re-proved: `Mod.scalarRestriction` (`one_smul`, `mul_smul`) and `Mod.scalarRestriction_hom`

Source: `Mathlib/CategoryTheory/Monoidal/Mod.lean` (Kim Morrison, Paul Lezeau, Robin Carlier;
`MonoidalLeftAction` refactor by Robin Carlier, #25762), from `Mod_.comap`. Same generality as
Mathlib: `C` monoidal acting on an arbitrary category `D`, which need not be monoidal.

Every step is a diagram move on one side of the goal, in the action mode of the conventional
block (`Diagram.Tactic.Block`): no step names a layer.  A step finds its place from what it
names (`exchange f past s`, the unique collectable range of `collect scalars`, the unique scalar
where a rule applies `under action`).  Structural bookkeeping is done by `close`, which closes by
*coherence of the action*: the goal is translated into the collage bicategory of the action and
closed by Mathlib's `bicategory`. The scalar region `Φ ⊵ₗ M` is edited in place with the
monoidal tools.  The layer-tactic form of the same moves (`action_* … at i j`) is the editor
replay `Tests/Widget/ReplayR4.lean`.

The raw action laws are proved first (PLAN §11.1 item 3), then packaged.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped ModObj
open Diagram.Templates

universe v₁ v₂ u₁ u₂

namespace Diagram.Reproofs.R4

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
  -- rhs: αₗ, A ⊴ₗ f ⊵ₗ M, A ⊴ₗ γ, f ⊵ₗ M, γ
  diagram conventional using ModuleObject
    rhs exchange f past (A ⊴ₗ γ[B,M])               -- f past the inner action
    rhs apply (ModObj.assoc_flip M)                  -- … ≫ (αₗ B B M).inv ≫ μ ⊵ₗ M ≫ γ
    -- lhs: the two scalars over `M` are one scalar; apply `mul_hom` under the action
    lhs collect scalars                              -- (μ ≫ f) ⊵ₗ M ≫ γ
    lhs apply (IsMonHom.mul_hom f) under action      -- (f ▷ A ≫ B ◁ f ≫ μ) ⊵ₗ M ≫ γ
    lhs exchange under action                        -- (A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M ≫ γ
    close                                            -- coherence of the action

/-- `Mod.scalarRestriction`, rebuilt from the two laws. -/
@[instance_reducible]
def scalarRestriction (M : D) [ModObj B M] : ModObj A M where
  smul := f ⊵ₗ M ≫ γ[B,M]
  one_smul := one_smul f M
  mul_smul := mul_smul f M

/-- `Mod.scalarRestriction_hom`, with Mathlib's statement. The restricted actions
`γ[A,M] = f ⊵ₗ M ≫ γ[B,M]` are read through the pending instances (no `show`). -/
lemma scalarRestriction_hom
    (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := Mod.scalarRestriction f M
    letI := Mod.scalarRestriction f N
    IsModHom A g :=
  letI := Mod.scalarRestriction f M
  letI := Mod.scalarRestriction f N
  { smul_hom := by
      -- lhs: f ⊵ₗ M, γ, g        rhs: A ⊴ₗ g, f ⊵ₗ N, γ
      diagram conventional using ModuleObject
        rhs exchange f past (A ⊴ₗ g)                 -- f ⊵ₗ M ≫ B ⊴ₗ g ≫ γ
        rhs apply ← (IsModHom.smul_hom (A := B) (f := g))
        close }

/-- The same, for the rebuilt structure. -/
lemma scalarRestriction_hom'
    (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := scalarRestriction f M
    letI := scalarRestriction f N
    IsModHom A g :=
  letI := scalarRestriction f M
  letI := scalarRestriction f N
  { smul_hom := by
      diagram conventional using ModuleObject
        rhs exchange f past (A ⊴ₗ g)
        rhs apply ← (IsModHom.smul_hom (A := B) (f := g))
        close }

/-! ## Statement checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement scalarRestriction CategoryTheory.Mod.scalarRestriction

/-- The rebuilt structure is Mathlib's. -/
example (M : D) [ModObj B M] : scalarRestriction f M = Mod.scalarRestriction f M := rfl

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement scalarRestriction_hom CategoryTheory.Mod.scalarRestriction_hom

/-- Mathlib's fields have the raw laws as types (default transparency). -/
example (M : D) [ModObj B M] : η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom :=
  (Mod.scalarRestriction f M).one_smul

example (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) :=
  (Mod.scalarRestriction f M).mul_smul

/-! ## Dependency audit (denylist R4 of `Tests/MathlibProofs/MANIFEST.md`) -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction_hom [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction_hom' [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4]

end Diagram.Reproofs.R4

/-- info: 'Diagram.Reproofs.R4.scalarRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Reproofs.R4.scalarRestriction

/-- info: 'Diagram.Reproofs.R4.scalarRestriction_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Reproofs.R4.scalarRestriction_hom
