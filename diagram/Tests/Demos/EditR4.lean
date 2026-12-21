/-
Edit demo (PLAN §11.1 item 4, Tests/Demos/README.md): the saved R4 re-proof with the editor
marker `diagram? […]` (a no-op) before the first step of `mul_smul`.
-/
import Diagram.Tactic.Action
import Mathlib.CategoryTheory.Monoidal.Mod
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Diagram.Widget -- editor panel only

/-!
# R4 re-proved: `Mod.scalarRestriction` (`one_smul`, `mul_smul`) and `Mod.scalarRestriction_hom`

Source: `Mathlib/CategoryTheory/Monoidal/Mod.lean` (Kim Morrison, Paul Lezeau, Robin Carlier;
`MonoidalLeftAction` refactor by Robin Carlier, #25762), from `Mod_.comap`. Same generality as
Mathlib: `C` monoidal acting on an arbitrary category `D`, which need not be monoidal.

Every step is a diagram move on one side of the goal, printed as its layers (`≫` factors).
Structural bookkeeping is done by `action_close`, which closes by *coherence of the action*:
the goal is translated into the collage bicategory of the action and closed by Mathlib's
`bicategory`. The scalar region `Φ ⊵ₗ M` is edited in place with the monoidal tools.

The raw action laws are proved first (PLAN §11.1 item 3), then packaged.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

universe v₁ v₂ u₁ u₂

namespace Diagram.Demos.EditR4

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- The unit law of the restricted action. -/
theorem one_smul (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  action_collect lhs at 1 2                             -- (η ≫ f) ⊵ₗ M ≫ γ
  action_scalar_rw lhs [IsMonHom.one_hom f] at 1 1 2    -- η ⊵ₗ M ≫ γ
  action_rw lhs [ModObj.one_smul M] at 1 2              -- (λₗ M).hom
  action_close

/-- The multiplication law of the restricted action, edited from the right side. -/
theorem mul_smul (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  -- rhs: αₗ, A ⊴ₗ f ⊵ₗ M, A ⊴ₗ γ, f ⊵ₗ M, γ
  diagram? [ModObj.assoc_flip M, IsMonHom.mul_hom f]  -- EDIT
  action_exchange rhs at 3                              -- f past the inner action
  action_rw rhs [ModObj.assoc_flip M] at 4 5            -- … ≫ (αₗ B B M).inv ≫ μ ⊵ₗ M ≫ γ
  -- lhs: the two scalars over `M` are one scalar; apply `mul_hom` under the action
  action_collect lhs at 1 2                             -- (μ ≫ f) ⊵ₗ M ≫ γ
  action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2    -- (f ▷ A ≫ B ◁ f ≫ μ) ⊵ₗ M ≫ γ
  action_scalar_exchange lhs at 1 1                     -- (A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M ≫ γ
  action_close                                          -- coherence of the action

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
      action_exchange rhs at 1                          -- f ⊵ₗ M ≫ B ⊴ₗ g ≫ γ
      action_rw rhs [← IsModHom.smul_hom (A := B) (f := g)] at 2 3
      action_close }

/-- The same, for the rebuilt structure. -/
lemma scalarRestriction_hom'
    (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := scalarRestriction f M
    letI := scalarRestriction f N
    IsModHom A g :=
  letI := scalarRestriction f M
  letI := scalarRestriction f N
  { smul_hom := by
      action_exchange rhs at 1
      action_rw rhs [← IsModHom.smul_hom (A := B) (f := g)] at 2 3
      action_close }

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

end Diagram.Demos.EditR4

/-- info: 'Diagram.Demos.EditR4.scalarRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Demos.EditR4.scalarRestriction

/-- info: 'Diagram.Demos.EditR4.scalarRestriction_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Demos.EditR4.scalarRestriction_hom
