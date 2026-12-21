import Diagram.Tactic.Template.Mathlib
import Diagram.Tactic.Action

/-!
# Module bindings (T0): `ModObj` over a general left action

`ModuleObject` is extracted from `ModObj`: its telescope has two categories, the action
`[MonoidalLeftAction C D]` (`D` need not be monoidal), the monoid object `M` of `C` (so it *uses*
`MonoidObject`), the object `X` of `D` and the subject `[ModObj M X]`.  The action map
`γ : M ⊙ₗ X ⟶ X` has an *acting* port `M` and a *base* port `X`.

R4's `scalarRestriction` is reproved with the action tactics using only template law names.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open Diagram.Templates

universe v₁ v₂ u₁ u₂

/--
info: template Diagram.Templates.ModuleObject (schema 1, version 1)
binding: some (CategoryTheory.ModObj)
parents: []
uses: [Diagram.Templates.MonoidObject]
telescope:
  (C : Type u₁) — category
  (inst✝⁴ : Category.{v₁, u₁} C) — instance
  (inst✝³ : MonoidalCategory C) — instance
  (D : Type u₂) — category
  (inst✝² : Category.{v₂, u₂} D) — instance
  (inst✝¹ : MonoidalLeftAction C D) — instance
  (M : C) — object
  (inst✝ : MonObj M) — instance
  (X : D) — object
  (self : ModObj M X) — instance
generators:
  smul : [M, X] → [X] [merge]
laws:
  one_smul ↔ : [one, smul] ⟶ []
  mul_smul ↔ : [mul, smul] ⟶ [smul]
  assoc_flip ↔ : [smul] ⟶ [mul, smul]
-/
#guard_msgs in
#diagram_template ModuleObject

open Lean Elab Command in
run_cmd do
  let some t := Diagram.Tactic.Template.findTemplate? (← getEnv) `Diagram.Templates.ModuleObject
    | throwError "missing"
  let some g := t.findGenerator? `smul | throwError "no smul"
  unless g.src.map (·.sort) == #[.acting, .base] && g.tgt.map (·.sort) == #[.base] do
    throwError "wrong port sorts"

namespace Diagram.Tests.Template

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- `Mod.scalarRestriction`, with template laws only. -/
@[instance_reducible]
def scalarRestriction (M : D) [ModObj B M] : ModObj A M where
  smul := f ⊵ₗ M ≫ γ[B,M]
  one_smul := by
    action_collect lhs at 1 2                              -- (η ≫ f) ⊵ₗ M ≫ γ
    action_scalar_rw lhs [MonoidHom.one_hom] at 1 1 2      -- η ⊵ₗ M ≫ γ
    action_rw lhs [ModuleObject.one_smul] at 1 2
    action_close
  mul_smul := by
    action_exchange rhs at 3
    action_rw rhs [ModuleObject.assoc_flip] at 4 5
    action_collect rhs at 1 5
    action_collect lhs at 1 2
    action_scalar_rw lhs [MonoidHom.mul_hom] at 1 1 2
    action_scalar_exchange lhs at 1 1
    action_close

/-- `Mod.scalarRestriction_hom`, with the module-morphism template law. -/
lemma scalarRestriction_hom (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := scalarRestriction f M
    letI := scalarRestriction f N
    IsModHom A g :=
  letI := scalarRestriction f M
  letI := scalarRestriction f N
  { smul_hom := by
      show (f ⊵ₗ M ≫ γ[B,M]) ≫ g = A ⊴ₗ g ≫ f ⊵ₗ N ≫ γ[B,N]
      action_exchange rhs at 1
      action_rw rhs [← ModuleHom.smul_hom] at 2 3
      action_close }

end Diagram.Tests.Template

/-- info: 'Diagram.Tests.Template.scalarRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Tests.Template.scalarRestriction
