import Diagram.Tactic.Template.Mathlib
import Diagram.Tactic.Template.Palette

/-!
# Typed telescopes and generator families (T0)

* A template extracted from a class: `HopfMonoid` (from `HopfObj`): universe parameters, the
  category, its instances, the object and the subject, each classified.
* Families: `LaxMonoidalFunctor` has the tensorator `μ X Y` (a family of arity 2) whose ports depend on
  the family binders; `BraidedMonoidal` has the braiding (an invertible 2 → 2 family).
* A template with an explicit telescope, declared generators and a law (the C3 smoke test
  `LaxTensor`), used by name with `diagram_rw`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

universe v₁ v₂ u₁ u₂

/--
info: template Diagram.Templates.HopfMonoid (schema 1, version 1)
binding: some (CategoryTheory.HopfObj)
parents: [Diagram.Templates.Bimonoid]
uses: [Diagram.Templates.BraidedMonoidal]
telescope:
  (C : Type u₁) — category
  (inst✝² : Category.{v₁, u₁} C) — instance
  (inst✝¹ : MonoidalCategory C) — instance
  (inst✝ : BraidedCategory C) — instance
  (X : C) — object
  (self : HopfObj X) — instance
generators:
  antipode : [X] → [X] [box]
  one : [] → [X] [unit] (from Diagram.Templates.Bimonoid)
  mul : [X, X] → [X] [merge] (from Diagram.Templates.Bimonoid)
  counit : [X] → [] [counit] (from Diagram.Templates.Bimonoid)
  comul : [X] → [X, X] [split] (from Diagram.Templates.Bimonoid)
laws:
  antipode_left ↔ : [comul, antipode, mul] ⟶ [counit, one]
  antipode_right ↔ : [comul, antipode, mul] ⟶ [counit, one]
  mul_comul ↔ : [mul, comul] ⟶ [comul, tensorμ, mul] (from Diagram.Templates.Bimonoid)
  one_comul ↔ : [one, comul] ⟶ [one] (from Diagram.Templates.Bimonoid)
  mul_counit ↔ : [mul, counit] ⟶ [counit] (from Diagram.Templates.Bimonoid)
  one_counit ↔ : [one, counit] ⟶ [] (from Diagram.Templates.Bimonoid)
  one_mul ↔ : [one, mul] ⟶ [] (from Diagram.Templates.Bimonoid)
  mul_one ↔ : [one, mul] ⟶ [] (from Diagram.Templates.Bimonoid)
  mul_assoc ↔ : [mul] ⟶ [mul] (from Diagram.Templates.Bimonoid)
  mul_assoc_flip ↔ : [mul] ⟶ [mul] (from Diagram.Templates.Bimonoid)
  counit_comul ↔ : [comul, counit] ⟶ [] (from Diagram.Templates.Bimonoid)
  comul_counit ↔ : [comul, counit] ⟶ [] (from Diagram.Templates.Bimonoid)
  comul_assoc ↔ : [comul] ⟶ [comul] (from Diagram.Templates.Bimonoid)
-/
#guard_msgs in
#diagram_template HopfMonoid

#guard_msgs (drop info) in
#diagram_template LaxMonoidalFunctor

open Lean Elab Command Diagram.Theory.Template in
run_cmd do
  let env ← getEnv
  let some t := Diagram.Tactic.Template.findTemplate? env `Diagram.Templates.LaxMonoidalFunctor
    | throwError "missing"
  unless t.params.map (·.kind) ==
      #[.category, .inst, .inst, .category, .inst, .inst, .object, .inst] do
    throwError "LaxMonoidal parameter kinds"
  let some mu := t.findGenerator? `μ | throwError "no μ"
  unless mu.familyArity == 2 && mu.src.size == 2 && mu.tgt.size == 1 do throwError "μ ports"
  let some b := Diagram.Tactic.Template.findTemplate? env `Diagram.Templates.BraidedMonoidal
    | throwError "missing"
  let some br := b.findGenerator? `braiding | throwError "no braiding"
  unless br.invertible && br.familyArity == 2 && br.defaultShape == "crossing" do
    throwError "braiding"

namespace Diagram.Tests.Template

/-- The C3 smoke-test template, with an explicit telescope. -/
diagram_template LaxTensor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] where
  generator unit := Functor.LaxMonoidal.ε F
  generator mu := Functor.LaxMonoidal.μ F
  law slide := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F _
  glyph mu "merge_with_functor_boundary"

open Lean Elab Command Diagram.Theory.Template in
run_cmd do
  let some t := Diagram.Tactic.Template.findTemplate? (← getEnv)
      `Diagram.Tests.Template.LaxTensor | throwError "missing"
  unless t.subject == some 7 && t.binding == some ``Functor.LaxMonoidal do throwError "subject"
  unless t.params[6]!.kind == .object do throwError "F is an object of the functor category"
  unless (t.findGenerator? `mu).any (·.defaultShape == "merge_with_functor_boundary") do
    throwError "glyph"

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- PLAN §8.2 C3, first smoke test: slide two morphisms through the tensorator, by the
template law's name. -/
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram_rw lhs [LaxTensor.slide] at 1 3
  diagram_close

/-- Two functors in one goal: the law is instantiated at the functor of the selection. -/
example (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') (h : F.obj (X' ⊗ Y') ⟶ G.obj X ⊗ G.obj Y) :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' ≫ h ≫ Functor.LaxMonoidal.μ G X Y =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) ≫ h ≫ Functor.LaxMonoidal.μ G X Y := by
  diagram_rw lhs [LaxTensor.slide] at 1 3
  diagram_close

end Diagram.Tests.Template
