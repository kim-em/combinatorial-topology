import Diagram.Tactic.Template.Mathlib
import Diagram.Tactic.Template.Palette

/-!
# Inherited laws (T0): `BimonObj`, `HopfObj`, `IsBimonHom`

`Bimonoid` is extracted from `BimonObj`, whose parents `MonObj` and `ComonObj` are bound to
`MonoidObject` and `ComonoidObject`.  The compiler instantiates each parent telescope at the
projection of the subject (`BimonObj.toMonObj self`) and restates every parent law in the child's
telescope, where the kernel checks it.  The statements below are those restatements: each is
quantified over `[BimonObj M]` (resp. `[HopfObj M]`, `[IsBimonHom f]`), not over the parent class.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Tests.Template

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-! ## Restated statements -/

example : ∀ (M : C) [BimonObj M], μ[M] ▷ M ≫ μ = (α_ M M M).hom ≫ M ◁ μ ≫ μ :=
  Bimonoid.mul_assoc
example : ∀ (M : C) [BimonObj M], Δ[M] ≫ ε ▷ M = (λ_ M).inv := Bimonoid.counit_comul
example : ∀ (M : C) [BimonObj M], η[M] ≫ ε[M] = 𝟙 (𝟙_ C) := Bimonoid.one_counit
-- two levels: `MonoidObject → Bimonoid → HopfMonoid`, plus the declared extra `mul_assoc_flip`
example : ∀ (M : C) [HopfObj M], M ◁ μ ≫ μ = (α_ M M M).inv ≫ μ ▷ M ≫ μ[M] :=
  HopfMonoid.mul_assoc_flip
example : ∀ (M : C) [HopfObj M], Δ[M] ≫ M ◁ Δ = Δ ≫ Δ ▷ M ≫ (α_ M M M).hom :=
  HopfMonoid.comul_assoc
example : ∀ {M N : C} [BimonObj M] [BimonObj N] (f : M ⟶ N) [IsBimonHom f],
    f ≫ Δ = Δ ≫ (f ⊗ₘ f) := BimonoidHom.hom_comul
example : ∀ {M N : C} [BimonObj M] [BimonObj N] (f : M ⟶ N) [IsBimonHom f],
    μ ≫ f = (f ⊗ₘ f) ≫ μ := BimonoidHom.mul_hom

/-! ## The registry records the inheritance -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some b := Diagram.Tactic.Template.findTemplate? env `Diagram.Templates.Bimonoid | throwError "no Bimonoid"
  unless b.parents.map (·.name) == #[`Diagram.Templates.MonoidObject, `Diagram.Templates.ComonoidObject] do
    throwError "Bimonoid parents: {b.parents.map (·.name)}"
  for n in [`mul_assoc, `one_mul, `mul_one, `counit_comul, `comul_counit, `comul_assoc,
      `mul_comul, `one_comul, `mul_counit, `one_counit] do
    unless (b.findLaw? n).isSome do throwError "Bimonoid lacks {n}"
  let some h := Diagram.Tactic.Template.findTemplate? env `Diagram.Templates.HopfMonoid | throwError "no Hopf"
  unless h.parents.map (·.name) == #[`Diagram.Templates.Bimonoid] do throwError "HopfMonoid parents"
  unless h.generators.map (·.name) == #[`antipode, `one, `mul, `counit, `comul] do
    throwError "HopfMonoid generators: {h.generators.map (·.name)}"

/-! ## Inherited laws check the instance actually used in the goal

A second, unrelated monoid structure on the carrier of a bimonoid: the bimonoid's inherited law
does not apply to it, the plain monoid law does. -/

example (M : C) [BimonObj M] (other : MonObj M) :
    @MonObj.mul C _ _ M other ▷ M ≫ @MonObj.mul C _ _ M other =
      (α_ M M M).hom ≫ M ◁ @MonObj.mul C _ _ M other ≫ @MonObj.mul C _ _ M other := by
  fail_if_success diagram_rw lhs [Bimonoid.mul_assoc] at 1 2
  diagram_rw lhs [MonoidObject.mul_assoc] at 1 2
  diagram_close

/-! ## A downstream law propagates to the descendants -/

omit [BraidedCategory C] in
/-- A downstream lemma about monoid objects. -/
theorem one_mul_twice (X : C) [MonObj X] :
    η ▷ X ≫ μ ≫ (λ_ X).inv ≫ η ▷ X ≫ μ = (λ_ X).hom := by
  simp

attribute [diagram_law MonoidObject] one_mul_twice

example : ∀ (M : C) [HopfObj M], η ▷ M ≫ μ ≫ (λ_ M).inv ≫ η ▷ M ≫ μ[M] = (λ_ M).hom :=
  HopfMonoid.one_mul_twice
example : ∀ (M : C) [BimonObj M], η ▷ M ≫ μ ≫ (λ_ M).inv ≫ η ▷ M ≫ μ[M] = (λ_ M).hom :=
  Bimonoid.one_mul_twice

end Diagram.Tests.Template
