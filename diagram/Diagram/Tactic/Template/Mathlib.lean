module

public meta import Diagram.Tactic.Template.Command
public import Diagram.Tactic.Template.Command
public meta import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public meta import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Mod
public meta import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Templates bound to Mathlib's classes (PLAN §8.1 T0, first part of T1)

Each template below is extracted from the Mathlib class it names; inheritance follows the
classes' `extends` clauses, so `Bimonoid` gets the monoid and comonoid laws, `HopfMonoid` gets the
bimonoid laws, and `BimonHom` the laws of monoid and comonoid morphisms, without restating
anything by hand.  Extra laws that are lemmas rather than fields are added with `law … := …`.

All laws are declared as theorems `Diagram.Templates.<Template>.<law>`.
-/

@[expose] public section

namespace Diagram.Templates

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj MonoidalLeftAction

universe v₁ u₁

/-- Braided monoidal categories: the braiding is an invertible 2→2 family (a crossing). -/
diagram_template BraidedMonoidal from CategoryTheory.BraidedCategory where
  generator tensorμ := fun (X₁ X₂ Y₁ Y₂ : C) => MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂
  law tensorμ_natural := @MonoidalCategory.tensorμ_natural C _ _ self
  glyph tensorμ "crossing"

/-- Monoid objects `[MonObj A]`: merge `μ`, unit `η`. -/
diagram_template MonoidObject from CategoryTheory.MonObj where
  law mul_assoc_flip := MonObj.mul_assoc_flip X

/-- Comonoid objects `[ComonObj A]`: split `Δ`, counit `ε`. -/
diagram_template ComonoidObject from CategoryTheory.ComonObj

/-- Bimonoids: inherits `MonoidObject` and `ComonoidObject` from `BimonObj`'s parents. -/
diagram_template Bimonoid from CategoryTheory.BimonObj

/-- Hopf monoids: inherits `Bimonoid`; adds the antipode `𝒮` and its two laws. -/
diagram_template HopfMonoid from CategoryTheory.HopfObj

/-- Monoid morphisms `[IsMonHom f]` (the box `f` is the morphism parameter). -/
diagram_template MonHom from CategoryTheory.IsMonHom

/-- Comonoid morphisms `[IsComonHom f]`. -/
diagram_template ComonHom from CategoryTheory.IsComonHom

/-- Bimonoid morphisms: inherits `MonHom` and `ComonHom`. -/
diagram_template BimonHom from CategoryTheory.IsBimonHom

/-- Module objects `[ModObj M X]` over a monoid object of the acting category; the action map
`γ : M ⊙ₗ X ⟶ X` has an acting port `M` and a base port `X`. -/
diagram_template ModuleObject from CategoryTheory.ModObj where
  law assoc_flip := ModObj.assoc_flip (M := M) X

/-- Module morphisms `[IsModHom A f]`. -/
diagram_template ModHom from CategoryTheory.IsModHom

/-- Lax monoidal functors `[F.LaxMonoidal]`: the unit `ε` and the tensorator family `μ X Y`. -/
diagram_template LaxMonoidalFunctor from CategoryTheory.Functor.LaxMonoidal where
  law μ_natural := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F self

end Diagram.Templates
