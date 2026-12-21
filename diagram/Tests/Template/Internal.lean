import Diagram.Tactic.Template.Internal
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Internal (free) templates (T0)

An internal template declares generating objects, generators with ordered ports and relations.
It compiles to a `Signature`, typed free generators and relations between parallel free terms;
a model in a monoidal category interprets them, and satisfaction of a relation is a theorem.
Here: the free monoid signature, its model in any `[MonObj A]`, and the proof that the model
satisfies the relations, using the monoid laws.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj
open Diagram.Theory.Template Free

namespace Diagram.Tests.Template

/-- The walking monoid, as a free signature. -/
diagram_template IMonoid internal where
  object a
  generator mu : a a → a
  generator eta : → a
  relation assoc : (mu ⊗ᶠ wires [a]) ≫ᶠ mu = (wires [a] ⊗ᶠ mu) ≫ᶠ mu
  relation unit_left : (eta ⊗ᶠ wires [a]) ≫ᶠ mu = wires [a]

/--
info: template Diagram.Tests.Template.IMonoid (schema 1, version 1)
binding: none
parents: []
uses: []
telescope:
  ⏎
generators:
  mu : [a, a] → [a] [merge]
  eta : [] → [a] [unit]
laws:
  assoc ↔ : [] ⟶ []
  unit_left ↔ : [] ⟶ []
-/
#guard_msgs in
#diagram_template IMonoid

-- generators are typed by their ordered ports
example : Free.Hom IMonoid.sig [.a, .a] [.a] := IMonoid.mu
example : Free.Hom IMonoid.sig [] [.a] := IMonoid.eta

/-- Two different coupons with equal boundaries stay different. -/
diagram_template TwoCoupons internal where
  object a
  generator f : a → a
  generator g : a → a

example : TwoCoupons.f ≠ TwoCoupons.g := by
  intro h; cases h

/-! ## A model, and satisfaction of the relations -/

variable {C : Type*} [Category C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The model of the walking monoid at a monoid object. -/
def IMonoid.model : IMonoid.sig.Model C where
  obj _ := A
  gen
    | .mu => μ[A]
    | .eta => η[A]

theorem IMonoid.model_assoc : (IMonoid.model A).Holds IMonoid.assoc := by
  show ((A ◁ 𝟙 (A ⊗ A) ≫ (α_ A A A).inv) ≫ (μ ⊗ₘ 𝟙 A) ≫ 𝟙 (A ⊗ A)) ≫ μ =
    (𝟙 (A ⊗ A ⊗ A) ≫ (𝟙 A ⊗ₘ μ) ≫ 𝟙 (A ⊗ A)) ≫ μ
  simp [MonObj.mul_assoc]

theorem IMonoid.model_unit_left : (IMonoid.model A).Holds IMonoid.unit_left := by
  show ((λ_ A).inv ≫ (η ⊗ₘ 𝟙 A) ≫ 𝟙 (A ⊗ A)) ≫ μ = 𝟙 A
  simp

end Diagram.Tests.Template

/-- info: 'Diagram.Tests.Template.IMonoid.model_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Tests.Template.IMonoid.model_assoc
