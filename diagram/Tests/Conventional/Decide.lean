import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib

/-!
# `decide` and complete `normalize planar` / `normalize braided` (PLAN §7.2 N5)

`planar` decides equality in the free monoidal category on the atoms of the goal
(`Diagram.Decide.Planar`), and `braided` decides equality of positive braids
(`Diagram.Decide.Braid`).  The cases here are the ones the bubble form `exchangeNormalize` misses:
components with no wires between them, which can pass each other on either side.
-/

open CategoryTheory MonoidalCategory
open Diagram.Templates

universe v u

namespace Diagram.Tests.Decide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A B X Y Z : C}

section Planar

variable (φ ψ : 𝟙_ C ⟶ 𝟙_ C) (ε : A ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ B) (f : A ⊗ B ⟶ X)

/-- Two scalars commute.  The bubble form keeps both orders, so this needs the class search. -/
example : φ ≫ ψ = ψ ≫ φ := by
  diagram conventional using BraidedMonoidal
    normalize planar

example : φ ≫ ψ = ψ ≫ φ := by
  diagram conventional using BraidedMonoidal
    decide

/-- A counit above a unit equals the unit on either side of the counit. -/
example : ε ≫ η = (λ_ A).inv ≫ η ▷ A ≫ B ◁ ε ≫ (ρ_ B).hom := by
  diagram conventional using BraidedMonoidal
    decide

example : ε ≫ η = (ρ_ A).inv ≫ A ◁ η ≫ ε ▷ B ≫ (λ_ B).hom := by
  diagram conventional using BraidedMonoidal
    decide planar

example : (λ_ A).inv ≫ η ▷ A ≫ B ◁ ε ≫ (ρ_ B).hom =
    (ρ_ A).inv ≫ A ◁ η ≫ ε ▷ B ≫ (λ_ B).hom := by
  diagram conventional using BraidedMonoidal
    normalize planar

/-- The side forms are canonical: both sides normalise to the same diagram. -/
example : (λ_ A).inv ≫ η ▷ A ≫ B ◁ ε ≫ (ρ_ B).hom =
    (ρ_ A).inv ≫ A ◁ η ≫ ε ▷ B ≫ (λ_ B).hom := by
  diagram conventional using BraidedMonoidal
    lhs normalize planar
    rhs normalize planar
    normalize monoidal

-- A scalar between the inputs of `f` cannot leave the region it is in: refuted.
/--
error: diagram [decide/refuted]: the two sides are not equal in the free monoidal category on their 2 atoms: the class of the left side under interchange has 1 diagram(s) and does not contain the right side (certificate checked by `Diagram.Decide.Planar.not_equiv_of_refutes`). Relations between the atoms are not used
-/
#guard_msgs in
example : (ρ_ A).inv ▷ B ≫ (A ◁ φ) ▷ B ≫ (ρ_ A).hom ▷ B ≫ f = f ≫ (λ_ X).inv ≫ φ ▷ X ≫ (λ_ X).hom := by
  diagram conventional using BraidedMonoidal
    decide

-- `normalize planar` reports the same refutation.
/--
error: diagram [coherence/failed]: the two sides do not have the same normal form in the profile `planar` (structural isomorphisms and interchange of independent layers)
the two sides are not equal in the free monoidal category on their 2 atoms: the class of the left side under interchange has 1 diagram(s) and does not contain the right side (certificate checked by `Diagram.Decide.Planar.not_equiv_of_refutes`). Relations between the atoms are not used
-/
#guard_msgs in
example : (ρ_ A).inv ▷ B ≫ (A ◁ φ) ▷ B ≫ (ρ_ A).hom ▷ B ≫ f = f ≫ (λ_ X).inv ≫ φ ▷ X ≫ (λ_ X).hom := by
  diagram conventional using BraidedMonoidal
    normalize planar

-- Only `planar` and `braided` are decided.
/-- error: diagram [unsupported/decide]: `decide monoidal` is not a decision: `decide` decides the free fragments of `planar` and `braided`; use `normalize monoidal` -/
#guard_msgs in
example : φ = φ := by
  diagram conventional using BraidedMonoidal
    decide monoidal

end Planar

section Braided

/-- `σ₁σ₂σ₁σ₁ = σ₂σ₁σ₂σ₁` on single strands: a positive braid that is not a permutation braid. -/
example : (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
      (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (β_ Z Y).hom ▷ X ≫ (α_ Y Z X).hom =
    X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
      Z ◁ (β_ X Y).hom ≫ (α_ Z Y X).inv ≫ (β_ Z Y).hom ▷ X ≫ (α_ Y Z X).hom := by
  diagram conventional using BraidedMonoidal
    decide braided

-- A double crossing is not the identity: refuted by Artin's action.
/--
error: diagram [decide/refuted]: the two sides are different braids: Artin's action on the free group differs (checked by `Diagram.Decide.BraidGroup.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category
-/
#guard_msgs in
example : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- Crossings of both signs: a crossing and its inverse cancel. -/
example : (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 (X ⊗ Y) := by
  diagram conventional using BraidedMonoidal
    decide braided

example : (β_ X Y).inv ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- `σ₁σ₂σ₁⁻¹ = σ₂⁻¹σ₁σ₂`: a mixed relation, which needs the half twist. -/
example : (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
      (α_ Y Z X).inv ≫ (β_ Z Y).inv ▷ X ≫ (α_ Z Y X).hom =
    X ◁ (β_ Z Y).inv ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
      Z ◁ (β_ X Y).hom := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- `normalize braided` uses the same decision. -/
example : (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
      (α_ Y Z X).inv ≫ (β_ Z Y).inv ▷ X ≫ (α_ Z Y X).hom =
    X ◁ (β_ Z Y).inv ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
      Z ◁ (β_ X Y).hom := by
  diagram conventional using BraidedMonoidal
    normalize braided

/-- Compound strands are expanded first: `β_{X⊗Y,Z}` followed by its inverse. -/
example : (β_ (X ⊗ Y) Z).hom ≫ (β_ (X ⊗ Y) Z).inv = 𝟙 _ := by
  diagram conventional using BraidedMonoidal
    decide braided

-- `σ₁σ₂⁻¹ ≠ σ₂⁻¹σ₁`, on one object.
/--
error: diagram [decide/refuted]: the two sides are different braids: Artin's action on the free group differs (checked by `Diagram.Decide.BraidGroup.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category
-/
#guard_msgs in
example : (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).inv =
    X ◁ (β_ X X).inv ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- Four strands with three inverse crossings: `σ₃σ₂⁻¹σ₁⁻¹σ₂σ₁σ₂σ₃⁻¹ = σ₁`. -/
example : X ◁ X ◁ (β_ X X).hom ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ (β_ X X).inv ▷ X ▷ X ⊗≫
    X ◁ (β_ X X).hom ▷ X ⊗≫ (β_ X X).hom ▷ X ▷ X ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
    X ◁ X ◁ (β_ X X).inv =
    𝟙 (X ⊗ X ⊗ X ⊗ X) ⊗≫ (β_ X X).hom ▷ X ▷ X ⊗≫ 𝟙 (X ⊗ X ⊗ X ⊗ X) := by
  diagram conventional using BraidedMonoidal
    decide braided

-- Naturality of the crossing is decided for atoms with one input and one output wire
-- (`Tests/Conventional/DecideBeads.lean`), not for other atoms: no decision.
/--
error: diagram [unsupported/decide]: no decision in `braided`: the two sides are not equal up to interchange and Yang–Baxter moves (1 diagram(s) in the class), but they are not braids of single strands, and naturality of crossings, hexagons and cancellation of crossings are not searched
-/
#guard_msgs in
example {W : C} (f : X ⊗ Y ⟶ Z) : f ▷ W ≫ (β_ Z W).hom = (β_ (X ⊗ Y) W).hom ≫ W ◁ f := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- `side normalize braided` puts a braid in Garside's normal form, so equal braids get the same
side form: here `σ₁σ₂σ₁⁻¹` and `σ₂⁻¹σ₁σ₂`. -/
example : (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
      (α_ Y Z X).inv ≫ (β_ Z Y).inv ▷ X ≫ (α_ Z Y X).hom =
    X ◁ (β_ Z Y).inv ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
      Z ◁ (β_ X Y).hom := by
  diagram conventional using BraidedMonoidal
    lhs normalize braided
    rhs normalize braided
    normalize monoidal

/-- A crossing followed by its inverse normalises to the identity. -/
example : (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 (X ⊗ Y) := by
  diagram conventional using BraidedMonoidal
    lhs normalize braided
    normalize monoidal

/-- Negative powers of the half twist: `σ₁⁻¹σ₂⁻¹σ₁⁻¹ = σ₂⁻¹σ₁⁻¹σ₂⁻¹`, both normalised to `Δ⁻¹`. -/
example : (α_ X X X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).inv ≫
      (α_ X X X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom =
    X ◁ (β_ X X).inv ≫ (α_ X X X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom ≫
      X ◁ (β_ X X).inv := by
  diagram conventional using BraidedMonoidal
    lhs normalize braided
    rhs normalize braided
    normalize monoidal

/-- Strands carrying different objects, crossings of both signs (by reflection): on four strands,
`σ₂σ₁⁻¹σ₃σ₂ = σ₂σ₃σ₁⁻¹σ₂`, after inserting and cancelling a pair. -/
example {W : C} : 𝟙 (A ⊗ B ⊗ X ⊗ W) ⊗≫ A ◁ (β_ B X).hom ▷ W ⊗≫ (β_ X A).inv ▷ (B ⊗ W) ⊗≫
      X ◁ A ◁ (β_ B W).hom ⊗≫ X ◁ (β_ A W).hom ▷ B ⊗≫ 𝟙 (X ⊗ W ⊗ A ⊗ B) =
    𝟙 (A ⊗ B ⊗ X ⊗ W) ⊗≫ A ◁ (β_ B X).hom ▷ W ⊗≫ A ◁ X ◁ (β_ B W).hom ⊗≫
      A ◁ X ◁ (β_ W B).hom ⊗≫ A ◁ X ◁ (β_ W B).inv ⊗≫
      (β_ X A).inv ▷ (W ⊗ B) ⊗≫ X ◁ (β_ A W).hom ▷ B ⊗≫ 𝟙 (X ⊗ W ⊗ A ⊗ B) := by
  diagram conventional using BraidedMonoidal
    decide braided

set_option diagram.braidReflect false in
/-- The same, with every move replayed as a rewrite of the expression. -/
example {W : C} : 𝟙 (A ⊗ B ⊗ X ⊗ W) ⊗≫ A ◁ (β_ B X).hom ▷ W ⊗≫ (β_ X A).inv ▷ (B ⊗ W) ⊗≫
      X ◁ A ◁ (β_ B W).hom ⊗≫ X ◁ (β_ A W).hom ▷ B ⊗≫ 𝟙 (X ⊗ W ⊗ A ⊗ B) =
    𝟙 (A ⊗ B ⊗ X ⊗ W) ⊗≫ A ◁ (β_ B X).hom ▷ W ⊗≫ A ◁ X ◁ (β_ B W).hom ⊗≫
      A ◁ X ◁ (β_ W B).hom ⊗≫ A ◁ X ◁ (β_ W B).inv ⊗≫
      (β_ X A).inv ▷ (W ⊗ B) ⊗≫ X ◁ (β_ A W).hom ▷ B ⊗≫ 𝟙 (X ⊗ W ⊗ A ⊗ B) := by
  diagram conventional using BraidedMonoidal
    decide braided

set_option diagram.braidReflect false in
/-- Side normal forms with every move replayed. -/
example : (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
      (α_ Y Z X).inv ≫ (β_ Z Y).inv ▷ X ≫ (α_ Z Y X).hom =
    X ◁ (β_ Z Y).inv ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
      Z ◁ (β_ X Y).hom := by
  diagram conventional using BraidedMonoidal
    lhs normalize braided
    rhs normalize braided
    normalize monoidal

end Braided

end Diagram.Tests.Decide
