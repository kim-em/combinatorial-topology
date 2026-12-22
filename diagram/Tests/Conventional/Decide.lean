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

-- A double crossing is not the identity: refuted in the positive braid monoid.
/--
error: diagram [decide/refuted]: the two sides are different positive braids: the class of the left side under far commutation and Yang–Baxter has 1 word(s) and does not contain the right side (certificate checked by `Diagram.Decide.Braid.not_equiv_of_refutes`)
-/
#guard_msgs in
example : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  diagram conventional using BraidedMonoidal
    decide braided

-- With inverse crossings the class is infinite and nothing is refuted.
/--
error: diagram [unsupported/decide]: no decision in `braided`: the two sides are not equal up to interchange and Yang–Baxter moves (1 diagram(s) in the class), but they are not pure braids of one sign, and naturality, hexagons and cancellation of crossings are not searched
-/
#guard_msgs in
example : (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 (X ⊗ Y) := by
  diagram conventional using BraidedMonoidal
    decide braided

end Braided

end Diagram.Tests.Decide
