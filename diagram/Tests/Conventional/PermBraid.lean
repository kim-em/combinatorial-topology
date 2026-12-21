import Diagram.Tactic.Braided

/-!
# Regression tests for `diagram_braid` (permutation braids)

Yang–Baxter in both directions for positive and inverse crossings, a far commutation, the longest
permutation of four strands, hexagons (crossings of compound strands), `tensorμ`, the empty braid,
and refusals: a double crossing, mixed signs, different permutations and a non-braid layer.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Diagram.Tests.Conventional.PermBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (W X Y Z : C)

-- Yang–Baxter, as Mathlib states it, and backwards.
example : (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
    Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
      (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom := by
  diagram_braid

example : X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
      (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom =
    (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
    Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom := by
  diagram_braid

-- Inverse crossings.
example : (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X ≫ (α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫
      (α_ Y X Z).inv ≫ (β_ X Y).inv ▷ Z ≫ (α_ X Y Z).hom =
      Z ◁ (β_ X Y).inv ≫ (α_ Z X Y).inv ≫ (β_ X Z).inv ▷ Y ≫ (α_ X Z Y).hom ≫
        X ◁ (β_ Y Z).inv := by
  diagram_braid

-- Far commutation.
example : (β_ W X).hom ▷ (Y ⊗ Z) ≫ (X ⊗ W) ◁ (β_ Y Z).hom =
    (W ⊗ X) ◁ (β_ Y Z).hom ≫ (β_ W X).hom ▷ (Z ⊗ Y) := by
  diagram_braid

-- A hexagon: the crossing of `X` with `Y ⊗ Z` is expanded first.
example : (β_ X (Y ⊗ Z)).hom =
    (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv := by
  diagram_braid

-- The longest permutation of four strands, as two different reduced words.
example : (β_ (W ⊗ X) (Y ⊗ Z)).hom =
    𝟙 _ ⊗≫ W ◁ (β_ X Y).hom ▷ Z ⊗≫ (β_ W Y).hom ▷ (X ⊗ Z) ⊗≫ (Y ⊗ W) ◁ (β_ X Z).hom ⊗≫
      Y ◁ (β_ W Z).hom ▷ X ⊗≫ 𝟙 _ := by
  diagram_braid

-- Six crossings on four strands: the inverse of the full twist's half on `W X Y Z`.
example : (β_ W (X ⊗ Y ⊗ Z)).hom ≫ (β_ X (Y ⊗ Z)).hom ▷ W ≫ ((β_ Y Z).hom ▷ X) ▷ W =
    𝟙 _ ⊗≫ W ◁ X ◁ (β_ Y Z).hom ⊗≫ W ◁ (β_ X (Z ⊗ Y)).hom ⊗≫ (β_ W (Z ⊗ Y ⊗ X)).hom ⊗≫ 𝟙 _ := by
  diagram_braid

-- `tensorμ` is the middle crossing.
example : tensorμ W X Y Z = (α_ W X (Y ⊗ Z)).hom ≫ W ◁ (α_ X Y Z).inv ≫
    W ◁ (β_ X Y).hom ▷ Z ≫ W ◁ (α_ Y X Z).hom ≫ (α_ W Y (X ⊗ Z)).inv := by
  diagram_braid

-- The empty braid.
example : (α_ X Y Z).hom ≫ (α_ X Y Z).inv = 𝟙 _ := by
  diagram_braid

/--
error: diagram_braid: on the left side, two strands cross twice. Only permutation braids are decided: a double crossing is not the identity in a braided category.
-/
#guard_msgs in
example : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  diagram_braid

/--
error: diagram_braid: the left side mixes positive and inverse crossings. Its braid is not determined by a permutation, so `diagram_braid` does not decide it.
-/
#guard_msgs in
example : (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 _ := by
  diagram_braid

/--
error: diagram_braid: the two sides permute the strands differently ([1, 0, 2] and [0, 2, 1]), so they are different braids
-/
#guard_msgs in
example : (β_ X X).hom ▷ X = (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv := by
  diagram_braid

/--
error: diagram_braid: the left side is not a braid: it has the layer
  f
-/
#guard_msgs in
example (f : X ⟶ Y) : f ▷ Z ≫ (β_ Y Z).hom = (β_ X Z).hom ≫ Z ◁ f := by
  diagram_braid

end Diagram.Tests.Conventional.PermBraid
