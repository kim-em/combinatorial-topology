import Diagram.Tactic.Braided

/-!
# Regression tests for crossings (`diagram_slide`, `diagram_expand`, folds, insertions)

Each of the eight naturality forms (hom/inv crossing × left/right strand × morphism above/below),
a slide along part of a compound strand, a Yang–Baxter move (a crossing sliding through a crossing
of a compound strand), hexagon folds with inferred arguments, and refusals.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Diagram.Tests.Conventional.Crossings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A A' B B' D : C} (f : A ⟶ A') (g : B ⟶ B')

-- hom crossing, morphism above, on the A / B strand
example : f ▷ B ≫ (β_ A' B).hom = (β_ A B).hom ≫ B ◁ f := by
  diagram_slide lhs at 1; diagram_close
example : A ◁ g ≫ (β_ A B').hom = (β_ A B).hom ≫ g ▷ A := by
  diagram_slide lhs at 1; diagram_close
-- hom crossing, morphism below
example : (β_ A B).hom ≫ B ◁ f = f ▷ B ≫ (β_ A' B).hom := by
  diagram_slide lhs at 1; diagram_close
example : (β_ A B).hom ≫ g ▷ A = A ◁ g ≫ (β_ A B').hom := by
  diagram_slide lhs at 1; diagram_close
-- inv crossing (`B ⊗ A ⟶ A ⊗ B`), morphism above
example : g ▷ A ≫ (β_ A B').inv = (β_ A B).inv ≫ A ◁ g := by
  diagram_slide lhs at 1; diagram_close
example : B ◁ f ≫ (β_ A' B).inv = (β_ A B).inv ≫ f ▷ B := by
  diagram_slide lhs at 1; diagram_close
-- inv crossing, morphism below
example : (β_ A B).inv ≫ f ▷ B = B ◁ f ≫ (β_ A' B).inv := by
  diagram_slide lhs at 1; diagram_close
example : (β_ A B).inv ≫ A ◁ g = g ▷ A ≫ (β_ A B').inv := by
  diagram_slide lhs at 1; diagram_close

/-- A morphism on part of a compound strand, under a whisker. -/
example : D ◁ (f ▷ B ▷ B ≫ (β_ (A' ⊗ B) B).hom) =
    D ◁ ((β_ (A ⊗ B) B).hom ≫ B ◁ f ▷ B) := by
  diagram_slide lhs at 1
  diagram_close

/-- Yang–Baxter as naturality: a crossing slides through a crossing of a compound strand. -/
example : (β_ A B).hom ▷ D ≫ (β_ (B ⊗ A) D).hom = (β_ (A ⊗ B) D).hom ≫ D ◁ (β_ A B).hom := by
  diagram_slide lhs at 1
  diagram_close

/-- The braid relation, from the hexagons and naturality. -/
example : (β_ A B).hom ▷ D ⊗≫ B ◁ (β_ A D).hom ⊗≫ (β_ B D).hom ▷ A =
    (α_ A B D).hom ≫ A ◁ (β_ B D).hom ⊗≫ (β_ A D).hom ▷ B ⊗≫ D ◁ (β_ A B).hom ≫
      (α_ D B A).inv := by
  diagram_rw lhs [← braiding_tensor_right_hom] at 1 2   -- β_A(B⊗D), β_BD ▷ A
  diagram_slide lhs at 1                               -- A ◁ β_BD, β_A(D⊗B)
  diagram_expand lhs at 2                              -- A ◁ β_BD, β_AD ▷ B, D ◁ β_AB
  diagram_close

/-- `diagram_expand` undoes the hexagon folds. -/
example : (β_ (A ⊗ B) (D ⊗ A)).hom = (β_ (A ⊗ B) (D ⊗ A)).hom := by
  diagram_expand lhs
  diagram_expand rhs
  diagram_close

/-- Refusals: a morphism not on a strand of the crossing, and nothing to expand. -/
example (h : D ⟶ D) : h ▷ (A ⊗ B) ≫ D ◁ (β_ A B).hom = D ◁ (β_ A B).hom ≫ h ▷ (B ⊗ A) := by
  fail_if_success diagram_slide lhs at 1
  fail_if_success diagram_expand lhs
  diagram_close

/-- Insertion of an inverse pair, under whiskers, at a chosen wire. -/
example : (β_ A B).hom ▷ D ▷ D = (β_ A B).hom ▷ D ▷ D ⊗≫ B ◁ A ◁ (β_ D D).hom ⊗≫
    B ◁ A ◁ (β_ D D).inv ⊗≫ 𝟙 (((B ⊗ A) ⊗ D) ⊗ D) := by
  fail_if_success diagram_insert rhs [← Iso.hom_inv_id (β_ A B)] at 1 wire 2
  diagram_insert lhs [← Iso.hom_inv_id (β_ D D)] at 1
  diagram_close

end Diagram.Tests.Conventional.Crossings
