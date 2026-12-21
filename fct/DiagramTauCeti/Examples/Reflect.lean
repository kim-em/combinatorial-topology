module

public import DiagramTauCeti.Reflect
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# `diagram_reflect`: braided goals in Tau Ceti's free braided category

Each example moves a goal in an arbitrary braided category `C` to the free braided category
`(sig C Set.univ).FreeBraided`. There it is closed by a lemma that holds in every braided category,
or by `monoidal`. The kernel checks the transport back to `C`.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open Diagram.TauCeti.Reflect

namespace Diagram.TauCeti.Examples.Reflect

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- A hexagon, with no opaque arrows. -/
example (X Y Z : C) :
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) := by
  diagram_reflect
  exact hexagon_forward _ _ _

/-- Naturality of the braiding: `f` becomes a coupon, interpreted by itself. -/
example {X Y : C} (f : X ⟶ Y) (Z : C) :
    (f ▷ Z) ≫ (β_ Y Z).hom = (β_ X Z).hom ≫ (Z ◁ f) := by
  diagram_reflect
  exact braiding_naturality_left _ _

/-- Opaque arrows with tensor boundaries, and a structural goal for `monoidal`. -/
example {X Y Z W : C} (f : X ⊗ Y ⟶ Z) (g : Z ⟶ W) :
    (λ_ (X ⊗ Y)).inv ≫ (𝟙_ C ◁ (f ≫ g)) ≫ (λ_ W).hom = f ≫ (ρ_ Z).inv ≫ (g ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ W).hom := by
  diagram_reflect
  monoidal

/-- `⊗≫` and `tensorμ` are unfolded to their structural components. -/
example (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ =
      (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫ (X₁ ◁ (α_ X₂ Y₁ Y₂).inv) ≫
        (X₁ ◁ ((β_ X₂ Y₁).hom ▷ Y₂)) ≫ (X₁ ◁ (α_ Y₁ X₂ Y₂).hom) ≫
          (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv := by
  diagram_reflect
  rfl

example {X Y : C} (f : X ⟶ Y) (g : Y ⊗ 𝟙_ C ⟶ X) :
    f ⊗≫ g = f ≫ (ρ_ Y).inv ≫ g := by
  diagram_reflect
  monoidal

/-- In a theorem (universe parameters, not metavariables), covered by the axiom audit. -/
theorem hexagon_reverse_reflect (X Y Z : C) :
    (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) := by
  diagram_reflect
  exact hexagon_reverse _ _ _

/-- Not an equation of morphisms. -/
example : (1 : ℕ) = 1 := by
  fail_if_success diagram_reflect
  rfl

end Diagram.TauCeti.Examples.Reflect
