import Diagram.Tactic.Conventional
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Smoke test: sliding morphisms through the tensorator of a lax monoidal functor (PLAN §8.2 C3)
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

namespace Diagram.Tests.Conventional

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

example (F : C ⥤ D) [F.LaxMonoidal] {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ μ F X' Y' = μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram_rw lhs [μ_natural F f g] at 1 3
  diagram_close

/-- The slide inside a whiskered composite, with other material around it. -/
example (F : C ⥤ D) [F.LaxMonoidal] {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (W : D)
    (h : W ⟶ W) :
    h ▷ (F.obj X ⊗ F.obj Y) ≫ W ◁ ((F.map f ⊗ₘ F.map g) ≫ μ F X' Y') =
      W ◁ μ F X Y ≫ h ▷ F.obj (X ⊗ Y) ≫ W ◁ F.map (f ⊗ₘ g) := by
  diagram_rw lhs [μ_natural F f g] at 2 4
  diagram_exchange lhs at 1
  diagram_close

end Diagram.Tests.Conventional
