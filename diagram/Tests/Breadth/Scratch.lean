import Diagram.Tactic.Bicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

open CategoryTheory Bicategory

universe w v u
variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}
  {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

open Bicategory.Adjunction in
example (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    leftZigzag (compUnit adj₁ adj₂) (compCounit adj₁ adj₂) = (λ_ _).hom ≫ (ρ_ _).inv := by
  dsimp only [compUnit, compCounit]
  diagram_show
  diagram_exchange lhs at 2
  diagram_show
  diagram_rw lhs [adj₁.left_triangle] at 1 2
  diagram_show
  diagram_rw lhs [adj₂.left_triangle] at 1 2
  diagram_close
