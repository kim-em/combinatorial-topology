import Diagram.Widget
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Editor fixture: a bicategory goal (U2)

T1's `rightZigzag_idempotent_of_left_triangle` after one exchange: the zigzag `h` is the
non-contiguous selection `{1, 4}` of the left-hand side.  The objects `a`, `b` label the regions
between the wires.
-/

open CategoryTheory Bicategory

namespace Diagram.Tests.Widget.EditorBicat

universe w₁ v₁ u₁

variable {𝔅 : Type u₁} [Bicategory.{w₁, v₁} 𝔅] {a b : 𝔅} {f : a ⟶ b} {g : b ⟶ a}

example (u : 𝟙 a ⟶ f ≫ g) (c : g ≫ f ⟶ 𝟙 b) (h : leftZigzag u c = (λ_ _).hom ≫ (ρ_ _).inv) :
    rightZigzag u c ⊗≫ rightZigzag u c = rightZigzag u c := by
  diagram_exchange lhs at 2
  diagram? [h]

end Diagram.Tests.Widget.EditorBicat
