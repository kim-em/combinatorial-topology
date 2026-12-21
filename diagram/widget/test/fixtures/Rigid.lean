import Diagram.Widget
import Diagram.Tactic.Template.Breadth

/-!
# Editor fixture: cups and caps (M4)

A snake in a rigid category. `RigidPairing` declares `glyph coevaluation "cup"` and
`glyph evaluation "cap"`, so the panel draws the two layers as turning strands, not boxes.
-/

open CategoryTheory MonoidalCategory

namespace Diagram.Tests.Widget.EditorRigid

example {C : Type} [Category C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y]
    (h : (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X) :
    (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X := by
  diagram?
  exact h

end Diagram.Tests.Widget.EditorRigid
