import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Diagram.Widget
import Diagram.Tactic.Template.Breadth

/-!
# Editor fixture: R1 rebuilt by gestures (U4)

`braiding_leftUnitor_aux₂` (Mathlib `Braided/Basic.lean`), with only a marker. The browser harness
rebuilds the proof by clicking: the strand below the crossing and the inverse pair inserted there,
then the hexagon pattern, the naturality rule of the marker, the cancellation, and `close`. The
naturality rule is the one the reader finds in the original proof term: its argument `λ_ 𝟙` is
structural, so the editor cannot infer it from a layer. The cancellation `Iso.hom_inv_id` is not a
template law, so the marker lists it too. In a braided category the strand has no
dual, so the cup/cap entry is refused with `rule/unlicensed`.
-/

open CategoryTheory MonoidalCategory

namespace Diagram.Tests.Widget.EditorInsertR1

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  diagram? [BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom, Iso.hom_inv_id]

end Diagram.Tests.Widget.EditorInsertR1
