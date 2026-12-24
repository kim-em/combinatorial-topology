import Diagram.Tactic.Select
import Mathlib.CategoryTheory.Monoidal.Category
import Diagram.Widget -- editor only

/-!
# Editor fixture: duplicate display names and long Unicode labels

PLAN §11.2 *Editor integrity*, "duplicate names, long Unicode".

* `dup`: `e` takes its object implicitly, so `e (X := A)` and `e (X := B)` are both displayed
  `e`.  A move on either is named by its occurrence (`occ 1`, `occ 2`) or by its layers, never by
  the displayed term alone, and it rewrites the occurrence that was selected.
* `long`: a morphism whose name has 42 characters, 9 of them outside the Basic Multilingual Plane
  (two UTF-16 units each), a morphism named with CJK characters (two columns each), and a rule
  named with CJK characters and an emoji.  The panel draws the long label shortened and fits the
  box to the wide characters, keeps the label whole in the tooltip and the layer list, and the
  inserted line, its range and its undo are counted in UTF-16 units, as LSP positions are.
-/

open CategoryTheory MonoidalCategory

namespace Diagram.Tests.Widget.EditorLabels

variable {C : Type} [Category C] [MonoidalCategory C]

theorem dup {A B : C} (e : ∀ {X : C}, X ⟶ X) (g : A ⟶ B)
    (hA : e (X := A) = 𝟙 A) (he : ∀ X : C, e (X := X) = 𝟙 X) :
    e ≫ g ≫ e = g := by
  diagram? [hA, he]

theorem long {A B : C} (𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über : A ⟶ B) («逆向きの射» : B ⟶ A)
    («長い名前🙂» : 𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über ≫ «逆向きの射» = 𝟙 A) :
    𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über ≫ «逆向きの射» = 𝟙 A := by
  diagram? [«長い名前🙂»]

end Diagram.Tests.Widget.EditorLabels
