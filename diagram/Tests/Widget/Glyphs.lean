import Diagram.Widget
import Diagram.Tactic.Template.Breadth

/-!
# Template glyphs reach the scene (M4, rigid and pivotal adapters)

A generator whose template declares a glyph (`glyph coevaluation "cup"` in `RigidPairing`,
`glyph unit "cup"` in `BicatAdjunction`) carries it in the scene layer (`glyph?`), and the panel
draws it as a turning strand (`isTurn` in `widget/src/scene.ts`).  Generators without a declared
glyph keep `glyph? = none`, so their scenes are unchanged.
-/

open CategoryTheory
open Lean Elab Tactic Diagram.Widget

set_option linter.unusedTactic false

namespace Diagram.Tests.Widget.Glyphs

universe w v u

def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

/-- The glyphs of the canonical layers of each side of the main goal. -/
def glyphs : TacticM (Array (Array (Option String))) := do
  let s ← sceneOfGoal 0 (← getMainGoal)
  return s.sides.map (·.layers.map (·.glyph?))

section Monoidal
open MonoidalCategory

/-- A snake: the cup and the cap carry their glyphs; the identity side has no layers. -/
example {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y]
    (h : (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X) :
    (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X := by
  run_tac do
    let gs ← glyphs
    check (gs == #[#[some "cup", some "cap"], #[]]) s!"{gs}"
  exact h

/-- An atom of no template keeps no glyph. -/
example {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C} (f g : X ⟶ Y)
    (h : f = g) : f = g := by
  run_tac do
    let gs ← glyphs
    check (gs == #[#[none], #[none]]) s!"{gs}"
  exact h

end Monoidal

section Bicat
open Bicategory

/-- The unit and counit of an adjunction in a bicategory. -/
example {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (h : adj.unit ▷ f ⊗≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv) :
    adj.unit ▷ f ⊗≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
  run_tac do
    let gs ← glyphs
    check (gs[0]! == #[some "cup", some "cap"]) s!"{gs}"
  exact h

end Bicat

end Diagram.Tests.Widget.Glyphs
