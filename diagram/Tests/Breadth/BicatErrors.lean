import Diagram.Tactic.Bicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! Error messages of the bicategory backend are reported as such (not the monoidal backend's). -/

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/--
error: diagram: layers 1 and 2 cannot be exchanged: the atom
  adj.counit
uses an output wire of
  adj.unit
-/
#guard_msgs in
example (adj : f ⊣ g) : adj.unit ▷ f ⊗≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
  diagram_exchange lhs at 1
