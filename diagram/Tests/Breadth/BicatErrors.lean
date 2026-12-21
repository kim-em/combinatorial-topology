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

/-! `diagram_show` on 2-cells (the shared table) also prints the regions of each atom. -/

/--
info: lhs : 𝟙 a ≫ f ⟶ f ≫ 𝟙 b
  1: adj.unit ▷ f  — adj.unit creates wires 1–2 left of wire 1 of 1, regions a | a
  2: f ◁ adj.counit  — adj.counit on wires 2–3 of 3, no outputs, regions b | b
rhs : 𝟙 a ≫ f ⟶ f ≫ 𝟙 b
  (no non-structural layers)
-/
#guard_msgs in
example (adj : f ⊣ g) : adj.unit ▷ f ⊗≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
  diagram_show
  exact adj.left_triangle
