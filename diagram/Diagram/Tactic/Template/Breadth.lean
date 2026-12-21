import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# T1 breadth: templates for monoidal functors, symmetry, duals and adjunctions

The second batch of templates bound to Mathlib (PLAN §8.1 T1 second table, §10.2 M2):

| Template | Binding | Generators | Laws |
|---|---|---|---|
| `OplaxMonoidalFunctor` | `[F.OplaxMonoidal]` | `η`, `δ X Y` (splits) | naturality, (co)associativity, unitality |
| `StrongMonoidalFunctor` | `[F.Monoidal]` | inherited `ε μ η δ` | `ε_η`, `η_ε`, `μ_δ`, `δ_μ` (+ inherited) |
| `SymmetricMonoidal` | `[SymmetricCategory C]` | inherited crossing | `symmetry` (involutive crossing) |
| `RigidPairing` | `[ExactPairing X Y]` | cup `η_ X Y`, cap `ε_ X Y` | two snakes (two forms each) |
| `BicatAdjunction` | `adj : f ⊣ g` (bicategory) | unit (cup), counit (cap) | the two zigzags |

Laws whose Mathlib statement hides the composite behind an abbreviation (`leftZigzag`) are
restated with the composite spelled out (`show … from`), so that their left-hand sides are layered
patterns.  The strong monoidal functor inherits the lax and oplax laws from the class parents; a
merely lax functor has no `δ`, so no inverse handle is available (`Tests/Breadth/Functor.lean`).
-/

universe w v u

namespace Diagram.Templates

section Monoidal

open CategoryTheory MonoidalCategory

/-- Oplax monoidal functors `[F.OplaxMonoidal]`: the counit `η` and the cotensorator family
`δ X Y : F (X ⊗ Y) ⟶ F X ⊗ F Y`. -/
diagram_template OplaxMonoidalFunctor from CategoryTheory.Functor.OplaxMonoidal where
  law δ_natural := @Functor.OplaxMonoidal.δ_natural _ _ _ _ _ _ F self
  glyph δ "split_with_functor_boundary"

/-- Strong monoidal functors `[F.Monoidal]`: inherits `LaxMonoidalFunctor` and
`OplaxMonoidalFunctor`; adds the four cancellations of the comparison isomorphisms. -/
diagram_template StrongMonoidalFunctor from CategoryTheory.Functor.Monoidal

/-- Symmetric monoidal categories: inherits `BraidedMonoidal`; the crossing is involutive. -/
diagram_template SymmetricMonoidal from CategoryTheory.SymmetricCategory

/-- Exact pairings (duals in a rigid category): the cup `η_ X Y : 𝟙_ ⟶ X ⊗ Y` and the cap
`ε_ X Y : Y ⊗ X ⟶ 𝟙_` with both snake equations (with explicit associators and with `⊗≫`). -/
diagram_template RigidPairing {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C)
    [ExactPairing X Y] where
  generator coevaluation := η_ X Y
  generator evaluation := ε_ X Y
  law snake_right := ExactPairing.coevaluation_evaluation X Y
  law snake_left := ExactPairing.evaluation_coevaluation X Y
  law snake_right' := ExactPairing.coevaluation_evaluation'' X Y
  law snake_left' := ExactPairing.evaluation_coevaluation'' X Y
  glyph coevaluation "cup"
  glyph evaluation "cap"

end Monoidal

section Bicat

open CategoryTheory Bicategory

/-- Adjunctions `adj : f ⊣ g` in a bicategory: regions `a`, `b`; the unit is a cup
`𝟙 a ⟶ f ≫ g` and the counit a cap `g ≫ f ⟶ 𝟙 b`; the laws are the two zigzags
(`left_triangle`, `right_triangle`), stated with the composites spelled out. -/
diagram_template BicatAdjunction {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) where
  generator unit := adj.unit
  generator counit := adj.counit
  law left_triangle := show adj.unit ▷ f ⊗≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv from
    adj.left_triangle
  law right_triangle := show g ◁ adj.unit ⊗≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv from
    adj.right_triangle
  glyph unit "cup"
  glyph counit "cap"

end Bicat

end Diagram.Templates
