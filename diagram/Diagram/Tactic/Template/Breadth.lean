module

public meta import Diagram.Tactic.Template.Mathlib
public import Diagram.Tactic.Template.Mathlib
public meta import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public meta import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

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

@[expose] public section

universe w v u v₁ v₂ u₁ u₂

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

attribute [diagram_law LaxMonoidalFunctor] Functor.LaxMonoidal.associativity_inv
  Functor.LaxMonoidal.left_unitality_inv Functor.LaxMonoidal.right_unitality_inv
attribute [diagram_law OplaxMonoidalFunctor] Functor.OplaxMonoidal.associativity_inv
  Functor.OplaxMonoidal.left_unitality_hom Functor.OplaxMonoidal.right_unitality_hom

/-- Functor boxes: `F.map φ` is the box `φ` drawn inside an `F`-region.  Boxes split and merge
vertically (`map_comp`, read either way), an empty box is a wire (`map_id`), and boxes around the
two halves of an isomorphism cancel (`map_hom_inv_id`, `map_inv_hom_id`).  For a strong monoidal
functor the box is opened horizontally by the comparison maps (`map_whiskerLeft`,
`map_whiskerRight`, `map_tensor`). -/
diagram_template FunctorBox {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) where
  generator box := fun (X Y : C) (φ : X ⟶ Y) => F.map φ
  law map_comp := @Functor.map_comp _ _ _ _ F
  law map_id := @Functor.map_id _ _ _ _ F
  law map_hom_inv_id := fun {X Y : C} (e : X ≅ Y) => e.hom_inv_id_map F
  law map_inv_hom_id := fun {X Y : C} (e : X ≅ Y) => e.inv_hom_id_map F
  glyph box "functor_box"

/-- Opening a box of a strong monoidal functor through whiskering and tensoring. -/
diagram_template StrongFunctorBox {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] where
  law map_whiskerLeft := Functor.Monoidal.map_whiskerLeft F
  law map_whiskerRight := @Functor.Monoidal.map_whiskerRight _ _ _ _ _ _ F _
  law map_tensor := @Functor.Monoidal.map_tensor _ _ _ _ _ _ F _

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
