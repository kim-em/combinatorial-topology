module

public meta import Diagram.Tactic.Template.Mathlib
public import Diagram.Tactic.Template.Mathlib
public meta import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public meta import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic

/-!
# Rigid duals and Tau Ceti's pivotal structures as templates, with rotation moves

PLAN §8.1 T1 second table, row "Rigid, pivotal, ribbon"; `docs/DiagrammaticCoherence-notes.md`
§2 item 5: pivotal templates are *conventional only* (Tau Ceti has no free pivotal category at
our pin), bound to `TauCeti.PivotalCategory`.

| Template | Binding | Generators | Laws |
|---|---|---|---|
| `RigidDuals C` | `[RigidCategory C]` | cap `ε_ X Xᘁ`, cup `η_ X Xᘁ`, mate `fᘁ` (families) | snakes; **rotations** `mate_evaluation`, `coevaluation_mate`; `mate_comp`, `mate_id` |
| `Pivotal C` | `[TauCeti.PivotalCategory C]`, extends `RigidDuals C` | `φ_X = pivotalIsoApp X` (iso family) | naturality of `φ` and `φ⁻¹`, cancellations, double mate, Freyd–Yetter, dinaturality of the pivotal cap and cup |

A **rotation move** slides a box around a cup or a cap, turning it into its mate on the other
strand: `fᘁ ▷ X ≫ ε_ X Xᘁ = Yᘁ ◁ f ≫ ε_ Y Yᘁ` (`mate_evaluation`) and
`η_ Y Yᘁ ≫ Yᘁ ◁ fᘁ = η_ X Xᘁ ≫ f ▷ Xᘁ` (`coevaluation_mate`).  In a rigid category these change
the strand a box sits on but never identify `Xᘁᘁ` with `X`; the pivotal template adds exactly
that identification, through the chosen `φ_X : X ≅ Xᘁᘁ` and its naturality (`fᘁᘁ` slides through
`φ` as `f`), so a box can be rotated all the way around a loop (`Reproofs/PivotalTrace.lean`).
The rigid-only profile has no such move: see `Tests/Reproofs/T1Rigid.lean` in `diagram` for the
double dual that cannot be straightened, and the negative tests in
`Reproofs/PivotalTrace.lean`.
-/

@[expose] public section

universe v u

namespace Diagram.Templates

open CategoryTheory MonoidalCategory TauCeti

/-- Right duals in a rigid category: caps, cups, mates, the snakes and the rotation moves. -/
diagram_template RigidDuals (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] where
  generator evaluation := fun X : C => ε_ X Xᘁ
  generator coevaluation := fun X : C => η_ X Xᘁ
  generator mate := fun (X Y : C) (f : X ⟶ Y) => fᘁ
  law snake_right := fun X : C => ExactPairing.coevaluation_evaluation'' X Xᘁ
  law snake_left := fun X : C => ExactPairing.evaluation_coevaluation'' X Xᘁ
  law mate_evaluation := fun (X Y : C) (f : X ⟶ Y) => rightAdjointMate_comp_evaluation f
  law coevaluation_mate := fun (X Y : C) (f : X ⟶ Y) => coevaluation_comp_rightAdjointMate f
  law mate_comp := fun (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) => comp_rightAdjointMate (f := f) (g := g)
  law mate_id := fun X : C => rightAdjointMate_id (X := X)
  glyph evaluation "cap"
  glyph coevaluation "cup"
  glyph mate "rotated_box"

/-- Tau Ceti's pivotal structures `[PivotalCategory C]`: the pivotal isomorphism
`φ_X : X ≅ Xᘁᘁ` with its naturality, monoidality consequences and the rotation of boxes around the
pivotal (left) cap and cup.  Extends `RigidDuals C`. -/
diagram_template Pivotal (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] where
  extends RigidDuals C
  generator pivot := fun X : C => pivotalIsoApp X
  law pivot_naturality := fun (X Y : C) (f : X ⟶ Y) => pivotalIsoApp_hom_naturality f
  law pivot_inv_naturality := fun (X Y : C) (f : X ⟶ Y) => pivotalIsoApp_inv_naturality f
  law pivot_hom_inv := fun X : C => (pivotalIsoApp X).hom_inv_id
  law pivot_inv_hom := fun X : C => (pivotalIsoApp X).inv_hom_id
  law double_mate := fun (X Y : C) (f : X ⟶ Y) => rightAdjointMate_rightAdjointMate f
  law freyd_yetter := fun X : C => pivotalIsoApp_rightDual X
  law freyd_yetter_inv := fun X : C => pivotalIsoApp_rightDual_inv X
  law pivotal_cap_rotation := fun (X Y : C) (f : X ⟶ Y) =>
    whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight f
  glyph pivot "pivot"

end Diagram.Templates
