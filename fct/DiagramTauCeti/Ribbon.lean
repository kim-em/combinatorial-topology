module

public meta import DiagramTauCeti.Pivotal
public import DiagramTauCeti.Pivotal
public meta import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public meta import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace

/-!
# Twists, ribbon structures and pivotal traces as templates (M4)

PLAN §8.1, row "Rigid, pivotal, ribbon" of the second table: "separate twist and ribbon law".

| Template | Binding | Generators | Laws |
|---|---|---|---|
| `Balanced C` | `[TauCeti.BalancedCategory C]` | twist `θ_X = twistHom X` and its inverse | naturality of `θ` and `θ⁻¹`, balancing (`θ_{X ⊗ Y}`), `θ_𝟙 = 𝟙` |
| `Ribbon C` | `[TauCeti.RibbonCategory C]`, extends `Balanced C` and `RigidDuals C` | — | `twist_rightDual`: `θ_{Xᘁ} = (θ_X)ᘁ` |
| `PivotalTrace C` | `[TauCeti.PivotalCategory C]`, extends `Pivotal C` | left and right traces (scalar families) | definitions of both traces as loops, orientation reversal (`leftTrace fᘁ = rightTrace f` and back), cyclicity |

The twist and the ribbon law are kept separate.  A balanced category has a twist, but
orientation reversal of a twisted strand is not one of its moves: `θ_{Xᘁ}` and `(θ_X)ᘁ` are
different boxes.  That move is exactly the ribbon law, and with it a twist slides around a cap
or a cup onto the reversed strand (`DiagramTauCeti/Examples/Ribbon.lean`).  The traces are
the loops of `Reproofs/PivotalTrace.lean`, and their orientation reversal
(`leftTrace_rightAdjointMate`) is re-proved there by rotation moves.
-/

@[expose] public section

universe v u

namespace Diagram.Templates

open CategoryTheory MonoidalCategory TauCeti

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C]

/-- The twist `θ_X : X ⟶ X` of a balanced category, with its endpoints stated as `X`.  The
component `twist.hom.app X` has type `(𝟭 C).obj X ⟶ (𝟭 C).obj X`, which the layered reifier
does not unfold, so the twist enters diagrams through this constant. -/
def twistHom (X : C) : X ⟶ X := (BalancedCategory.twist (C := C)).hom.app X

/-- The inverse twist `θ_X⁻¹ : X ⟶ X`. -/
def twistInv (X : C) : X ⟶ X := (BalancedCategory.twist (C := C)).inv.app X

theorem twistHom_naturality {X Y : C} (f : X ⟶ Y) : f ≫ twistHom Y = twistHom X ≫ f :=
  (BalancedCategory.twist (C := C)).hom.naturality f

theorem twistInv_naturality {X Y : C} (f : X ⟶ Y) : f ≫ twistInv Y = twistInv X ≫ f :=
  (BalancedCategory.twist (C := C)).inv.naturality f

theorem twistHom_tensor (X Y : C) :
    twistHom (X ⊗ Y) = (twistHom X ⊗ₘ twistHom Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom :=
  BalancedCategory.twist_tensor X Y

theorem twistHom_unit : twistHom (𝟙_ C) = 𝟙 (𝟙_ C) :=
  BalancedCategory.twist_hom_app_unit

theorem twistHom_twistInv (X : C) : twistHom X ≫ twistInv X = 𝟙 X :=
  ((BalancedCategory.twist (C := C)).app X).hom_inv_id

theorem twistInv_twistHom (X : C) : twistInv X ≫ twistHom X = 𝟙 X :=
  ((BalancedCategory.twist (C := C)).app X).inv_hom_id

theorem twistHom_rightDual [RigidCategory C] [RibbonCategory C] (X : C) :
    twistHom (Xᘁ) = (twistHom X)ᘁ :=
  RibbonCategory.twist_rightDual X

end Twist

/-- Tau Ceti's balanced categories `[BalancedCategory C]`: the twist `θ_X` (`twistHom X`) and its
inverse, natural and compatible with the tensor product through the double braiding. -/
diagram_template Balanced (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] where
  extends BraidedMonoidal C
  generator twist := fun X : C => twistHom X
  generator twistInv := fun X : C => twistInv X
  law twist_naturality := fun (X Y : C) (f : X ⟶ Y) => twistHom_naturality f
  law twist_inv_naturality := fun (X Y : C) (f : X ⟶ Y) => twistInv_naturality f
  law twist_tensor := fun X Y : C => twistHom_tensor X Y
  law twist_unit := twistHom_unit (C := C)
  law twist_hom_inv := fun X : C => twistHom_twistInv X
  law twist_inv_hom := fun X : C => twistInv_twistHom X

/-- Ribbon categories `[RibbonCategory C]`: a balanced rigid category whose twist commutes with
right duality.  The one law is the orientation reversal of a twisted strand. -/
diagram_template Ribbon (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [BalancedCategory C] [RibbonCategory C] where
  extends Balanced C
  extends RigidDuals C
  law twist_rightDual := fun X : C => twistHom_rightDual X

/-- The left and right traces of a pivotal category, as loops; orientation reversal and
cyclicity. -/
diagram_template PivotalTrace (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] where
  extends Pivotal C
  generator leftTrace := fun (X : C) (f : X ⟶ X) => leftTrace f
  generator rightTrace := fun (X : C) (f : X ⟶ X) => rightTrace f
  law leftTrace_def := fun (X : C) (f : X ⟶ X) => leftTrace_def f
  law rightTrace_def := fun (X : C) (f : X ⟶ X) => rightTrace_def f
  law leftTrace_mate := fun (X : C) (f : X ⟶ X) => leftTrace_rightAdjointMate f
  law rightTrace_mate := fun (X : C) (f : X ⟶ X) => rightTrace_rightAdjointMate f
  law leftTrace_comm := fun (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X) => leftTrace_comm f g
  law rightTrace_comm := fun (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X) => rightTrace_comm f g

end Diagram.Templates
