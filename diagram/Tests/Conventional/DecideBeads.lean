import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib

/-!
# `decide braided` with beads: naturality of the crossings (PLAN §7.2 N5)

Braids of single strands with *beads*, atoms with one input and one output wire
(`Diagram.Decide.Bead`).  The beads are pushed to the top through the crossings by naturality,
and the braids are decided by Garside's method; a refutation compares the braids by Artin's action
and the beads on each strand.
-/

open CategoryTheory MonoidalCategory
open Diagram.Templates

universe v u

namespace Diagram.Tests.DecideBeads

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A B X Y Z W : C}

/-- Naturality of the crossing, on the left strand. -/
example (f : X ⟶ Y) : f ▷ Z ≫ (β_ Y Z).hom = (β_ X Z).hom ≫ Z ◁ f := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- Naturality of the inverse crossing, on the right strand. -/
example (f : X ⟶ Y) : Z ◁ f ≫ (β_ Y Z).inv = (β_ X Z).inv ≫ f ▷ Z := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A bead slides through a full twist. -/
example (f : X ⟶ Y) :
    f ▷ Z ≫ (β_ Y Z).hom ≫ (β_ Z Y).hom = (β_ X Z).hom ≫ (β_ Z X).hom ≫ f ▷ Z := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- Two beads, three strands, crossings of both signs, and an inverse pair on one side. -/
example (f : X ⟶ Y) (g : A ⟶ B) :
    f ▷ A ▷ Z ≫ (Y ◁ g) ▷ Z ≫ (β_ Y B).hom ▷ Z ≫ (α_ B Y Z).hom ≫ B ◁ (β_ Z Y).inv =
      (β_ X A).hom ▷ Z ≫ (β_ X A).inv ▷ Z ≫ (β_ X A).hom ▷ Z ≫ (α_ A X Z).hom ≫
        A ◁ (β_ Z X).inv ≫ g ▷ (Z ⊗ X) ≫ B ◁ Z ◁ f := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- Beads on one strand keep their order. -/
example (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) ▷ W ≫ (β_ Z W).hom = (β_ X W).hom ≫ W ◁ f ≫ W ◁ g := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- `normalize braided` uses the same decision. -/
example (f : X ⟶ Y) : f ▷ Z ≫ (β_ Y Z).hom = (β_ X Z).hom ≫ Z ◁ f := by
  diagram conventional using BraidedMonoidal
    normalize braided

-- A bead slides onto the other strand: a crossing below the bead is a different morphism.
/--
error: diagram [decide/refuted]: the two sides are different braids with beads: their braids act differently on the free group, or a strand carries different beads (checked by `Diagram.Decide.Bead.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on the beads
-/
#guard_msgs in
example (f : X ⟶ X) : f ▷ X ≫ (β_ X X).hom = (β_ X X).hom ≫ f ▷ X := by
  diagram conventional using BraidedMonoidal
    decide braided

-- The order of two beads on one strand matters.
/--
error: diagram [decide/refuted]: the two sides are different braids with beads: their braids act differently on the free group, or a strand carries different beads (checked by `Diagram.Decide.Bead.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on the beads
-/
#guard_msgs in
example (f g : X ⟶ X) : (f ≫ g) ▷ X ≫ (β_ X X).hom = (β_ X X).hom ≫ X ◁ (g ≫ f) := by
  diagram conventional using BraidedMonoidal
    decide braided

-- The braid matters: a crossing is not its inverse, even with beads.
/--
error: diagram [decide/refuted]: the two sides are different braids with beads: their braids act differently on the free group, or a strand carries different beads (checked by `Diagram.Decide.Bead.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on the beads
-/
#guard_msgs in
example (f : X ⟶ Y) : f ▷ Z ≫ (β_ Y Z).hom = (β_ Z X).inv ≫ Z ◁ f := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- `side normalize braided` pushes the beads to the top, so both sides get the same form. -/
example (f : X ⟶ Y) (g : A ⟶ B) :
    f ▷ A ≫ Y ◁ g ≫ (β_ Y B).hom ≫ (β_ B Y).hom =
      (β_ X A).hom ≫ (β_ A X).hom ≫ f ▷ A ≫ Y ◁ g := by
  diagram conventional using BraidedMonoidal
    lhs normalize braided
    rhs normalize braided
    normalize monoidal

/-- info: 'Diagram.Decide.Bead.equiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Decide.Bead.equiv_iff

/--
info: 'Diagram.Decide.Bead.not_equiv_of_refutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diagram.Decide.Bead.not_equiv_of_refutes

end Diagram.Tests.DecideBeads

