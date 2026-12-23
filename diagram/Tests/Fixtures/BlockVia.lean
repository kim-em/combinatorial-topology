import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib

/-!
# Fixture `block-via`: Lean side

The data recorded in `Fixtures/examples/block-via.json`: a commutator of pure braids on three
strands, `σ₁² σ₂² σ₁⁻² σ₂⁻²`, below a three-input atom `m : X ⊗ X ⊗ X ⟶ Y`. The conventional
step `side via (t)` (`docs/Syntax.md`, "`side via (t)`") replaces a side by `t` and closes
`side = t` by `decide braided`:

* `via_witness`: `t` is the same braid with a cancelling pair `σ₂⁻¹ σ₂` inserted, which the
  decision proves (braid by braid between the atoms, in `B_3`);
* `rhs_via`: `via` on the right side;
* refutation: `t = σ₁ ⊗≫ m` is a different string diagram (`decide/refuted`);
* inconclusive: `t = α ≫ m`, the same string diagram with the same phases; the commutator is
  not decided (`unsupported/decide`);
* a `t` with a hole `_` (`goal/mvars`), and `via` in action mode (`unsupported/decide`, in
  `Tests/Conventional/NormalizeAction.lean`).
-/

open CategoryTheory MonoidalCategory
open Diagram.Templates

namespace Diagram.Fixtures.BlockVia

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X Y : C}

/-- Expected `InterpEq` witness: `via` to the same braid with a cancelling pair inserted. -/
theorem via_witness (m : X ⊗ X ⊗ X ⟶ Y) :
    (β_ X X).hom ▷ X ≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ≫ X ◁ (β_ X X).hom ⊗≫
      (β_ X X).inv ▷ X ≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ≫ X ◁ (β_ X X).inv ≫ m =
    (β_ X X).hom ▷ X ≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ≫ X ◁ (β_ X X).hom ⊗≫
      (β_ X X).inv ▷ X ≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ≫
      X ◁ ((β_ X X).inv ≫ (β_ X X).hom ≫ (β_ X X).inv) ≫ m := by
  diagram conventional using BraidedMonoidal
    lhs via ((β_ X X).hom ▷ X ≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ≫ X ◁ (β_ X X).hom ⊗≫
      (β_ X X).inv ▷ X ≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ≫
      X ◁ ((β_ X X).inv ≫ (β_ X X).hom ≫ (β_ X X).inv) ≫ m)
    close

/-- `via` on the right side: a crossing and its inverse cancel above `m`. -/
theorem rhs_via (m : X ⊗ X ⟶ Y) : m = (β_ X X).hom ≫ (β_ X X).inv ≫ m := by
  diagram conventional using BraidedMonoidal
    rhs via (m)
    close

-- Refutation: `σ₁ ⊗≫ m` is a different string diagram.
/--
error: diagram [decide/refuted]: `lhs via`: the lhs is not equal to the term: the two sides are different string diagrams: read in the free symmetric monoidal category, their strands or their atoms without outputs carry different terms (checked by `Diagram.Decide.Coupon.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 1 atoms
-/
#guard_msgs in
example (m : X ⊗ X ⊗ X ⟶ Y) :
    (β_ X X).hom ▷ X ≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ≫ X ◁ (β_ X X).hom ⊗≫
      (β_ X X).inv ▷ X ≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ≫ X ◁ (β_ X X).inv ≫ m =
      (α_ X X X).hom ≫ m := by
  diagram conventional using BraidedMonoidal
    lhs via ((β_ X X).hom ▷ X ⊗≫ m)
    close

-- Inconclusive: the same string diagram with the same phases; the commutator is not decided.
/--
error: diagram [unsupported/decide]: `lhs via`: no decision in `braided` that the lhs equals the term: after pushing the atoms through the crossings by naturality, the two sides are the same string diagram and their crossings carry the same phases, but their braidings are not matched by interchange and Yang–Baxter moves of one sign, nor braid by braid between their atoms; equality of such braidings is not decided
-/
#guard_msgs in
example (m : X ⊗ X ⊗ X ⟶ Y) :
    (β_ X X).hom ▷ X ≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ≫ X ◁ (β_ X X).hom ⊗≫
      (β_ X X).inv ▷ X ≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ≫ X ◁ (β_ X X).inv ≫ m =
      (α_ X X X).hom ≫ m := by
  diagram conventional using BraidedMonoidal
    lhs via ((α_ X X X).hom ≫ m)
    close

-- The term must be closed.
/-- error: diagram [goal/mvars]: the term of `rhs via` contains unassigned metavariables; write the whole picture -/
#guard_msgs in
example (m : X ⊗ X ⟶ Y) : m = (β_ X X).hom ≫ (β_ X X).inv ≫ m := by
  diagram conventional using BraidedMonoidal
    rhs via (_ ≫ m)
    close

end Diagram.Fixtures.BlockVia

/-- info: 'Diagram.Fixtures.BlockVia.via_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Fixtures.BlockVia.via_witness
