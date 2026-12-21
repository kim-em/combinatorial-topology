import Diagram.Tactic.Select
import Diagram.Tactic.Template.Breadth
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# T1 re-proofs: symmetric monoidal categories (the involutive crossing)

Mathlib `Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean` (pin `3b556f815b81`):

* `SymmetricCategory.tensorμ_braid_swap` (lines 794–800, `simp` with three lemmas, among them
  `braiding_swap_eq_inv_braiding`);
* `SymmetricCategory.braiding_swap_eq_inv_braiding` (368–370, a term proof).

`SymmetricMonoidal.symmetry` is the only move a symmetric category adds to a braided one: two
successive positive crossings on exchanged colours cancel.  In `tensorμ_braid_swap` the middle
crossing of `tensorμ` meets the first crossing of the expanded block braid; cancelling them leaves
exactly the expanded right-hand side.
-/

open CategoryTheory MonoidalCategory
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Reproofs.T1Symmetric

theorem tensorμ_braid_swap
    {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y : C) :
    tensorμ X X Y Y ≫ (β_ (X ⊗ Y) (X ⊗ Y)).hom =
      ((β_ X X).hom ⊗ₘ (β_ Y Y).hom) ≫ tensorμ X X Y Y := by
  diagram_expand lhs                                   -- βXY, βYX, βYY, βXX, βXY
  diagram_rw lhs [SymmetricMonoidal.symmetry] at 1 2   -- βYY, βXX, βXY
  diagram_expand rhs                                   -- βXX, βYY, βXY
  diagram_close

theorem braiding_swap_eq_inv_braiding {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C] (X Y : C) :
    (β_ Y X).hom = (β_ X Y).inv := by
  diagram_insert lhs [← Iso.hom_inv_id (β_ X Y)] at 1   -- βYX, βXY, βXY⁻¹
  diagram_rw lhs [SymmetricMonoidal.symmetry] at 1 2   -- βXY⁻¹
  diagram_close

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement tensorμ_braid_swap CategoryTheory.SymmetricCategory.tensorμ_braid_swap

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement braiding_swap_eq_inv_braiding
  CategoryTheory.SymmetricCategory.braiding_swap_eq_inv_braiding

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorμ_braid_swap [CategoryTheory.SymmetricCategory.tensorμ_braid_swap,
  CategoryTheory.SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden braiding_swap_eq_inv_braiding
  [CategoryTheory.SymmetricCategory.braiding_swap_eq_inv_braiding]

/--
info: 'Diagram.Reproofs.T1Symmetric.tensorμ_braid_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tensorμ_braid_swap

/-! ## Negative tests -/

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- In a braided category two positive crossings on exchanged colours do not cancel; the
inverse crossing does. -/
example (X Y : C) : (β_ X Y).hom ≫ (β_ Y X).hom = (β_ X Y).hom ≫ (β_ Y X).hom := by
  fail_if_success diagram_rw lhs [SymmetricMonoidal.symmetry] at 1 2
  rfl

example (X Y : C) : (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 _ := by
  diagram_rw lhs [Iso.hom_inv_id] at 1 2
  diagram_close

end Braided

/-- In a symmetric category, `(β_ X Y).hom ≫ (β_ X Y).hom` (same colours, `X ≠ Y`) is not a
pattern of `symmetry`: it does not even typecheck unless `X ⊗ Y = Y ⊗ X`; and the crossing of
equal colours `(β_ X X).hom ≫ (β_ X X).hom` is cancelled by `symmetry` with `X = Y`. -/
example {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C] (X : C) :
    (β_ X X).hom ≫ (β_ X X).hom = 𝟙 _ := by
  diagram_rw lhs [SymmetricMonoidal.symmetry] at 1 2
  diagram_close

end Diagram.Reproofs.T1Symmetric
