import Diagram.Tactic.Braided
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R1 re-proved with diagram moves: `braiding_leftUnitor_aux₂`, `braiding_leftUnitor`

Mathlib `Braided/Basic.lean:278–297` (plan pin 281–300); original authors Scott Morrison / Kim
Morrison, Yuma Mizuno and others (see `Tests/MathlibProofs/MANIFEST.md`).

Unit strands carry no wires, so the left-hand side of `aux₂` is a single crossing `β_X𝟙` on one
wire and the right-hand side is structural.  The calculation of the original `calc` chain becomes:

1. insert the inverse pair `β_X𝟙 ≫ β_X𝟙⁻¹` below the crossing;
2. fold the two crossings `β_X𝟙 ▷ 𝟙`, `𝟙 ◁ β_X𝟙` into `β_X(𝟙⊗𝟙)` by the hexagon;
3. slide the unitor `λ_𝟙 : 𝟙 ⊗ 𝟙 ⟶ 𝟙` into the crossing by naturality, giving `β_X𝟙`;
4. cancel the crossing against its inverse.

`braiding_leftUnitor_aux₁` (the allowed structural input) is not needed: `monoidal` proves every
factorisation.  `braiding_leftUnitor` then follows from `aux₂` by one diagram rewrite, since the
whiskering by `𝟙_ C` is invisible in the diagram (the original uses `whiskerRight_iff`).
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v₁ u₁

namespace DiagramTests.Reproofs.R1

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

theorem braiding_leftUnitor_aux₂ (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  -- lhs layers: β_X𝟙
  diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] below (β_ X (𝟙_ C)).hom -- β_X𝟙, β_X𝟙, β_X𝟙⁻¹
  diagram_rw lhs [← braiding_tensor_right_hom] at 1 2          -- β_X(𝟙⊗𝟙), β_X𝟙⁻¹
  diagram_rw lhs [← braiding_naturality_right X (λ_ (𝟙_ C)).hom] at 1 1  -- β_X𝟙, β_X𝟙⁻¹
  diagram_rw lhs [Iso.hom_inv_id] at 1 2                       -- (structural)
  diagram_close

theorem braiding_leftUnitor (X : C) : (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom := by
  diagram_rw lhs [braiding_leftUnitor_aux₂ X] at 1 1
  diagram_close

/-! ## Invalid edits are refused and leave the goal intact -/

example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] below (β_ X (𝟙_ C)).hom
  -- Erasing a double braid: two positive crossings do not cancel.
  fail_if_success diagram_rw lhs [Iso.hom_inv_id] at 1 2
  -- The wrong hexagon (`β_(𝟙⊗𝟙)X`-shaped) does not match.
  fail_if_success diagram_rw lhs [← braiding_tensor_left_hom] at 1 2
  diagram_rw lhs [← braiding_tensor_right_hom] at 1 2
  diagram_rw lhs [← braiding_naturality_right X (λ_ (𝟙_ C)).hom] at 1 1
  diagram_rw lhs [Iso.hom_inv_id] at 1 2
  diagram_close

/-! ## Statement checks and dependency audit (PLAN §11.1 item 3) -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement braiding_leftUnitor_aux₂ CategoryTheory.braiding_leftUnitor_aux₂

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement braiding_leftUnitor CategoryTheory.braiding_leftUnitor

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden braiding_leftUnitor_aux₂ [CategoryTheory.braiding_leftUnitor_aux₂,
  CategoryTheory.braiding_leftUnitor, CategoryTheory.braiding_rightUnitor_aux₂,
  CategoryTheory.braiding_rightUnitor, DiagramTests.MathlibProofs.R1]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden braiding_leftUnitor [CategoryTheory.braiding_leftUnitor_aux₂,
  CategoryTheory.braiding_leftUnitor, CategoryTheory.braiding_rightUnitor_aux₂,
  CategoryTheory.braiding_rightUnitor, DiagramTests.MathlibProofs.R1]

/-- Positive control: the audit catches a direct use of the original. -/
theorem braiding_leftUnitor_cheat (X : C) :
    (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom :=
  CategoryTheory.braiding_leftUnitor X

/--
info: forbidden: CategoryTheory.braiding_leftUnitor via []
-/
#guard_msgs in
#audit_forbidden braiding_leftUnitor_cheat [CategoryTheory.braiding_leftUnitor]

end DiagramTests.Reproofs.R1

/-- info: 'DiagramTests.Reproofs.R1.braiding_leftUnitor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagramTests.Reproofs.R1.braiding_leftUnitor
