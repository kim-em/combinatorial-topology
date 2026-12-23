module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Braided
public import Diagram.Tactic.Template.Mathlib
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R1 judging demo: `braiding_leftUnitor_aux₂`, `braiding_leftUnitor` as scripts

Mathlib `Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean:278–297` (plan pin 281–300), Scott
Morrison / Kim Morrison, Yuma Mizuno and others (see `Tests/MathlibProofs/MANIFEST.md`).
Baseline: `Tests/MathlibProofs/R1BraidingLeftUnitor.lean`; layer-tactic re-proof:
`Tests/Reproofs/R1BraidingLeftUnitor.lean`.

PLAN §8.4 R1, following the `calc` chain: insert an inverse pair below the crossing, fold the two
crossings into `β_X(𝟙⊗𝟙)` by the hexagon, slide the unitor `λ_𝟙` into the crossing by naturality,
and cancel the crossing against its inverse.  Unit strands carry no wires, so the left side of
`aux₂` is the single crossing `β_X𝟙` on one wire and the right side is structural.

The insertion is the one step outside the block: a conventional block has no step that inserts
a rule whose source has no layers (`apply ← (Iso.hom_inv_id _)` is refused with
`select/no-match`, "has no non-structural layers").  It is `diagram_insert`, placed by the
named pattern `(β_ X (𝟙_ C)).hom`, with no layer number.  Every block step names its law.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Demos.R1

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

theorem braiding_leftUnitor_aux₂ (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] below (β_ X (𝟙_ C)).hom
  diagram conventional using BraidedMonoidal          -- β_X𝟙, β_X𝟙, β_X𝟙⁻¹
    lhs apply ← braiding_tensor_right_hom              -- β_X(𝟙⊗𝟙), β_X𝟙⁻¹ (the hexagon)
    lhs apply ← (braiding_naturality_right X (λ_ (𝟙_ C)).hom)  -- λ_𝟙 slides in: β_X𝟙, β_X𝟙⁻¹
    lhs apply Iso.hom_inv_id                           -- the crossing cancels its inverse
    close

theorem braiding_leftUnitor (X : C) : (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom := by
  diagram conventional using BraidedMonoidal          -- whiskering by `𝟙_ C` is invisible
    lhs apply (braiding_leftUnitor_aux₂ X)
    close

/-! ## Checks: the same statements and audits as the re-proof -/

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
  CategoryTheory.braiding_rightUnitor, DiagramTests.MathlibProofs.R1, DiagramTests.Reproofs.R1]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden braiding_leftUnitor [CategoryTheory.braiding_leftUnitor_aux₂,
  CategoryTheory.braiding_leftUnitor, CategoryTheory.braiding_rightUnitor_aux₂,
  CategoryTheory.braiding_rightUnitor, DiagramTests.MathlibProofs.R1, DiagramTests.Reproofs.R1]

/-- info: 'Diagram.Demos.R1.braiding_leftUnitor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms braiding_leftUnitor

/-! ## Invalid edits are refused and leave the goal intact

The inserted pair is `β_X𝟙 ≫ β_X𝟙⁻¹`, so the crossing cancels only by `Iso.hom_inv_id`: the
inverse order `Iso.inv_hom_id` has no occurrence.  The other hexagon, which expands a crossing
of a compound strand `β_(Y⊗Z)X`, has no occurrence either. -/

example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] below (β_ X (𝟙_ C)).hom
  fail_if_success
    diagram conventional using BraidedMonoidal
      lhs apply ← braiding_tensor_right_hom
      lhs apply ← (braiding_naturality_right X (λ_ (𝟙_ C)).hom)
      lhs apply Iso.inv_hom_id
      close
  fail_if_success
    diagram conventional using BraidedMonoidal
      lhs apply ← braiding_tensor_left_hom
      close
  diagram conventional using BraidedMonoidal
    lhs apply ← braiding_tensor_right_hom
    lhs apply ← (braiding_naturality_right X (λ_ (𝟙_ C)).hom)
    lhs apply Iso.hom_inv_id
    close

end Diagram.Demos.R1
