import Diagram.Tactic.Bicategory
import Diagram.Tactic.Template.Breadth
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# T1 re-proofs: adjunctions in a bicategory (zigzags as cups and caps)

Mathlib `Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean` (pin `3b556f815b81`):

* `Bicategory.rightZigzag_idempotent_of_left_triangle` (lines 73–86, a 4-step `calc`, 12 nonblank
  proof lines);
* `Bicategory.Adjunction.comp_left_triangle_aux` (129–142, 3-step `calc`, 13 lines);
* `Bicategory.Adjunction.comp_right_triangle_aux` (144–157, 3-step `calc`, 13 lines).

The goals are 2-cells of a bicategory: wires are 1-cells, regions are objects, the unit `η` is a
cup and the counit `ε` a cap.  Each proof is a sequence of interchanges that brings a zigzag
together, the zigzag law (`BicatAdjunction.left_triangle`/`right_triangle`, found by matching), and
`diagram_close` (Mathlib's `bicategory`).
-/

open CategoryTheory Bicategory
open Diagram.Templates

universe w₁ v₁ u₁

namespace Diagram.Reproofs.T1Bicat

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a}

/-- `rightZigzag η ε ⊗≫ rightZigzag η ε = rightZigzag η ε` given the left triangle. -/
theorem rightZigzag_idempotent_of_left_triangle
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (h : leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv) :
    rightZigzag η ε ⊗≫ rightZigzag η ε = rightZigzag η ε := by
  diagram_exchange lhs at 2    -- g ◁ η, (g f g) ◁ η, ε ▷ _, ε ▷ g
  diagram_exchange lhs at 3    -- the two caps: the inner one first
  diagram_exchange lhs at 1    -- the two cups: the outer one first
  diagram_rw lhs [h] at 2 3    -- a left zigzag, straightened
  diagram_close

section Composition

variable {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

open Bicategory.Adjunction

theorem comp_left_triangle_aux (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    leftZigzag (compUnit adj₁ adj₂) (compCounit adj₁ adj₂) = (λ_ _).hom ≫ (ρ_ _).inv := by
  dsimp only [compUnit, compCounit]           -- η₁, η₂, ε₁, ε₂
  diagram_exchange lhs at 2                   -- η₁, ε₁, η₂, ε₂
  diagram_rw lhs [BicatAdjunction.left_triangle] at 1 2
  diagram_rw lhs [BicatAdjunction.left_triangle] at 1 2
  diagram_close

theorem comp_right_triangle_aux (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    rightZigzag (compUnit adj₁ adj₂) (compCounit adj₁ adj₂) = (ρ_ _).hom ≫ (λ_ _).inv := by
  dsimp only [compUnit, compCounit]           -- η₁, η₂, ε₁, ε₂
  diagram_exchange lhs at 2                   -- η₁, ε₁, η₂, ε₂
  diagram_rw lhs [BicatAdjunction.right_triangle] at 1 2
  diagram_rw lhs [BicatAdjunction.right_triangle] at 1 2
  diagram_close

end Composition

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement rightZigzag_idempotent_of_left_triangle
  CategoryTheory.Bicategory.rightZigzag_idempotent_of_left_triangle

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement comp_left_triangle_aux
  CategoryTheory.Bicategory.Adjunction.comp_left_triangle_aux

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement comp_right_triangle_aux
  CategoryTheory.Bicategory.Adjunction.comp_right_triangle_aux

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden rightZigzag_idempotent_of_left_triangle
  [CategoryTheory.Bicategory.rightZigzag_idempotent_of_left_triangle]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden comp_left_triangle_aux [CategoryTheory.Bicategory.Adjunction.comp_left_triangle_aux,
  CategoryTheory.Bicategory.Adjunction.comp]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden comp_right_triangle_aux
  [CategoryTheory.Bicategory.Adjunction.comp_right_triangle_aux,
  CategoryTheory.Bicategory.Adjunction.comp]

/--
info: 'Diagram.Reproofs.T1Bicat.comp_left_triangle_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms comp_left_triangle_aux

/-! ## Negative tests -/

/-- A zigzag of the wrong adjunction is refused. -/
example (adj₁ adj₂ : f ⊣ g) :
    adj₁.unit ▷ f ⊗≫ f ◁ adj₂.counit = adj₁.unit ▷ f ⊗≫ f ◁ adj₂.counit := by
  fail_if_success diagram_rw lhs [BicatAdjunction.left_triangle] at 1 2
  rfl

/-- The left zigzag law does not apply to a right zigzag. -/
example (adj : f ⊣ g) : g ◁ adj.unit ⊗≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := by
  fail_if_success diagram_rw lhs [BicatAdjunction.left_triangle] at 1 2
  diagram_rw lhs [BicatAdjunction.right_triangle] at 1 2
  diagram_close

/-- Dependent layers (a cup and the cap that consumes it) cannot be exchanged. -/
example (adj : f ⊣ g) : adj.unit ▷ f ⊗≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
  fail_if_success diagram_exchange lhs at 1
  diagram_rw lhs [BicatAdjunction.left_triangle] at 1 2
  diagram_close

end Diagram.Reproofs.T1Bicat
