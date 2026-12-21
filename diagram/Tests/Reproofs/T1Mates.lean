import Diagram.Tactic.Bicategory
import Diagram.Tactic.Template.Breadth
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# T1 re-proofs: conjugates of 2-cells between adjunctions (mates in a bicategory)

Mathlib `Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean` (pin `3b556f815b81`):

* `Bicategory.conjugateEquiv_id` (lines 423–431: `rw` and a 2-step `calc`, 7 nonblank proof
  lines);
* `Bicategory.conjugateEquiv_comp` (531–545: `simp only`, a 2-step `calc` through
  `rightAdjointSquare.vcomp` and `mateEquiv_vcomp`, 12 lines).

After unfolding the conjugates (`conjugateEquiv_apply'`), the conjugate of `α` is the box `α` with
a cup of one adjunction and a cap of the other.  In the composite of two conjugates, the cap of
`adj₂` and the cup of `adj₂` form a zigzag, interleaved with the boxes and the other cup and cap;
the pattern-directed `diagram_rw` finds it, exposes it by interchanges and straightens it.

The last section runs the same tactics in the bicategory `Cat` on the bicategorical adjunction
`adj.toCat` of an adjunction of functors `adj : F ⊣ G` (Mathlib's `CategoryTheory.Adjunction`).
-/

open CategoryTheory Bicategory
open Diagram.Templates

universe w v u

namespace Diagram.Reproofs.T1Mates

variable {B : Type u} [Bicategory.{w, v} B]

section
variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

theorem conjugateEquiv_id : conjugateEquiv adj₁ adj₁ (𝟙 _) = 𝟙 _ := by
  rw [conjugateEquiv_apply']
  diagram_rw lhs [BicatAdjunction.right_triangle]
  diagram_close

end

section
variable {c d : B} {l₁ l₂ l₃ : c ⟶ d} {r₁ r₂ r₃ : d ⟶ c}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)

theorem conjugateEquiv_comp (α : l₂ ⟶ l₁) (β : l₃ ⟶ l₂) :
    conjugateEquiv adj₁ adj₂ α ≫ conjugateEquiv adj₂ adj₃ β =
      conjugateEquiv adj₁ adj₃ (β ≫ α) := by
  simp only [conjugateEquiv_apply']             -- η₂, α, ε₁, η₃, β, ε₂
  diagram_rw lhs [BicatAdjunction.left_triangle]  -- the zigzag of `adj₂`: η₃, β, α, ε₁
  diagram_close

end

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement conjugateEquiv_id CategoryTheory.Bicategory.conjugateEquiv_id

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement conjugateEquiv_comp CategoryTheory.Bicategory.conjugateEquiv_comp

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden conjugateEquiv_id [CategoryTheory.Bicategory.conjugateEquiv_id,
  CategoryTheory.Bicategory.conjugateEquiv_comp, CategoryTheory.Bicategory.conjugateEquiv_symm_id]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden conjugateEquiv_comp [CategoryTheory.Bicategory.conjugateEquiv_comp,
  CategoryTheory.Bicategory.mateEquiv_vcomp, CategoryTheory.Bicategory.conjugateEquiv_symm_comp]

/--
info: 'Diagram.Reproofs.T1Mates.conjugateEquiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjugateEquiv_comp

/-! ## Adjunctions of functors, through `Cat` -/

section Cat

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D} {G : D ⥤ C}

/-- Both zigzags of `adj.toCat`, straightened in `Cat`. -/
example (adj : CategoryTheory.Adjunction F G) :
    adj.toCat.unit ▷ F.toCatHom ⊗≫ F.toCatHom ◁ adj.toCat.counit = (λ_ _).hom ≫ (ρ_ _).inv := by
  diagram_rw lhs [BicatAdjunction.left_triangle]
  diagram_close

/-- The conjugate of the identity, for adjunctions of functors seen in `Cat`. -/
example (adj : CategoryTheory.Adjunction F G) :
    conjugateEquiv adj.toCat adj.toCat (𝟙 _) = 𝟙 _ := by
  rw [conjugateEquiv_apply']
  diagram_rw lhs [BicatAdjunction.right_triangle]
  diagram_close

/-- The unit of one adjunction and the counit of another do not form a zigzag. -/
example (adj adj' : CategoryTheory.Adjunction F G) :
    adj.toCat.unit ▷ F.toCatHom ⊗≫ F.toCatHom ◁ adj'.toCat.counit =
      adj.toCat.unit ▷ F.toCatHom ⊗≫ F.toCatHom ◁ adj'.toCat.counit := by
  fail_if_success diagram_rw lhs [BicatAdjunction.left_triangle]
  rfl

end Cat

end Diagram.Reproofs.T1Mates
