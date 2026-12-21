import Mathlib.CategoryTheory.Monoidal.Conv
import Mathlib.CategoryTheory.Monoidal.Bimon_

/-!
# Presentation wrappers for the Hopf/convolution targets

Folding and unfolding lemmas that let the layered diagram tactics see through the two wrappers that
hide string diagrams in `Mathlib/CategoryTheory/Monoidal/{Conv,Bimon_}.lean`:

* **convolution** `Conv.mk`: a product `Conv.mk f * Conv.mk g` is the diagram
  `Δ ≫ f ▷ M ≫ N ◁ g ≫ μ`, and `1` is `ε ≫ η` (`conv_mul_eq_one_iff`).  The reduction
  "left inverse equals right inverse around `a`" is `conv_eq_of_inverses`, used by the tactic
  `diagram_convolution around a`;
* **`tensorμ`**, the four-strand shuffle, unfolds to its middle crossing between associators
  (`tensorμ_eq`); `BimonObj.mul_comul` with the shuffle unfolded is `mul_comul_unfolded`.

None of these uses a Hopf structure.
-/

namespace Diagram.Conventional

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

section Conv

variable {M N : C} [ComonObj M] [MonObj N]

/-- Unfold an equation `f ⋆ g = 1` in the convolution monoid to its string diagram. -/
theorem conv_mul_eq_one_iff (f g : M ⟶ N) :
    Conv.mk f * Conv.mk g = 1 ↔ Δ[M] ≫ f ▷ M ≫ N ◁ g ≫ μ[N] = ε[M] ≫ η[N] :=
  Conv.ext_iff

/-- Left inverse equals right inverse around `a` in the convolution monoid `Conv M N`, stated on
string diagrams: if `l ⋆ a = 1` and `a ⋆ r = 1` then `l = r`. -/
theorem conv_eq_of_inverses (a : M ⟶ N) {l r : M ⟶ N}
    (left : Δ[M] ≫ l ▷ M ≫ N ◁ a ≫ μ[N] = ε[M] ≫ η[N])
    (right : Δ[M] ≫ a ▷ M ≫ N ◁ r ≫ μ[N] = ε[M] ≫ η[N]) : l = r :=
  congr(Conv.hom $(left_inv_eq_right_inv (a := Conv.mk a)
    ((conv_mul_eq_one_iff _ _).2 left) ((conv_mul_eq_one_iff _ _).2 right)))

end Conv

section Braided

variable [BraidedCategory C]

/-- `tensorμ` unfolded: the middle crossing of the four-strand shuffle, between associators. -/
theorem tensorμ_eq (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ = (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫ X₁ ◁ (α_ X₂ Y₁ Y₂).inv ≫
      X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ≫ X₁ ◁ (α_ Y₁ X₂ Y₂).hom ≫ (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv :=
  rfl

/-- The bimonoid law `BimonObj.mul_comul` with the shuffle `tensorμ` unfolded. -/
theorem mul_comul_unfolded (M : C) [BimonObj M] :
    μ[M] ≫ Δ[M] = (Δ[M] ⊗ₘ Δ[M]) ≫ (α_ M M (M ⊗ M)).hom ≫ M ◁ (α_ M M M).inv ≫
      M ◁ (β_ M M).hom ▷ M ≫ M ◁ (α_ M M M).hom ≫ (α_ M M (M ⊗ M)).inv ≫ (μ[M] ⊗ₘ μ[M]) := by
  rw [BimonObj.mul_comul, tensorμ_eq]; simp only [Category.assoc]

end Braided

end Diagram.Conventional
