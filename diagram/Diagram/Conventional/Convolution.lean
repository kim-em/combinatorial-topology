module

public import Mathlib.CategoryTheory.Monoidal.Conv

/-!
# Convolution as a presentation wrapper

Folding and unfolding lemmas that let the layered diagram tactics see through the convolution
wrapper of `Mathlib/CategoryTheory/Monoidal/Conv.lean`
(the `tensorμ` wrapper is unfolded by `Diagram.Conventional.tensorμ_unfold`, in `Braided.lean`):

* **convolution** `Conv.mk`: a product `Conv.mk f * Conv.mk g` is the diagram
  `Δ ≫ f ▷ M ≫ N ◁ g ≫ μ`, and `1` is `ε ≫ η` (`conv_mul_eq_one_iff`).  The reduction
  "left inverse equals right inverse around `a`" is `conv_eq_of_inverses`, used by the tactic
  `diagram_convolution around a`.

None of these uses a Hopf structure.
-/

@[expose] public section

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

end Diagram.Conventional
