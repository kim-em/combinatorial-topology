module

public import DiagramTauCeti.Refute

/-!
# `diagram_refute`: braided goals that the braided axioms do not prove

Each example states an equation in an arbitrary braided category `C` that is false in the free
braided category on its arrows. `diagram_refute` names the invariant that separates the sides and
fails with that explanation, which `#guard_msgs` records.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace Diagram.TauCeti.Examples.Refute

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

-- A double crossing is not the identity unless `C` is symmetric.
/--
error: diagram_refute: this equation is not a consequence of the axioms of a braided monoidal category: the signed number of crossings is 2 on the left and 0 on the right. The two sides differ in the free braided category on the arrows of the goal (checked by the kernel).
-/
#guard_msgs in
example (X Y : C) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  diagram_refute

-- The inverse braiding is not the braiding.
/--
error: diagram_refute: this equation is not a consequence of the axioms of a braided monoidal category: the signed number of crossings is 1 on the left and -1 on the right. The two sides differ in the free braided category on the arrows of the goal (checked by the kernel).
-/
#guard_msgs in
example (X Y : C) : (β_ X Y).hom = (β_ Y X).inv := by
  diagram_refute

-- Crossings weigh strands: braiding `X ⊗ Y` past `Z` crosses twice.
/--
error: diagram_refute: this equation is not a consequence of the axioms of a braided monoidal category: the signed number of crossings is 4 on the left and 2 on the right. The two sides differ in the free braided category on the arrows of the goal (checked by the kernel).
-/
#guard_msgs in
example (X Y Z : C) :
    (β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom =
      (α_ X Y Z).hom ≫ (X ◁ ((β_ Y Z).hom ≫ (β_ Z Y).hom)) ≫ (α_ X Y Z).inv := by
  diagram_refute

-- An arrow that changes the number of strands: crossings are skipped, occurrences count.
/--
error: diagram_refute: this equation is not a consequence of the axioms of a braided monoidal category: the number of occurrences of u is 2 on the left and 1 on the right. The two sides differ in the free braided category on the arrows of the goal (checked by the kernel).
-/
#guard_msgs in
example (X : C) (m : X ⊗ X ⟶ X) (u : 𝟙_ C ⟶ X) :
    (u ⊗ₘ ((u ⊗ₘ 𝟙 X) ≫ m)) ≫ m = (𝟙_ C ◁ (λ_ X).hom) ≫ (u ⊗ₘ 𝟙 X) ≫ m := by
  diagram_refute

-- A coupon that keeps the number of strands: crossings still count.
/--
error: diagram_refute: this equation is not a consequence of the axioms of a braided monoidal category: the signed number of crossings is 1 on the left and -1 on the right. The two sides differ in the free braided category on the arrows of the goal (checked by the kernel).
-/
#guard_msgs in
example {X Y : C} (f : X ⟶ Y) (Z : C) :
    (f ▷ Z) ≫ (β_ Y Z).hom = (β_ Z X).inv ≫ (Z ◁ f) := by
  diagram_refute

-- Not an equation of a braided category.
/--
error: diagram_reflect: not a morphism
  1
-/
#guard_msgs in
example : (1 : ℕ) = 1 := by
  diagram_refute

-- Naturality holds, so nothing separates the sides.
/--
error: diagram_refute: no invariant separates the two sides (the signed number of crossings is 1 on both sides; the number of occurrences of f is 1 on both sides)
-/
#guard_msgs in
example {X Y : C} (f : X ⟶ Y) (Z : C) :
    (f ▷ Z) ≫ (β_ Y Z).hom = (β_ X Z).hom ≫ (Z ◁ f) := by
  diagram_refute

end Diagram.TauCeti.Examples.Refute
