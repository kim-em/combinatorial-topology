import Diagram.Tactic.Select
import Diagram.Tactic.Template.Breadth
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# T1 re-proofs: lax, oplax and strong monoidal functors (functor boxes)

Mathlib `Mathlib/CategoryTheory/Monoidal/Functor.lean` (pin `3b556f815b81`):

* `Functor.LaxMonoidal.left_unitality_inv` (lines 108–112, one 8-step `rw`, 2 lines);
* `Functor.OplaxMonoidal.associativity_inv` (313–318, one 10-step `rw`, 2 lines);
* `Functor.Monoidal.map_associator_inv` (490–498, `cancel_epi` and a 15-step `rw`, 4 lines).

A morphism `F.map φ` of `D` is a *functor box*: the diagram `φ` of `C` inside an `F`-region.
The comparison maps `ε, μ` (lax), `η, δ` (oplax) are the merges and splits of `F`-regions; their
coherence laws are template laws, and a box around a structural isomorphism cancels against the
box around its inverse (`FunctorBox.map_hom_inv_id`).  The recipe is the same in all three
proofs: insert a cancelling pair of boxes, rewrite by the coherence law of the comparison maps,
cancel, close.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Diagram.Templates

universe v₁ v₂ u₁ u₂

namespace Diagram.Reproofs.T1Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]

theorem left_unitality_inv (F : C ⥤ D) [F.LaxMonoidal] (X : C) :
    (λ_ (F.obj X)).inv ≫ ε F ▷ F.obj X ≫ μ F (𝟙_ C) X = F.map (λ_ X).inv := by
  diagram_insert lhs [← Iso.hom_inv_id_map (λ_ X) F] at 2     -- ε, μ, F(λ), F(λ⁻¹)
  diagram_rw lhs [← LaxMonoidalFunctor.left_unitality] at 1 3  -- F(λ⁻¹)
  diagram_close

theorem associativity_inv (F : C ⥤ D) [F.OplaxMonoidal] (X Y Z : C) :
    δ F X (Y ⊗ Z) ≫ F.obj X ◁ δ F Y Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv =
      F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z ≫ δ F X Y ▷ F.obj Z := by
  diagram_insert lhs [← Iso.inv_hom_id_map (α_ X Y Z) F] at 0  -- F(α⁻¹), F(α), δ, X ◁ δ
  diagram_rw lhs [← OplaxMonoidalFunctor.oplax_associativity] at 2 4  -- F(α⁻¹), δ, δ ▷ Z
  diagram_close

theorem map_associator_inv (F : C ⥤ D) [F.Monoidal] (X Y Z : C) :
    F.map (α_ X Y Z).inv =
      δ F X (Y ⊗ Z) ≫ F.obj X ◁ δ F Y Z ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z := by
  diagram_insert rhs [← Iso.hom_inv_id_map (α_ X Y Z) F] at 4  -- …, μ ▷ Z, μ, F(α), F(α⁻¹)
  diagram_rw rhs [LaxMonoidalFunctor.associativity] at 3 5       -- δ, X ◁ δ, X ◁ μ, μ, F(α⁻¹)
  diagram_rw rhs [StrongMonoidalFunctor.δ_μ] at 2 3               -- δ, μ, F(α⁻¹)
  diagram_rw rhs [StrongMonoidalFunctor.δ_μ] at 1 2               -- F(α⁻¹)
  diagram_close

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement left_unitality_inv CategoryTheory.Functor.LaxMonoidal.left_unitality_inv

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement associativity_inv CategoryTheory.Functor.OplaxMonoidal.associativity_inv

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement map_associator_inv CategoryTheory.Functor.Monoidal.map_associator_inv

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden left_unitality_inv [CategoryTheory.Functor.LaxMonoidal.left_unitality_inv,
  CategoryTheory.Functor.Monoidal.map_leftUnitor_inv]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden associativity_inv [CategoryTheory.Functor.OplaxMonoidal.associativity_inv]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden map_associator_inv [CategoryTheory.Functor.Monoidal.map_associator_inv,
  CategoryTheory.Functor.LaxMonoidal.associativity_inv]

/--
info: 'Diagram.Reproofs.T1Functor.map_associator_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms map_associator_inv

/-! ## Functor boxes: positive and negative examples (PLAN §8.1, second table) -/

/-- Slide two morphisms into the box through the tensorator, inside a whiskered composite. -/
example (F : C ⥤ D) [F.LaxMonoidal] {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (W : D) :
    W ◁ ((F.map f ⊗ₘ F.map g) ≫ μ F X' Y') = W ◁ μ F X Y ≫ W ◁ F.map (f ⊗ₘ g) := by
  diagram_rw lhs [LaxMonoidalFunctor.μ_natural] at 1 3
  diagram_close

/-- Split a box vertically, and merge it back. -/
example (F : C ⥤ D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (W : D) :
    F.map (f ≫ g) ▷ W = F.map f ▷ W ≫ F.map g ▷ W := by
  diagram_rw lhs [FunctorBox.map_comp] at 1 1
  diagram_rw lhs [← FunctorBox.map_comp] at 1 2
  diagram_rw lhs [FunctorBox.map_comp] at 1 1
  diagram_close

/-- Open the box of a strong monoidal functor through a whiskering. -/
example (F : C ⥤ D) [F.Monoidal] (X : C) {Y Z : C} (f : Y ⟶ Z) :
    F.map (X ◁ f) ≫ δ F X Z = δ F X Y ≫ F.obj X ◁ F.map f := by
  diagram_rw lhs [StrongFunctorBox.map_whiskerLeft] at 1 1   -- δ, X ◁ F f, μ, δ
  diagram_rw lhs [StrongMonoidalFunctor.μ_δ] at 3 4
  diagram_close

/-- Cancel a strong comparison under whiskering. -/
example (F : C ⥤ D) [F.Monoidal] (X Y : C) (W : D) :
    W ◁ μ F X Y ≫ W ◁ δ F X Y = 𝟙 _ := by
  diagram_rw lhs [StrongMonoidalFunctor.μ_δ] at 1 2
  diagram_close

/-- No inverse handle for a merely lax functor. -/
example (F : C ⥤ D) [F.LaxMonoidal] (X Y : C) (g : F.obj (X ⊗ Y) ⟶ F.obj X ⊗ F.obj Y) :
    μ F X Y ≫ g = μ F X Y ≫ g := by
  fail_if_success diagram_rw lhs [StrongMonoidalFunctor.μ_δ] at 1 2
  rfl

/-- Two functors in one goal are distinguished: `G`'s tensorator does not slide `F`'s boxes. -/
example (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : F.obj X' ⊗ F.obj Y' ⟶ G.obj X' ⊗ G.obj Y') :
    (F.map f ⊗ₘ F.map g) ≫ h ≫ μ G X' Y' = (F.map f ⊗ₘ F.map g) ≫ h ≫ μ G X' Y' := by
  fail_if_success diagram_rw lhs [LaxMonoidalFunctor.μ_natural] at 1 3
  rfl

end Diagram.Reproofs.T1Functor
