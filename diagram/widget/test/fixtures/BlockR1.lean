import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Diagram.Widget -- editor only

/-!
# Replay: R1 (`braiding_leftUnitor_aux₂`) as a conventional block, built in the editor

Each block was started with the editor marker as its only step, and every step was inserted by
the editor as a block step, checked as a step of the block itself (the block commands of PLAN
§8.4).  R1 starts from the strand below the crossing: the editor offers the inverse pair as
`insert … below (t)`, the layer named by its atom.  The hexagon is folded (`fold`, beside
`apply ←`), the unitor slides in by the naturality rule of the marker, and the crossing cancels.  Two smaller blocks use `whisker` and `insert_unit … #k`.  When a block's goal
was coherent its marker line was deleted, and the block's `close` checks.  Source statement:
Mathlib `Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean`, `braiding_leftUnitor_aux₂` (Scott
Morrison, Kim Morrison, Yuma Mizuno and others).
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open Diagram.Templates

namespace Diagram.Tests.Widget.ReplayBlockR1

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

theorem braiding_leftUnitor_aux₂ (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  diagram conventional using BraidedMonoidal
    diagram? [BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom, Iso.hom_inv_id]
    close

/-- The rebuilt statement is Mathlib's. -/
example (X : C) : braiding_leftUnitor_aux₂ X = CategoryTheory.braiding_leftUnitor_aux₂ X := rfl

omit [BraidedCategory C] in
theorem whisker_one_mul {A : C} [MonObj A] (X : C) :
    X ◁ (η[A] ▷ A ≫ μ[A]) = X ◁ (λ_ A).hom := by
  diagram conventional using MonoidObject
    diagram?
    close

theorem counit_above {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  diagram conventional using Bimonoid
    diagram?
    close

/-- info: 'Diagram.Tests.Widget.ReplayBlockR1.braiding_leftUnitor_aux₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms braiding_leftUnitor_aux₂

end Diagram.Tests.Widget.ReplayBlockR1
