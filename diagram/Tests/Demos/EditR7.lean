/-
Edit demo (PLAN §11.1 item 4, docs/ClickThrough.md): the readable R7 script `Tests/Demos/R7.lean`
with the editor marker `diagram? […]` as a step of the `antipode_comul₂` block, where `p₂ S q₁`
is contracted.  The marker is a no-op step, so the proof checks as it stands; at the marker the
editor inserts block steps.
-/
import Diagram.Tactic.Block
import Diagram.Tactic.Convolution
import Diagram.Tactic.Template.Mathlib
import Tests.Demos.R2
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Diagram.Widget -- editor panel only

/-!
# R7 script: `HopfObj.antipode_comul₁`, `antipode_comul₂`, `antipode_comul`, with the editor marker

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:140–270` (plan pin 143–273), Kim Morrison
(#13317), Yuma Mizuno (#24646, #26705, #16852), Robin Carlier (#25922), David Loeffler (#47012),
Yaël Dillies (#28406, #29641, #29660), Ruben Van de Velde (#20154), Joël Riou (#17904), Joachim
Breitner (#26430).  Baseline: `Tests/MathlibProofs/R7AntipodeComul.lean`; re-proof:
`Tests/Reproofs/R7AntipodeComul.lean`.

PLAN §8.4 R7: in `Conv A (A ⊗ A)` around `Δ`, use the reconstructed R2 law
(`Diagram.Demos.R2.compatibility`), coassociativity and the antipode laws (only `antipode_right`
in the long helper, as in the pinned proof), and expose the order in
`𝒮[A] ≫ Δ[A] = Δ[A] ≫ (β_ A A).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A])`.  The source (`Hopf_.lean:200`) asks for a
`slice_lhs` that zooms through whiskerings: every `apply` here finds its occurrence under whatever
whiskers and exposes it by proved interchanges.  Only the frozen grammar of `docs/Syntax.md` §1 is
used.  The one tie-break is `#2` in the second coassociativity step: `Δ ≫ A ◁ Δ` occurs twice as
consecutive layers, and the second one (`p₂ ⊗ q`) is meant.

Strands: `Δ x = p ⊗ q`, `Δ p = p₁ ⊗ p₂`, `Δ q = q₁ ⊗ q₂`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates
open Diagram.Demos (R2.compatibility)
open Diagram.Conventional (tensorμ_unfold)

universe v₁ u₁

namespace Diagram.Demos.EditR7

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- `Δ(S p) · Δ q = Δ(S p · q)`: fold the bimonoid law, contract, push `η` through `Δ`. -/
theorem antipode_comul₁ (A : C) [HopfObj A] :
    Δ[A] ≫
      𝒮[A] ▷ A ≫
      Δ[A] ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ A ◁ Δ[A] ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      A ◁ (α_ A A A).hom ≫
      (α_ A A (A ⊗ A)).inv ≫
      (μ[A] ⊗ₘ μ[A]) =
    ε[A] ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
  diagram conventional using HopfMonoid
    lhs apply (R2.compatibility A)                -- the shuffle is `μ ≫ Δ`
    lhs apply (HopfObj.antipode_left A)           -- `Δ ≫ 𝒮 ▷ A ≫ μ` is `ε ≫ η`
    lhs apply (BimonObj.one_comul A)              -- `η ≫ Δ` is `η[A ⊗ A]`
    lhs apply (MonObj.tensorObj.one_def)          -- `η[A ⊗ A]` is `η ⊗ η`
    close

/-- `(p₁ S q₂) ⊗ (p₂ S q₁) = ε ⊗ ε`. -/
theorem antipode_comul₂ (A : C) [HopfObj A] :
    Δ[A] ≫
      Δ[A] ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ A ◁ Δ[A] ≫
      A ◁ A ◁ (β_ A A).hom ≫
      A ◁ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      A ◁ (α_ A A A).hom ≫
      (α_ A A (A ⊗ A)).inv ≫
      (μ[A] ⊗ₘ μ[A]) =
    ε[A] ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
  diagram conventional using HopfMonoid
    lhs apply ← (BraidedCategory.braiding_naturality)          -- 𝒮 ⊗ 𝒮 above the crossing
    lhs apply ← (BraidedCategory.hexagon_reverse A A A)        -- q₂ crosses p₂ ⊗ q₁ at once
    lhs apply ← (BraidedCategory.braiding_naturality_left)     -- … and then p₂ · S q₁
    lhs apply ← (ComonObj.comul_assoc A)                       -- x ↦ p₁ ⊗ (p₂ ⊗ q)
    lhs apply (ComonObj.comul_assoc A) at (Δ[A] ≫ A ◁ Δ[A]) #2  -- p₂ ⊗ q ↦ (p₂ ⊗ q₁) ⊗ q₂
    diagram? [HopfObj.antipode_left A, HopfObj.antipode_right A]  -- EDIT
    lhs apply (HopfObj.antipode_right A)                       -- p₂ S q₁ = ε · 1
    lhs apply (BraidedCategory.braiding_naturality_left)       -- 1 below the crossing
    lhs apply braiding_tensorUnit_left                         -- crossing the unit is trivial
    lhs apply (ComonObj.counit_comul A)                        -- ε absorbed by its Δ
    lhs apply (HopfObj.antipode_right A)                       -- p₁ S q₂ = ε · 1
    close                                                      -- ε, η, η commute

/-- `𝒮 ≫ Δ = Δ ≫ β ≫ (𝒮 ⊗ 𝒮)`: both sides are the convolution inverse of `Δ` in
`Conv A (A ⊗ A)`. -/
theorem antipode_comul (A : C) [HopfObj A] :
    𝒮[A] ≫ Δ[A] = Δ[A] ≫ (β_ _ _).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A]) := by
  diagram_convolution around Δ[A]
  case left =>                                    -- 𝒮 ⋆ Δ = 1
    diagram conventional using HopfMonoid
      lhs apply (MonObj.tensorObj.mul_def)        -- μ[A ⊗ A] is tensorμ ≫ (μ ⊗ μ)
      lhs apply tensorμ_unfold                    -- … with its middle crossing
      rhs apply (MonObj.tensorObj.one_def)        -- η[A ⊗ A] is η ⊗ η
      lhs apply (antipode_comul₁ A)
      close
  case right =>                                   -- Δ ⋆ (β ≫ 𝒮 ⊗ 𝒮) = 1
    diagram conventional using HopfMonoid
      lhs apply (MonObj.tensorObj.mul_def)
      lhs apply tensorμ_unfold
      rhs apply (MonObj.tensorObj.one_def)
      lhs apply (antipode_comul₂ A)
      close

/-! ## Checks: the same statements and audits as the re-proof -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul₁ CategoryTheory.HopfObj.antipode_comul₁

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul₂ CategoryTheory.HopfObj.antipode_comul₂

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_comul CategoryTheory.HopfObj.antipode_comul

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul₁ [CategoryTheory.HopfObj.antipode_comul₁,
  CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul,
  CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R7, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R7, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul₂ [CategoryTheory.HopfObj.antipode_comul₁,
  CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul,
  CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R7, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R7, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_comul [CategoryTheory.HopfObj.antipode_comul₁,
  CategoryTheory.HopfObj.antipode_comul₂, CategoryTheory.HopfObj.antipode_comul,
  CategoryTheory.Bimon.compatibility, CategoryTheory.Bimon.one_comul,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R7, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R7, DiagramTests.Reproofs.R2]

/-- info: 'Diagram.Demos.EditR7.antipode_comul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms antipode_comul

/-! ## Invalid edits: a dual-looking diagram must still check the direction

The two crossings come right-then-left, so only the *reverse* hexagon fuses them, and `p₂ S q₁`
has the antipode on the right port, so only `antipode_right` contracts it.  Each wrong step is
rejected with `select/no-match` and leaves the goal unchanged. -/

example (A : C) [HopfObj A] :
    Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ A ◁ Δ[A] ≫ A ◁ A ◁ (β_ A A).hom ≫
      A ◁ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫ A ◁ (α_ A A A).inv ≫ A ◁ (β_ A A).hom ▷ A ≫
      A ◁ (α_ A A A).hom ≫ (α_ A A (A ⊗ A)).inv ≫ (μ[A] ⊗ₘ μ[A]) =
    ε[A] ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
  fail_if_success
    diagram conventional using HopfMonoid
      lhs apply ← (BraidedCategory.braiding_naturality)
      lhs apply ← (BraidedCategory.hexagon_forward A A A)
      close
  fail_if_success
    diagram conventional using HopfMonoid
      lhs apply ← (BraidedCategory.braiding_naturality)
      lhs apply ← (BraidedCategory.hexagon_reverse A A A)
      lhs apply ← (BraidedCategory.braiding_naturality_left)
      lhs apply ← (ComonObj.comul_assoc A)
      lhs apply (ComonObj.comul_assoc A) at (Δ[A] ≫ A ◁ Δ[A]) #2
      lhs apply (HopfObj.antipode_left A)
      close
  exact antipode_comul₂ A

end Diagram.Demos.EditR7
