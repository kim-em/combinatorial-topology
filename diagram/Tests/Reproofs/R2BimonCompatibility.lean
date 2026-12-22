import Diagram.Tactic.Braided
import Diagram.Tactic.Select
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# R2 re-proved with diagram moves: `Bimon.one_comul`, `Bimon.mul_counit`, `Bimon.compatibility`

Mathlib `Bimon_.lean:279–298` (plan pin 282–301); original authors Kim Morrison (#13317), Yaël
Dillies, Yuma Mizuno, Robin Carlier (see `Tests/MathlibProofs/MANIFEST.md`).

Derived from the class laws `BimonObj.one_comul`, `BimonObj.mul_counit`, `BimonObj.mul_comul`, the
definitions of the tensor (co)monoid structure (`MonObj.tensorObj.one_def`,
`Comon.tensorObj_counit`) and of `tensorμ` (`Diagram.Conventional.tensorμ_unfold`, which is `rfl`).

Each proof is one `diagram_exact`: the chain of laws used, closed up to coherence (the diagrams
of the two equations agree after the structural isomorphisms are factored out).  `one_comul`
and `mul_counit` chain the bimonoid law with the tensor (co)unit; `compatibility` is the
compatibility law read backwards, with `tensorμ M M M M` unfolded into its middle crossing.
The two examples after it prove the same statement by diagram moves: on the left, fold the
middle crossing into `tensorμ M M M M` and the five layers into `μ ≫ Δ`; on the right, unfold
the law and expand `tensorμ` into its crossing.

The theorems carry `@[reassoc]`, so `compatibility_assoc` etc. are available to R6/R7.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open Diagram.Conventional (tensorμ_unfold)

universe v₁ u₁

namespace DiagramTests.Reproofs.R2

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

@[reassoc]
theorem one_comul (M : C) [BimonObj M] :
    η[M] ≫ Δ[M] = (λ_ _).inv ≫ (η[M] ⊗ₘ η[M]) := by
  diagram_exact (BimonObj.one_comul M).trans MonObj.tensorObj.one_def  -- η[M ⊗ M], then η, η

@[reassoc]
theorem mul_counit (M : C) [BimonObj M] :
    μ[M] ≫ ε[M] = (ε[M] ⊗ₘ ε[M]) ≫ (λ_ _).hom := by
  diagram_exact (BimonObj.mul_counit M).trans (Comon.tensorObj_counit M M)  -- ε[M ⊗ M], then ε, ε

/-- Compatibility of the monoid and comonoid structures, in terms of morphisms in `C`. -/
@[reassoc]
theorem compatibility (M : C) [BimonObj M] :
    (Δ[M] ⊗ₘ Δ[M]) ≫
      (α_ _ _ (M ⊗ M)).hom ≫ M ◁ (α_ _ _ _).inv ≫
      M ◁ (β_ M M).hom ▷ M ≫
      M ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      (μ[M] ⊗ₘ μ[M]) =
    μ[M] ≫ Δ[M] := by
  -- lhs layers: Δ, Δ, β_MM (middle crossing), μ, μ; the law's right side has `tensorμ M M M M`
  diagram_exact ((BimonObj.mul_comul M).trans (by rw [tensorμ_unfold])).symm

/-- The same statement as diagram moves on the left: fold the middle crossing into `tensorμ`,
then fold the five layers into `μ ≫ Δ`. -/
example (M : C) [BimonObj M] :
    (Δ[M] ⊗ₘ Δ[M]) ≫
      (α_ _ _ (M ⊗ M)).hom ≫ M ◁ (α_ _ _ _).inv ≫
      M ◁ (β_ M M).hom ▷ M ≫
      M ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      (μ[M] ⊗ₘ μ[M]) =
    μ[M] ≫ Δ[M] := by
  diagram_rw lhs [← tensorμ_unfold M M M M]  -- Δ, Δ, tensorμ M M M M, μ, μ
  diagram_rw lhs [← BimonObj.mul_comul]      -- μ, Δ
  diagram_close

/-- The same statement, proved from the right: unfold the law and expand `tensorμ`. -/
example (M : C) [BimonObj M] :
    (Δ[M] ⊗ₘ Δ[M]) ≫
      (α_ _ _ (M ⊗ M)).hom ≫ M ◁ (α_ _ _ _).inv ≫
      M ◁ (β_ M M).hom ▷ M ≫
      M ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      (μ[M] ⊗ₘ μ[M]) =
    μ[M] ≫ Δ[M] := by
  diagram_rw rhs [BimonObj.mul_comul]  -- Δ, Δ, tensorμ, μ, μ
  diagram_expand rhs                   -- Δ, Δ, β_MM, μ, μ
  diagram_close

/-- Invalid edits: the inverse crossing is not the middle of `tensorμ`, and `tensorμ` cannot be
folded around the outer strands. -/
example (M : C) [BimonObj M] :
    (Δ[M] ⊗ₘ Δ[M]) ≫ (α_ _ _ (M ⊗ M)).hom ≫ M ◁ (α_ _ _ _).inv ≫ M ◁ (β_ M M).hom ▷ M ≫
      M ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (μ[M] ⊗ₘ μ[M]) = μ[M] ≫ Δ[M] := by
  fail_if_success diagram_rw lhs [← Diagram.Conventional.tensorδ_unfold] at 3 3
  fail_if_success diagram_rw lhs [← tensorμ_unfold] at 2 3
  diagram_rw lhs [← tensorμ_unfold] at 3 3
  diagram_rw lhs [← BimonObj.mul_comul]
  diagram_close

/-! ## Statement checks and dependency audit (PLAN §11.1 item 3) -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement one_comul CategoryTheory.Bimon.one_comul

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_counit CategoryTheory.Bimon.mul_counit

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement compatibility CategoryTheory.Bimon.compatibility

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement compatibility_assoc CategoryTheory.Bimon.compatibility_assoc

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_comul [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit,
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_counit [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit,
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden compatibility [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit,
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden compatibility_assoc [CategoryTheory.Bimon.one_comul,
  CategoryTheory.Bimon.mul_counit, CategoryTheory.Bimon.compatibility,
  DiagramTests.MathlibProofs.R2]

end DiagramTests.Reproofs.R2

/-- info: 'DiagramTests.Reproofs.R2.compatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagramTests.Reproofs.R2.compatibility
