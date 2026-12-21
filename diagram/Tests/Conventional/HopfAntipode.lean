import Diagram.Tactic.Conventional
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Conv

/-!
# R3 (`HopfObj.hom_antipode`) with layered selections

Source: `Mathlib/CategoryTheory/Monoidal/Hopf_.lean`, `HopfObj.hom_antipode` (Kim Morrison,
Mathlib PR #13317).  The statement below is the Mathlib statement verbatim; the convolution
reduction is ordinary Lean, and each branch is a sequence of selected diagram moves replacing the
ten positional `slice_lhs` steps of the original.  Layer numbers refer to the `≫`-factors of the
displayed side.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v₁ u₁

namespace Diagram.Tests.Conventional

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- Left convolution branch of R3, as it arises after `ext; simp only [Conv.mul_hom, …]`. -/
theorem hom_antipode_left {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  -- layers: Δ, f ▷ A, 𝒮 ▷ A, B ◁ f, μ
  diagram_exchange lhs at 3                           -- Δ, f ▷ A, B ◁ f, 𝒮 ▷ B, μ
  diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3    -- f, Δ, 𝒮 ▷ B, μ
  diagram_rw lhs [HopfObj.antipode_left B] at 2 4     -- f, ε, η
  diagram_rw lhs [IsComonHom.hom_counit f] at 1 2     -- ε, η
  diagram_close

/-- Right convolution branch of R3. -/
theorem hom_antipode_right {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  -- layers: Δ, f ▷ A, B ◁ 𝒮, B ◁ f, μ
  diagram_exchange lhs at 2                           -- Δ, A ◁ 𝒮, f ▷ A, B ◁ f, μ
  diagram_rw lhs [← IsMonHom.mul_hom f] at 3 5        -- Δ, A ◁ 𝒮, μ, f
  diagram_rw lhs [HopfObj.antipode_right A] at 1 3    -- ε, η, f
  diagram_rw lhs [IsMonHom.one_hom f] at 2 3          -- ε, η
  diagram_close

/-- `HopfObj.hom_antipode`, restated and reproved with the branch lemmas above. -/
theorem hom_antipode {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  suffices h : Conv.mk (f ≫ 𝒮) = Conv.mk (𝒮 ≫ f) from congr(Conv.hom $h)
  apply left_inv_eq_right_inv (a := .mk f) <;>
    ext <;> simp only [Conv.mul_hom, Conv.one_hom]
  · exact hom_antipode_left f
  · exact hom_antipode_right f

/-- The same left branch, but sitting under whiskers on both sides: every selection is
factored through `X ◁ - ▷ Y` automatically. -/
theorem hom_antipode_left_whiskered {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B)
    [IsBimonHom f] (X Y : C) :
    X ◁ (Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ) ▷ Y = X ◁ (ε ≫ η) ▷ Y := by
  diagram_exchange lhs at 3
  diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3
  diagram_rw lhs [HopfObj.antipode_left B] at 2 4
  diagram_rw lhs [IsComonHom.hom_counit f] at 1 2
  diagram_close

/-! ## Negative tests -/

/-- `f ▷ A` consumes an output of `Δ`: no exchange.  The left antipode law does not match the
right branch.  Each failure leaves the goal unchanged. -/
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  fail_if_success diagram_exchange lhs at 1
  fail_if_success diagram_exchange lhs at 5
  diagram_exchange lhs at 2
  diagram_rw lhs [← IsMonHom.mul_hom f] at 3 5
  -- `Δ ≫ 𝒮 ▷ A ≫ μ` is the *left* law; the selection has the antipode on the right port.
  fail_if_success diagram_rw lhs [HopfObj.antipode_left A] at 1 3
  diagram_rw lhs [HopfObj.antipode_right A] at 1 3
  diagram_rw lhs [IsMonHom.one_hom f] at 2 3
  diagram_close

end Diagram.Tests.Conventional

/-- info: 'Diagram.Tests.Conventional.hom_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Tests.Conventional.hom_antipode
