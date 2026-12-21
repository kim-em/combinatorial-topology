import Tests.Reproofs.R6MulAntipode

/-!
# R8 re-proof: `HopfObj.antipode_antipode`

Mathlib `Mathlib/CategoryTheory/Monoidal/Hopf_.lean:433–447` (plan pin 436–450), Kim Morrison
(#13317), David Loeffler (#47012), Yuma Mizuno (#24646), Yaël Dillies (#29641).  Baseline:
`Tests/MathlibProofs/R8AntipodeAntipode.lean`.

Both sides are convolution inverses of `𝒮`.  The left branch uses the local commutativity
hypothesis to insert a crossing before `μ`, and then the *reconstructed* R6 theorem
`Diagram.Reproofs.R6.mul_antipode` to fold `(𝒮 ⊗ 𝒮) ≫ β ≫ μ` into `μ ≫ 𝒮`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v₁ u₁

namespace Diagram.Reproofs.R8

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

theorem antipode_antipode (A : C) [HopfObj A] (comm : (β_ _ _).hom ≫ μ[A] = μ[A]) :
    𝒮[A] ≫ 𝒮[A] = 𝟙 A := by
  diagram_convolution around 𝒮[A]
  case left =>                                      -- Δ ≫ (𝒮 ≫ 𝒮) ▷ A ≫ A ◁ 𝒮 ≫ μ
    diagram_rw lhs [← comm]                         -- μ = β ≫ μ: the commutativity move
    diagram_rw lhs [← Diagram.Reproofs.R6.mul_antipode A]  -- (𝒮 ⊗ 𝒮) ≫ β ≫ μ = μ ≫ 𝒮
    diagram_contract_antipode                       -- Δ ≫ 𝒮 ▷ A ≫ μ = ε ≫ η
    diagram_rw lhs [HopfObj.one_antipode A]
    diagram_close
  case right =>                                     -- Δ ≫ 𝒮 ▷ A ≫ A ◁ 𝟙 ≫ μ
    diagram_contract_antipode
    diagram_close

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement antipode_antipode CategoryTheory.HopfObj.antipode_antipode

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden antipode_antipode [CategoryTheory.HopfObj.antipode_antipode, CategoryTheory.HopfObj.mul_antipode₁, CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode, DiagramTests.MathlibProofs.R8, DiagramTests.MathlibProofs.R6]

/-- info: 'Diagram.Reproofs.R8.antipode_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms antipode_antipode

/-! ## Negative control (PLAN §8.4 R8)

Without the commutativity hypothesis the commutativity move disappears, and the script fails
exactly at the next step: there is no crossing before `μ` to fold. -/

/--
error: diagram: no occurrence of
  (𝒮 ⊗ₘ 𝒮) ≫ (β_ A A).hom ≫ μ
that can be exposed by exchanges of independent layers
-/
#guard_msgs in
example (A : C) [HopfObj A] : 𝒮[A] ≫ 𝒮[A] = 𝟙 A := by
  diagram_convolution around 𝒮[A]
  case left =>
    diagram_rw lhs [← Diagram.Reproofs.R6.mul_antipode A]
    diagram_contract_antipode
    diagram_rw lhs [HopfObj.one_antipode A]
    diagram_close
  case right =>
    diagram_contract_antipode
    diagram_close

end Diagram.Reproofs.R8
