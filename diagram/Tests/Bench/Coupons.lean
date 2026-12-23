import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib

/-!
# Gate fixtures: 30-coupon goals (PLAN §11.2, "Provisional performance gates")

Three goals with 30 coupons (opaque atoms), closed or refuted by `decide` in the profile
`planar`.  Each needs about a hundred interchanges, and the class of each left side has
millions of diagrams (`C(30, 15)` for the ladder), far above the cap of the class search, so
these are decided by the polynomial checks of `Diagram.Decide.PlanarFast`.  `scripts/bench-gates.sh`
replays this file and measures it; `diagram/bench/Gates.lean` times the editor on the same goals.

* `ladder30`: endomorphisms `f₀ … f₁₄` of `A` and `g₀ … g₁₄` of `B`, interleaved, equal the
  `f`s followed by the `g`s.
* `mixed30`: ten blocks of a multiplication `μₖ : X ⊗ X ⟶ X`, a comultiplication
  `δₖ : X ⟶ X ⊗ X` and an endomorphism `hₖ` of the third wire (between or after them), equal
  the ten `μₖ, δₖ` pairs followed by the ten `hₖ`.
* The ladder with `f₀, f₁` exchanged is refuted.
-/

open CategoryTheory MonoidalCategory
open Diagram.Templates

namespace Diagram.Tests.Bench

variable {C : Type} [Category C] [MonoidalCategory C] {A B X : C}

theorem ladder30 (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 : A ⟶ A)
    (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 : B ⟶ B) :
    f0 ▷ B ≫ A ◁ g0 ≫ f1 ▷ B ≫ A ◁ g1 ≫ f2 ▷ B ≫ A ◁ g2 ≫ f3 ▷ B ≫ A ◁ g3 ≫ f4 ▷ B ≫ A ◁ g4
    ≫ f5 ▷ B ≫ A ◁ g5 ≫ f6 ▷ B ≫ A ◁ g6 ≫ f7 ▷ B ≫ A ◁ g7 ≫ f8 ▷ B ≫ A ◁ g8 ≫ f9 ▷ B
    ≫ A ◁ g9 ≫ f10 ▷ B ≫ A ◁ g10 ≫ f11 ▷ B ≫ A ◁ g11 ≫ f12 ▷ B ≫ A ◁ g12 ≫ f13 ▷ B
    ≫ A ◁ g13 ≫ f14 ▷ B ≫ A ◁ g14 =
    f0 ▷ B ≫ f1 ▷ B ≫ f2 ▷ B ≫ f3 ▷ B ≫ f4 ▷ B ≫ f5 ▷ B ≫ f6 ▷ B ≫ f7 ▷ B ≫ f8 ▷ B ≫ f9 ▷ B
    ≫ f10 ▷ B ≫ f11 ▷ B ≫ f12 ▷ B ≫ f13 ▷ B ≫ f14 ▷ B ≫ A ◁ g0 ≫ A ◁ g1 ≫ A ◁ g2
    ≫ A ◁ g3 ≫ A ◁ g4 ≫ A ◁ g5 ≫ A ◁ g6 ≫ A ◁ g7 ≫ A ◁ g8 ≫ A ◁ g9 ≫ A ◁ g10 ≫ A ◁ g11
    ≫ A ◁ g12 ≫ A ◁ g13 ≫ A ◁ g14 := by
  diagram conventional using BraidedMonoidal
    decide

theorem mixed30 (μ0 μ1 μ2 μ3 μ4 μ5 μ6 μ7 μ8 μ9 : X ⊗ X ⟶ X)
    (δ0 δ1 δ2 δ3 δ4 δ5 δ6 δ7 δ8 δ9 : X ⟶ X ⊗ X)
    (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : X ⟶ X) :
    μ0 ▷ X ≫ δ0 ▷ X ≫ (X ⊗ X) ◁ h0 ≫ μ1 ▷ X ≫ X ◁ h1 ≫ δ1 ▷ X ≫ μ2 ▷ X ≫ δ2 ▷ X
    ≫ (X ⊗ X) ◁ h2 ≫ μ3 ▷ X ≫ X ◁ h3 ≫ δ3 ▷ X ≫ μ4 ▷ X ≫ δ4 ▷ X ≫ (X ⊗ X) ◁ h4 ≫ μ5 ▷ X
    ≫ X ◁ h5 ≫ δ5 ▷ X ≫ μ6 ▷ X ≫ δ6 ▷ X ≫ (X ⊗ X) ◁ h6 ≫ μ7 ▷ X ≫ X ◁ h7 ≫ δ7 ▷ X
    ≫ μ8 ▷ X ≫ δ8 ▷ X ≫ (X ⊗ X) ◁ h8 ≫ μ9 ▷ X ≫ X ◁ h9 ≫ δ9 ▷ X =
    μ0 ▷ X ≫ δ0 ▷ X ≫ μ1 ▷ X ≫ δ1 ▷ X ≫ μ2 ▷ X ≫ δ2 ▷ X ≫ μ3 ▷ X ≫ δ3 ▷ X ≫ μ4 ▷ X ≫ δ4 ▷ X
    ≫ μ5 ▷ X ≫ δ5 ▷ X ≫ μ6 ▷ X ≫ δ6 ▷ X ≫ μ7 ▷ X ≫ δ7 ▷ X ≫ μ8 ▷ X ≫ δ8 ▷ X ≫ μ9 ▷ X
    ≫ δ9 ▷ X ≫ (X ⊗ X) ◁ h0 ≫ (X ⊗ X) ◁ h1 ≫ (X ⊗ X) ◁ h2 ≫ (X ⊗ X) ◁ h3 ≫ (X ⊗ X) ◁ h4
    ≫ (X ⊗ X) ◁ h5 ≫ (X ⊗ X) ◁ h6 ≫ (X ⊗ X) ◁ h7 ≫ (X ⊗ X) ◁ h8 ≫ (X ⊗ X) ◁ h9 := by
  diagram conventional using BraidedMonoidal
    decide

/--
error: diagram [decide/refuted]: the two sides are not equal in the free monoidal category on their 30 atoms: their readings in the free symmetric monoidal category differ (checked by `Diagram.Decide.Planar.not_equiv_of_refutesSym`). Relations between the atoms are not used
-/
#guard_msgs in
example (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 : A ⟶ A)
    (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 : B ⟶ B) :
    f0 ▷ B ≫ A ◁ g0 ≫ f1 ▷ B ≫ A ◁ g1 ≫ f2 ▷ B ≫ A ◁ g2 ≫ f3 ▷ B ≫ A ◁ g3 ≫ f4 ▷ B ≫ A ◁ g4
    ≫ f5 ▷ B ≫ A ◁ g5 ≫ f6 ▷ B ≫ A ◁ g6 ≫ f7 ▷ B ≫ A ◁ g7 ≫ f8 ▷ B ≫ A ◁ g8 ≫ f9 ▷ B
    ≫ A ◁ g9 ≫ f10 ▷ B ≫ A ◁ g10 ≫ f11 ▷ B ≫ A ◁ g11 ≫ f12 ▷ B ≫ A ◁ g12 ≫ f13 ▷ B
    ≫ A ◁ g13 ≫ f14 ▷ B ≫ A ◁ g14 =
    f1 ▷ B ≫ f0 ▷ B ≫ f2 ▷ B ≫ f3 ▷ B ≫ f4 ▷ B ≫ f5 ▷ B ≫ f6 ▷ B ≫ f7 ▷ B ≫ f8 ▷ B ≫ f9 ▷ B
    ≫ f10 ▷ B ≫ f11 ▷ B ≫ f12 ▷ B ≫ f13 ▷ B ≫ f14 ▷ B ≫ A ◁ g0 ≫ A ◁ g1 ≫ A ◁ g2
    ≫ A ◁ g3 ≫ A ◁ g4 ≫ A ◁ g5 ≫ A ◁ g6 ≫ A ◁ g7 ≫ A ◁ g8 ≫ A ◁ g9 ≫ A ◁ g10 ≫ A ◁ g11
    ≫ A ◁ g12 ≫ A ◁ g13 ≫ A ◁ g14 := by
  diagram conventional using BraidedMonoidal
    decide

end Diagram.Tests.Bench
