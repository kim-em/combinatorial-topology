module

public import Diagram.Tactic.Block
public import Diagram.Tactic.Convolution
public import Diagram.Tactic.Template.Mathlib
public import Tests.Demos.R2
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

/-!
# The judging demos with `normalize <profile>` instead of `close`

The scripts of `R2.lean`, `R3.lean`, `R4.lean`, `R6.lean` and `R7.lean`, step for step, with
each final `close` replaced by `normalize <profile>`, naming the weakest profile that closes the
structural residual (`docs/Syntax.md`, "`normalize <profile>` and `decide`").  The statements
and audits are the demos' (`#assert_same_statement`, `#audit_forbidden`).

| Demo | Theorem | Residual closed by |
|---|---|---|
| R2 | `one_comul`, `mul_counit`, `compatibility` | `normalize monoidal` |
| R3 | `hom_antipode` (both branches) | `normalize monoidal` |
| R4 | `one_smul`, `mul_smul`, `scalarRestriction_hom` | `normalize action` |
| R6 | `mul_antipode₁`, `mul_antipode` (both branches) | `normalize monoidal` |
| R6 | `mul_antipode₂` | `normalize planar`: the two counits `ε x`, `ε y` are exchanged |
| R7 | `antipode_comul₁`, `antipode_comul` (both branches) | `normalize monoidal` |
| R7 | `antipode_comul₂` | `normalize planar`: `ε`, `η`, `η` are exchanged |

So only two residuals need interchange; every other one is equal up to structural isomorphisms
alone.  `normalize monoidal` refuses the two planar residuals (with a hint to use `planar`).

What backs the profiles: Mathlib's coherence (`monoidal`), proved interchange steps (`planar`)
and action coherence (`action`), as for `close`.  N2–N4 do not apply to opaque Mathlib atoms
(PLAN §7.2); the N4-certified profile is `internal`, in internal blocks.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

/-! ## R2 -/

section R2

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open Diagram.Templates
open Diagram.Conventional (tensorμ_unfold)

namespace Diagram.Demos.Normalize.R2


variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

@[reassoc]
theorem one_comul (M : C) [BimonObj M] :
    η[M] ≫ Δ[M] = (λ_ _).inv ≫ (η[M] ⊗ₘ η[M]) := by
  diagram conventional using Bimonoid
    lhs apply (BimonObj.one_comul M)            -- η[M ⊗ M]
    lhs apply (MonObj.tensorObj.one_def)        -- η, η
    normalize monoidal

@[reassoc]
theorem mul_counit (M : C) [BimonObj M] :
    μ[M] ≫ ε[M] = (ε[M] ⊗ₘ ε[M]) ≫ (λ_ _).hom := by
  diagram conventional using Bimonoid
    lhs apply (BimonObj.mul_counit M)           -- ε[M ⊗ M]
    lhs apply (Comon.tensorObj_counit)          -- ε, ε
    normalize monoidal

/-- Compatibility of the monoid and comonoid structures, in terms of morphisms in `C`. -/
@[reassoc]
theorem compatibility (M : C) [BimonObj M] :
    (Δ[M] ⊗ₘ Δ[M]) ≫
      (α_ _ _ (M ⊗ M)).hom ≫ M ◁ (α_ _ _ _).inv ≫
      M ◁ (β_ M M).hom ▷ M ≫
      M ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      (μ[M] ⊗ₘ μ[M]) =
    μ[M] ≫ Δ[M] := by
  diagram conventional using Bimonoid           -- Δ, Δ, β_MM (middle crossing), μ, μ
    lhs apply ← tensorμ_unfold at ((β_ M M).hom)  -- Δ, Δ, tensorμ M M M M, μ, μ
    lhs apply ← (BimonObj.mul_comul M)          -- μ, Δ
    normalize monoidal

/-! ### Checks: the same statements and audits as the demo -/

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
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_counit [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit,
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden compatibility [CategoryTheory.Bimon.one_comul, CategoryTheory.Bimon.mul_counit,
  CategoryTheory.Bimon.compatibility, DiagramTests.MathlibProofs.R2, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden compatibility_assoc [CategoryTheory.Bimon.one_comul,
  CategoryTheory.Bimon.mul_counit, CategoryTheory.Bimon.compatibility,
  DiagramTests.MathlibProofs.R2, DiagramTests.Reproofs.R2]

end Diagram.Demos.Normalize.R2

end R2

/-! ## R3 -/

section R3

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

namespace Diagram.Demos.Normalize.R3


variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

theorem hom_antipode {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  diagram_convolution around f
  case left =>                                      -- Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η
    diagram conventional using HopfMonoid
      lhs apply ← (IsComonHom.hom_comul f)          -- f ≫ Δ ≫ 𝒮 ▷ B ≫ μ
      lhs apply (HopfObj.antipode_left B)           -- f ≫ ε ≫ η
      lhs apply (IsComonHom.hom_counit f)           -- ε ≫ η
      normalize monoidal
  case right =>                                     -- Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η
    diagram conventional using HopfMonoid
      lhs apply ← (IsMonHom.mul_hom f)              -- Δ ≫ A ◁ 𝒮 ≫ μ ≫ f
      lhs apply (HopfObj.antipode_right A)          -- ε ≫ η ≫ f
      lhs apply (IsMonHom.one_hom f)                -- ε ≫ η
      normalize monoidal

/-! ### Checks: the same statement and the same audit as the demo -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement hom_antipode CategoryTheory.HopfObj.hom_antipode

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden hom_antipode [CategoryTheory.HopfObj.hom_antipode, DiagramTests.MathlibProofs.R3,
  Diagram.Reproofs.R3]

end Diagram.Demos.Normalize.R3

end R3

/-! ## R4 -/

section R4

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped ModObj
open Diagram.Templates

namespace Diagram.Demos.Normalize.R4


variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- The unit law of the restricted action. -/
theorem one_smul (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    lhs collect scalars                              -- (η ≫ f) ⊵ₗ M ≫ γ
    lhs apply (IsMonHom.one_hom f) under action      -- η ⊵ₗ M ≫ γ
    lhs apply (ModObj.one_smul M)                    -- (λₗ M).hom
    normalize action

/-- The multiplication law of the restricted action, edited from the right side. -/
theorem mul_smul (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  diagram conventional using ModuleObject
    rhs exchange f past (A ⊴ₗ γ[B,M])               -- f past the inner action
    rhs apply (ModObj.assoc_flip M)                  -- … ≫ (αₗ B B M).inv ≫ μ ⊵ₗ M ≫ γ
    lhs collect scalars                              -- (μ ≫ f) ⊵ₗ M ≫ γ
    lhs apply (IsMonHom.mul_hom f) under action      -- (f ▷ A ≫ B ◁ f ≫ μ) ⊵ₗ M ≫ γ
    lhs exchange under action                        -- (A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M ≫ γ
    normalize action

/-- `Mod.scalarRestriction`, rebuilt from the two laws. -/
@[instance_reducible]
def scalarRestriction (M : D) [ModObj B M] : ModObj A M where
  smul := f ⊵ₗ M ≫ γ[B,M]
  one_smul := one_smul f M
  mul_smul := mul_smul f M

/-- `Mod.scalarRestriction_hom`, with Mathlib's statement. -/
lemma scalarRestriction_hom
    (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := Mod.scalarRestriction f M
    letI := Mod.scalarRestriction f N
    IsModHom A g :=
  letI := Mod.scalarRestriction f M
  letI := Mod.scalarRestriction f N
  { smul_hom := by
      diagram conventional using ModuleObject
        rhs exchange f past (A ⊴ₗ g)                 -- f ⊵ₗ M ≫ B ⊴ₗ g ≫ γ
        rhs apply ← (IsModHom.smul_hom (A := B) (f := g))
        normalize action }

/-! ### Checks: the same statements and audits as the demo -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement scalarRestriction CategoryTheory.Mod.scalarRestriction

/-- The rebuilt structure is Mathlib's. -/
example (M : D) [ModObj B M] : scalarRestriction f M = Mod.scalarRestriction f M := rfl

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement scalarRestriction_hom CategoryTheory.Mod.scalarRestriction_hom

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction_hom [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4]

end Diagram.Demos.Normalize.R4

end R4

/-! ## R6 -/

section R6

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates
open Diagram.Demos (R2.compatibility R2.mul_counit)
open Diagram.Conventional (tensorμ_unfold)

namespace Diagram.Demos.Normalize.R6


variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- `S(x y) ⋆ (x y) = ε`: fold the bimonoid law, contract, split `ε`. -/
theorem mul_antipode₁ (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫
      (α_ A A (A ⊗ A)).hom ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫
      (α_ A A A).inv ▷ A ≫
      μ[A] ▷ A ▷ A ≫
      𝒮[A] ▷ A ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ μ[A] ≫
      μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  diagram conventional using HopfMonoid
    lhs apply (R2.compatibility A)                -- the shuffle is `μ ≫ Δ`
    lhs apply (HopfObj.antipode_left A)           -- `Δ ≫ 𝒮 ▷ A ≫ μ` is `ε ≫ η`
    lhs apply (R2.mul_counit A)                   -- `μ ≫ ε` is `ε ⊗ ε`
    normalize monoidal

/-- `(x y) ⋆ S(y) S(x) = ε`. -/
theorem mul_antipode₂ (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫
      (α_ A A (A ⊗ A)).hom ≫
      A ◁ (α_ A A A).inv ≫
      A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫
      (α_ A A A).inv ▷ A ≫
      μ[A] ▷ A ▷ A ≫
      (α_ A A A).hom ≫
      A ◁ (β_ A A).hom ≫
      A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫
      A ◁ μ[A] ≫ μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  diagram conventional using HopfMonoid
    lhs apply (MonObj.mul_assoc_flip A)                    -- (x₁y₁ · S y₂) · S x₂
    lhs apply (MonObj.mul_assoc A) #1                      -- (x₁ · y₁ S y₂) · S x₂
    lhs apply ← (BraidedCategory.hexagon_forward A A A)    -- x₂ crosses y₁ ⊗ y₂ at once
    lhs apply (BraidedCategory.braiding_naturality_right)  -- … so x₂ crosses y before Δ
    lhs apply (HopfObj.antipode_right A)                   -- y₁ S y₂ = ε y · 1
    lhs apply (MonObj.mul_one A)                           -- x₁ · 1 = x₁
    lhs apply ← (BraidedCategory.braiding_naturality_right)  -- ε y before the crossing
    lhs apply braiding_tensorUnit_right                    -- crossing the unit is trivial
    lhs apply (HopfObj.antipode_right A)                   -- x₁ S x₂ = ε x · 1
    normalize planar                                                  -- the two counits commute

/-- `μ ≫ 𝒮 = (𝒮 ⊗ 𝒮) ≫ β ≫ μ`: both sides are the convolution inverse of `μ` in
`Conv (A ⊗ A) A`. -/
theorem mul_antipode (A : C) [HopfObj A] :
    μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ _ _).hom ≫ μ[A] := by
  diagram_convolution around μ[A]
  case left =>                                    -- 𝒮 ⋆ μ = 1
    diagram conventional using HopfMonoid
      lhs apply (Comon.tensorObj_comul)           -- Δ[A ⊗ A] is (Δ ⊗ Δ) ≫ tensorμ
      lhs apply tensorμ_unfold                    -- … with its middle crossing
      rhs apply (Comon.tensorObj_counit)          -- ε[A ⊗ A] is ε ⊗ ε
      lhs apply (mul_antipode₁ A)
      normalize monoidal
  case right =>                                   -- μ ⋆ (𝒮 ⊗ 𝒮 ≫ β ≫ μ) = 1
    diagram conventional using HopfMonoid
      lhs apply (Comon.tensorObj_comul)
      lhs apply tensorμ_unfold
      rhs apply (Comon.tensorObj_counit)
      lhs apply (BraidedCategory.braiding_naturality)  -- 𝒮 ⊗ 𝒮 below the crossing
      lhs apply (mul_antipode₂ A)
      normalize monoidal

/-- The residual of `mul_antipode₂` needs interchange: `normalize monoidal` refuses it. -/
example (A : C) [HopfObj A] :
    (Δ[A] ⊗ₘ Δ[A]) ≫ (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv ≫ A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫ (α_ A A A).inv ▷ A ≫ μ[A] ▷ A ▷ A ≫ (α_ A A A).hom ≫
      A ◁ (β_ A A).hom ≫ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫ A ◁ μ[A] ≫ μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  fail_if_success
    diagram conventional using HopfMonoid
      lhs apply (MonObj.mul_assoc_flip A)
      lhs apply (MonObj.mul_assoc A) #1
      lhs apply ← (BraidedCategory.hexagon_forward A A A)
      lhs apply (BraidedCategory.braiding_naturality_right)
      lhs apply (HopfObj.antipode_right A)
      lhs apply (MonObj.mul_one A)
      lhs apply ← (BraidedCategory.braiding_naturality_right)
      lhs apply braiding_tensorUnit_right
      lhs apply (HopfObj.antipode_right A)
      normalize monoidal
  exact mul_antipode₂ A

/-! ### Checks: the same statements and audits as the demo -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode₁ CategoryTheory.HopfObj.mul_antipode₁

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode₂ CategoryTheory.HopfObj.mul_antipode₂

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement mul_antipode CategoryTheory.HopfObj.mul_antipode

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode₁ [CategoryTheory.HopfObj.mul_antipode₁,
  CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode,
  CategoryTheory.HopfObj.antipode_antipode, CategoryTheory.Bimon.compatibility,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R6, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R6, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode₂ [CategoryTheory.HopfObj.mul_antipode₁,
  CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode,
  CategoryTheory.HopfObj.antipode_antipode, CategoryTheory.Bimon.compatibility,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R6, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R6, DiagramTests.Reproofs.R2]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_antipode [CategoryTheory.HopfObj.mul_antipode₁,
  CategoryTheory.HopfObj.mul_antipode₂, CategoryTheory.HopfObj.mul_antipode,
  CategoryTheory.HopfObj.antipode_antipode, CategoryTheory.Bimon.compatibility,
  CategoryTheory.Bimon.mul_counit, DiagramTests.MathlibProofs.R6, DiagramTests.MathlibProofs.R2,
  Diagram.Reproofs.R6, DiagramTests.Reproofs.R2]

end Diagram.Demos.Normalize.R6

end R6

/-! ## R7 -/

section R7

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates
open Diagram.Demos (R2.compatibility)
open Diagram.Conventional (tensorμ_unfold)

namespace Diagram.Demos.Normalize.R7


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
    normalize monoidal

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
    lhs apply (HopfObj.antipode_right A)                       -- p₂ S q₁ = ε · 1
    lhs apply (BraidedCategory.braiding_naturality_left)       -- 1 below the crossing
    lhs apply braiding_tensorUnit_left                         -- crossing the unit is trivial
    lhs apply (ComonObj.counit_comul A)                        -- ε absorbed by its Δ
    lhs apply (HopfObj.antipode_right A)                       -- p₁ S q₂ = ε · 1
    normalize planar                                                      -- ε, η, η commute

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
      normalize monoidal
  case right =>                                   -- Δ ⋆ (β ≫ 𝒮 ⊗ 𝒮) = 1
    diagram conventional using HopfMonoid
      lhs apply (MonObj.tensorObj.mul_def)
      lhs apply tensorμ_unfold
      rhs apply (MonObj.tensorObj.one_def)
      lhs apply (antipode_comul₂ A)
      normalize monoidal

/-! ### Checks: the same statements and audits as the demo -/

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

end Diagram.Demos.Normalize.R7

end R7
