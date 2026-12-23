import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib

/-!
# Action mode of the conventional `diagram` block (interface request D1-1)

R4 (`Mod.scalarRestriction`): the raw `one_smul`/`mul_smul` laws and the morphism law, as
blocks over a general `MonoidalLeftAction C D`, with no layer numbers.  Then every error code.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped ModObj
open Diagram.Templates

universe v₁ v₂ u₁ u₂

namespace Diagram.Tests.Template.BlockAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

theorem one_smul (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    lhs collect scalars                              -- (η ≫ f) ⊵ₗ M ≫ γ
    lhs apply (IsMonHom.one_hom f) under action      -- η ⊵ₗ M ≫ γ
    lhs apply (ModObj.one_smul M)                    -- (λₗ M).hom
    close

theorem mul_smul (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  diagram conventional using ModuleObject
    rhs exchange f past (A ⊴ₗ γ[B,M])               -- f past the inner action
    rhs apply (ModObj.assoc_flip M)                  -- … ≫ (αₗ B B M).inv ≫ μ ⊵ₗ M ≫ γ
    lhs collect scalars                              -- (μ ≫ f) ⊵ₗ M ≫ γ
    lhs apply (IsMonHom.mul_hom f) under action      -- (f ▷ A ≫ B ◁ f ≫ μ) ⊵ₗ M ≫ γ
    lhs exchange under action                        -- (A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M ≫ γ
    close

/-- info: 'Diagram.Tests.Template.BlockAction.mul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_smul

omit [MonObj A] [IsMonHom f] in
theorem smul_hom (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    (f ⊵ₗ M ≫ γ[B,M]) ≫ g = A ⊴ₗ g ≫ (f ⊵ₗ N ≫ γ[B,N]) := by
  diagram conventional using ModuleObject
    rhs exchange f past (A ⊴ₗ g)                     -- f ⊵ₗ M ≫ B ⊴ₗ g ≫ γ
    rhs apply ← (IsModHom.smul_hom (A := B) (f := g))
    close

/-! ## Exposure by exchanges, and collection under the action

Without a selector, `apply r` brings its occurrence together by exchanges of independent layers
first, and `apply r under action` collects the scalars that the source of `r` spans. -/

theorem one_smul' (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    lhs apply (IsMonHom.one_hom f) under action      -- collects (η ≫ f) ⊵ₗ M, then η ⊵ₗ M
    lhs apply (ModObj.one_smul M)
    close

theorem mul_smul' (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  diagram conventional using ModuleObject
    rhs apply (ModObj.assoc_flip M)                  -- exchanges f past A ⊴ₗ γ first
    rhs apply ← (IsMonHom.mul_hom f) under action    -- collects A ◁ f ≫ f ▷ B ≫ μ first
    close

omit [MonObj A] [IsMonHom f] in
theorem smul_hom' (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    (f ⊵ₗ M ≫ γ[B,M]) ≫ g = A ⊴ₗ g ≫ (f ⊵ₗ N ≫ γ[B,N]) := by
  diagram conventional using ModuleObject
    rhs apply ← (IsModHom.smul_hom (A := B) (f := g))  -- exchanges f past A ⊴ₗ g first
    close

/-- An explicit range to collect. -/
example (M : D) [ModObj B M] : η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    lhs apply (IsMonHom.one_hom f) under action at 1..2
    lhs apply (ModObj.one_smul M)
    close

/--
error: diagram [select/no-match]: layers 2..3 cannot be collected into one scalar containing the source of (IsMonHom.one_hom f)
action: the selection must end at an object `c ⊙ₗ d`
-/
#guard_msgs in
example (M : D) [ModObj B M] : η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  diagram conventional using ModuleObject
    lhs apply (IsMonHom.one_hom f) under action at 2..3
    close

/-! ## Rejections -/

section Rejections

variable (M : D) [ModObj B M]

/-- The goal of `mul_smul`. -/
abbrev MulSmul : Prop :=
  μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
    (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M])

/-- error: diagram [select/no-match]: no scalar layer next to layer 3 mentions M -/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    rhs exchange M past (A ⊴ₗ γ[B,M])
    close

/-- error: diagram [select/no-match]: no layers of rhs match the source of (ModObj.one_smul M) -/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    rhs apply (ModObj.one_smul M)
    close

/--
error: diagram [select/no-match]: no scalar of lhs contains the source of (IsMonHom.one_hom f)
-/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    lhs apply (IsMonHom.one_hom f) under action
    close

/--
error: diagram [select/no-match]: no two adjacent layers inside a scalar of rhs are independent
-/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    rhs exchange under action
    close

/--
error: diagram [select/ambiguous]: pattern A ⊴ₗ _ matches 2 times (layers 2, 3); add #k to choose
-/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    rhs select (A ⊴ₗ _)
    close

/--
error: diagram [unsupported/occurrence]: `#k` is not supported in action mode; use a pattern selector `at (t) #k`
-/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    rhs apply (ModObj.assoc_flip M) #1
    close

/-- error: diagram [unsupported/slide]: `slide` is not supported in action mode yet -/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    lhs slide f at 1
    close

/-- `close` after collecting only the left side fails by coherence. -/
example : MulSmul f M := by
  unfold MulSmul
  fail_if_success
    diagram conventional using ModuleObject
      lhs collect scalars
      close  -- coherence/failed: the scalars still differ
  exact mul_smul f M

/-! ### The §8.4 R4 sketch: `reassociate action`, `collect scalars f f`, and `close` up to
interchange inside the scalars -/

example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    rhs exchange f past (A ⊴ₗ γ[B,M])
    rhs reassociate action
    rhs apply (ModObj.assoc_flip M)
    rhs collect scalars f f
    lhs apply (IsMonHom.mul_hom f) under action
    close

/--
error: diagram [select/no-match]: no collectable range of scalars of rhs carries f f f
-/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    rhs exchange f past (A ⊴ₗ γ[B,M])
    rhs apply (ModObj.assoc_flip M)
    rhs collect scalars f f f
    close

/--
error: diagram [unsupported/insert]: `insert` is not supported in action mode yet
-/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    lhs insert ← (MonObj.one_mul A) above (μ[A] ⊵ₗ M)
    close

/--
error: diagram [unsupported/whisker]: `whisker` is not supported in action mode yet
-/
#guard_msgs in
example : MulSmul f M := by
  unfold MulSmul
  diagram conventional using ModuleObject
    whisker
    close

end Rejections

section Monoidal

open scoped MonObj ComonObj

/--
error: diagram [unsupported/action]: `collect scalars` is not supported in monoidal mode yet
-/
#guard_msgs in
example {X : C} [MonObj X] : μ[X] = μ[X] := by
  diagram conventional using MonoidObject
    lhs collect scalars
    close

/--
error: diagram [unsupported/action]: `exchange under action` is not supported in monoidal mode yet
-/
#guard_msgs in
example {X : C} [MonObj X] : μ[X] = μ[X] := by
  diagram conventional using MonoidObject
    lhs exchange under action
    close

/--
error: diagram [unsupported/action]: `apply … under action` is not supported in monoidal mode yet
-/
#guard_msgs in
example {X : C} [MonObj X] : μ[X] = μ[X] := by
  diagram conventional using MonoidObject
    lhs apply (MonObj.one_mul X) under action
    close

/--
error: diagram [unsupported/action]: `exchange … past` is not supported in monoidal mode yet
-/
#guard_msgs in
example {X : C} [MonObj X] (h : X ⟶ X) : μ[X] ≫ h = μ[X] ≫ h := by
  diagram conventional using MonoidObject
    lhs exchange h past (μ[X])
    close

end Monoidal

end Diagram.Tests.Template.BlockAction
