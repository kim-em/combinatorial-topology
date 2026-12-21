import Diagram.Tactic.Action
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# R4 (`Mod.scalarRestriction`) over a general left action

Source: `Mathlib/CategoryTheory/Monoidal/Mod.lean`, `scalarRestriction` and
`scalarRestriction_hom` (Kim Morrison, Paul Lezeau, Robin Carlier).  Same generality as Mathlib:
`C` monoidal acting on an arbitrary category `D`.  The `mul_smul` field is proved from the right
side by an exchange of `f` with the inner action, `ModObj.assoc_flip`, collecting the scalars, and
`IsMonHom.mul_hom` under the action, replacing four positional slices and a `simp only`.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

universe v₁ v₂ u₁ u₂

namespace Diagram.Tests.Conventional

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- `Mod.scalarRestriction`, rebuilt. -/
@[instance_reducible]
def scalarRestriction (M : D) [ModObj B M] : ModObj A M where
  smul := f ⊵ₗ M ≫ γ[B,M]
  one_smul := by
    -- η ⊵ₗ M ≫ f ⊵ₗ M ≫ γ = (λₗ M).hom
    action_collect lhs at 1 2                       -- (η ≫ f) ⊵ₗ M ≫ γ
    action_scalar_rw lhs [IsMonHom.one_hom f] at 1 1 2   -- η ⊵ₗ M ≫ γ
    action_rw lhs [ModObj.one_smul M] at 1 2
    action_close
  mul_smul := by
    -- μ ⊵ₗ M ≫ f ⊵ₗ M ≫ γ = (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ) ≫ f ⊵ₗ M ≫ γ
    -- rhs layers: αₗ, A ⊴ₗ f ⊵ₗ M, A ⊴ₗ γ, f ⊵ₗ M, γ
    action_exchange rhs at 3                        -- … f ⊵ₗ (B ⊙ₗ M) ≫ B ⊴ₗ γ ≫ γ
    action_rw rhs [ModObj.assoc_flip M] at 4 5      -- … (αₗ B B M).inv ≫ μ ⊵ₗ M ≫ γ
    action_collect rhs at 1 5                       -- (A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M ≫ γ
    action_collect lhs at 1 2                       -- (μ ≫ f) ⊵ₗ M ≫ γ
    action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2   -- (f ▷ A ≫ B ◁ f ≫ μ) ⊵ₗ M ≫ γ
    action_scalar_exchange lhs at 1 1               -- (A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M ≫ γ
    action_close

/-- `Mod.scalarRestriction_hom`, rebuilt: the restricted action is shown as its underlying
composite before the move. -/
lemma scalarRestriction_hom (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := scalarRestriction f M
    letI := scalarRestriction f N
    IsModHom A g :=
  letI := scalarRestriction f M
  letI := scalarRestriction f N
  { smul_hom := by
      show (f ⊵ₗ M ≫ γ[B,M]) ≫ g = A ⊴ₗ g ≫ f ⊵ₗ N ≫ γ[B,N]
      action_exchange rhs at 1                      -- f ⊵ₗ M ≫ B ⊴ₗ g ≫ γ
      action_rw rhs [← IsModHom.smul_hom (A := B) (f := g)] at 2 3
      action_close }

/-! ## Exchange *under* an action, and negative tests -/

example (c₀ : C) {c c' : C} {d d' : D} (φ : c ⟶ c') (g : d ⟶ d') :
    c₀ ⊴ₗ (c ⊴ₗ g ≫ φ ⊵ₗ d') = c₀ ⊴ₗ (φ ⊵ₗ d ≫ c' ⊴ₗ g) := by
  action_exchange lhs at 1
  action_close

example (c₀ : C) {c c' : C} {d d' : D} (φ : c ⟶ c') (g : d ⟶ d') (k : c₀ ⊙ₗ c ⊙ₗ d ⟶ c₀ ⊙ₗ c ⊙ₗ d) :
    k ≫ c₀ ⊴ₗ (φ ⊵ₗ d ≫ c' ⊴ₗ g) = k ≫ c₀ ⊴ₗ (c ⊴ₗ g ≫ φ ⊵ₗ d') := by
  action_exchange lhs at 2
  action_close

example (M : D) [ModObj B M] :
    μ ⊵ₗ M ≫ f ⊵ₗ M ≫ γ = (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ f ⊵ₗ M ≫ γ[B,M] := by
  -- `f ⊵ₗ M ≫ γ`: the action map consumes the scalar strand, no exchange.
  fail_if_success action_exchange rhs at 4
  -- two scalars over different objects cannot be collected without the associator
  fail_if_success action_collect rhs at 2 2
  -- `γ` is not a scalar
  fail_if_success action_collect lhs at 1 3
  exact (scalarRestriction f M).mul_smul

end Diagram.Tests.Conventional

/-- info: 'Diagram.Tests.Conventional.scalarRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Tests.Conventional.scalarRestriction
