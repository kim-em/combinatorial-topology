import Diagram.Tactic.Action
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Coherence of a left action through the collage bicategory

`action_coherence` translates an equation in `D` into the collage bicategory of the action and
closes it with Mathlib's `bicategory`. It proves the action axioms and their consequences, and it
refuses interchange, which is a move (`action_exchange`), not coherence.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ v₂ u₁ u₂

namespace Diagram.Tests.ActionCoherence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]

/-! The axioms of `MonoidalLeftAction` that are coherence statements. -/

example (c₁ c₂ c₃ : C) (d : D) :
    (α_ c₁ c₂ c₃).hom ⊵ₗ d ≫ (αₗ c₁ (c₂ ⊗ c₃) d).hom ≫ c₁ ⊴ₗ (αₗ c₂ c₃ d).hom =
      (αₗ (c₁ ⊗ c₂ : C) c₃ d).hom ≫ (αₗ c₁ c₂ (c₃ ⊙ₗ d)).hom := by
  action_coherence

example (c : C) (d : D) : (λ_ c).hom ⊵ₗ d = (αₗ _ _ _).hom ≫ (λₗ _).hom := by
  action_coherence

example (c : C) (d : D) : (ρ_ c).hom ⊵ₗ d = (αₗ _ _ _).hom ≫ c ⊴ₗ (λₗ _).hom := by
  action_coherence

/-! Naturality of the structural isomorphisms and functoriality of `⊵ₗ`, `⊴ₗ`. -/

example (c c' : C) {d d' : D} (g : d ⟶ d') :
    (c ⊗ c') ⊴ₗ g = (αₗ c c' d).hom ≫ c ⊴ₗ c' ⊴ₗ g ≫ (αₗ c c' d').inv := by
  action_coherence

example {d d' : D} (g : d ⟶ d') : (𝟙_ C) ⊴ₗ g = (λₗ d).hom ≫ g ≫ (λₗ d').inv := by
  action_coherence

example (c : C) {c' c'' : C} (φ : c' ⟶ c'') (d : D) :
    (c ◁ φ) ⊵ₗ d = (αₗ _ _ _).hom ≫ c ⊴ₗ φ ⊵ₗ d ≫ (αₗ _ _ _).inv := by
  action_coherence

example {a b : C} (φ : a ⟶ b) (c : C) (d : D) :
    (φ ▷ c) ⊵ₗ d = (αₗ a c d).hom ≫ φ ⊵ₗ (c ⊙ₗ d) ≫ (αₗ b c d).inv := by
  action_coherence

example {a b c : C} (φ : a ⟶ b) (ψ : b ⟶ c) (d : D) (x : C) {e e' : D} (g : e ⟶ e') :
    (φ ≫ ψ) ⊵ₗ d ≫ 𝟙 _ = φ ⊵ₗ d ≫ ψ ⊵ₗ d ∧ x ⊴ₗ (g ≫ 𝟙 _) = x ⊴ₗ g := by
  constructor <;> action_coherence

/-! The step of R4 that C0 closed with a `simp` set. -/

example {A B : C} (f : A ⟶ B) (μ' : B ⊗ B ⟶ B) (M : D) :
    (αₗ A A M).hom ≫ A ⊴ₗ f ⊵ₗ M ≫ f ⊵ₗ (B ⊙ₗ M) ≫ (αₗ B B M).inv ≫ μ' ⊵ₗ M =
      (A ◁ f ≫ f ▷ B ≫ μ') ⊵ₗ M := by
  action_coherence

/-! Negative tests: interchange and genuine equations are not coherence. -/

example {a b : C} (φ : a ⟶ b) {d d' : D} (g : d ⟶ d') :
    a ⊴ₗ g ≫ φ ⊵ₗ d' = φ ⊵ₗ d ≫ b ⊴ₗ g := by
  fail_if_success action_coherence
  exact action_exchange φ g

example {d : D} (g h : d ⟶ d) (hgh : g = h) : g = h := by
  fail_if_success action_coherence
  exact hgh

end Diagram.Tests.ActionCoherence
