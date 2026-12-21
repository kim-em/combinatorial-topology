import Diagram.Conventional.Layered

/-!
# Regression tests for the compiled coherence prover (`DiagramCoherence.Prover`)

`compiled_coherence` runs `Diagram.Coherence.prove?` alone, without the `monoidal` fallback, and
closes the goal with its proof. So each positive example is checked by the kernel, and each
negative example confirms that the prover declines (returns `none`), so that the caller can fall
back.
-/

open CategoryTheory MonoidalCategory Lean Meta Elab Tactic

namespace Diagram.Tests.CompiledCoherence

/-- Close `lhs = rhs` with the compiled prover only. -/
elab "compiled_coherence" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
    let some p ← Diagram.Coherence.prove? l r | throwError "compiled coherence: no proof"
    g.assign p
    replaceMainGoal []

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B D : C}
  (Δ : A ⟶ A ⊗ A) (μ : A ⊗ A ⟶ A) (β : A ⊗ A ⟶ A ⊗ A) (η : 𝟙_ C ⟶ A) (f : A ⟶ B) (g : B ⟶ D)

/-! Pure coherence (reflection into the free monoidal category). -/

example : (α_ A B D).hom ≫ (α_ A B D).inv = 𝟙 _ := by compiled_coherence
example : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := by compiled_coherence
example : (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv =
    (α_ (A ⊗ A) A A).inv ≫ (α_ A A A).hom ▷ A ≫ (α_ A (A ⊗ A) A).hom := by
  compiled_coherence
example : (⊗𝟙 : (A ⊗ B) ⊗ D ≅ A ⊗ (B ⊗ D)).hom = (α_ A B D).hom := by compiled_coherence
example : (⊗𝟙 : 𝟙_ C ⊗ A ≅ A ⊗ 𝟙_ C).hom = (λ_ A).hom ≫ (ρ_ A).inv := by compiled_coherence

/-! Whiskered atoms: tensor and unit whiskers, `⊗ₘ`, `⊗≫`. -/

example : Δ ▷ A ≫ (A ⊗ A) ◁ Δ = Δ ▷ A ⊗≫ A ◁ A ◁ Δ ⊗≫ 𝟙 _ := by compiled_coherence
example : Δ ▷ A ≫ ⊗𝟙.hom ≫ A ◁ A ◁ Δ ≫ ⊗𝟙.hom ≫ A ◁ β ▷ A ≫ ⊗𝟙.hom ≫ μ ▷ A ▷ A ≫ ⊗𝟙.hom ≫
      A ◁ μ =
    (Δ ▷ A ≫ (A ⊗ A) ◁ Δ) ≫ (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv ≫ A ◁ β ▷ A ≫
      A ◁ (α_ A A A).hom ≫ (α_ A A (A ⊗ A)).inv ≫ μ ▷ (A ⊗ A) ≫ A ◁ μ := by
  compiled_coherence
example : 𝟙_ C ◁ f = (λ_ A).hom ≫ f ≫ (λ_ B).inv := by compiled_coherence
example : f ▷ 𝟙_ C ≫ (ρ_ B).hom = (ρ_ A).hom ≫ f := by compiled_coherence
example : (f ⊗ₘ g) = f ▷ B ≫ B ◁ g := by compiled_coherence
example : (λ_ (𝟙_ C)).inv ≫ η ▷ 𝟙_ C ≫ A ◁ η = η ⊗≫ A ◁ η := by compiled_coherence
example : (A ◁ f) ▷ D = (α_ A A D).hom ≫ A ◁ (f ▷ D) ≫ (α_ A B D).inv := by compiled_coherence

/-! The prover declines goals outside its fragment (different layers). -/

/-- error: compiled coherence: no proof -/
#guard_msgs in
example : f ▷ A ≫ B ◁ f = A ◁ f ≫ f ▷ B := by compiled_coherence

end Diagram.Tests.CompiledCoherence
