import Diagram.Conventional.Layered
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Regression tests for the compiled bicategory coherence prover (`DiagramCoherence.Bicategory`)

`compiled_bicat_coherence` runs `Diagram.Coherence.Bicat.prove?` alone, without the `bicategory`
fallback, and closes the goal with its proof. So each positive example is checked by the kernel,
and each negative example confirms that the prover declines (returns `none`), so that the caller
can fall back.
-/

open CategoryTheory Bicategory Lean Meta Elab Tactic

namespace Diagram.Tests.CompiledBicatCoherence

/-- Close `lhs = rhs` with the compiled bicategory prover only. -/
elab "compiled_bicat_coherence" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
    let some p ← Diagram.Coherence.Bicat.prove? l r | throwError "compiled coherence: no proof"
    g.assign p
    replaceMainGoal []

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}
  (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (f' : a ⟶ b) (g' : b ⟶ c)
  (η : f ⟶ f') (θ : g ⟶ g') (u : a ⟶ a) (ε : u ⟶ 𝟙 a) (ι : 𝟙 a ⟶ u)
  (k : b ⟶ a) (η₀ : 𝟙 a ⟶ f ≫ k) (ε₀ : k ≫ f ⟶ 𝟙 b)

/-! Pure coherence (reflection into the free bicategory). -/

example : (α_ f g h).hom ≫ (α_ f g h).inv = 𝟙 _ := by compiled_bicat_coherence
example : (λ_ (𝟙 a)).hom = (ρ_ (𝟙 a)).hom := by compiled_bicat_coherence
example : (α_ f g h).hom ≫ f ◁ (λ_ (g ≫ h)).inv =
    (α_ f g h).hom ≫ f ◁ (λ_ g).inv ▷ h ≫ f ◁ (α_ (𝟙 b) g h).hom := by
  compiled_bicat_coherence
example : (α_ f (𝟙 b) g).hom ≫ f ◁ (λ_ g).hom = (ρ_ f).hom ▷ g := by compiled_bicat_coherence
example : (⊗𝟙 : (f ≫ g) ≫ h ≅ f ≫ g ≫ h).hom = (α_ f g h).hom := by compiled_bicat_coherence

/-! Whiskered atoms: composite and identity whiskers, `⊗≫`. -/

example : η ▷ g ≫ f' ◁ θ = η ▷ g ⊗≫ f' ◁ θ := by compiled_bicat_coherence
example : 𝟙 a ◁ η = (λ_ f).hom ≫ η ≫ (λ_ f').inv := by compiled_bicat_coherence
example : η ▷ 𝟙 b ≫ (ρ_ f').hom = (ρ_ f).hom ≫ η := by compiled_bicat_coherence
example : η ▷ (g ≫ h) = (α_ f g h).inv ≫ η ▷ g ▷ h ≫ (α_ f' g h).hom := by
  compiled_bicat_coherence
example : (f ≫ g) ◁ (𝟙 h) = 𝟙 _ := by compiled_bicat_coherence
example : (u ≫ f) ◁ θ = (α_ u f g).hom ≫ u ◁ f ◁ θ ≫ (α_ u f g').inv := by
  compiled_bicat_coherence
example : (f ◁ θ) ▷ h = (α_ f g h).hom ≫ f ◁ (θ ▷ h) ≫ (α_ f g' h).inv := by
  compiled_bicat_coherence
example : (ρ_ u).inv ≫ ε ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ ι = ε ⊗≫ ι := by compiled_bicat_coherence
example : u ◁ (ε ≫ ι) ▷ f = u ◁ ε ▷ f ⊗≫ u ◁ ι ▷ f := by compiled_bicat_coherence
example : (u ◁ ε ≫ (ρ_ u).hom) ▷ f = (α_ u u f).hom ≫ u ◁ ε ▷ f ⊗≫ 𝟙 _ := by
  compiled_bicat_coherence

/-! Abbreviations are unfolded, as `bicategory` does. -/

example : (λ_ f).inv ≫ leftZigzag η₀ ε₀ ≫ (ρ_ f).hom = 𝟙 f ⊗≫ η₀ ▷ f ⊗≫ f ◁ ε₀ ⊗≫ 𝟙 f := by
  compiled_bicat_coherence

/-! The prover declines goals outside its fragment (different layers). -/

/-- error: compiled coherence: no proof -/
#guard_msgs in
example : η ▷ g ≫ f' ◁ θ = f ◁ θ ≫ η ▷ g' := by compiled_bicat_coherence

end Diagram.Tests.CompiledBicatCoherence
