module

public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import Mathlib.CategoryTheory.Bicategory.Coherence

/-!
# Lemmas for the compiled coherence prover (`DiagramCoherence.Prover`)

The prover in `DiagramCoherence` imports only Lean, so it is compiled to native code
(`precompileModules`), and it refers to the lemmas below by name.  It brings both sides of a
coherence goal to a chain `s₀ ≫ ℓ₁ ≫ s₁ ≫ ⋯ ≫ ℓₙ ≫ sₙ` of structural morphisms `sᵢ` and
canonical layers `ℓᵢ = l₁ ◁ ⋯ ◁ (a ▷ r₁ ▷ ⋯)` (whiskered by atomic objects only), with
Mathlib's whiskering lemmas.  It then compares the layers and proves each structural gap
`sᵢ = tᵢ` by reflection into the free monoidal category, which is thin (`free_coherence`).

The bicategory prover (`DiagramCoherence.Bicategory`) does the same for 2-cells, with layers
`f₁ ◁ ⋯ ◁ (η ▷ g₁ ▷ ⋯)` and reflection into the free bicategory (`free_bicat_coherence`).
-/

@[expose] public section

namespace Diagram.Conventional.Coherence

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C]

theorem comp_congr {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') :
    f ≫ g = f' ≫ g' := by
  subst hf hg; rfl

/-- Appending a chain: `(p ≫ r) ≫ q = p ≫ d` from `r ≫ q = d`. -/
theorem append_cons {W X Y Z : C} (p : W ⟶ X) {r : X ⟶ Y} {q : Y ⟶ Z} {d : X ⟶ Z}
    (h : r ≫ q = d) : (p ≫ r) ≫ q = p ≫ d := by
  rw [Category.assoc, h]

/-- A layer without structural neighbours: `ℓ ≫ r = 𝟙 ≫ ℓ ≫ d` from `r = d`. -/
theorem group_layer {X Y Z : C} (l : X ⟶ Y) {r d : Y ⟶ Z} (h : r = d) :
    l ≫ r = 𝟙 X ≫ l ≫ d := by
  rw [Category.id_comp, h]

/-- A last layer: `ℓ = 𝟙 ≫ ℓ ≫ 𝟙`. -/
theorem group_last {X Y : C} (l : X ⟶ Y) : l = 𝟙 X ≫ l ≫ 𝟙 Y := by
  simp

/-- Merging a structural morphism into the next group: `s ≫ r = (s ≫ s₀) ≫ d`. -/
theorem group_str {W X Y Z : C} (s : W ⟶ X) {r : X ⟶ Z} {s₀ : X ⟶ Y} {d : Y ⟶ Z}
    (h : r = s₀ ≫ d) : s ≫ r = (s ≫ s₀) ≫ d := by
  rw [h, Category.assoc]

variable [MonoidalCategory C]

theorem whiskerLeft_congr (W : C) {X Y : C} {f f' : X ⟶ Y} (h : f = f') :
    W ◁ f = W ◁ f' := by
  subst h; rfl

theorem whiskerRight_congr {X Y : C} {f f' : X ⟶ Y} (h : f = f') (W : C) :
    f ▷ W = f' ▷ W := by
  subst h; rfl

/-- Coherence in the free monoidal category: two formal structural morphisms with the same
ends have equal projections.  The prover uses this at the type `s = t`, which is the same up to
unfolding `projectMapAux` and `projectObj`. -/
theorem free_coherence {X Y : FreeMonoidalCategory C}
    (f g : FreeMonoidalCategory.Hom X Y) :
    FreeMonoidalCategory.projectMapAux (_root_.id : C → C) f =
      FreeMonoidalCategory.projectMapAux (_root_.id : C → C) g :=
  congrArg (FreeMonoidalCategory.projectMap _root_.id X Y)
    (Subsingleton.elim (FreeMonoidalCategory.homMk f) (FreeMonoidalCategory.homMk g))

section Bicategory

open Bicategory

universe w₂ v₂ u₂

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

theorem bicat_whiskerLeft_congr {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η η' : g ⟶ h}
    (H : η = η') : f ◁ η = f ◁ η' := by
  subst H; rfl

theorem bicat_whiskerRight_congr {a b c : B} {f g : a ⟶ b} {η η' : f ⟶ g} (H : η = η')
    (h : b ⟶ c) : η ▷ h = η' ▷ h := by
  subst H; rfl

/-- Coherence in the free bicategory: two formal structural 2-cells with the same ends have
equal images under `liftHom₂ (Prefunctor.id B)`.  The prover uses this at the type `s = t`,
which is the same up to unfolding `liftHom₂` and `liftHom`. -/
theorem free_bicat_coherence {a b : FreeBicategory B} {f g : a ⟶ b}
    (η θ : FreeBicategory.Hom₂ f g) :
    FreeBicategory.liftHom₂ (Prefunctor.id B) η = FreeBicategory.liftHom₂ (Prefunctor.id B) θ :=
  congrArg (Quot.lift (FreeBicategory.liftHom₂ (Prefunctor.id B))
      fun _ _ H => FreeBicategory.liftHom₂_congr _ H)
    (Subsingleton.elim (α := f ⟶ g) (Quot.mk _ η) (Quot.mk _ θ))

end Bicategory

end Diagram.Conventional.Coherence
