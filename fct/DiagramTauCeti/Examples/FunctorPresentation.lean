module

public import Diagram.Tactic.Select
public import DiagramTauCeti.FunctorPresentation

/-!
# The lax and strong monoidal-functor families as a free presentation (PLAN §8.1)

The families `ε`, `μ`, `F.map` (and `η`, `δ`) expanded at the six objects and four arrows the
goal names, with the law schemas instantiated as relations (`DiagramTauCeti.FunctorPresentation`).

1. `doubleSlide`: two slides through the tensorator, proved by `diagram_rw` with the presented
   law `slideP` in the presented category (consequences of the relations only).
2. `doubleSlide_eval`: the same equation for **every** lax monoidal functor `F : C ⥤ D` and
   arrows `f f' g g'`, by descent (`laxDescend`), with no use of `μ_natural` after descent other
   than through the descended functor (the proof rewrites only by the computation rules).
3. `slideCancel` / `slideCancel_eval`: in the strong presentation, a reversed slide and the
   cancellation `μ ≫ δ = 𝟙`, then the equation for every strong monoidal `F`.
4. The lax presentation has no `η`/`δ` coupon.
-/

open CategoryTheory MonoidalCategory TauCeti Diagram.TauCeti.FunctorPres

namespace Diagram.TauCeti.Examples.FunctorPres

/-- Names of the objects a goal demands. -/
inductive O | x₀ | x₁ | x₂ | y₀ | y₁ | y₂

/-- Names of its arrows: `f : x₀ → x₁`, `f' : x₁ → x₂`, `g : y₀ → y₁`, `g' : y₁ → y₂`. -/
inductive Ar | f | f' | g | g'

/-- Domains. -/
abbrev Ar.dom : Ar → FreeMonoidalCategory O
  | .f => .of .x₀ | .f' => .of .x₁ | .g => .of .y₀ | .g' => .of .y₁

/-- Codomains. -/
abbrev Ar.cod : Ar → FreeMonoidalCategory O
  | .f => .of .x₁ | .f' => .of .x₂ | .g => .of .y₁ | .g' => .of .y₂

/-- The lax presentation at these names. -/
abbrev lax : Names := ⟨O, Ar, Ar.dom, Ar.cod, false⟩

abbrev R := LaxRel lax
abbrev hR : ∀ ⦃X Y⦄ ⦃f g : X ⟶ Y⦄, LaxRel lax f g → R f g := fun _ _ _ _ h => h

abbrev Ff : FArr lax (.of .x₀) (.of .x₁) := FArr.atom (d := lax) Ar.f
abbrev Ff' : FArr lax (.of .x₁) (.of .x₂) := FArr.atom (d := lax) Ar.f'
abbrev Fg : FArr lax (.of .y₀) (.of .y₁) := FArr.atom (d := lax) Ar.g
abbrev Fg' : FArr lax (.of .y₁) (.of .y₂) := FArr.atom (d := lax) Ar.g'

/-- Two slides through the tensorator, proved once in the free quotient. -/
theorem doubleSlide :
    (mapP R Ff ⊗ₘ mapP R Fg) ≫ (mapP R Ff' ⊗ₘ mapP R Fg') ≫ μP R (.of .x₂) (.of .y₂) =
      μP R (.of .x₀) (.of .y₀) ≫ mapP R (.tensor Ff Fg) ≫ mapP R (.tensor Ff' Fg') := by
  diagram_rw lhs [slideP hR]
  diagram_rw lhs [slideP hR]
  diagram_close

/-! ## Descent: the same equation for every lax monoidal functor -/

section Transport

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
  {X₀ X₁ X₂ Y₀ Y₁ Y₂ : C} (f : X₀ ⟶ X₁) (f' : X₁ ⟶ X₂) (g : Y₀ ⟶ Y₁) (g' : Y₁ ⟶ Y₂)

/-- The objects named. -/
def objsOf (X₀ X₁ X₂ Y₀ Y₁ Y₂ : C) : O → C
  | .x₀ => X₀ | .x₁ => X₁ | .x₂ => X₂ | .y₀ => Y₀ | .y₁ => Y₁ | .y₂ => Y₂

/-- The arrows named. -/
def arrsOf : ∀ k : Ar, FreeMonoidalCategory.projectObj (objsOf X₀ X₁ X₂ Y₀ Y₁ Y₂) (Ar.dom k) ⟶
    FreeMonoidalCategory.projectObj (objsOf X₀ X₁ X₂ Y₀ Y₁ Y₂) (Ar.cod k)
  | .f => f | .f' => f' | .g => g | .g' => g'

/-- The C3 smoke test, twice: for every lax monoidal `F`, from the single proof `doubleSlide`. -/
theorem doubleSlide_eval :
    (F.map f ⊗ₘ F.map g) ≫ (F.map f' ⊗ₘ F.map g') ≫ Functor.LaxMonoidal.μ F X₂ Y₂ =
      Functor.LaxMonoidal.μ F X₀ Y₀ ≫ F.map (f ⊗ₘ g) ≫ F.map (f' ⊗ₘ g') := by
  have := congrArg (laxDescend F (objsOf X₀ X₁ X₂ Y₀ Y₁ Y₂) (arrsOf f f' g g') rfl).map doubleSlide
  simp only [Functor.map_comp, TensorSignature.Presented.lift_map_tensorHom, laxDescend_mapc,
    laxDescend_μc, evalA, arrsOf] at this
  exact this

end Transport

/-! ## Strong functors: cancelling a comparison -/

/-- The same names, strong. -/
abbrev strong : Names := ⟨O, Ar, Ar.dom, Ar.cod, true⟩

abbrev RS := StrongRel strong

abbrev Sf : FArr strong (.of .x₀) (.of .x₁) := FArr.atom (d := strong) Ar.f
abbrev Sg : FArr strong (.of .y₀) (.of .y₁) := FArr.atom (d := strong) Ar.g

/-- `μ` followed by `δ` cancels, after sliding. -/
theorem slideCancel :
    μP RS (.of .x₀) (.of .y₀) ≫ mapP RS (.tensor Sf Sg) ≫ δP RS (.of .x₁) (.of .y₁) rfl =
      mapP RS Sf ⊗ₘ mapP RS Sg := by
  diagram_rw lhs [← slideP (R := RS) (fun _ _ _ _ h => .lax h)]
  diagram_rw lhs [μ_δP]
  diagram_close

section TransportStrong

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  {X₀ X₁ Y₀ Y₁ : C} (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁)

/-- For every strong monoidal `F`. -/
theorem slideCancel_eval :
    Functor.LaxMonoidal.μ F X₀ Y₀ ≫ F.map (f ⊗ₘ g) ≫ Functor.OplaxMonoidal.δ F X₁ Y₁ =
      F.map f ⊗ₘ F.map g := by
  have := congrArg (strongDescend F (objsOf X₀ X₁ X₁ Y₀ Y₁ Y₁) (arrsOf f (𝟙 _) g (𝟙 _))).map slideCancel
  simp only [Functor.map_comp, TensorSignature.Presented.lift_map_tensorHom, strongDescend_mapc,
    strongDescend_μc, strongDescend_δc, evalA, arrsOf] at this
  exact this

end TransportStrong

/-- A merely lax presentation has no inverse handle: the comparison coupons need
`lax.strong = true`, which is false. -/
example : ¬ lax.strong = true := Bool.false_ne_true

end Diagram.TauCeti.Examples.FunctorPres
