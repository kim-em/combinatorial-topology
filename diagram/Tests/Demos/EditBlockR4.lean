/-
Edit demo (PLAN §11.1 item 4): the readable R4 script `Tests/Demos/R4.lean` with the editor
marker `diagram? […]` as the first step of the block of `mul_smul`.  The marker is a no-op step,
so the proof checks as it stands; at the marker the editor inserts action-mode block steps
(`exchange … past`, `collect scalars`, `apply … under action`, …), each checked as a step of the
block through the action reifier.
-/
import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Diagram.Widget -- editor panel only

/-!
# R4 script: `Mod.scalarRestriction` as `diagram conventional` blocks, with the editor marker

Mathlib `Mathlib/CategoryTheory/Monoidal/Mod.lean:342–382` (plan pin 345–385), Kim Morrison, Paul
Lezeau, Robin Carlier (`MonoidalLeftAction` refactor #25762, from `Mod_.comap`), Christian Merten,
Yaël Dillies.  The script is `Tests/Demos/R4.lean`; the marker sits before the first step of
`mul_smul`, where selecting the right side's layer 3 (`A ⊴ₗ γ`) offers
`rhs exchange f past (A ⊴ₗ γ)`.  The whole of R4 rebuilt from markers alone is the harness
fixture `widget/test/fixtures/BlockR4.lean` (replay `Tests/Widget/ReplayBlockR4.lean`).
-/


open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped ModObj
open Diagram.Templates

universe v₁ v₂ u₁ u₂

namespace Diagram.Demos.EditBlockR4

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
    close

/-- The multiplication law of the restricted action, edited from the right side. -/
theorem mul_smul (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  diagram conventional using ModuleObject
    diagram? [ModObj.assoc_flip M, IsMonHom.mul_hom f]  -- EDIT
    rhs exchange f past (A ⊴ₗ γ[B,M])               -- f past the inner action
    rhs apply (ModObj.assoc_flip M)                  -- … ≫ (αₗ B B M).inv ≫ μ ⊵ₗ M ≫ γ
    lhs collect scalars                              -- (μ ≫ f) ⊵ₗ M ≫ γ
    lhs apply (IsMonHom.mul_hom f) under action      -- (f ▷ A ≫ B ◁ f ≫ μ) ⊵ₗ M ≫ γ
    lhs exchange under action                        -- (A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M ≫ γ
    close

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
        close }

/-! ## Checks: the same statements and audits as the re-proof -/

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
#audit_forbidden one_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4, Diagram.Demos.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4, Diagram.Demos.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4, Diagram.Demos.R4]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction_hom [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap, DiagramTests.MathlibProofs.R4, Diagram.Reproofs.R4, Diagram.Demos.R4]

end Diagram.Demos.EditBlockR4

/-- info: 'Diagram.Demos.EditBlockR4.scalarRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Demos.EditBlockR4.scalarRestriction
