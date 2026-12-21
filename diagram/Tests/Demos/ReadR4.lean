/-
Reading copy for the judging demo (PLAN §11.1 item 1, Tests/Demos/README.md): the Mathlib proofs
of `Tests/MathlibProofs/R4ScalarRestriction.lean`, verbatim, with the proof reader panel switched on. Not a module: the
widget panel instance needs the widget's (meta) declarations.
Do not edit the proofs; the edit demos are in `Tests/Demos/EditR4.lean`.

Original header:

R4 (M1): `Mod.scalarRestriction` fields `one_smul` and `mul_smul`, then
`Mod.scalarRestriction_hom` (PLAN.md §8.4).

Baseline copied from Mathlib `Mathlib/CategoryTheory/Monoidal/Mod.lean`,
lines 340–382 at revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0
(lines 343–385 at the plan pin 59eeb892af; the only drift is three removed `set_option` lines).
File header: Copyright (c) 2020 Kim Morrison; Authors: Kim Morrison, Paul Lezeau, Robin Carlier.
Line blame of the range: Robin Carlier (refactor to `MonoidalLeftAction`, #25762, 12bf70911d6),
Christian Merten (#38722, #38342), Yaël Dillies (#29660, #29641), euprunin (#32324),
Harald Husum (#33747), Garmelon (#41779).
Original calculation: `Mod_.comap` at 3b8ea3556c2:Mathlib/CategoryTheory/Monoidal/Mod_.lean:123–149.
Released under Apache 2.0 license as described in Mathlib's LICENSE.

The raw action laws are stated first as separate theorems (PLAN.md §11.1 item 3: "In R4 check
the raw action law before packaging the new instance"), with Mathlib's field proofs copied
verbatim; then the definition is rebuilt from them.
-/

import Mathlib.CategoryTheory.Monoidal.Mod
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Diagram.Widget

section

-- The proof reader panel follows the cursor in every proof below (Tests/Demos/README.md).
show_panel_widgets [Diagram.Widget.DiagramReader]

universe v₁ v₂ u₁ u₂

namespace Diagram.Demos.ReadR4

open CategoryTheory MonoidalCategory MonObj MonoidalLeftAction
open scoped ModObj MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]

variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- The `one_smul` field of `Mod.scalarRestriction f M`, as a raw action law.
Proof: Mathlib Mod.lean:352–354. -/
theorem one_smul (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  rw [← comp_actionHomLeft_assoc]
  rw [IsMonHom.one_hom, ModObj.one_smul]

/-- The `mul_smul` field of `Mod.scalarRestriction f M`, as a raw action law.
Proof: Mathlib Mod.lean:355–364. -/
theorem mul_smul (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  -- oh, for homotopy.io in a widget!
  slice_rhs 2 3 => rw [action_exchange]
  simp only [actionHomLeft_action_assoc, Category.assoc, Iso.hom_inv_id_assoc,
    actionHomRight_comp]
  slice_rhs 4 6 => rw [ModObj.assoc_flip]
  slice_rhs 2 4 => rw [← whiskerLeft_actionHomLeft]
  slice_rhs 1 2 => rw [← comp_actionHomLeft]
  rw [← comp_actionHomLeft, Category.assoc, ← comp_actionHomLeft_assoc,
    IsMonHom.mul_hom, tensorHom_def, Category.assoc]

/-- Restriction of scalars, rebuilt from the two laws above (Mathlib Mod.lean:342–351). -/
abbrev scalarRestriction (M : D) [ModObj B M] : ModObj A M where
  smul := f ⊵ₗ M ≫ γ[B,M]
  one_smul := one_smul f M
  mul_smul := mul_smul f M

-- Mathlib Mod.lean:366–382
/-- If `g : M ⟶ N` is a `B`-linear morphism of `B`-modules, then it induces an
`A`-linear morphism when `M` and `N` have an `A`-module structure obtained
by restricting scalars along a monoid morphism `A ⟶ B`. -/
theorem scalarRestriction_hom
    (M N : D) [ModObj B M] [ModObj B N] (g : M ⟶ N) [IsModHom B g] :
    letI := scalarRestriction f M
    letI := scalarRestriction f N
    IsModHom A g :=
  letI := scalarRestriction f M
  letI := scalarRestriction f N
  { smul_hom := by
      simpa using (action_exchange_assoc f g γ).symm }

/-! Statement checks against the Mathlib declarations. -/

/-- The rebuilt structure is literally Mathlib's. -/
example (M : D) [ModObj B M] : scalarRestriction f M = Mod.scalarRestriction f M := rfl

/-- The action map is Mathlib's, by the generated `simps` lemma. -/
example (M : D) [ModObj B M] :
    (scalarRestriction f M).smul = (Mod.scalarRestriction f M).smul :=
  (Mod.scalarRestriction_smul f M).symm

/-- Mathlib's field proves the raw `one_smul` law (default transparency;
it fails at reducible transparency because `Mod.scalarRestriction` is a plain `def`). -/
example (M : D) [ModObj B M] : η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  exact (Mod.scalarRestriction f M).one_smul

/-- Mathlib's field proves the raw `mul_smul` law (default transparency). -/
example (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  exact (Mod.scalarRestriction f M).mul_smul

-- Not syntactically identical: the statement mentions the rebuilt `scalarRestriction` (an
-- `abbrev`) where Mathlib's mentions `Mod.scalarRestriction`.
/--
info: defeq statement (reducible), not syntactically identical
first difference:
  @scalarRestriction
vs
  @Mod.scalarRestriction
-/
#guard_msgs in
#assert_same_statement scalarRestriction_hom CategoryTheory.Mod.scalarRestriction_hom


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `Mod.scalarRestriction`, `Mod.scalarRestriction_smul`, `Mod.scalarRestriction_hom`, `Mod.comap`, `AddMod.scalarRestriction`, `AddMod.scalarRestriction_vadd`, `AddMod.scalarRestriction_hom`, `AddMod.comap`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden one_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden mul_smul [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden scalarRestriction_hom [CategoryTheory.Mod.scalarRestriction, CategoryTheory.Mod.scalarRestriction_smul, CategoryTheory.Mod.scalarRestriction_hom, CategoryTheory.Mod.comap, CategoryTheory.AddMod.scalarRestriction, CategoryTheory.AddMod.scalarRestriction_vadd, CategoryTheory.AddMod.scalarRestriction_hom, CategoryTheory.AddMod.comap]

/-- Audit control: a "proof" that takes the field from the packaged original. -/
theorem mul_smul_cheat (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) :=
  (Mod.scalarRestriction f M).mul_smul

/-- info: forbidden: CategoryTheory.Mod.scalarRestriction via [] -/
#guard_msgs in
#audit_forbidden mul_smul_cheat [CategoryTheory.Mod.scalarRestriction]

end Diagram.Demos.ReadR4

end
