/-
Auxiliary inputs named in PLAN.md §8.4 (end of the braided module paragraph):

* `Comon.tensorObj_comul` — an expandable input to R6. Copied from Mathlib
  `Mathlib/CategoryTheory/Monoidal/Comon_.lean` lines 364–377 at revision
  3b556f815b813d7d43e156c4ffc2c07abb413ce0 (367–380 at the plan pin 59eeb892af). File header: Copyright (c) 2024 Lean FRO LLC;
  Authors: Kim Morrison. Line blame: Kim Morrison (#10098, 7f5ae31cc05), Yuma Mizuno (#24646),
  Yaël Dillies (#28406), Robin Carlier (#25922), euprunin (#35156).
* `Functor.isCommMonObj_obj` — a test of the distinction between local commutativity and functor
  braiding. Copied from Mathlib `Mathlib/CategoryTheory/Monoidal/CommMon_.lean` lines 156–158
  (159–161 at the plan pin). File header: Copyright (c) 2020 Kim Morrison; Authors: Kim Morrison.
  Line blame: Yaël Dillies (#25327, cdf36433a2b; #29641).
Released under Apache 2.0 license as described in Mathlib's LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.CommMon_
import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace DiagramTests.MathlibProofs.AuxInputs

open CategoryTheory MonoidalCategory Opposite
open scoped MonObj ComonObj

section Comon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

-- Mathlib Comon_.lean:359–367
/--
Preliminary statement of the comultiplication for a tensor product of comonoids.
This version is the definitional equality provided by transport, and not quite as good as
the version provided in `tensorObj_comul` below.
-/
theorem tensorObj_comul' (A B : C) [ComonObj A] [ComonObj B] :
    Δ[A ⊗ B] =
      (Δ[A] ⊗ₘ Δ[B]) ≫ (tensorμ (op A) (op B) (op A) (op B)).unop := by
  rfl

-- Mathlib Comon_.lean:369–377 (the `@[simp]` attribute is dropped here). Mathlib's proof is
-- `simp [tensorObj_comul']`; here the imported `@[simp]` original must be erased, or `simp` closes
-- the goal with `Comon.tensorObj_comul` itself (caught by the audit below).
/--
The comultiplication on the tensor product of two comonoids is
the tensor product of the comultiplications followed by the tensor strength
(to shuffle the factors back into order).
-/
theorem tensorObj_comul (A B : C) [ComonObj A] [ComonObj B] :
    Δ[A ⊗ B] = (Δ[A] ⊗ₘ Δ[B]) ≫ tensorμ A A B B := by
  simp [-Comon.tensorObj_comul, DiagramTests.MathlibProofs.AuxInputs.tensorObj_comul']

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement tensorObj_comul' CategoryTheory.Comon.tensorObj_comul'

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement tensorObj_comul CategoryTheory.Comon.tensorObj_comul

end Comon

section CommMon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} [F.LaxBraided]

open scoped Obj

-- Mathlib CommMon_.lean:156–158 (an instance there; a theorem here).
theorem isCommMonObj_obj {M : C} [MonObj M] [IsCommMonObj M] : IsCommMonObj (F.obj M) where
  mul_comm := by
    dsimp; rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp, IsCommMonObj.mul_comm]

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement isCommMonObj_obj CategoryTheory.Functor.isCommMonObj_obj

end CommMon


/-! Dependency audit of the baseline proofs (PLAN.md §11.1 item 3).
Denylist: `Comon.tensorObj_comul`, `Comon.tensorObj_comul'`, `Functor.isCommMonObj_obj`, `Functor.mapCommMon`. -/

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden tensorObj_comul [CategoryTheory.Comon.tensorObj_comul, CategoryTheory.Comon.tensorObj_comul', CategoryTheory.Functor.isCommMonObj_obj, CategoryTheory.Functor.mapCommMon]

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden isCommMonObj_obj [CategoryTheory.Comon.tensorObj_comul, CategoryTheory.Comon.tensorObj_comul', CategoryTheory.Functor.isCommMonObj_obj, CategoryTheory.Functor.mapCommMon]

end DiagramTests.MathlibProofs.AuxInputs

end
