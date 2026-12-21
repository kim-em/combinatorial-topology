module

public import Diagram.Tactic.Select
public import DiagramTauCeti.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
public import Tests.MathlibProofs.Check
public import Tests.MathlibProofs.Audit

/-!
# Re-proofs: the pivotal traces by rotation moves

Tau Ceti `TauCeti/CategoryTheory/Monoidal/Pivotal/Trace.lean` (pin `234714a1a48`),
`TauCeti.leftTrace_comm` (lines 139–149: three `rw` chains with 13 rewrites — the rotations
interleaved with `whisker_exchange_assoc`, `whiskerLeft_comp` and `Category.assoc` bookkeeping —
6 code lines plus 3 comment lines explaining the moves):

  `leftTrace (f ≫ g) = leftTrace (g ≫ f)` for `f : X ⟶ Y`, `g : Y ⟶ X`.

The left trace is the loop `cup(Xᘁ) ; Xᘁ ◁ φ_X⁻¹ ; Xᘁ ◁ (f ≫ g) ; cap(X)`.  The diagram proof
rotates `g` once around the loop:

1. `mate_evaluation` (rotation at the cap): `Xᘁ ◁ g` followed by the cap of `X` becomes `gᘁ`
   on the other strand followed by the cap of `Y`;
2. `coevaluation_mate` (rotation at the cup), after `gᘁ` slides up past `f` and `φ⁻¹` by
   interchange (found automatically): `gᘁ` below the cup of `Xᘁ` becomes `gᘁᘁ` below the cup of
   `Yᘁ`;
3. `pivot_inv_naturality` (the pivotal move): `gᘁᘁ ≫ φ_X⁻¹ = φ_Y⁻¹ ≫ g`;
4. close (coherence).

Ours: the unfolding `rw` and three named moves and a close, 5 lines, no bookkeeping.  The second
re-proof, `leftTrace_rightAdjointMate` (lines 152–156, one `rw` of six rewrites, 3 lines), takes
four named moves and a close; it is longer but every line is one picture move.

Statements identical to Tau Ceti's; the audits forbid the original theorems and the trace lemmas
proved from them.  In a rigid category without a pivotal structure step 3 is not
available (negative tests below).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TauCeti
open Diagram.Templates

universe v u

namespace Diagram.TauCeti.Reproofs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

theorem leftTrace_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
  rw [leftTrace_eq_pivotalIsoApp, leftTrace_eq_pivotalIsoApp]
  diagram_rw lhs [← RigidDuals.mate_evaluation]    -- g rotates around the cap of X
  diagram_rw lhs [← RigidDuals.coevaluation_mate]  -- … and around the cup, becoming gᘁᘁ
  diagram_rw lhs [Pivotal.pivot_inv_naturality]    -- gᘁᘁ ≫ φ_X⁻¹ = φ_Y⁻¹ ≫ g
  diagram_close

/-- **The mate exchanges the two traces** (`TauCeti.leftTrace_rightAdjointMate`, Trace.lean
lines 152–156, one `rw` with six rewrites): rotate `φ_{Xᘁ}⁻¹ = (φ_X)ᘁ` (Freyd–Yetter) around the
cup, rotate `fᘁ` around the cap into `fᘁᘁ`, and slide it through `φ_X` by naturality. -/
theorem leftTrace_rightAdjointMate {X : C} (f : X ⟶ X) : leftTrace (fᘁ) = rightTrace f := by
  rw [leftTrace_eq_pivotalIsoApp, rightTrace_eq_pivotalIsoApp]
  diagram_rw lhs [Pivotal.freyd_yetter_inv]        -- φ_{Xᘁ}⁻¹ = (φ_X)ᘁ
  diagram_rw lhs [RigidDuals.coevaluation_mate]    -- (φ_X)ᘁ rotates around the cup
  diagram_rw lhs [← RigidDuals.mate_evaluation]    -- fᘁ rotates around the cap into fᘁᘁ
  diagram_rw lhs [← Pivotal.pivot_naturality]      -- φ_X ≫ fᘁᘁ = f ≫ φ_X
  diagram_close

/-! ## Checks -/

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement leftTrace_comm TauCeti.leftTrace_comm

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden leftTrace_comm [TauCeti.leftTrace_comm, TauCeti.rightTrace_comm,
  TauCeti.leftTrace_conj, TauCeti.rightTrace_conj, TauCeti.leftDim_congr, TauCeti.rightDim_congr]

/-- info: identical statement -/
#guard_msgs in
#assert_same_statement leftTrace_rightAdjointMate TauCeti.leftTrace_rightAdjointMate

/-- info: no forbidden dependencies -/
#guard_msgs in
#audit_forbidden leftTrace_rightAdjointMate [TauCeti.leftTrace_rightAdjointMate,
  TauCeti.rightTrace_rightAdjointMate, TauCeti.rightTrace_comm, TauCeti.leftDim_rightDual,
  TauCeti.rightDim_rightDual]

/--
info: 'Diagram.TauCeti.Reproofs.leftTrace_rightAdjointMate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leftTrace_rightAdjointMate

/--
info: 'Diagram.TauCeti.Reproofs.leftTrace_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leftTrace_comm

/-! ## Negative tests -/

/-- In a rigid category without a pivotal structure the rotations still apply, but nothing turns
the double mate `gᘁᘁ` back into `g`: the pivotal move is not available, and `diagram_close`
cannot finish the rotated loop (only rotating back can). -/
example {D : Type u} [Category.{v} D] [MonoidalCategory D] [RigidCategory D] {X Y : D}
    (f : X ⟶ Y) (g : Y ⟶ X) (ψ : (Xᘁ : D)ᘁ ⟶ X) :
    η_ (Xᘁ : D) ((Xᘁ : D)ᘁ) ≫ Xᘁ ◁ ψ ≫ Xᘁ ◁ f ≫ Xᘁ ◁ g ≫ ε_ X Xᘁ =
      η_ (Xᘁ : D) ((Xᘁ : D)ᘁ) ≫ Xᘁ ◁ ψ ≫ Xᘁ ◁ f ≫ Xᘁ ◁ g ≫ ε_ X Xᘁ := by
  diagram_rw lhs [← RigidDuals.mate_evaluation]
  diagram_rw lhs [← RigidDuals.coevaluation_mate]
  fail_if_success diagram_rw lhs [Pivotal.pivot_inv_naturality]
  fail_if_success diagram_close
  diagram_rw lhs [RigidDuals.coevaluation_mate]   -- the rotations are reversible
  diagram_rw lhs [RigidDuals.mate_evaluation]
  diagram_close

/-- The pivotal move needs the double mate to sit directly against `φ⁻¹` *of the matching
object*: before the rotations it does not apply. -/
example {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ Xᘁ ◁ (pivotalIsoApp X).inv ≫ Xᘁ ◁ f ≫ Xᘁ ◁ g ≫ ε_ X Xᘁ =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ Xᘁ ◁ (pivotalIsoApp X).inv ≫ Xᘁ ◁ f ≫ Xᘁ ◁ g ≫ ε_ X Xᘁ := by
  fail_if_success diagram_rw lhs [Pivotal.pivot_inv_naturality]
  rfl

end Diagram.TauCeti.Reproofs
