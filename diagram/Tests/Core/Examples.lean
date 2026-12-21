import Diagram.Core.Examples

/-! Kernel-checked tests of the K0 examples (`decide`, no `native_decide`). -/

namespace Diagram.Core.Tests

open Diagram.Core Diagram.Core.Examples

example : isOk (zero.check monoidSig) = true := by decide
example : isOk (identity.check monoidSig) = true := by decide
example : isOk (weakUnit.check monoidSig) = true := by decide
example : isOk (fDiag.check monoidSig) = true := by decide
example : isOk (twoCospan.check monoidSig) = true := by decide
example : isOk (mult.check monoidSig) = true := by decide
example : isOk (identityTwo.check monoidSig) = true := by decide
example : isOk (weakUnitTwo.check monoidSig) = true := by decide
example : isOk (identityThree.check monoidSig) = true := by decide
example : isOk (weakUnitThree.check monoidSig) = true := by decide

/-- Identity and weak unit are different codes (structural equality only). -/
example : identity ≠ weakUnit := by decide
/-- The point and the length-0 zigzag on it live in different dimensions;
the length-0 zigzag has exactly one slice, the point. -/
example : identity.slices monoidSig = .ok [zero] := by decide
example : weakUnit.slices monoidSig = .ok [zero, zero, zero] := by decide

/-- Slices of `mult`: `f⊗f`, the singular slice `x → m ← x`, and `f`. -/
example : mult.slices monoidSig = .ok [twoCospan, Diag.mk zero [cm], fDiag] := by decide
example : mult.tgt monoidSig = .ok fDiag := by decide
example : mult.src = twoCospan := rfl

/-- The forward leg of `m` checks and computes its codomain. -/
example : mFwd.check monoidSig twoCospan = .ok (Diag.mk zero [cm]) := by decide
/-- The unit cone inserts a level: `identity ⟶ weakUnit`. -/
example : unitIns.check monoidSig identity = .ok weakUnit := by decide

/-- Composition with identities. -/
example : Rew.comp monoidSig twoCospan (Rew.id 1) mFwd = .ok mFwd := by decide
example : Rew.comp monoidSig twoCospan mFwd (Rew.id 1) = .ok mFwd := by decide
example : Rew.comp monoidSig identity unitIns (Rew.id 1) = .ok unitIns := by decide

/-- Two unit insertions compose to a two-level insertion, and the composite
checks with the expected codomain. -/
example : Rew.comp monoidSig identity unitIns unitIns =
    .ok (Rew.mk [⟨0, unitBody⟩, ⟨0, unitBody⟩]) := by decide
example : (do let r ← Rew.comp monoidSig identity unitIns unitIns; Rew.check monoidSig r identity) =
    .ok (Diag.mk zero [⟨Rew0.id, Rew0.id⟩, ⟨Rew0.id, Rew0.id⟩]) := by decide

/-- Composing level-0 incidences uses the label table: the target end of the
first input wire of `m` is the middle region. -/
example : Rew.comp (n := 0) monoidSig x (.step x f (some fTgt)) (.step f m (some mIn0)) =
    .ok (.step x m (some mM)) := by decide

end Diagram.Core.Tests
