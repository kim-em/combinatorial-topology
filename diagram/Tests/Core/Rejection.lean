import Diagram.Core.Examples

/-!
Invalid-label and malformed-code rejection, kernel-checked.  Each test names the
exact first violated invariant (`errKind?`) and, where relevant, its trace.
-/

namespace Diagram.Core.Tests.Rejection

open Diagram.Core Diagram.Core.Examples

/-- A wire with the given legs. -/
def wire (a b : Rew 0) : Diag 1 := Diag.mk zero [⟨a, b⟩]

/-! ## Labels on incidences into `f` -/

example : errKind? ((wire (.step x f none) (.step x f (some fTgt))).check monoidSig) =
    some (.label .missing gf none) := by decide

example : errKind? ((wire (.step x f (some ⟨⟨.source, 0⟩, []⟩)) (.step x f (some fTgt))).check
    monoidSig) = some (.label .emptyClass gf (some ⟨⟨.source, 0⟩, []⟩)) := by decide

example : errKind? ((wire (.step x f (some ⟨⟨.source, 1⟩, [[]]⟩)) (.step x f (some fTgt))).check
    monoidSig) = some (.label (.depth 1 1) gf (some ⟨⟨.source, 1⟩, [[]]⟩)) := by decide

example : errKind? ((wire (.step x f (some ⟨⟨.source, 0⟩, [[.regular 0]]⟩))
    (.step x f (some fTgt))).check monoidSig) =
    some (.label (.arity 0 1) gf (some ⟨⟨.source, 0⟩, [[.regular 0]]⟩)) := by decide

/-- Error location: dimension 0, inside cospan 0. -/
example : ((wire (.step x f none) (.step x f (some fTgt))).check monoidSig) =
    .error { kind := .label .missing gf none, dim := 0, trace := [0] } := by decide

/-! ## Labels on incidences into `m` (inside the 2-diagram) -/

/-- `mult` with the singular witness of the first input wire relabelled. -/
def multWith (l : FrameLabel) : Diag 2 :=
  Diag.mk twoCospan [⟨Rew.mk
    [⟨0, { source := [cf, cf], target := cm,
           sing := [.step f m (some l), .step f m (some mIn1)],
           reg := [.step x m (some mL), .step x m (some mM), .step x m (some mR)] }⟩], mBwd⟩]

def unsorted : FrameLabel := ⟨⟨.source, 0⟩, [[.singular 1], [.singular 0]]⟩
def dup : FrameLabel := ⟨⟨.source, 0⟩, [[.singular 0], [.singular 0]]⟩
def notPort : FrameLabel := ⟨⟨.source, 0⟩, [[.singular 2]]⟩

example : errKind? ((multWith unsorted).check monoidSig) =
    some (.label .notCanonical gm (some unsorted)) := by decide
example : errKind? ((multWith dup).check monoidSig) = some (.label .notCanonical gm (some dup)) := by
  decide
example : errKind? ((multWith notPort).check monoidSig) =
    some (.label .notAPort gm (some notPort)) := by decide
/-- A port of `m` that carries the wrong generator: `mL` is the left region of `m`, where `x`
sits, but here it labels an incidence `f → m`. -/
example : errKind? ((multWith mL).check monoidSig) =
    some (.label (.portGenerator gx gf) gm (some mL)) := by decide
/-- The same port on the incidence it types, `x → m`, is accepted by `checkLabel`. -/
example : checkLabel monoidSig gx gm (some mL) = .ok () := by decide
example : checkLabel monoidSig gf gm (some mL) =
    .error { kind := .label (.portGenerator gx gf) gm (some mL), dim := 0 } := by decide
/-- A wire `x → f` whose leg is labelled by an `f`-generator port of `m` fails on the generator. -/
example : checkLabel monoidSig gf gm (some mIn0) = .ok () := by decide
example : checkLabel monoidSig gx gm (some mIn0) =
    .error { kind := .label (.portGenerator gf gx) gm (some mIn0), dim := 0 } := by decide
/-- A label of the wrong arity for `m`'s boundary (`fSrc` is a port of `f`). -/
example : errKind? ((multWith fSrc).check monoidSig) =
    some (.label (.arity 1 0) gm (some fSrc)) := by decide
example : errKind? ((multWith ⟨⟨.target, 2⟩, [[]]⟩).check monoidSig) =
    some (.label (.depth 2 2) gm (some ⟨⟨.target, 2⟩, [[]]⟩)) := by decide

/-- Swapping the two equal inputs is caught: the composite with the target end of
the first wire is no longer the middle region.  Equal inputs stay distinguished. -/
def multSwapped : Diag 2 :=
  Diag.mk twoCospan [⟨Rew.mk
    [⟨0, { source := [cf, cf], target := cm,
           sing := [.step f m (some mIn1), .step f m (some mIn0)],
           reg := [.step x m (some mL), .step x m (some mM), .step x m (some mR)] }⟩], mBwd⟩]

example : multSwapped.check monoidSig =
    .error { kind := .coneEquation 0 0, dim := 1, trace := [0, 0] } := by decide

/-- An unframed generator must not carry labels. -/
def sigU : Signature :=
  { monoidSig with gens := monoidSig.gens ++ [{ gen := ⟨3, 1⟩, framed := false }] }

example : isOk ((Diag.mk zero [⟨.step x ⟨⟨3, 1⟩, .pos⟩ none, .step x ⟨⟨3, 1⟩, .pos⟩ none⟩] :
    Diag 1).check sigU) = true := by decide
example : errKind? ((Diag.mk zero [⟨.step x ⟨⟨3, 1⟩, .pos⟩ (some fSrc),
    .step x ⟨⟨3, 1⟩, .pos⟩ none⟩] : Diag 1).check sigU) =
    some (.label .unexpected ⟨3, 1⟩ (some fSrc)) := by decide

/-! ## Other invariants -/

example : errKind? ((Diag.point ⟨⟨9, 0⟩, .pos⟩).check monoidSig) =
    some (.unknownGenerator ⟨9, 0⟩) := by decide

/-- Incidences must raise dimension. -/
example : errKind? ((Diag.mk (Diag.point f) [⟨.step f x none, .step f x none⟩] : Diag 1).check
    monoidSig) = some (.dimensionOrder gf gx) := by decide

/-- Legs of a cospan that disagree on the singular slice. -/
example : ((wire (.step x f (some fSrc)) (.step x m (some mR))).check monoidSig) =
    .error { kind := .rewriteCodomain, dim := 0, trace := [0] } := by decide

/-- A backward leg that does not land in the singular slice of the forward leg. -/
example : errKind? ((wire (.step x f (some fSrc)) (.step f m (some mOut))).check monoidSig) =
    some .rewriteCodomain := by decide

/-- A cone whose source block is not the diagram's. -/
example : errKind? ((Diag.mk fDiag [⟨mFwd, mBwd⟩] : Diag 2).check monoidSig) =
    some (.coneRange 0 2 1) := by decide

/-- Wrong number of witnesses. -/
example : errKind? ((Diag.mk twoCospan [⟨Rew.mk
    [⟨0, { source := [cf, cf], target := cm, sing := [.step f m (some mIn0)],
           reg := [] }⟩], mBwd⟩] : Diag 2).check monoidSig) =
    some (.coneArity 0 2 1 3 0) := by decide

/-- Identity cones are not canonical. -/
example : errKind? ((Diag.mk fDiag [⟨Rew.mk
    [⟨0, { source := [cf], target := cf, sing := [Rew0.id],
           reg := [.step x f (some fSrc), .step x f (some fTgt)] }⟩], Rew.id 1⟩] : Diag 2).check
    monoidSig) = some (.identityCone 0) := by decide

/-- Cones out of order. -/
example : errKind? (Rew.check monoidSig (n := 1) (Rew.mk [⟨1, unitBody⟩, ⟨0, unitBody⟩]) weakUnit) =
    some (.coneOrder 0 1) := by decide

/-- Two unit cones at the same index are fine: they insert two levels. -/
example : Rew.check monoidSig (n := 1) (Rew.mk [⟨0, unitBody⟩, ⟨0, unitBody⟩]) identity =
    .ok (Diag.mk zero [⟨Rew0.id, Rew0.id⟩, ⟨Rew0.id, Rew0.id⟩]) := by decide

def noRules : Signature := { monoidSig with rules := [] }

/-- Label composition is never silently erased: a missing table row is an error. -/
example : errKind? (Rew.comp (n := 0) noRules x (.step x f (some fTgt))
    (.step f m (some mIn0))) = some (.labelComposition (some fTgt) gf (some mIn0) gm) := by decide

end Diagram.Core.Tests.Rejection
