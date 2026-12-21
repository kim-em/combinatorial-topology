import Diagram.Internal.Eval
import Diagram.Typing.Typed
import Diagram.Tactic.Internal

/-!
# Which checked, locally typed 2-diagrams resolve (K1-eval)

Local typing (K2's `LocalTyped`) is invariant under the permitted degeneracies: identity levels
and weak units. Resolution reads codes exactly. Two kernel-checked examples over the magma with
a unit show where the two differ:

* **An identity level.** `m` followed by an identity cospan `⟨[], []⟩` is checked and locally
  typed. One event per height (`resolve`) rejects it. Heights (`resolveH`) read the identity
  cospan as the empty height, so it resolves.
* **A weak unit under a cone.** `m` applied to the word `f · u · f`, where `u` is the weak unit
  `⟨.id, .id⟩` and the cone of `m` covers all three cospans, is checked and locally typed. It
  does not resolve, because its cospan is not the atomic cone of `m` shifted. Its value in a
  model is still the value of `m`.

So the resolution theorem holds only for diagrams without weak units under their cones. Diagrams
with such units have to be evaluated through their normal forms.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Typing

namespace K1EvalResolveTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f

/-! ## An identity level -/

/-- `m`, then an identity level. -/
def dId : Diag 2 := ⟨diagram% Mon (f f), Mon.m.cospans ++ [⟨[], []⟩]⟩

example : dId.check Mon.sig = .ok () := by decide +kernel
example : LocalTyped Mon 2 dId := (checkLocal_iff Mon 2 dId).mp (by decide +kernel)
example : resolve Mon 0 0 (diagram% Mon (f f)).cospans dId.cospans = none := by decide +kernel
example : resolveH Mon 0 0 (diagram% Mon (f f)).cospans dId.cospans = some [[(0, 2)], []] := by
  decide +kernel

/-! ## A weak unit under a cone -/

/-- The forward cone of `m`. -/
def mCone : Cone Rew0 := Mon.m.cospans.head!.fwd.head!

/-- The weak unit on `x`. -/
def unit0 : Cospan Rew0 := ⟨.id, .id⟩

/-- The word `f · u · f`. -/
def fuf : Diag 1 :=
  ⟨(diagram% Mon (f f)).source,
    [(diagram% Mon (f f)).cospans[0]!, unit0, (diagram% Mon (f f)).cospans[1]!]⟩

/-- The cone of `m` stretched over `f · u · f`: the unit and the regular heights around it go
to the middle point of the source of `m`. -/
def mConeU : Cone Rew0 :=
  ⟨0, ⟨fuf.cospans, mCone.body.target,
    [mCone.body.reg[0]!, mCone.body.reg[1]!, mCone.body.reg[1]!, mCone.body.reg[2]!],
    [mCone.body.sing[0]!, mCone.body.reg[1]!, mCone.body.sing[1]!]⟩⟩

/-- `m` on `f · u · f`. -/
def dUnit : Diag 2 := ⟨fuf, [⟨[mConeU], Mon.m.cospans.head!.bwd⟩]⟩

example : fuf.check Mon.sig = .ok () := by decide +kernel
example : LocalTyped Mon 1 fuf := (checkLocal_iff Mon 1 fuf).mp (by decide +kernel)
example : dUnit.check Mon.sig = .ok () := by decide +kernel
example : LocalTyped Mon 2 dUnit := (checkLocal_iff Mon 2 dUnit).mp (by decide +kernel)
example : resolveH Mon 0 0 fuf.cospans dUnit.cospans = none := by decide +kernel
example : resolve Mon 0 0 fuf.cospans dUnit.cospans = none := by decide +kernel

end K1EvalResolveTest
