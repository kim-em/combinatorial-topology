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

So the resolution theorem holds only for diagrams without weak units under their cones. The
weak-unit theorems have the same support boundary: `Mon` passes `bdUnitFreeB`, and the cone
of `dUnit` still covers a weak unit. Diagrams with such units are evaluated through their
normal forms. The encoded normal form of `dUnit` is `m` (kernel `decide`), and it passes
`nfUnitFree`. `dUnit` satisfies `RegMin`, so it has a resolved encoded normal form
(`dUnit_nfRes`).

The presentation checks of `Eval.Resolve` (`bdTypedB`, `atomBdryB`) hold for this presentation.
A `Split` height, `m` on the last two letters of `f f f`, is typed (`Split.seqOK`), and the cell
`(f m) ; m` resolves by `Cell.resolveH?_isSome` from an `HChain` built by hand.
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

/-- The cone of `dUnit` covers the weak unit, so `dUnit` is outside `AvoidD` and outside the
weak-unit theorems of `Eval.UnitDec`. This holds even though `Mon` passes `bdUnitFreeB`. -/
example : u0 ∈ (show Word from mConeU.body.source) := by decide +kernel

/-! ## A weak unit beside a cone -/

/-- The word `f · f · u`. -/
def ffu : Diag 1 := ⟨(diagram% Mon (f f)).source, (diagram% Mon (f f)).cospans ++ [(show Cospan (Rew 0) from unit0)]⟩

/-- `m` on the first two letters of `f · f · u`: the unit is a strand beside the cone. -/
def dBeside : Diag 2 := ⟨ffu, Mon.m.cospans⟩

example : dBeside.check Mon.sig = .ok () := by decide +kernel
example : resolveH Mon 0 0 ffu.cospans dBeside.cospans = some [[(0, 2)]] := by decide +kernel
example : unitFree Mon.sig dBeside = false := by decide +kernel

/-! ## Presentation checks and the assembly -/

example : bdTypedB Mon = true := by decide +kernel
example : atomBdryB Mon = true := by decide +kernel
example : atom1LetterB Mon = true := by decide +kernel
example : bdUnitFreeB Mon = true := by decide +kernel

theorem hB : BdTyped Mon := bdTyped_of_bdTypedB Mon (by decide +kernel)

/-- The declared boundaries of `m`. -/
theorem m_bd : bd2 Mon .cell 2 = some (diagram% Mon (f f), Mon.f) := by decide +kernel

/-- `m` on the last two letters of `f f f`, as a split height. -/
theorem split_fm : Split Mon 0 0 (Mon.f.cospans ++ (diagram% Mon (f f)).cospans ++ [])
    [(Mon.f.cospans.length, 2)] :=
  Split.cons' Mon hB (x := 0) (y := 0) (es := []) m_bd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Split.nil (by decide +kernel))

example : seqOK Mon 0 0 (diagram% Mon (f f f)).cospans [(1, 2)] := (Split.seqOK Mon split_fm).1

/-- `(f m) ; m` as a checked cell. -/
def fmm : Cell Mon 2 (diagram% Mon (f f f)) Mon.f := ⟨diagram% Mon ((f m) ; m), by decide, by decide⟩

/-- `m` on `f f`, as a split height. -/
theorem split_m : Split Mon 0 0 (([] : Word) ++ (diagram% Mon (f f)).cospans ++ []) [(([] : Word).length, 2)] :=
  Split.cons' Mon hB (x := 0) (y := 0) (es := []) m_bd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Split.nil (by decide +kernel))

example : (Cell.resolveH? fmm).isSome :=
  Cell.resolveH?_isSome Mon fmm (b := 0)
    (HChain.cons (es := [(1, 2)]) (by decide +kernel) (by decide +kernel) split_fm
      (HChain.cons (es := [(0, 2)]) (by decide +kernel) (by decide +kernel) split_m (HChain.nil (by decide +kernel))))

/-! ## The resolution theorem -/

/-- The checks of `Resolvable` hold for `Mon`, all decided. -/
theorem resolvable : Resolvable Mon :=
  ⟨labelLawful?_sound (by decide +kernel), conesNondeg?_sound (by decide +kernel),
    conesNormal?_sound (by decide +kernel), hB,
    atomBdry_of_atomBdryB Mon (by decide +kernel), atom1Letter_of_atom1LetterB Mon (by decide +kernel),
    atomCone_of_atomConeB Mon (by decide +kernel)⟩

/-- `(f m) ; m` resolves by the resolution theorem, with no chain built by hand. -/
theorem fmm_resolves : (Cell.resolveH? fmm).isSome :=
  Cell.resolveH?_isSome_of_typed resolvable fmm
    ((checkLocal_iff Mon 2 fmm.code).mp (by decide +kernel)) (by decide +kernel)

/-- The weak unit under the cone of `m` is what the theorem excludes. -/
example : unitFree Mon.sig dUnit = false := by decide +kernel

end K1EvalResolveTest

namespace K1EvalResolveTest

/-! ## Evaluation through the normal form -/

/-- The normal form removes the weak unit under the cone of `dUnit`: its encoding is `m`. -/
example : nfCode Mon.sig dUnit = some Mon.m := by decide +kernel

example : nfUnitFree Mon.sig dUnit = true := by decide +kernel

example : RegMin Mon.sig dUnit := by decide +kernel

/-- `dUnit` as a cell `f · u · f ⇒ f`. -/
def dUnitC : Cell Mon 2 fuf Mon.f := ⟨dUnit, by decide +kernel, by decide +kernel⟩

/-- `dUnit` does not resolve, but its normal form does (`Cell.nfRes?_isSome`). -/
theorem dUnit_nfRes : (Cell.nfRes? dUnitC).isSome :=
  Cell.nfRes?_isSome resolvable dUnitC ((checkLocal_iff Mon 2 dUnit).mp (by decide +kernel))
    (by decide +kernel)

/-- The same from local typing alone (`Cell.nfRes?_isSome_typed`). -/
example : (Cell.nfRes? dUnitC).isSome :=
  Cell.nfRes?_isSome_typed resolvable dUnitC ((checkLocal_iff Mon 2 dUnit).mp (by decide +kernel))

end K1EvalResolveTest
