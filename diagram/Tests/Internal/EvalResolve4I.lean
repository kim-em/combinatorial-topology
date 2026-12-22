import Diagram.Internal.Eval.Resolve4I
import Tests.Internal.EvalIchg4

/-!
# 4-cells with interchangers of steps (K1-eval, `n = 4`)

On `beads` of `Bead3`, the 4-diagram of the interchanger of `θ` on the first bead and `θ` on the
second (`K1EvalIchg4Test.C`) is a checked 4-cell from `X` to `X'`. It resolves into the single
4-step `ichg (0, true)`. The 4-cell that interchanges and then interchanges back resolves into
the two interchangers. Each 4-step is the only typed reading of its cospan, so the resolution is
unique. Both have values in every `Gens4H`, independent of the resolution, and the interchanger has
a value in every `Gens3S`.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EvalResolve3HTest K1EvalIchg4Test

namespace K1EvalResolve4ITest

example : taggedB Bead3 = true := by decide +kernel
example : tagged4B Bead3 = true := by decide +kernel

/-- The readings tried for the cospan of the interchanger. -/
example : step4Cands C = [.ichg ⟨0, true⟩, .ichg ⟨0, false⟩] := by decide +kernel

/-- The interchanger as a checked 4-cell. -/
def ichgCell : Cell Bead3 4 X X' := ⟨Diag.mk X [C], by decide +kernel, by decide +kernel⟩

/-- It resolves into the interchanger, on the heights and steps of `X`. -/
example : (Cell.resolve4I? ichgCell).map (fun r => (r.hs, r.L, r.M)) =
    some (H, L, [.ichg ⟨0, true⟩]) := by decide +kernel

/-- The interchanger, then the interchanger back. -/
def backCell : Cell Bead3 4 X X := ⟨Diag.mk X [C, ⟨C.bwd, C.fwd⟩], by decide +kernel,
  by decide +kernel⟩

example : (Cell.resolve4I? backCell).map (fun r => r.M) =
    some [.ichg ⟨0, true⟩, .ichg ⟨0, false⟩] := by decide +kernel

/-- The 4-steps of `backCell`, read by `resolve4I` from the steps of `X`. -/
example : resolve4I Bead3 0 0 W H (show DiagN (Diag 2) (Rew 2) from X).cospans L
    [C, ⟨C.bwd, C.fwd⟩] = some [.ichg ⟨0, true⟩, .ichg ⟨0, false⟩] := by decide +kernel

/-- Not every cospan reads: the interchanger on the other order is not typed on `X`. -/
example : resolve4I Bead3 0 0 W H (show DiagN (Diag 2) (Rew 2) from X').cospans L
    [⟨C.bwd, C.fwd⟩] = none := by decide +kernel

universe w₄ w₃ w₂ v u

/-- The value of the interchanger in an arbitrary `Gens3S`. -/
noncomputable example {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S Bead3 B) :=
  G.evalIchg4 (by decide +kernel) (show Ichg4OK Bead3 0 0 W H L ⟨0, true⟩ by decide +kernel)
    rfl

/-- The values of the resolved cells in an arbitrary `Gens4H`. -/
noncomputable example {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens4H Bead3 B) (r : Resolution4I ichgCell)
    (r' : Resolution4I backCell) :=
  (evalCell4I G r, evalCell4I G r')

/-- Each 4-step of `backCell` is the only typed reading of its cospan. -/
example : seqS4Unamb Bead3 0 0 W H L [.ichg ⟨0, true⟩, .ichg ⟨0, false⟩] := by decide +kernel

/-- Every resolution is the one found. -/
example (r : Resolution4I backCell) : Cell.resolve4I? backCell = some r :=
  Cell.resolve4I?_eq (tagged_of_taggedB Bead3 (by decide +kernel))
    (tagged4_of_tagged4B Bead3 (by decide +kernel)) r

/-- The value does not depend on the resolution. -/
example {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens4H Bead3 B) (r r' : Resolution4I backCell) :
    HEq (evalCell4I G r) (evalCell4I G r') :=
  evalCell4I_unique G (tagged_of_taggedB Bead3 (by decide +kernel))
    (tagged4_of_tagged4B Bead3 (by decide +kernel)) r r'

end K1EvalResolve4ITest
