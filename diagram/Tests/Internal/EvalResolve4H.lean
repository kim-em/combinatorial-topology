import Diagram.Internal.Eval.Resolve4H
import Diagram.Internal.Eval.Shift4
import Tests.Internal.EvalResolve3H

/-!
# 4-diagrams whose 3-slices have a contraction step (K1-eval, `n = 4`)

`EHc` is `EH` with a 4-generator `c : interchange ⇛ interchange`, whose two sides are the
interchange contraction of the scalars `a ; b`. Its boundary is read into steps (`bd4H?`): the
heights of `a ; b` and, on each side, the single contraction step, which can be shifted. `c` as a
checked 4-cell resolves (`Cell.resolve4H?`) into the single 4-event `(0, 0, 0, c)` on that step,
and its cone, shifted by one height, reads as `c` at height offset `1` above an `a` (`resolve4H`).
The resolved cell has a value in every `Gens4H`, independent of the resolution; `Shift4` gives
one such `Gens4H`.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EckmannHiltonTest K1EvalCtrTest K1EvalResolve3HTest

namespace K1EvalResolve4HTest

/-- `EH` with the 4-generator `c : interchange ⇛ interchange`. -/
def EHcPres : Presentation :=
  ⟨EH.pres.gens ++ [{ name := "c", bdry := some ⟨3, interchange, interchange⟩ }]⟩

/-- The compiled signature. -/
def EHcSig : Signature :=
  match EHcPres.compile with
  | .ok c => c.sig
  | .error _ => ⟨[], []⟩

/-- The atomic cones. -/
def EHcCones : List (Option (Σ n, Diag n)) :=
  match EHcPres.compile with
  | .ok c => c.diags
  | .error _ => []

theorem EHc_valid :
    (EHcPres.compile.map fun c => (c.sig, c.diags)) = .ok (EHcSig, EHcCones) := by
  decide +kernel

/-- The checked presentation. -/
def EHc : CheckedPres := ⟨EHcPres, EHcSig, EHcCones, EHc_valid⟩

example : taggedB EHc = true := by decide +kernel
example : tagged4B EHc = true := by decide +kernel

/-- The boundary of `c`: the heights of `a ; b`, and the contraction step on both sides. -/
example : (bd4H? EHc 3).map (fun d => (d.hs, d.L, d.L')) =
    some ([[(0, 1)], [(0, 2)]], [⟨[cab.toMergeG], []⟩], [⟨[cab.toMergeG], []⟩]) := by
  decide +kernel

/-- The atomic 4-cone of `c`. -/
def cD : Diag 4 :=
  match EHcCones[3]? with
  | some (some d) => (asDim 4 d).getD (Diag.identity interchange)
  | _ => Diag.identity interchange

/-- `c` as a checked 4-cell. -/
def cCell : Cell EHc 4 interchange interchange := ⟨cD, by decide +kernel, by decide +kernel⟩

/-- The cell reads as one 4-event on the contraction step. -/
example : (Cell.resolve4H? cCell).map (fun r => (r.hs, r.L)) =
    some ([[(0, 1)], [(0, 2)]], [⟨[cab.toMergeG], []⟩]) := by
  decide +kernel

example : (Cell.resolve4H? cCell).map (fun r => r.M) = some [(0, 0, 0, 3)] := by
  decide +kernel

/-- `resolve3` does not read the sides of `c`: they are not lists of 3-generator events. -/
example : bd4Ev? EHc 3 = none := by decide +kernel

/-- The cone of `c`, shifted by one height. -/
def shifted : List (Cospan (Rew 3)) :=
  ((atom4 EHc 3).map (Cospan.shift 3 [0, 1, 0])).toList

/-- On `a ; a ; b`, with the contraction of `a ; b` one height up, it reads as `c` at height
offset `1`. -/
example : resolve4H EHc 0 0 [] [[(0, 1)], [(0, 1)], [(0, 2)]]
    [(⟨[cab.toMergeG], []⟩ : MStep).shift 1 0] shifted = some [(0, 1, 0, 3)] := by
  decide +kernel

/-- Unshifted, it does not apply there. -/
example : resolve4H EHc 0 0 [] [[(0, 1)], [(0, 1)], [(0, 2)]]
    [(⟨[cab.toMergeG], []⟩ : MStep).shift 1 0] (atom4 EHc 3).toList = none := by
  decide +kernel

universe w₄ w₃ w₂ v u

/-- The value of the cell in any `Gens4H`. -/
noncomputable example {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens4H EHc B) (r : Resolution4H cCell) :=
  evalCell4H G r

/-- `Shift4` as a `Gens4H`: the 4-generator `i` is the translation by `v i`. -/
def shiftGens (v : Nat → ℕ) : Gens4H EHc Shift4.Obj4 :=
  { (Shift4.gens4 EHc v).toGens3S with hom4H := fun i _ _ => Shift4.shift (v i) }

/-- The value of the cell in `Shift4`. -/
noncomputable example (v : Nat → ℕ) (r : Resolution4H cCell) :=
  evalCell4H (shiftGens v) r

/-- It does not depend on the resolution. -/
example {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens4H EHc B) (r r' : Resolution4H cCell) :
    HEq (evalCell4H G r) (evalCell4H G r') :=
  evalCell4H_unique G (tagged_of_taggedB EHc (by decide +kernel))
    (tagged4_of_tagged4B EHc (by decide +kernel)) r r'

/-- `resolve4H?` finds every resolution. -/
example (r : Resolution4H cCell) : Cell.resolve4H? cCell = some r :=
  Cell.resolve4H?_eq (tagged_of_taggedB EHc (by decide +kernel))
    (tagged4_of_tagged4B EHc (by decide +kernel)) r

end K1EvalResolve4HTest
