import Tests.Internal.EvalResolve4
import Diagram.Internal.Eval.Shift4

/-!
# A model in dimension 4 with non-trivial 4-cells (K1-eval, `n = 4`)

In `Shift4`, the 4-cells are the translations of `ℕ`. The presentation with the 4-generator
`inv : assoc ; assoc' ⇛ id` has no 5-dimensional declarations, so every choice of values of its
4-generators is a `Model4`. The checked 4-cell `inv` evaluates to the translation by the value
of `inv`: with `inv ↦ 7` it takes `0` to `7`, so it is not the identity 4-cell, and two models
give it different values.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Internal.Eval.Shift4
open CategoryTheory K1EvalResolve4Test

namespace K1EvalShift4Test

example : no5B M4 = true := by decide +kernel

/-- `inv ↦ 7`, every other generator trivial. -/
def v₇ (i : Nat) : ℕ := if i = 5 then 7 else 0

/-- A model of the presentation in `Shift4`. -/
def model₇ : Model4 M4 Obj4 := model4 M4 v₇ (no5_of_no5B (by decide +kernel))

theorem invCell_M (r : Resolution4 invCell) : r.M = [(0, 0, 0, 5)] := by
  have h := Cell.resolve4?_eq (tagged_of_taggedB M4 (by decide +kernel))
    (tagged3_of_tagged3B M4 (by decide +kernel)) (tagged4_of_tagged4B M4 (by decide +kernel)) r
  have h' : (Cell.resolve4? invCell).map (fun r => r.M) = some [(0, 0, 0, 5)] := by
    decide +kernel
  rw [h] at h'
  exact Option.some.inj h'

/-- The value of `inv` takes `0` to `7`. -/
example (r : Resolution4 invCell) :
    (show Shift from evalCell4 model₇.toGens4 r).1 0 = 7 := by
  have h := evalCell4_apply v₇ r 0
  rw [invCell_M] at h
  exact h

/-- `inv ↦ 3`. -/
def model₃ : Model4 M4 Obj4 :=
  model4 M4 (fun i => if i = 5 then 3 else 0) (no5_of_no5B (by decide +kernel))

/-- The two models give `inv` different values. -/
example (r : Resolution4 invCell) :
    (show Shift from evalCell4 model₇.toGens4 r) ≠ (show Shift from evalCell4 model₃.toGens4 r) := by
  intro h
  have h₇ := evalCell4_apply v₇ r 0
  have h₃ := evalCell4_apply (fun i => if i = 5 then 3 else 0) r 0
  rw [invCell_M] at h₇ h₃
  have := (congrArg (fun f : Shift => f.1 0) h)
  simp only at this
  rw [show model₇.toGens4 = gens4 M4 v₇ from rfl] at this
  rw [show model₃.toGens4 = gens4 M4 (fun i => if i = 5 then 3 else 0) from rfl] at this
  rw [h₇, h₃] at this
  exact absurd this (by decide)

end K1EvalShift4Test
