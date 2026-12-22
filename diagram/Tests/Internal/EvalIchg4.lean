import Diagram.Internal.Eval.Ichg4
import Diagram.Internal.Contract
import Tests.Internal.EvalResolve3H

/-!
# Interchangers of steps in 4-diagrams (K1-eval, `n = 4`)

On `beads` (the 2-diagram `(α a) ; (a α)` of `Bead3`), `θ` on the first bead then `θ` on the
second is a 3-diagram of two steps on disjoint windows of heights. Their interchanger
`(0, true)` is typed, its result is the other order, and its code is the contraction of the two
steps (K4's `contractBase`) with the contraction of the other order as its backward cone. The
4-diagram of one interchanger is well formed, and its cospan is read back as the interchanger,
not as a 4-event; the reverse cospan, on the other order, is read as `(0, false)`.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Internal.Contract
open K1EvalResolve3HTest

namespace K1EvalIchg4Test

/-- `θ` on the first bead, then on the second. -/
def X : Diag 3 :=
  Diag.mk beads ((ev3Code Bead3 (0, 0, 4)).toList ++ (ev3Code Bead3 (1, 1, 4)).toList)

/-- `θ` on the second bead, then on the first. -/
def X' : Diag 3 :=
  Diag.mk beads ((ev3Code Bead3 (1, 1, 4)).toList ++ (ev3Code Bead3 (0, 0, 4)).toList)

example : X.check Bead3.sig = .ok () := by decide +kernel
example : X'.check Bead3.sig = .ok () := by decide +kernel

/-- The heights of `beads`. -/
def H : List (List Event) := [[(0, 2)], [(1, 2)]]

/-- The word below `beads`. -/
def W : Word := (diagram% Bead3 (a a)).cospans

/-- `θ` at height `j` and letter `k`, as a step. -/
def θAt (j k : Nat) : MStep := ⟨[⟨j, 1, false, [.cell k 4 [0]]⟩], [⟨j, 1, true, [.cell k 4 [0]]⟩]⟩

/-- The steps of `X` and `X'`. -/
def L : List MStep := [θAt 0 0, θAt 1 1]
def L' : List MStep := [θAt 1 1, θAt 0 0]

example : resolve3H Bead3 0 0 W H (show DiagN (Diag 2) (Rew 2) from X).cospans = some L := by
  decide +kernel
example : resolve3H Bead3 0 0 W H (show DiagN (Diag 2) (Rew 2) from X').cospans = some L' := by
  decide +kernel

/-- The lower step is `θ` on the first bead; the upper is `θ` on the second, on its own height. -/
example : (Ichg4.mk 0 true).parts Bead3 H L = some (θAt 0 0, θAt 0 1) := by decide +kernel

/-- The interchanger is typed, and its result is the other order. -/
example : Ichg4OK Bead3 0 0 W H L ⟨0, true⟩ := by decide +kernel
example : (Ichg4.mk 0 true).apply Bead3 H L = L' := by decide +kernel

/-- The reverse interchanger, on the other order. -/
example : Ichg4OK Bead3 0 0 W H L' ⟨0, false⟩ := by decide +kernel
example : (Ichg4.mk 0 false).apply Bead3 H L' = L := by decide +kernel

/-- The code of the interchanger. -/
def C : Cospan (Rew 3) := ((Ichg4.mk 0 true).code Bead3 H L).get (by decide +kernel)

-- Its forward cone is K4's contraction of the two steps of `X`, and its backward cone the
-- contraction of the two steps of `X'`.
#guard (match contractBase Bead3.sig X 0 2 with
  | .ok w => w == (show Rew 3 from C.fwd) | .error _ => false)
#guard (match contractBase Bead3.sig X' 0 2 with
  | .ok w => w == (show Rew 3 from C.bwd) | .error _ => false)

/-- The 4-diagram of the interchanger is well formed. -/
example : (Diag.mk X [C] : Diag 4).check Bead3.sig = .ok () := by decide +kernel

/-- Its cospan is read as the interchanger, and not as a 4-event. -/
example : decodeIchg4 Bead3 0 0 W H L C = some ⟨0, true⟩ := by decide +kernel
example : decodeEv4 Bead3 C = none := by decide +kernel

/-- The reverse cospan, on the other order, is read as the reverse interchanger. -/
example : decodeIchg4 Bead3 0 0 W H L' ⟨C.bwd, C.fwd⟩ = some ⟨0, false⟩ := by decide +kernel

end K1EvalIchg4Test
