import Diagram.Internal.Eval
import Diagram.Tactic.Internal

/-!
# N4 equivalence and evaluation (K1-eval)

On checked codes with no weak unit in any slice and no identity level, N4 equivalence is
equality of codes (`eq_of_equivalent`), so it implies equal evaluation
(`evalCellH_eq_of_equivalent`). The converse fails. The two sides of the interchanger on
`f f f f` have equal values in every strict 2-category (`K1EvalInterchangeTest.swap`), but
they are not `Equivalent`: their canonical codes differ (`codeEquiv?`, kernel `decide`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Typing Diagram.Theory.Decide

namespace K1EvalNormalTest

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

/-- `m` on the first pair, then on the second. -/
def left : Diag 2 := diagram% Mag ((m f f) ; (f m))
/-- `m` on the last pair, then on the first. -/
def right : Diag 2 := diagram% Mag ((f f m) ; (m f))

example : left.check Mag.sig = .ok () := by decide +kernel
example : right.check Mag.sig = .ok () := by decide +kernel
example : unitFree Mag.sig left = true ∧ levelFree left = true := by decide +kernel
example : unitFree Mag.sig right = true ∧ levelFree right = true := by decide +kernel

theorem lawful : LabelLawful Mag.sig := labelLawful?_sound (by decide +kernel)

/-- **The interchanger is not an N4 equivalence.** -/
theorem interchange_not_equivalent {X Y : VDiag (labLevel Mag.sig) 1}
    (hX : decV? Mag.sig 1 left = some X) (hY : decV? Mag.sig 1 right = some Y) :
    ¬ Equivalent _ 1 X Y :=
  not_equivalent_of_codeEquiv? Mag.sig lawful hX hY (by decide +kernel)

/-- An identity level is excluded by `levelFree`. -/
example : levelFree (Diag.mk (diagram% Mag (f f)) (Mag.m.cospans ++ [⟨Rew.mk [], Rew.mk []⟩]) :
    Diag 2) = false := by decide +kernel

end K1EvalNormalTest
