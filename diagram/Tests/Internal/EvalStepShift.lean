import Diagram.Internal.Eval.StepShift
import Diagram.Internal.Eval.IchgWhisk
import Tests.Internal.EvalMergeSeg

/-!
# Cospan steps shifted into a larger 3-diagram (K1-eval, `n = 4`)

The two-cone step `s4` on four beads (`Tests.Internal.EvalMergeSeg`), shifted by two heights and
three letters: its cones satisfy `OffsOK`, their source heights and keyed source orders are the
shifted ones (`MergeG.src_shift`, `MergeG.srcK_shift`), they still sort (`MergeG.Sorts.shift`),
and the kept cone is the shifted kept cone (`MergeG.keep_shift`). The interchanger whiskered by
1-cells (`Eval.IchgWhisk`) is exercised through its statement only.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EvalCtrTest K1EvalMergeSegTest

namespace K1EvalStepShiftTest

/-- The first forward cone of `s4`. -/
def m₀ : MergeG := ⟨0, 2, false, [.ev 0 3 0, .ev 1 4 1]⟩

theorem hoff : m₀.OffsOK Beads := by decide +kernel

example : (m₀.shift 2 3).src Beads = (m₀.src Beads).map (shiftH 3) := MergeG.src_shift Beads hoff 2 3
example : (m₀.shift 2 3).src Beads = some [[(3, 3)], [(4, 4)]] := by decide +kernel
example : (m₀.shift 2 3).srcK Beads = (m₀.srcK Beads).map (shiftKE 3) :=
  MergeG.srcK_shift Beads hoff 2 3

theorem hsorts : m₀.Sorts Beads := by decide +kernel

example : (m₀.shift 2 3).Sorts Beads := hsorts.shift Beads 3 hoff 2

example : (m₀.shift 2 3).keep 3 false = (m₀.keep 1 false).shift 2 3 := MergeG.keep_shift 2 3 1 _ _

end K1EvalStepShiftTest
