import Diagram.Internal.Eval.MergeSort
import Tests.Internal.EvalCtrG

/-!
# The value of a merge cospan (K1-eval)

* **θ beside a bead.** The cospan of `genD` composed with the contraction of its singular slice
  (`Tests.Internal.EvalCtrG`) is a merge cospan: its forward and backward cones are merge cones,
  and it is typed (`MCospOK`), so it has a value in every Gray model (`Gens3.mergeVal`). The sort
  of the forward cone swaps the bead past `θ`'s source event.
* **Interleaved heights.** The associator of `Mon` on heights `0` and `2`, with a passive `m` on
  height `1`: the sort is valid and gathers the associator's two source events.
* **Sorts are derived**: both cones are disjoint, so their sorts are valid by
  `MergeG.sorts_of_disjoint`, with no computation of the sort.
* **A sort that is not valid**: it would move an event past one on its left.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EckmannHiltonTest K1EvalCtrTest K1EvalResolve3HTest K1EvalCtrGTest

namespace K1EvalMergeValTest

/-- `θ` (height `0`) beside the bead `α` (height `1`), forward and backward. -/
def mθ : MergeG := ⟨0, 2, false, [.cell 0 4 [0], .ev 1 2 1]⟩
def mθ' : MergeG := ⟨0, 2, true, [.cell 0 4 [0], .ev 1 2 1]⟩

/-- The source heights of the forward cone. -/
def hsθ : List (List Event) := (mθ.src Bead3).getD []

example : hsθ = [[(0, 2)], [(1, 2)]] := by decide +kernel

/-- The keyed flat source order, and its sort: the bead moves before `θ`'s source event. -/
example : mθ.srcK Bead3 = [((0, 2), 0), ((1, 2), 1)] := by decide +kernel
example : sortK Bead3 (mθ.srcK Bead3) = [((1, 2), 1), ((0, 2), 0)] := by decide +kernel

-- The code of the merge cospan is the contracted cospan of `genD`, in both legs.
#guard (mCode Bead3 mθ mθ').map (·.fwd) == mergedFwd
#guard (mCode Bead3 mθ mθ').map (·.bwd) == mergedBwd

/-- **The merge cospan is typed.** -/
theorem okθ : MCospOK Bead3 0 0 (diagram% Bead3 (a a)).cospans hsθ mθ mθ' := by decide +kernel

/-- Its value, in any Gray model. -/
noncomputable def valθ {B : Type} [Category B] [GrayCategory B] (G : Gens3 Bead3 B) :=
  G.mergeVal okθ rfl

/-! ## Interleaved heights -/

/-- The associator of `Mon` on heights `0` and `2`, a passive `m` on height `1`. -/
def mA : MergeG := ⟨0, 3, false, [.cell 0 4 [0, 2], .ev 3 2 1]⟩

example : mA.Sorts K1EvalMonTest.Mon := by decide +kernel

/-! ## Sorts from disjointness -/

example : mA.Sorts K1EvalMonTest.Mon := MergeG.sorts_of_disjoint (by decide +kernel)
example : mθ.Sorts Bead3 := MergeG.sorts_of_disjoint (by decide +kernel)
example : mθ'.Sorts Bead3 := MergeG.sorts_of_disjoint (by decide +kernel)

/-! ## A sort that is not valid -/

/-- The insertion moves `(1, 2)` past `(0, 2)`, which lies on its left. -/
example : ¬ SortOK Bead3 [((1, 2), 0), ((0, 2), 1)] := by decide +kernel

end K1EvalMergeValTest
