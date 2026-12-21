import Diagram.Internal.Eval.MergeSeg
import Tests.Internal.EvalMergeVal

/-!
# Cospans with several merge cones per leg (K1-eval)

* **One cone in each leg.** `θ` beside a bead (`Tests.Internal.EvalMergeVal`) as a step.
* **A keep leg.** The Eckmann–Hilton contraction `a ; b ⇛ side` is one forward cone, kept by the
  backward leg; the half braid is that step, then a backward cone kept by the forward leg.
* **Two cones in a leg.** On four beads, the forward leg contracts heights `0, 1` and `2, 3`; the
  backward leg expands the first merged height into the other order and keeps the second.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EckmannHiltonTest K1EvalCtrTest K1EvalResolve3HTest K1EvalCtrGTest K1EvalMergeValTest

namespace K1EvalMergeSegTest

/-! ## One cone in each leg -/

def sθ : MStep := ⟨[mθ], [mθ']⟩

example : sθ.segs = [(mθ, mθ')] := by decide +kernel
example : sθ.code Bead3 = mCode Bead3 mθ mθ' := MStep.code_single _ _ _
example : sθ.OK Bead3 0 0 (diagram% Bead3 (a a)).cospans hsθ := by decide +kernel

/-! ## A keep leg -/

/-- The contraction of `a ; b`, and the expansion into `b ; a`. -/
def sC : MStep := ⟨[cab.toMergeG], []⟩
def sE : MStep := ⟨[], [{ (Ctr.toMergeG ⟨0, (0, 1), (0, 2), false⟩) with back := true }]⟩

example : sC.code EH = some ⟨contract true, Rew.id 2⟩ := by decide +kernel
example : sE.code EH = some ⟨Rew.id 2, contract false⟩ := by decide +kernel

theorem okC : sC.OK EH 0 0 [] [[(0, 1)], [(0, 2)]] := by decide +kernel
example : sC.next EH [[(0, 1)], [(0, 2)]] = [[(0, 1), (0, 2)]] := by decide +kernel
example : sE.OK EH 0 0 [] [[(0, 1), (0, 2)]] := by decide +kernel
example : sE.next EH [[(0, 1), (0, 2)]] = [[(0, 2)], [(0, 1)]] := by decide +kernel

/-- Its value, in any Gray model. -/
noncomputable def valC {B : Type} [Category B] [GrayCategory B] (G : Gens3 EH B) :=
  G.mstepVal sC okC rfl

/-! ## Two cones in a leg -/

def hs4 : List (List Event) := [[(0, 3)], [(1, 4)], [(2, 3)], [(3, 4)]]

def s4 : MStep :=
  ⟨[⟨0, 2, false, [.ev 0 3 0, .ev 1 4 1]⟩, ⟨2, 2, false, [.ev 2 3 0, .ev 3 4 1]⟩],
    [⟨0, 2, true, [.ev 0 3 1, .ev 1 4 0]⟩]⟩

/-- The second forward cone is at singular height `1`, which the backward leg keeps, at its
position `1` in the regular slice above. -/
example : s4.segs.map (fun p => (p.1.j, p.2.j, p.2.n)) = [(2, 0, 1), (0, 0, 2)] := by
  decide +kernel

example : s4.OK Beads 0 0 (diagram% Beads (a b a b)).cospans hs4 := by decide +kernel
example : s4.next Beads hs4 = [[(1, 4)], [(0, 3)], [(2, 3), (3, 4)]] := by decide +kernel

end K1EvalMergeSegTest
