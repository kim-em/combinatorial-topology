import Diagram.Internal.Eval.CtrG
import Diagram.Internal.Contract
import Tests.Internal.EvalCtr
import Tests.Internal.EvalResolve3H
import Tests.Internal.EvalResolve3

/-!
# Merge cones of 3-diagrams (K1-eval)

* **Two events.** On the contractions of `Eval.Ctr`, the merge cone code is `Ctr.code`.
* **Pure contractions.** On three one-event heights, in several orders, and on a height of two
  events next to a height of one, the code is K4's `contractBase`.
* **Atomic 3-cones.** A single 3-cell is its atomic cone, shifted (`ev3Code`), in both legs.
* **A 3-cell beside an event.** Contracting the singular slice of a 3-cell applied beside a
  bead (K4's `contractIn`) gives the merge cone of the 3-cell and the passive bead.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Internal.Contract
open K1EckmannHiltonTest K1EvalCtrTest K1EvalResolve3HTest

namespace K1EvalCtrGTest

/-- The code of a merge cone as a 2-rewrite. -/
def code (P : CheckedPres) (m : MergeG) : Option (Rew 2) := (m.cone P).map fun k => Rew.mk [k]

/-! ## Two events -/

example : code EH (Ctr.toMergeG ⟨0, (0, 1), (0, 2), true⟩) = some (contract true) := by
  decide +kernel
example : code EH (Ctr.toMergeG ⟨0, (0, 1), (0, 2), false⟩) = some (contract false) := by
  decide +kernel

#guard ([⟨0, (0, 3), (1, 4), true⟩, ⟨0, (0, 3), (1, 4), false⟩, ⟨0, (0, 5), (2, 5), true⟩,
    ⟨0, (0, 5), (2, 5), false⟩, ⟨3, (1, 3), (2, 4), true⟩] : List Ctr).all fun c =>
  code Beads c.toMergeG == Ctr.code Beads c

/-! ## Pure contractions -/

/-- Three beads, left to right, and right to left. -/
def three : Diag 2 := diagram% Beads ((α b a) ; (a β a) ; (a b α))
def threeR : Diag 2 := diagram% Beads ((a b α) ; (a β a) ; (α b a))

#guard (contractBase Beads.sig three 0 3).toOption ==
  code Beads ⟨0, 3, false, [.ev 0 3 0, .ev 1 4 1, .ev 2 3 2]⟩
#guard (contractBase Beads.sig threeR 0 3).toOption ==
  code Beads ⟨0, 3, false, [.ev 0 3 2, .ev 1 4 1, .ev 2 3 0]⟩

/-- `γ` on `a b a b a b` three times: the source block of each is two letters, its target one. -/
def gamma3 : Diag 2 := diagram% Beads ((γ a b a b) ; (b γ a b) ; (b b γ))

#guard (contractBase Beads.sig gamma3 0 3).toOption ==
  code Beads ⟨0, 3, false, [.ev 0 5 0, .ev 2 5 1, .ev 4 5 2]⟩

-- Only the last two of three heights, at index `1`.
#guard (contractBase Beads.sig three 1 2).toOption ==
  code Beads ⟨1, 2, false, [.ev 1 4 0, .ev 2 3 1]⟩

/-- A height of two events (`α` and `β`) below a height of one (`α`). -/
def twoOne : Diag 2 :=
  Diag.mk (diagram% Beads (a b a)) ((heightsCode Beads [[(0, 3), (1, 4)], [(2, 3)]]).getD [])

example : twoOne.check Beads.sig = .ok () := by decide +kernel

#guard (contractBase Beads.sig twoOne 0 2).toOption ==
  code Beads ⟨0, 2, false, [.ev 0 3 0, .ev 1 4 0, .ev 2 3 1]⟩

/-- A height of one event between the two events of the height above it. -/
def oneTwo : Diag 2 :=
  Diag.mk (diagram% Beads (a b a)) ((heightsCode Beads [[(1, 4)], [(0, 3), (2, 3)]]).getD [])

#guard (contractBase Beads.sig oneTwo 0 2).toOption ==
  code Beads ⟨0, 2, false, [.ev 0 3 1, .ev 1 4 0, .ev 2 3 1]⟩

/-! ## Atomic 3-cones -/

/-- `θ` on the first bead of `beads`, and on the second. -/
example : (ev3Code Bead3 (0, 0, 4)).map (·.fwd) = code Bead3 ⟨0, 1, false, [.cell 0 4 [0]]⟩ := by
  decide +kernel
example : (ev3Code Bead3 (0, 0, 4)).map (·.bwd) = code Bead3 ⟨0, 1, true, [.cell 0 4 [0]]⟩ := by
  decide +kernel
example : (ev3Code Bead3 (1, 1, 4)).map (·.fwd) = code Bead3 ⟨1, 1, false, [.cell 1 4 [0]]⟩ := by
  decide +kernel

/-- The associator of `Mon`: a 3-cell with two source heights. -/
example : (ev3Code K1EvalMonTest.Mon (0, 0, 4)).map (·.fwd) =
    code K1EvalMonTest.Mon ⟨0, 2, false, [.cell 0 4 [0, 1]]⟩ := by decide +kernel

/-! ## A 3-cell beside an event -/

/-- `θ` on the first bead. -/
def genD : Diag 3 := Diag.mk beads (ev3Code Bead3 (0, 0, 4)).toList

example : genD.check Bead3.sig = .ok () := by decide +kernel

/-- The forward leg of `genD`, composed with the contraction of its singular slice. -/
def mergedFwd : Option (Rew 2) :=
  match (contractIn Bead3.sig 2 genD [.singular 0] 0 2).toOption with
  | some w =>
    match (show List (Cone (Rew 2)) from w) with
    | [k] => some k.body.target.fwd
    | _ => none
  | none => none

-- The merge cone of the 3-cell `θ` (height `0`) and the passive bead `α` (height `1`).
#guard mergedFwd == code Bead3 ⟨0, 2, false, [.cell 0 4 [0], .ev 1 2 1]⟩

/-- The backward leg of `genD`, composed with the same contraction. -/
def mergedBwd : Option (Rew 2) :=
  match (contractIn Bead3.sig 2 genD [.singular 0] 0 2).toOption with
  | some w =>
    match (show List (Cone (Rew 2)) from w) with
    | [k] => some k.body.target.bwd
    | _ => none
  | none => none

#guard mergedBwd == code Bead3 ⟨0, 2, true, [.cell 0 4 [0], .ev 1 2 1]⟩

/-! ## Disjointness -/

example : MergeG.Disjoint Beads ⟨0, 3, false, [.ev 0 3 0, .ev 1 4 1, .ev 2 3 2]⟩ := by
  decide +kernel
example : MergeG.Disjoint Bead3 ⟨0, 2, false, [.cell 0 4 [0], .ev 1 2 1]⟩ := by decide +kernel
/-- Overlapping blocks. -/
example : ¬ MergeG.Disjoint Beads ⟨0, 2, false, [.ev 0 3 0, .ev 0 4 1]⟩ := by decide +kernel
/-- A source height with no event. -/
example : ¬ MergeG.Disjoint Beads ⟨0, 3, false, [.ev 0 3 0, .ev 1 4 2]⟩ := by decide +kernel

/-! ## Canonical orders -/

/-- `θ` beside a bead: the bead (right) comes first, then `θ`'s source event. -/
example : (⟨0, 2, false, [.cell 0 4 [0], .ev 1 2 1]⟩ : MergeG).canon Bead3 = [(1, 2), (0, 2)] := by
  decide +kernel
example : (⟨0, 2, false, [.cell 0 4 [0], .ev 1 2 1]⟩ : MergeG).cells Bead3 = [(1, 0, 4)] := by
  decide +kernel

/-- The 3-cells are typed on the canonical order and end at `canon'`. -/
example : seq3OK Bead3 0 0 (diagram% Bead3 (a a)).cospans [(1, 2), (0, 2)] [(1, 0, 4)] ∧
    seq3Apply Bead3 [(1, 2), (0, 2)] [(1, 0, 4)] =
      (⟨0, 2, false, [.cell 0 4 [0], .ev 1 2 1]⟩ : MergeG).canon' Bead3 := by decide +kernel

/-- The associator beside a passive `m`: two 3-cells' worth of events, contiguous. -/
example : (⟨0, 3, false, [.cell 0 4 [0, 2], .ev 3 2 1]⟩ : MergeG).canon K1EvalMonTest.Mon =
    [(3, 2), (0, 2), (0, 2)] := by decide +kernel

end K1EvalCtrGTest
