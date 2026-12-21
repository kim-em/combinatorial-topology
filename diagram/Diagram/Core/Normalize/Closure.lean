module

/-!
# Diagram.Core.Normalize.Closure — forward closure of a retained family

Lean/Std only.  Nodes are natural numbers `0 … n-1`; a family of nodes is a
`List Bool` of length `n` (the *marks*); `edges` lists forward actions `a ↦ b`.
`forwardClosure edges m` is the least family containing `m` and closed under the
edges.  Each round of `closeStep` marks every target of an edge from a marked
node; the loop stops at the first fixed point, and the number of unmarked nodes
is the fuel (a round that changes the marks marks at least one more node).

The specification (`m ≤ result`, closedness, leastness) is proved in
`Diagram.Theory.Normalize.Closure`.

This is PLAN §7.2 N2 "over a base close the retained family under the required
forward actions until fixed, using the number of unmarked pairs as fuel".
-/

@[expose] public section

namespace Diagram.Core.Normalize

/-- Read a mark, defaulting to unmarked out of range. -/
def mark (m : List Bool) (i : Nat) : Bool := m.getD i false

/-- One round: additionally mark every target of an edge from a marked node. -/
def closeStep (edges : List (Nat × Nat)) (m : List Bool) : List Bool :=
  m.mapIdx fun i b => b || edges.any fun e => e.2 == i && mark m e.1

/-- Iterate rounds until a fixed point, with explicit fuel. -/
def closeFuel (edges : List (Nat × Nat)) : Nat → List Bool → List Bool
  | 0, m => m
  | fuel + 1, m =>
    let m' := closeStep edges m
    if m' == m then m else closeFuel edges fuel m'

/-- The least family containing `m` and closed under `edges` (fuel: the number of
unmarked nodes). -/
def forwardClosure (edges : List (Nat × Nat)) (m : List Bool) : List Bool :=
  closeFuel edges (m.count false) m

end Diagram.Core.Normalize
