import Diagram.Widget -- editor only
import Diagram.Tactic.Internal
import Diagram.Tactic.Block

/-! Fixture of the internal editor's `smooth` offers (K4, K5): the editor offers `contract …
smooth` and `expand … smooth in …` only where smoothing changes the result.  Two weak units
contract and smooth to the identity, and a backward split inside a 3-diagram is smoothed. -/

open Diagram.Core Diagram.Internal

namespace Diagram.Tests.InternalSmooth

diagram_signature Sm where
  object x
  arrow a : x -> x

/-- Two weak units on the wire `a`. -/
def units : Diag 2 := Diag.mk (diagram% Sm (a)) [⟨Rew.id 1, Rew.id 1⟩, ⟨Rew.id 1, Rew.id 1⟩]

/-- The identity on `a`. -/
def idA : Diag 2 := Diag.identity (diagram% Sm (a))

/-- The two units contract, and the smoothing removes the redundant cospan. -/
def unitsSmooth : Cell Sm 3 units idA := by
  diagram? internal using Sm
    start units

diagram_signature Beads where
  object x
  arrow a b : x -> x
  cell α : a => a
  cell β : b => b

def beads : Diag 2 := diagram% Beads ((α b) ; (a β))

/-- `beads → side ← beads`, both legs the contraction of `beads`. -/
def twice : Diag 3 :=
  match Moves.contractStep Beads (Diag.identity beads) [] 0 2 with
  | .ok d => match Diag.cospans d with
    | [c] => Diag.mk beads [⟨c.fwd, c.fwd⟩]
    | _ => default
  | .error _ => default

/-- The identity on `beads`. -/
def idBeads : Diag 3 := Diag.identity beads

/-- The backward split inside `twice`, smoothed: the propagated cospan is redundant and is
removed. -/
def twiceSplit : Cell Beads 4 twice idBeads := by
  diagram? internal using Beads
    start twice

end Diagram.Tests.InternalSmooth
