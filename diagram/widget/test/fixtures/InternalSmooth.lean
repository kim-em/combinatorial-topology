import Diagram.Widget -- editor only
import Diagram.Tactic.Internal
import Diagram.Tactic.Block

/-! Fixture of the internal editor's `smooth` offers (K4, K5): the editor offers `contract …
smooth` and `expand … smooth in …` only where smoothing changes the result.  Two weak units
contract and smooth to the identity, a backward split inside a 3-diagram is smoothed, and two
weak units inside a singular slice contract and smooth through the path (`contract … smooth in s0`). -/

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

/-- Two weak units inserted into `a`. -/
def ins2 : Rew 2 := show List (Cone (Rew 1)) from
  [⟨0, { source := [], target := ⟨Rew.id 1, Rew.id 1⟩, reg := [Rew.id 1], sing := [] }⟩,
   ⟨0, { source := [], target := ⟨Rew.id 1, Rew.id 1⟩, reg := [Rew.id 1], sing := [] }⟩]

/-- `idA → units ← idA`: the units are a singular slice. -/
def unitsIn : Diag 3 := Diag.mk idA [⟨ins2, ins2⟩]

/-- The identity on `idA`. -/
def idIdA : Diag 3 := Diag.identity idA

/-- The units contract inside the slice `s0`, and the smoothing propagates out: the redundant
cospan is removed, and the target is the identity. -/
def unitsInSmooth : Cell Sm 4 unitsIn idIdA := by
  diagram? internal using Sm
    start unitsIn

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
