import Diagram.Widget -- editor only
import Diagram.Tactic.Internal
import Diagram.Tactic.Block

/-! Fixture of the internal editor's homotopy moves (K4, K5): contractions and expansions
picked in the viewer of the internal editor marker, at the target and at the source, with a
bias where the unbiased contraction is refused. -/

open Diagram.Core Diagram.Internal

namespace Diagram.Tests.InternalMoves

diagram_signature Beads where
  object x
  arrow a b : x -> x
  cell α : a => a
  cell β : b => b

/-- `α` then `β`, and `β` then `α`. -/
def beads : Diag 2 := diagram% Beads ((α b) ; (a β))
def beads' : Diag 2 := diagram% Beads ((a β) ; (α b))

/-- The interchange, picked at the target: contract, then split with `α` moved later. -/
def interchange : Cell Beads 3 beads beads' := by
  diagram? internal using Beads
    start beads

diagram_signature Sc where
  object x
  cell φ ψ : id x => id x

def phiPsi : Diag 2 := diagram% Sc (φ ; ψ)
def psiPhi : Diag 2 := diagram% Sc (ψ ; φ)

/-- Two scalars swapped from the source end: the unbiased contraction is refused, so the
editor offers it with a bias. -/
def swapSrc : Cell Sc 3 psiPhi phiPsi := by
  diagram? internal using Sc
    start phiPsi

end Diagram.Tests.InternalMoves
