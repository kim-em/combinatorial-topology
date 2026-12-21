import Diagram.Collapse.Check
import Diagram.Tactic.Internal

/-! # K3 gate (iii): the reverse implication, bounded search

Gate (iii) asks for `LocalTyped → hcCheck` (H rejects only ill-typed diagrams, so a rejection
by the filter is a sound refutation) and for a complexity gain.  PLAN requires a bounded
counterexample search first.

`scripts/k3-search.py` enumerates the composite 2-cells of K1's monoid with at most three layers
of at most three atoms from `f`, `m`, `e` and widths at most three (2569 expressions, 2548
elaborate), plus the associator and four degenerate diagrams.  On every one the K0 check,
`hcCheck` and `checkLocal` all return `true`: no counterexample to (iii), and none to (ii) either.
Timings and the remaining open obligations are in `docs-notes/K3-collapse.md` §5.

This file re-checks a sample in the kernel. -/

open Diagram.Internal Diagram.Typing Diagram.Core Diagram.Collapse

namespace K3ReverseTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

set_option maxRecDepth 100000

/-- Both checks accept. -/
def both {n : Nat} (d : Diag n) : Bool := hcCheck Mon n d && checkLocal Mon n d

example : both (diagram% Mon ((e f) ; m)) = true := by decide +kernel
example : both (diagram% Mon ((f e) ; m)) = true := by decide +kernel
example : both (diagram% Mon ((e e) ; m)) = true := by decide +kernel
example : both (diagram% Mon ((m f) ; m)) = true := by decide +kernel
example : both (diagram% Mon ((f m) ; m)) = true := by decide +kernel
example : both (diagram% Mon ((e m) ; m)) = true := by decide +kernel
example : both (diagram% Mon (m e)) = true := by decide +kernel
example : both (diagram% Mon (e f e)) = true := by decide +kernel
example : both (Diag.weakUnit Mon.f) = true := by decide +kernel
example : both (Diag.identity Mon.m) = true := by decide +kernel

end K3ReverseTest
