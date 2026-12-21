module

public import Diagram.Core.Normalize.Closure
public import Diagram.Core.Normalize.Interval

/-!
# Diagram.Core.Normalize

Lean/Std-only normalisation code (PLAN §7.2 N2): forward closure of retained
families over a base, and the strict single-interval normal form of the top level
of a code.  Specifications and proofs: `Diagram.Theory.Normalize`.
-/

@[expose] public section
