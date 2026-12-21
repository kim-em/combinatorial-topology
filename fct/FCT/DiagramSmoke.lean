module

public import Diagram
public import FCT.Basic

/-!
# `diagram` + Tau Ceti on one Mathlib pin

Imports the Mathlib-only `diagram` library together with `FCT.Basic` (which imports Tau Ceti),
so the integration build fails if the two ever stop resolving to one Mathlib revision.
-/

@[expose] public section

namespace FCT

/-- A regular height of a length-`k` zigzag clamps to itself (Tau Ceti lemma, seen here
alongside `diagram`). -/
example (k : ℕ) (i : Fin (k + 1)) : Fin.clamp i k = i := clamp_regularHeight k i

end FCT
