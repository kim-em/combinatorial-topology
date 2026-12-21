import Diagram
import FCT.Basic

/-!
# `diagram` + Tau Ceti on one Mathlib pin

Imports the Mathlib-only `diagram` library together with `FCT.Basic` (which imports Tau Ceti),
so the integration build fails if the two ever stop resolving to one Mathlib revision.

This file is not a Lean `module` only because `Diagram` is not one yet (see
`docs/Conventions.md` §2 and `scripts/module-system-pending.txt`). Once `Diagram` is a module,
add `module`, make the imports `public`, and remove this file from the pending list.
-/

namespace FCT

/-- A regular height of a length-`k` zigzag clamps to itself (Tau Ceti lemma, seen here
alongside `diagram`). -/
example (k : ℕ) (i : Fin (k + 1)) : Fin.clamp i k = i := clamp_regularHeight k i

end FCT
