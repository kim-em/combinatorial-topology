module

public import TauCeti.Order.Fin.Clamp
public import Diagram

/-!
# Integration smoke test

Proves that the `fct` package sees both `diagram` and a Tau Ceti module on one Mathlib pin.
`TauCeti.Order.Fin.Clamp` is chosen for its tiny import closure; replace it with real
dependencies as `FCT.Truss` grows.
-/

public section

namespace FCT

/-- Uses Tau Ceti's `Fin.clamp_val_self`: clamping a regular height `i : Fin (k + 1)` of a
length-`k` zigzag to `k` returns `i`. -/
theorem clamp_regularHeight (k : ℕ) (i : Fin (k + 1)) : Fin.clamp i k = i :=
  Fin.clamp_val_self i

end FCT
