module

public import Diagram.Typing.Typed

/-!
# Diagram.Typing.RegMin — regular points of regular slices are 0-cells

A dense 2-diagram satisfies `RegMinD` when every regular point of every regular slice is
labelled by a generator of dimension `0`. A 2-code satisfies `RegMin` when its decoding does.
`regMinB` decides `RegMin`.

Normal forms of checked 2-codes with this property have no weak unit in any slice. Without it
that fails: a checked 2-code can be its own normal form and still contain a weak unit
(`Tests/Internal/EvalRegMin.lean`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape

variable {sig : Signature}

/-- Every regular point of every regular slice of a dense 2-diagram is a 0-cell. -/
def RegMinD (X : Zigzag (LL sig 1)) : Prop :=
  ∀ (i : Fin (X.len + 1)) (h : Fin ((X.reg i).len + 1)), ((X.reg i).reg h).gen.dim = 0

instance instDecRegMinD (X : Zigzag (LL sig 1)) : Decidable (RegMinD X) := by
  unfold RegMinD; infer_instance

variable (sig) in
/-- A 2-code satisfies `RegMin` when its decoding satisfies `RegMinD`. -/
def RegMin (d : Diag 2) : Prop := ∀ X, decD sig 2 d = some X → RegMinD X

variable (sig) in
/-- The decision procedure for `RegMin`. -/
def regMinB (d : Diag 2) : Bool :=
  match decD sig 2 d with
  | some X => @decide (RegMinD (sig := sig) X) (instDecRegMinD X)
  | none => true

theorem regMinB_iff (d : Diag 2) : regMinB sig d = true ↔ RegMin sig d := by
  unfold regMinB RegMin
  rcases h : decD sig 2 d with _ | X
  · simp
  · simp

instance (d : Diag 2) : Decidable (RegMin sig d) := decidable_of_iff _ (regMinB_iff d)

end Diagram.Typing
