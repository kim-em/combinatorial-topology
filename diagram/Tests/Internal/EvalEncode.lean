import Diagram.Internal.Eval
import Diagram.Tactic.Internal

/-!
# Encoding dense diagrams as codes (K1-eval)

`enc1` and `encM1` go back from the decoded dense form of a code. On valid zigzags and
valid globular maps, decoding inverts them (`decD_enc1`, `decR_encM1`, `decD_enc2`). On the canonical codes
below the other round trip holds as well (kernel `decide`): encoding the decoded word `f f f`
gives the word back, encoding the decoded first leg of `(m f) ; m` gives the leg back, and
encoding the decoded 2-code gives the 2-code back.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Typing

namespace K1EvalEncodeTest

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

/-- The word `f f f`. -/
def w : Diag 1 := diagram% Mag (f f f)

/-- `m` on the first pair, then `m` again. -/
def d : Diag 2 := diagram% Mag ((m f) ; m)

example : (decD Mag.sig 1 w).map enc1 = some w := by decide +kernel

example : d.src = w := by decide +kernel

/-- The first forward leg of `d`, out of `w`. -/
def r : Rew 1 := (show DiagN (Diag 1) (Rew 1) from d).cospans[0]!.fwd

example : ((decR Mag.sig 1 w r).map (encM1 (sig := Mag.sig)) : Option (List (Cone Rew0))) =
    some (show List (Cone Rew0) from r) := by
  decide +kernel

/-- The other round trip on the 2-code `d`. -/
example : (decD Mag.sig 2 d).map enc2 = some d := by decide +kernel

end K1EvalEncodeTest
