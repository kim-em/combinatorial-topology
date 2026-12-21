module

public import Diagram.Core.Code

/-!
# Diagram.Core.Normalize.Interval — strict normal form of the top level of a code

Lean/Std only.  In the sparse code a cospan whose two legs are identity rewrites
has its singular slice equal to both adjacent regular slices, so it is a
**trivially labelled singular** of the top interval (`Diagram.Theory.Normalize.
Interval.Triv`).  The strict normal form of a single interval retains exactly the
other cospans (PLAN §7.2 N2, single interval).  For the top level of a
`Diag (n+1)` this is `dropTrivialCospans`; the retained mask is `retainedMask`.

Only the top interval is normalised: the slices below are untouched.  A cone
with an identity body is not an identity in the *sparse* representation (the
canonical sparse form has none; see `Diagram.Core.Code.isIdBody`), so this
function is meant for canonical codes.
-/

@[expose] public section

namespace Diagram.Core.Normalize

open Diagram.Core

/-- Is a rewrite the identity code? -/
def isIdRew : (n : Nat) → Rew n → Bool
  | 0, r => match (show Rew0 from r) with
    | .id => true
    | .step .. => false
  | _ + 1, r => (show List (Cone _) from r).isEmpty

/-- Is a cospan trivially labelled (both legs identities)? -/
def isTrivialCospan {n : Nat} (c : Cospan (Rew n)) : Bool := isIdRew n c.fwd && isIdRew n c.bwd

/-- The retained singulars of the top interval: the nontrivial cospans. -/
def retainedMask {n : Nat} (d : Diag (n + 1)) : List Bool :=
  (show DiagN (Diag n) (Rew n) from d).cospans.map fun c => !isTrivialCospan c

/-- Strict single-interval normal form of the top level: drop the trivial cospans. -/
def dropTrivialCospans {n : Nat} (d : Diag (n + 1)) : Diag (n + 1) :=
  let d' : DiagN (Diag n) (Rew n) := d
  Diag.mk d'.source (d'.cospans.filter fun c => !isTrivialCospan c)

theorem dropTrivialCospans_idem {n : Nat} (d : Diag (n + 1)) :
    dropTrivialCospans (dropTrivialCospans d) = dropTrivialCospans d := by
  simp only [dropTrivialCospans, Diag.mk, List.filter_filter, Bool.and_self]
  rfl

/-- The weak unit normalises to the identity. -/
theorem dropTrivialCospans_weakUnit {n : Nat} (d : Diag n) :
    dropTrivialCospans (Diag.weakUnit d) = Diag.identity d := by
  cases n <;> rfl

end Diagram.Core.Normalize
