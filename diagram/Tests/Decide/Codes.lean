import Diagram.Internal.NormalizeCheck
import Tests.Internal.EckmannHiltonNF

/-!
# Tests.Decide.Codes — `Equiv internal` and `Normal internal` on codes (`Diagram.Internal.Normalize`)

Certificates by one kernel evaluation each, on the Eckmann–Hilton signature `EH`, in dimensions
2 and 3, and the encoded normal forms `nfCode?`:

* `a ; b` with a weak unit is equivalent to `a ; b`, and not normal; `a ; b` and `b ; a` are not
  equivalent;
* the half braid with an identity cospan inserted is equivalent to the half braid, which is
  normal; the interchange contraction and the half braid are not equivalent;
* the encoded normal forms are the expected codes;
* the certificate of `normalize internal` by one normalisation (`of_nfCode?`), in dimension 3;
* the output of `normalize internal` is a checked code (`check_nfCode?`), in dimension 3.
-/

open Diagram.Core Diagram.Internal Diagram.Typing K1EckmannHiltonTest K1EckmannHiltonNFTest

namespace Tests.Decide.Codes

set_option maxRecDepth 100000

theorem equiv_pad : CodeEquiv EH 2 abPadded ab := CodeEquiv.of_check (by decide +kernel) (by decide +kernel)
example : ¬ CodeNormal EH 2 abPadded := CodeNormal.not_of_check (by decide +kernel) (by decide +kernel)
example : ¬ CodeEquiv EH 2 ab ba := CodeEquiv.not_of_check (by decide +kernel) (by decide +kernel)

/-- The half braid with an identity cospan between the contraction and the expansion. -/
def halfBraidPadded : Diag 3 :=
  Diag.mk ab [⟨contract true, Rew.id 2⟩, ⟨Rew.id 2, Rew.id 2⟩, ⟨Rew.id 2, contract false⟩]

example : CodeEquiv EH 3 halfBraidPadded halfBraid :=
  CodeEquiv.of_check (by decide +kernel) (by decide +kernel)
example : CodeNormal EH 3 halfBraid := CodeNormal.of_check (by decide +kernel) (by decide +kernel)
example : ¬ CodeEquiv EH 3 interchange halfBraid :=
  CodeEquiv.not_of_check (by decide +kernel) (by decide +kernel)

/-! ## Encoded normal forms -/

example : nfCode? EH.sig 2 abPadded = some ab := by decide +kernel
example : nfCode? EH.sig 2 ab = some ab := by decide +kernel
example : nfCode? EH.sig 3 halfBraidPadded = some halfBraid := by decide +kernel

/-! ## The certificate by one normalisation -/

example : CodeEquiv EH 3 halfBraidPadded halfBraid ∧ CodeNormal EH 3 halfBraid :=
  of_nfCode? (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The encoded normal form is checked -/

example : halfBraid.check EH.sig = .ok () :=
  check_nfCode? (P := EH) (d := halfBraidPadded) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- info: 'Diagram.Internal.check_nfCode?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_nfCode?

/-- info: 'Diagram.Internal.nfCode?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nfCode?_spec

/-- info: 'Tests.Decide.Codes.equiv_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms equiv_pad

end Tests.Decide.Codes
