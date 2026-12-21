import Diagram.Typing.Decide
import Tests.Internal.EckmannHiltonNF

/-!
# Tests.Decide.Signature — deciding equivalence of internal diagrams (signature labels)

The Eckmann–Hilton signature `EH` of `Tests.Internal.EckmannHilton`: a point `x` and two
scalars `a b : id x ⇒ id x`.  Labels are the K2 label level `labLevel EH.sig`, whose table is
lawful (`labelLawful?`).  By kernel evaluation of the canonical codes:

* the Eckmann–Hilton endpoints `a ; b` and `b ; a` are **not** equivalent (no tower of
  coarsenings relates them: their normal forms differ);
* `a ; b` with an inserted weak unit (an identity cospan) **is** equivalent to `a ; b`.
-/

open Diagram.Core Diagram.Typing Diagram.Theory.Decide K1EckmannHiltonTest K1EckmannHiltonNFTest

namespace Tests.Decide.Signature

set_option maxRecDepth 100000

theorem lawfulEH : LabelLawful EH.sig := labelLawful?_sound (by decide +kernel)

example : codeEquiv? EH.sig 1 ab ba = false := by decide +kernel
example : codeEquiv? EH.sig 1 abPadded ab = true := by decide +kernel

/-- The decoded endpoints and the padded diagram, as valid dense 2-diagrams. -/
def vab : VDiag (labLevel EH.sig) 1 := (decV? EH.sig 1 ab).get (by decide +kernel)
def vba : VDiag (labLevel EH.sig) 1 := (decV? EH.sig 1 ba).get (by decide +kernel)
def vpad : VDiag (labLevel EH.sig) 1 := (decV? EH.sig 1 abPadded).get (by decide +kernel)

/-- **The Eckmann–Hilton endpoints are not equivalent.** -/
theorem not_equiv_ab_ba : ¬ Equivalent _ 1 vab vba :=
  not_equivalent_of_codeEquiv? EH.sig lawfulEH (Option.some_get _).symm (Option.some_get _).symm
    (by decide +kernel)

/-- **A weak-unit insertion is an equivalence.** -/
theorem equiv_pad_ab : Equivalent _ 1 vpad vab :=
  (codeEquiv?_iff EH.sig lawfulEH (Option.some_get _).symm (Option.some_get _).symm).1
    (by decide +kernel)

end Tests.Decide.Signature
