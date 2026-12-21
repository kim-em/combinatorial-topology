import Diagram.Typing.Typed
import Tests.Internal.EckmannHilton

/-!
# Eckmann–Hilton: normal forms and typing of the endpoints (M3)

`Tests/Internal/EckmannHilton.lean` builds the half braid `a ; b ⇛ b ; a` of two scalars
`a b : id x ⇒ id x` as a checked free 3-cell (`halfBraidCell`).  Here N3's absolute
normaliser over the label level of `EH` (`Diagram.Typing.nf`, frames and orientations
included) certifies the endpoints, all checked by the kernel:

* the label table of `EH` is lawful, so the normaliser is correct over it;
* both endpoints, the intermediate side-by-side diagram and the 3-cell itself are their
  own normal forms (`isNF`);
* the endpoints have distinct normal forms, so the 3-cell is not an identity up to
  normalisation;
* a presentation of `a ; b` padded with an identity cospan normalises to `a ; b`;
* every point of the endpoints and of the 3-cell is locally typed (`LocalTyped`, Dorn Ch. 8).
-/

open Diagram.Internal Diagram.Typing Diagram.Core K1EckmannHiltonTest

namespace K1EckmannHiltonNFTest

set_option maxRecDepth 100000

/-- The absolute normal form of the decoded code, if it decodes. -/
def nfOf (n : Nat) (d : Diag n) : Option (LL EH.sig n).Obj := (decD EH.sig n d).map (nf EH.sig n)

/-- `d` decodes and is its own absolute normal form. -/
def isNF (n : Nat) (d : Diag n) : Bool :=
  match decD EH.sig n d with
  | some X => (eqOps EH.sig n).eqO (nf EH.sig n X) X
  | none => false

/-- `d` and `e` decode to diagrams with equal normal forms. -/
def sameNF (n : Nat) (d e : Diag n) : Bool :=
  match nfOf n d, nfOf n e with
  | some X, some Y => (eqOps EH.sig n).eqO X Y
  | _, _ => false

/-! The same Booleans, evaluated with the kernel-friendly decoder, normaliser and equality
(`decDF_eq`, `nfF_eq`, `eqOpsF_eq`). -/

def isNFF (n : Nat) (d : Diag n) : Bool :=
  match decDF EH.sig n d with
  | some X => (eqOpsF EH.sig n).eqO (nfF EH.sig n X) X
  | none => false

def sameNFF (n : Nat) (d e : Diag n) : Bool :=
  match (decDF EH.sig n d).map (nfF EH.sig n), (decDF EH.sig n e).map (nfF EH.sig n) with
  | some X, some Y => (eqOpsF EH.sig n).eqO X Y
  | _, _ => false

theorem isNF_eq (n : Nat) (d : Diag n) : isNF n d = isNFF n d := by
  simp only [isNF, isNFF, decDF_eq, nfF_eq, eqOpsF_eq]

theorem sameNF_eq (n : Nat) (d e : Diag n) : sameNF n d e = sameNFF n d e := by
  simp only [sameNF, sameNFF, nfOf, decDF_eq, nfF_eq, eqOpsF_eq]

example : labelLawful? EH.sig = true := by decide +kernel

/-! ## Endpoints and the intermediate diagram are normal -/

example : isNF 2 ab = true := (isNF_eq _ _).trans (by decide +kernel)
example : isNF 2 ba = true := (isNF_eq _ _).trans (by decide +kernel)
example : isNF 2 side = true := (isNF_eq _ _).trans (by decide +kernel)
example : isNF 3 halfBraid = true := (isNF_eq _ _).trans (by decide +kernel)

/-- The endpoints are different normal forms. -/
example : sameNF 2 ab ba = false := (sameNF_eq _ _ _).trans (by decide +kernel)

/-- `a ; b` with an identity cospan between the scalars: checked, not normal, and its
normal form is that of `a ; b`. -/
def abPadded : Diag 2 := Diag.mk idx [ca, ⟨Rew.id 1, Rew.id 1⟩, cb]

example : isOk (abPadded.check EH.sig) = true := by decide +kernel
example : isNF 2 abPadded = false := (isNF_eq _ _).trans (by decide +kernel)
example : sameNF 2 abPadded ab = true := (sameNF_eq _ _ _).trans (by decide +kernel)

/-! ## Local typing (Dorn Ch. 8) -/

example : LocalTyped EH 2 ab := by decide +kernel
example : LocalTyped EH 2 ba := by decide +kernel
example : LocalTyped EH 2 side := by decide +kernel
example : LocalTyped EH 3 halfBraid := by decide +kernel

end K1EckmannHiltonNFTest
