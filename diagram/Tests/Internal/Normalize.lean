import Diagram.Tactic.Internal
import Tests.Internal.Moves
import Tests.Internal.EckmannHiltonNF

/-!
# `normalize internal` and `decide` in internal blocks (PLAN §7.2 N4, §8.2 C3)

The profile `internal`: N4's equivalence of dense diagrams over the label level
(`Diagram.Internal.CodeEquiv`), decided by kernel evaluation of the normal forms.

* **`decide`** closes `CodeEquiv P k d e`, `CodeNormal P k d` and their negations, in
  dimensions 2 and 3: the Eckmann–Hilton endpoints `a ; b` and `b ; a` are not equivalent; a weak
  unit inserted in `a ; b`, or an identity cospan inserted in the half braid, is an equivalence;
  the interchange contraction and the half braid are different 3-cells.
* **`normalize internal`** replaces the current cell by its normal form, with a kernel-checked
  certificate (`Normal internal` and `Equiv internal` to the cell before the step).  On the two
  homotopy-rs smoothing examples of `Tests/Internal/Moves.lean` it agrees with smoothing: the two
  weak units normalise to the identity, and the weak point next to the bead is removed.
* **Errors**: a refuted `decide` (`decide/refuted`), a conventional profile in an internal block
  and an unknown profile (`unsupported/profile`), `decide` in a cell block and other steps in a
  `decide` block (`unsupported/decide`, `unsupported/step`).
-/

open Diagram.Core Diagram.Internal Diagram.Typing

set_option maxRecDepth 100000

namespace Tests.Internal.Normalize

open K1EckmannHiltonTest K1EckmannHiltonNFTest

/-! ## `decide`, dimension 2 -/

/-- The Eckmann–Hilton endpoints are different normal forms: no tower of coarsenings relates
them (they are related by a 3-cell, the half braid, not by `Equiv internal`). -/
example : ¬ CodeEquiv EH 2 ab ba := by
  diagram internal using EH
    decide

/-- An inserted weak unit is an equivalence. -/
example : CodeEquiv EH 2 abPadded ab := by
  diagram internal using EH
    decide

example : CodeNormal EH 2 ab := by
  diagram internal using EH
    decide

example : ¬ CodeNormal EH 2 abPadded := by
  diagram internal using EH
    decide

/-! ## `decide`, dimension 3 -/

/-- The half braid with an identity cospan between the contraction and the expansion. -/
def halfBraidPadded : Diag 3 :=
  Diag.mk ab [⟨contract true, Rew.id 2⟩, ⟨Rew.id 2, Rew.id 2⟩, ⟨Rew.id 2, contract false⟩]

example : isOk (halfBraidPadded.check EH.sig) = true := by decide

example : CodeEquiv EH 3 halfBraidPadded halfBraid := by
  diagram internal using EH
    decide

example : CodeNormal EH 3 halfBraid := by
  diagram internal using EH
    decide

/-- Different targets, so different 3-cells. -/
example : ¬ CodeEquiv EH 3 interchange halfBraid := by
  diagram internal using EH
    decide

/-! ## `normalize internal` -/

/-- The padded half braid, normalised in a block: the certificate is added as an auxiliary
theorem, and the cell is the identity on the half braid. -/
example : Cell EH 4 halfBraid halfBraid := by
  diagram internal using EH
    start halfBraidPadded
    normalize internal
    finish halfBraid

open MovesTest in
/-- Two weak units on the wire `a` normalise to the identity, as `contract … smooth` gives. -/
example : nfCode? Sm.sig 2 units = some (Diag.identity (diagram% Sm (a))) := by decide +kernel

open MovesTest in
/-- The weak point next to the bead is removed, as cone-wise smoothing does. -/
example : nfCode? Sm.sig 2 pointBead = some aβ := by decide +kernel

open MovesTest in
/-- The unsmoothed contraction `units ⇛ weak unit` is, up to `Equiv internal`, the identity on
`a`: both ends normalise to `a` and so does the move. -/
example : nfCode? Sm.sig 3 unitsPlain.code =
    some (Diag.identity (Diag.identity (diagram% Sm (a)))) := by decide +kernel

open MovesTest in
/-- Starting from the weak point, `normalize internal` lets the block finish on `a β`. -/
example : Cell Sm 3 aβ aβ := by
  diagram internal using Sm
    start pointBead
    normalize internal
    finish aβ

/-- A normal cell is unchanged (only `Normal internal` is certified). -/
example : Cell EH 3 ab ba := by
  diagram internal using EH
    start ab
    contract at target s0 2 bias higher
    normalize internal
    expand at target s0 s0 backward
    finish ba

/-! ## Errors -/

/--
error: diagram [decide/refuted]: the two diagrams are not equivalent: their normal forms are
  a 2-diagram of height 2
and
  a 2-diagram of height 2
-/
#guard_msgs in
example : CodeEquiv EH 2 ab ba := by
  diagram internal using EH
    decide

/-- error: diagram [decide/refuted]: the diagram is normal -/
#guard_msgs in
example : ¬ CodeNormal EH 2 ab := by
  diagram internal using EH
    decide

/-- error: diagram [unsupported/profile]: `monoidal` is a conventional profile; an internal block normalizes with `normalize internal` -/
#guard_msgs in
example : Cell EH 3 ab ab := by
  diagram internal using EH
    start ab
    normalize monoidal
    finish ab

/-- error: diagram [unsupported/profile]: `strict` is not a normalization profile; internal mode has: internal -/
#guard_msgs in
example : Cell EH 3 ab ab := by
  diagram internal using EH
    start ab
    normalize strict
    finish ab

/-- error: diagram [unsupported/decide]: `decide` closes a goal `CodeEquiv P k d e` or `CodeNormal P k d`; to build a cell up to normal form use `normalize internal` and `finish t` -/
#guard_msgs in
example : Cell EH 3 ab ab := by
  diagram internal using EH
    start ab
    decide

/-- error: diagram [unsupported/step]: a `CodeEquiv` goal is closed by `decide` alone -/
#guard_msgs in
example : CodeEquiv EH 2 ab ab := by
  diagram internal using EH
    start ab

/-- error: diagram [decode/version]: `normalize` before `start` -/
#guard_msgs in
example : Cell EH 3 ab ab := by
  diagram internal using EH
    normalize internal
    finish ab

/-! ## Axioms -/

/-- The certificate theorem behind `decide` uses the standard axioms only. -/
theorem eh_not_equiv : ¬ CodeEquiv EH 2 ab ba := by
  diagram internal using EH
    decide

/-- info: 'Tests.Internal.Normalize.eh_not_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eh_not_equiv

end Tests.Internal.Normalize
