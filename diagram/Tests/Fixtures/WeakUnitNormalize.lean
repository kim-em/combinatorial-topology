import Diagram.Tactic.Internal

/-!
# Fixture `weak-unit-normalize`: Lean side

The data recorded in `Fixtures/examples/weak-unit-normalize.json`: two scalars `a b : id x ⇒ id x`
and the 2-diagram `a ; 1 ; b`, the composite `a ; b` with a weak unit (an identity cospan)
between the scalars.  Profile `internal` (`docs/Syntax.md`, "`normalize <profile>` and
`decide`"):

* `padded_not_normal`: `a ; 1 ; b` is not `Normal internal`;
* `padded_equiv`: it is `Equiv internal` to `a ; b`, and `normal_ab`: `a ; b` is normal;
* `not_equiv_ab_ba`: `a ; b` and `b ; a` are not equivalent (they are related by a 3-cell, the
  half braid, which is relation `Cell`, not `Equiv`);
* `padded_cell`: the identity 3-cell on `a ; b`, built from `a ; 1 ; b` by `normalize internal`.

Not a `module`: `diagram_signature` elaborates kernel checks against the presentation's
definitions, as in `Tests/Internal`.
-/

namespace Diagram.Fixtures.WeakUnitNormalize

open Diagram.Core Diagram.Internal

diagram_signature EHF where
  object x
  cell a b : id x => id x

/-- `a ; b`. -/
def ab : Diag 2 := diagram% EHF (a ; b)

/-- `b ; a`. -/
def ba : Diag 2 := diagram% EHF (b ; a)

/-- The fixture's diagram `a ; 1 ; b`: the cospans of `a ; b` with an identity cospan between. -/
def abPadded : Diag 2 :=
  Diag.mk (diagram% EHF (id x)) ((Diag.cospans ab).take 1 ++ [⟨Rew.id 1, Rew.id 1⟩] ++
    (Diag.cospans ab).drop 1)

theorem padded_wellFormed : isOk (abPadded.check EHF.sig) = true := by decide

theorem padded_not_normal : ¬ CodeNormal EHF 2 abPadded := by
  diagram internal using EHF
    decide

theorem normal_ab : CodeNormal EHF 2 ab := by
  diagram internal using EHF
    decide

theorem padded_equiv : CodeEquiv EHF 2 abPadded ab := by
  diagram internal using EHF
    decide

theorem not_equiv_ab_ba : ¬ CodeEquiv EHF 2 ab ba := by
  diagram internal using EHF
    decide

/-- The normal form of the identity 3-cell on `a ; 1 ; b` is the identity on `a ; b`. -/
def padded_cell : Cell EHF 3 ab ab := by
  diagram internal using EHF
    start abPadded
    normalize internal
    finish ab

/-! The expected failures; each leaves the goal unchanged. -/

/--
error: diagram [decide/refuted]: the two diagrams are not equivalent: their normal forms are
  a 2-diagram of height 2
and
  a 2-diagram of height 2
-/
#guard_msgs in
example : CodeEquiv EHF 2 ab ba := by
  diagram internal using EHF
    decide

/-- error: diagram [unsupported/profile]: `monoidal` is a conventional profile; an internal block normalizes with `normalize internal` -/
#guard_msgs in
example : Cell EHF 3 ab ab := by
  diagram internal using EHF
    start abPadded
    normalize monoidal
    finish ab

/-- error: diagram [unsupported/decide]: `decide` closes a goal `CodeEquiv P k d e` or `CodeNormal P k d`; to build a cell up to normal form use `normalize internal` and `finish t` -/
#guard_msgs in
example : Cell EHF 3 ab ab := by
  diagram internal using EHF
    start abPadded
    decide

end Diagram.Fixtures.WeakUnitNormalize
