module

public import Diagram.Typing.ColWin

/-!
# Diagram.Typing.CompWin — the window of a composite of 1-rewrites (K2, MergeCover)

STUB (owner: C2 agent). Statements are fixed; proofs to be supplied.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- **The window of a composite** at the target column `v` of `g` is the composite of the
windows: of `f` at the source block of `g`'s column, and of `g` at the column, out of the source
window of `f` there. -/
theorem comp_win {X Y Z : DiagN Cell0 Rew0} {sl : List (Diag 0)}
    (hX : Diag.check (n := 1) sig X = .ok ())
    (hsl : slicesAux (ops sig 0) X.source X.cospans = .ok sl)
    {f g r : List (Cone Rew0)} (hf : (ops sig 1).checkR f X = .ok Y)
    (hg : (ops sig 1).checkR g Y = .ok Z) (hc : (ops sig 1).comp X f g = .ok r)
    {fsf fsg fsr : List (Seg Rew0)} (hfs : segsOf 0 X.cospans.length f = some fsf)
    (hgs : segsOf 0 fsf.length g = some fsg) (hrs : segsOf 0 X.cospans.length r = some fsr)
    {v : Nat} (hv : v < fsg.length) :
    v < fsr.length ∧ segStart fsr v = segStart fsf (segStart fsg v) ∧
      winW fsr v 1 = winW fsf (segStart fsg v) (winW fsg v 1) ∧
      (ops sig 1).comp (winD X sl fsf (segStart fsg v) (winW fsg v 1))
        (winC fsf (segStart fsg v) (winW fsg v 1)) (winC fsg v 1) = .ok (winC fsr v 1) := by
  sorry

/-- Composing with the identity on the left. -/
theorem comp_nil_left {X Z : DiagN Cell0 Rew0} (hX : Diag.check (n := 1) sig X = .ok ())
    {g : List (Cone Rew0)} (hg : (ops sig 1).checkR g X = .ok Z) :
    (ops sig 1).comp X [] g = .ok g := by
  sorry

/-- Composing with the identity on the right. -/
theorem comp_nil_right {X Y : DiagN Cell0 Rew0} (hX : Diag.check (n := 1) sig X = .ok ())
    {f : List (Cone Rew0)} (hf : (ops sig 1).checkR f X = .ok Y) :
    (ops sig 1).comp X f [] = .ok f := by
  sorry

end Diagram.Typing
