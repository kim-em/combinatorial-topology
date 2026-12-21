module

public import Diagram.Internal.Eval.PieceLocal
public import Diagram.Typing.CompWin
public import Diagram.Typing.ColAtomicShape
public import Diagram.Typing.ColCovTyped
public import Diagram.Typing.ConeAtomic3

/-!
# Diagram.Internal.Eval.ColItemTyped — every active column of a typed cone is an item (K2)

STUB (owner: dense agent D). Statement fixed; proof to be supplied.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal
  Diagram.Internal.Eval

variable {P : CheckedPres}

/-- **Every active column of a cone of a typed 3-code is an item of a merge cone.** -/
theorem colItem_of_typed (hL : LabelLawful P.sig) (hC : ConesNormal P) (hCU : ConesUF P)
    (hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d)
    {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c) (b : Bool)
    {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from if b then c.bwd else c.fwd) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body))
    {sA : List (Diag 1)}
    (hsA : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).source
      (show DiagN (Diag 1) (Rew 1) from
        sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans = .ok sA)
    {v : Nat} (hv : actCols (R := Rew0) body.target v) :
    ∃ it, ColItem P d j t b sA (segStart fs t) body v it := by
  sorry

end Diagram.Typing
