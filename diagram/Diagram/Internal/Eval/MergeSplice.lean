module

public import Diagram.Internal.Eval.ColItem
public import Diagram.Internal.Eval.HeightSplice
public import Diagram.Typing.CompWin
public import Diagram.Typing.ColCovTyped
public import Diagram.Typing.ConeAtomic3

/-!
# Diagram.Internal.Eval.MergeSplice — a cone whose active columns are items is a merge cone (K2)

STUB (owner: C2 agent). Statement fixed; proof to be supplied.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

variable {P : CheckedPres}

/-- **A cone covered by its active columns, each an item, is a disjoint merge cone.** -/
theorem merge_of_items (hL : LabelLawful P.sig) {d : Diag 3} (hd : d.check P.sig = .ok ())
    (hU : UF3 P d) {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {j : Nat}
    {c : Cospan (Rew 2)} (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c)
    (b : Bool) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from if b then c.bwd else c.fwd) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body))
    {sA : List (Diag 1)}
    (hsA : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).source
      (show DiagN (Diag 1) (Rew 1) from
        sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans = .ok sA)
    (hcov : CovSet (actCols (R := Rew0) body.target) body)
    (hit : ∀ v, actCols (R := Rew0) body.target v →
      ∃ it, ColItem P d j t b sA (segStart fs t) body v it) :
    ∃ m : MergeG, m.back = b ∧ m.cone P = some ⟨segStart fs t, body⟩ ∧ m.Disjoint P ∧
      (m.gens ≠ [] → ∃ D v g, decD P.sig 3 d = some D ∧
        labD P.sig 3 D [.singular j, .singular t, .singular v] = some g ∧ 3 ≤ g.gen.dim) := by
  sorry

end Diagram.Typing
