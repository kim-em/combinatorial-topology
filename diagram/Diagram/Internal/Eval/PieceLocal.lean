module

public import Diagram.Internal.Eval.ColItem

/-!
# Diagram.Internal.Eval.PieceLocal — the local slices of the pieces of a merge cone (K2, MergeCover)

STUB (owner: C1 agent). Statements are fixed; proofs to be supplied.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

variable {P : CheckedPres}

/-- The atomic cone of a 3-generator has the declared boundary as its outer regular slices. -/
theorem coneOf_bd3 {g : Gen} {a : Diag 3} (ha : coneOf P g = some ⟨3, a⟩) :
    ∃ s t : Diag 2, bd3 P .cell g.id = some (s, t) ∧ ∀ sla, a.slices P.sig = .ok sla →
      sla.getD 0 (instInhabitedDiag 2).default = s ∧ sla.getD 2 (instInhabitedDiag 2).default = t := by
  sorry

/-- The atomic cone of a 2-generator has the declared boundary as its outer regular slices. -/
theorem coneOf_bd2 {g : Gen} {a : Diag 2} (ha : coneOf P g = some ⟨2, a⟩) :
    ∃ s t : Diag 1, bd2 P .cell g.id = some (s, t) ∧ ∀ sla, a.slices P.sig = .ok sla →
      sla.getD 0 (instInhabitedDiag 1).default = s ∧ sla.getD 2 (instInhabitedDiag 1).default = t := by
  sorry

/-- The single cospan of the atomic cone of a 3-generator is `atom3`. -/
theorem atom3_of_coneOf {g : Gen} {a : Diag 3} {x : Cospan (Rew 2)}
    (h : coneOf P g = some ⟨3, a⟩) (hx : (show DiagN (Diag 2) (Rew 2) from a).cospans = [x]) :
    atom3 P g.id = some x := by
  sorry

/-- **The local slices of a 3-cell piece.** The source (or, if `back`, target) 2-diagram `X` of
a 3-generator `i` has the local events of the piece as its cospans, and its regular and singular
slices have the piece's local lengths. -/
theorem cell_local {i : Nat} {s t : Diag 2} (hst : bd3 P .cell i = some (s, t)) {dEv : Bd3 P}
    (hd : bd3Ev? P i = some dEv) (back : Bool) {X : Diag 2} (hXe : X = if back then t else s)
    (hX : (ops P.sig 2).checkD X = .ok ()) {sX : List (Diag 1)}
    (hsX : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from X).source
      (show DiagN (Diag 1) (Rew 1) from X).cospans = .ok sX)
    (p : MPiece) (hw : p.w = dEv.w) (he : p.evs = if back then dEv.es' else dEv.es) :
    p.evs.length = (show DiagN (Diag 1) (Rew 1) from X).cospans.length ∧
      (∀ m, m ≤ p.evs.length → lenAt sX (2 * m) = p.regLen P m) ∧
      ∀ m (hm : m < p.evs.length),
        lenAt sX (2 * m + 1) = p.singLen P m ∧
        evCode P p.evs[m] = (show DiagN (Diag 1) (Rew 1) from X).cospans[m]? := by
  sorry

/-- **The local slices of a passive piece.** -/
theorem ev_local {i : Nat} {s t : Diag 1} (hst : bd2 P .cell i = some (s, t))
    {c : Cospan (Rew 1)} (hc : atom2 P i = some c) (p : MPiece) (hw : p.w = s.cospans)
    (he : p.evs = [(0, i)]) :
    p.regLen P 0 = s.cospans.length ∧ p.regLen P 1 = t.cospans.length ∧ p.singLen P 0 = 1 ∧
      evCode P (0, i) = some c := by
  sorry

end Diagram.Typing
