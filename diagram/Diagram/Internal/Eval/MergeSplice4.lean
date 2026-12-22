module

public import Diagram.Internal.Eval.MergeSplice3

/-!
# Diagram.Internal.Eval.MergeSplice4 — the column items of a cone, on its segment lists (K2)

`colItem_facts`: a column item of a cone (`ColItem`), read on the cone's segment lists
(`ConeSegs`): the local cone's parts are the windows of those lists at the column.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

variable {P : CheckedPres}

/-- **A column item on the segment lists of its cone.** -/
theorem colItem_facts {act : Nat → Prop} {sA : List (Diag 1)} {idx : Nat}
    {body : ConeBody (Rew 1)} {NC : Nat} {fsT fsTB : List (Seg Rew0)}
    {fsR fsW fsF fsB : Nat → List (Seg Rew0)}
    (hS : ConeSegs act sA idx body NC fsT fsTB fsR fsW fsF fsB) {d : Diag 3} {j t : Nat}
    {b : Bool} {v : Nat} {it : MItem} (h : ColItem P d j t b sA idx body v it) :
    ∃ p : MPiece, it.piece P b = some p ∧ p.off = segStart fsT v ∧ p.S = winW fsT v 1 ∧
      winC fsT v 1 = (p.body.target.fwd : List (Cone Rew0)) ∧
      winW fsTB v 1 = p.T P ∧ winC fsTB v 1 = (p.body.target.bwd : List (Cone Rew0)) ∧
      (∀ k ≤ body.source.length, winW (fsR k) v 1 = (p.regPart P k).1 ∧
        winC (fsR k) v 1 = ((p.regPart P k).2 : List (Cone Rew0))) ∧
      (∀ k < body.source.length, winW (fsW k) v 1 = (p.singPart P k).1 ∧
        winC (fsW k) v 1 = ((p.singPart P k).2 : List (Cone Rew0)) ∧
        winW (fsF k) (segStart (fsW k) v) (winW (fsW k) v 1) = (p.regPart P k).1 ∧
        winC (fsF k) (segStart (fsW k) v) (winW (fsW k) v 1) =
          ((p.locCode P k).fwd : List (Cone Rew0)) ∧
        winW (fsB k) (segStart (fsW k) v) (winW (fsW k) v 1) = (p.regPart P (k + 1)).1 ∧
        winC (fsB k) (segStart (fsW k) v) (winW (fsW k) v 1) =
          ((p.locCode P k).bwd : List (Cone Rew0))) ∧
      p.hts.Pairwise (· < ·) ∧ p.hts.length = p.evs.length ∧
      (∀ h ∈ p.hts, h < body.source.length) ∧
      (∀ o g hts, it = .cell o g hts → ∃ D gl, decD P.sig 3 d = some D ∧
        labD P.sig 3 D [.singular j, .singular t, .singular v] = some gl ∧ 3 ≤ gl.gen.dim) := by
  obtain ⟨p, hp, ⟨fsT', h1, -, hoff, hc, hw⟩, ⟨fsTB', h2, -, hc2, hw2⟩, hreg, hsing, hpw, hl, hlt,
    hcell⟩ := h
  obtain rfl := Option.some.inj (hS.hT.symm.trans h1)
  obtain rfl := Option.some.inj (hS.hTB.symm.trans h2)
  refine ⟨p, hp, (piece_off hp).trans hoff, hw.symm, hc, hw2, hc2, fun k hk => ?_, fun k hk => ?_,
    hpw, hl, hlt, hcell⟩
  · obtain ⟨fsr, e1, -, e2, e3⟩ := hreg k hk
    obtain rfl := Option.some.inj ((hS.hR k hk).symm.trans e1)
    exact ⟨e3, e2⟩
  · obtain ⟨fsw, e1, -, e2, e3, ⟨fsc, f1, -, f2, f3⟩, ⟨fsd, g1, -, g2, g3⟩⟩ := hsing k hk
    obtain rfl := Option.some.inj ((hS.hW k hk).symm.trans e1)
    obtain rfl := Option.some.inj ((hS.hF k hk).symm.trans f1)
    obtain rfl := Option.some.inj ((hS.hB k hk).symm.trans g1)
    exact ⟨e3, e2, f3, f2, g3, g2⟩

end Diagram.Typing
