module

public import Diagram.Internal.Eval.Classify3
public import Diagram.Internal.Eval.SpliceInv
public import Diagram.Internal.Eval.HeightSplice
public import Diagram.Typing.ColWin

/-!
# Diagram.Internal.Eval.ColItem — one column of a cone as an item of a merge cone (K2, MergeCover)

Let `body` be a cone of a leg of a cospan of a 3-code, out of the regular slice `A`, whose
1-dimensional slices are `sA`, at index `idx`. Its target is a cospan of 1-rewrites into the
singular height `M`; the columns are the heights of `M`. `ColItem … v it` says that the column
`v` of `body` is the item `it` of a merge cone: every component of `body`, read at the column
(`WinAt`, the window of a 1-rewrite at a target window), is the matching part of the item's local
cone (`MPiece.regPart`, `singPart`, `locCode`, the local target).

* `WinAt len r c m w x`: `x` is the window of `r` (out of a 1-diagram with `len` cospans) at the
  target window `[c, c + m)`, and the window is `w` wide in the source.
* `lenAt sA i`: the number of cospans of the slice `i`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

/-- `x` is the window of the 1-rewrite `r`, out of a 1-diagram with `len` cospans, at the target
window `[c, c + m)`, and the window is `w` wide in the source. -/
def WinAt (len : Nat) (r : Rew 1) (c m w : Nat) (x : Rew 1) : Prop :=
  ∃ fs : List (Seg Rew0), segsOf 0 len (show List (Cone Rew0) from r) = some fs ∧
    c + m ≤ fs.length ∧ winC fs c m = (show List (Cone Rew0) from x) ∧ winW fs c m = w

/-- The number of cospans of the slice `i` of a list of 1-diagrams. -/
def lenAt (sA : List (Diag 1)) (i : Nat) : Nat :=
  (show DiagN Cell0 Rew0 from sA.getD i (instInhabitedDiag 1).default).cospans.length

/-- **The column `v` of a cone is an item of a merge cone.** `body` is a cone of the leg `back`
of the cospan `j` of `d`, at target height `t`, out of the regular slice with 1-dimensional slices
`sA`, at index `idx`; `n` is its number of source heights. The item's local cone `p` is:

* the window of the target at `v`, at the offset of the column in the source word `W₀`;
* at every regular height `k ≤ n`, the window of `reg[k]` at `v`, `p.regPart k`;
* at every source height `k < n`, the window of `sing[k]` at `v`, `p.singPart k`, and the windows
  of the legs of `source[k]` at the source block of that window, `p.locCode k`, as wide as the
  matching windows of the regular witnesses.

The heights of the item increase, are below `n`, one per local height, and a 3-cell item sits at a
point `[sⱼ, sₜ, sᵥ]` labelled in dimension 3. -/
def ColItem (P : CheckedPres) (d : Diag 3) (j t : Nat) (back : Bool) (sA : List (Diag 1))
    (idx : Nat) (body : ConeBody (Rew 1)) (v : Nat) (it : MItem) : Prop :=
  ∃ p : MPiece, it.piece P back = some p ∧
    (∃ fsT : List (Seg Rew0),
      segsOf 0 (lenAt sA (2 * idx)) (show List (Cone Rew0) from body.target.fwd) = some fsT ∧
      v < fsT.length ∧ it.off = segStart fsT v ∧
      winC fsT v 1 = (show List (Cone Rew0) from p.body.target.fwd) ∧ winW fsT v 1 = p.S) ∧
    WinAt (lenAt sA (2 * (idx + body.source.length))) body.target.bwd v 1 (p.T P)
      p.body.target.bwd ∧
    (∀ k, k ≤ body.source.length →
      WinAt (lenAt sA (2 * (idx + k))) (body.reg.getD k (Rew.id 1)) v 1 (p.regPart P k).1
        (p.regPart P k).2) ∧
    (∀ k, k < body.source.length → ∃ fsw : List (Seg Rew0),
      segsOf 0 (lenAt sA (2 * (idx + k) + 1))
        (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) = some fsw ∧
      v < fsw.length ∧
      winC fsw v 1 = (show List (Cone Rew0) from (p.singPart P k).2) ∧
      winW fsw v 1 = (p.singPart P k).1 ∧
      WinAt (lenAt sA (2 * (idx + k))) (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd
        (segStart fsw v) (winW fsw v 1) (p.regPart P k).1 (p.locCode P k).fwd ∧
      WinAt (lenAt sA (2 * (idx + k + 1))) (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd
        (segStart fsw v) (winW fsw v 1) (p.regPart P (k + 1)).1 (p.locCode P k).bwd) ∧
    p.hts.Pairwise (· < ·) ∧ p.hts.length = p.lh.length ∧
    (∀ h ∈ p.hts, h < body.source.length) ∧
    (∀ o g hts, it = .cell o g hts → ∃ D gl, decD P.sig 3 d = some D ∧
      labD P.sig 3 D [.singular j, .singular t, .singular v] = some gl ∧ 3 ≤ gl.gen.dim)

end Diagram.Typing
