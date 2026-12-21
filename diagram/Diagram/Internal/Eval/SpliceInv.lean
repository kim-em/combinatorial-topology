module

public import Diagram.Internal.Eval.CtrG
public import Diagram.Typing.CompKeep

/-!
# Diagram.Internal.Eval.SpliceInv — 1-rewrites as splices of their windows (K2, MergeCover)

A 1-rewrite whose cones lie in disjoint windows of its source is K1-eval's `splice` of the window
rewrites. Read its segments as gaps of `keep`s and window segment lists: `blocksSegs`. Its cones
are the windows' cones, each moved up to the start of its window (`conesOf_blocks`). That is
`spliceC`, the positional splice. K1-eval's `splice S L` of entries `(o, s, l, r)` moves the
entry up by `o + L - S`, its offset in the source word plus the change of length to its left
(`splice_cons`). For entries whose blocks `[o, o + s)` are ordered and disjoint, it is `spliceC`
with gaps `o - (o' + s')` (`splice_eq_spliceC`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

section Blocks

variable {R : Type}

/-- Segments from blocks: each block is a gap of `keep`s, then a window's segments. -/
def blocksSegs : List (Nat × List (Seg R)) → Nat → List (Seg R)
  | [], tail => List.replicate tail .keep
  | (g, W) :: bs, tail => List.replicate g .keep ++ W ++ blocksSegs bs tail

/-- The positional splice: each window's cones moved up to the start of its window. -/
def spliceC : Nat → List (Nat × List (Seg R)) → List (Cone R)
  | _, [] => []
  | p, (g, W) :: bs => shiftC (p + g) (conesOf 0 W) ++ spliceC (p + g + segsWidth W) bs

theorem conesOf_append' : ∀ (p : Nat) (a b : List (Seg R)),
    conesOf p (a ++ b) = conesOf p a ++ conesOf (p + segsWidth a) b
  | p, [], b => by simp [conesOf, segsWidth]
  | p, .keep :: a, b => by
    simp only [List.cons_append, conesOf, segsWidth, Seg.width]
    rw [conesOf_append' (p + 1) a b, show p + 1 + segsWidth a = p + (1 + segsWidth a) by omega]
  | p, .cone c :: a, b => by
    simp only [List.cons_append, conesOf, segsWidth, Seg.width, List.cons_append]
    rw [conesOf_append' (p + c.source.length) a b,
      show p + c.source.length + segsWidth a = p + (c.source.length + segsWidth a) by omega]

/-- **The cones of a block decomposition** are the positional splice of the windows. -/
theorem conesOf_blocks : ∀ (p : Nat) (bs : List (Nat × List (Seg R))) (tail : Nat),
    conesOf p (blocksSegs bs tail) = spliceC p bs
  | p, [], tail => by
    simp only [blocksSegs, spliceC]
    rw [← List.append_nil (List.replicate tail _), conesOf_keeps]; rfl
  | p, (g, W) :: bs, tail => by
    simp only [blocksSegs, spliceC]
    rw [List.append_assoc, conesOf_keeps, conesOf_append', conesOf_blocks _ bs tail,
      ← conesOf_add, Nat.zero_add]

theorem segsWidth_blocks : ∀ (bs : List (Nat × List (Seg R))) (tail : Nat),
    segsWidth (blocksSegs bs tail) =
      (bs.map fun b => b.1 + segsWidth b.2).sum + tail
  | [], tail => by simp [blocksSegs, segsWidth_replicate_keep]
  | (g, W) :: bs, tail => by
    simp only [blocksSegs, segsWidth_append, segsWidth_replicate_keep, segsWidth_blocks bs tail,
      List.map_cons, List.sum_cons]
    omega

end Blocks

/-! ## K1-eval's splice -/

theorem shift1_shiftC (k : Nat) (r : Rew 1) :
    Rew.shift 1 [k] r = shiftC k (show List (Cone Rew0) from r) := shift1_eq k r

theorem splice_cons (S L o s l : Nat) (r : Rew 1) (es : List (Nat × Nat × Nat × Rew 1)) :
    (show List (Cone Rew0) from splice S L ((o, s, l, r) :: es)) =
      shiftC (o + L - S) (show List (Cone Rew0) from r) ++
        (show List (Cone Rew0) from splice (S + s) (L + l) es) := by
  show (show List (Cone Rew0) from Rew.shift 1 [o + L - S] r) ++ _ = _
  rw [shift1_shiftC]

/-- Ordered, disjoint blocks `[o, o + s)` starting at or after `S0`. -/
def Ordered : Nat → List (Nat × Nat × Nat × Rew 1) → Prop
  | _, [] => True
  | S0, (o, s, _, _) :: es => S0 ≤ o ∧ Ordered (o + s) es

/-- The gaps between consecutive blocks, from `S0` on. -/
def gapsOf : Nat → List (Nat × Nat × Nat × Rew 1) → List Nat
  | _, [] => []
  | S0, (o, s, _, _) :: es => (o - S0) :: gapsOf (o + s) es

/-- **K1-eval's splice is the positional splice.** Let the entries' blocks be ordered and
disjoint from `Send` on, and let `Ws` be segment lists with the entries' rewrites as cones and
the entries' local lengths as widths. If the slice position `E` and the source position `Send`
match the running lengths (`E + S = Send + L`), then `splice S L` is `spliceC` from `E`, with
the gaps between the blocks. -/
theorem splice_eq_spliceC : ∀ (S L E Send : Nat) (es : List (Nat × Nat × Nat × Rew 1))
    (Ws : List (List (Seg Rew0))), E + S = Send + L → Ordered Send es →
    Ws.length = es.length →
    (∀ i (h : i < es.length) (h' : i < Ws.length),
      conesOf 0 Ws[i] = (show List (Cone Rew0) from es[i].2.2.2) ∧
        segsWidth Ws[i] = es[i].2.2.1) →
    (show List (Cone Rew0) from splice S L es) = spliceC E ((gapsOf Send es).zip Ws)
  | S, L, E, Send, [], Ws, _, _, _, _ => by
    simp [splice, Rew.id, spliceC, gapsOf]
    rfl
  | S, L, E, Send, (o, s, l, r) :: es, W :: Ws, hE, ⟨h1, h2⟩, hl, hW => by
    obtain ⟨c0, w0⟩ := hW 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at c0 w0
    rw [splice_cons]
    simp only [gapsOf, List.zip_cons_cons, spliceC]
    rw [c0, w0, show E + (o - Send) = o + L - S by omega]
    congr 1
    exact splice_eq_spliceC (S + s) (L + l) (o + L - S + l) (o + s) es Ws (by omega) h2
      (by simpa using hl) (fun i h h' => by
        have := hW (i + 1) (by simpa using h) (by simpa using h')
        simp only [List.getElem_cons_succ] at this
        exact this)
  | _, _, _, _, _ :: _, [], _, _, hl, _ => by simp at hl

end Diagram.Typing
