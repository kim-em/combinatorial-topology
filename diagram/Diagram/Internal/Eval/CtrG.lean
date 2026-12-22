module

public import Diagram.Internal.Eval.Ctr
public import Diagram.Internal.Eval.Model3

/-!
# Diagram.Internal.Eval.CtrG — merge cones of 3-diagrams (PLAN §7.1 K1)

A cone of a leg of a typed homotopy.io 3-diagram merges several consecutive heights of a
regular slice into one height of the singular slice. Each event of the merged height is either
a *passive* 2-event, carried over from one source height, or the apex of a 3-cell, whose source
events lie on several source heights. The source heights may interleave: a 3-cell's heights
need not be consecutive, and one source height may carry events of several items. A pure
contraction (`Eval.Ctr`) has only passive events; an atomic 3-cone shifted (`ev3Code`) has one
3-cell and nothing else.

* `MItem`: an item of the merged height, at its offset in the source word `W₀` of the cone
  (the regular slice below the first source height). A passive event `ev off i h` is the
  2-generator `i` on source height `h`. A 3-cell `cell off g hts` is the 3-generator `g`, whose
  `m`-th declared source height (`bd3Ev?`, `Bd3.hs`) is part of the source height `hts[m]`.
* `MergeG`: a merge cone. `j` is its index, `n` its number of source heights, `items` its items
  left to right, and `back` says which leg it is in. In the forward leg a 3-cell contributes the
  forward cone of its atomic 3-cone (source events `es`); in the backward leg, the backward cone
  (`es'`). Passive events are the same in both legs.
* `MPiece`, `MItem.piece`: an item as a local cone, a word and local heights. A passive event is
  the trivial cone of its own cospan `c`: source `[c]`, target `c`, `reg = [c.fwd, c.bwd]`,
  `sing = [id]`. A 3-cell is its atomic cone.
* `MergeG.src`: the source heights. `MergeG.cone`: the code. Every witness is the items' local
  witnesses spliced side by side (`splice`), each shifted to its offset in the witness's source
  slice: the offset in `W₀` plus the change of length of the items to its left. At the regular
  slice `k` an item at stage `m` (that many of its heights below `k`) contributes `reg[m]`; at
  the singular slice of height `k` it contributes `sing[m]` if `k` is its own height, else
  `reg[m]`. This generalises `Ctr.sing` and `Ctr.mid` (`Ctr.code_eq_mergeG`).
* `MergeG.Disjoint`: the items are well formed and their blocks in `W₀` are disjoint and left to
  right; every item's heights increase and are below `n`; every source height has an event.
* `MergeG.gens`: the 3-cells as (offset, generator id).

The value of a merge cone (a canonical composite of interchangers, then the 3-cells in
context) is in a later file.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

/-- An item of a merged height, at its offset in the source word of the cone. -/
inductive MItem where
  /-- A passive event: the 2-generator `i` at offset `off`, on source height `h`. -/
  | ev (off i h : Nat)
  /-- A 3-cell: the 3-generator `g` at offset `off`. Its `m`-th declared source height is part
  of the source height `hts[m]`. -/
  | cell (off g : Nat) (hts : List Nat)
  deriving DecidableEq, Repr

namespace MItem

/-- The offset of an item in the source word of the cone. -/
def off : MItem → Nat
  | .ev o _ _ => o
  | .cell o _ _ => o

/-- The generator of an item. -/
def gen : MItem → Nat
  | .ev _ i _ => i
  | .cell _ g _ => g

/-- The source heights of an item. -/
def hts : MItem → List Nat
  | .ev _ _ h => [h]
  | .cell _ _ hts => hts

end MItem

/-- A merge cone: the cone at index `j` of a leg of a 3-diagram, from `n` source heights into
one height. Its items are listed left to right. `back` is set in a backward leg. -/
structure MergeG where
  /-- The index of the cone: its first source height in the regular slice. -/
  j : Nat
  /-- The number of source heights. -/
  n : Nat
  /-- Whether the cone is in a backward leg. -/
  back : Bool
  /-- The items of the merged height, left to right. -/
  items : List MItem
  deriving DecidableEq, Repr

/-- An item as a local cone: its atomic cone body, local source word and local heights (each a
list of local events, left to right), placed at offset `off` with its local heights on the
source heights `hts`. -/
structure MPiece where
  /-- The offset in the source word of the cone. -/
  off : Nat
  /-- The local cone. -/
  body : ConeBody (Rew 1)
  /-- The local source word. -/
  w : Word
  /-- The local heights, one per local source height, each listing its events left to right. -/
  lh : List (List Event)
  /-- The source heights of the local heights. -/
  hts : List Nat

section Code

variable (P : CheckedPres)

/-- The local cone of an item. A passive event is the trivial cone of its cospan. A 3-cell is
the forward (or, if `back`, backward) cone of its atomic 3-cone, with the events of its
declared source (or target). -/
def MItem.piece (back : Bool) : MItem → Option MPiece
  | .ev o i h =>
    match atom2 P i, bd2 P .cell i with
    | some c, some (s, _) =>
      some ⟨o, { source := [c], target := c, reg := [c.fwd, c.bwd], sing := [Rew.id 1] },
        s.cospans, [[(0, i)]], [h]⟩
    | _, _ => none
  | .cell o g hts =>
    match atom3 P g, bd3Ev? P g with
    | some A, some d =>
      match (show List (Cone (Rew 1)) from if back then A.bwd else A.fwd) with
      | [k] => some ⟨o, k.body, d.w, if back then d.hs' else d.hs, hts⟩
      | _ => none
    | _, _ => none

namespace MPiece

variable (p : MPiece)

/-- The local events, each local height right to left. -/
def evs : List Event := flat p.lh

/-- The length of the local word after the first `e` local events. -/
def eLen (e : Nat) : Nat := (seqApply P p.w (p.evs.take e)).length

/-- The number of local events below the local height `m`. -/
def evc (m : Nat) : Nat := (flat (p.lh.take m)).length

/-- The length of the local regular slice `m`. -/
def regLen (m : Nat) : Nat := p.eLen P (p.evc m)

/-- The local height `m`, or none. -/
def lhAt (m : Nat) : List Event := (p.lh[m]?).getD []

/-- The length of the local singular slice `m`: the block of each event of the local height
is one letter. -/
def singLen (m : Nat) : Nat :=
  p.regLen P m + (p.lhAt m).length - ((p.lhAt m).map fun e => srcLen P e.2).sum

/-- The length of the local source word. -/
def S : Nat := p.w.length

/-- The length of the local target word. -/
def T : Nat := p.eLen P p.evs.length

/-- The stage of the piece below source height `k`: the number of its heights below `k`. -/
def stage (k : Nat) : Nat := (p.hts.filter (· < k)).length

/-- Is source height `k` one of the piece's heights? -/
def onHt (k : Nat) : Bool := p.hts[p.stage k]? == some k

/-- The piece's part of the regular witness `k`: its local source length and local witness. -/
def regPart (k : Nat) : Nat × Rew 1 :=
  (p.regLen P (p.stage k), p.body.reg.getD (p.stage k) (Rew.id 1))

/-- The piece's part of the singular witness of source height `k`. -/
def singPart (k : Nat) : Nat × Rew 1 :=
  if p.onHt k then (p.singLen P (p.stage k), p.body.sing.getD (p.stage k) (Rew.id 1))
  else p.regPart P k

theorem T_eq : p.T P = p.regLen P p.lh.length := by
  simp [T, regLen, evc, evs]

/-- The number of local events below source height `k`. -/
def est (k : Nat) : Nat := p.evc (p.stage k)

/-- The piece's events on source height `k`, left to right, in local coordinates. -/
def evAt (k : Nat) : List Event := if p.onHt k then p.lhAt (p.stage k) else []

end MPiece

/-- Local witnesses side by side. Each entry is (offset in `W₀`, local length in `W₀`, local
length in the slice, local witness); `S` and `L` are the lengths of the entries to the left. -/
def splice : Nat → Nat → List (Nat × Nat × Nat × Rew 1) → Rew 1
  | _, _, [] => Rew.id 1
  | S, L, (o, s, l, r) :: es =>
    Rew.mk ((show List (Cone Rew0) from Rew.shift 1 [o + L - S] r) ++
      (show List (Cone Rew0) from splice (S + s) (L + l) es))

/-- The events of source height `k`, at their offsets in its source word. -/
def heightAt (k : Nat) : Nat → Nat → List MPiece → List Event
  | _, _, [] => []
  | S, L, p :: ps =>
    (p.evAt k).map (fun e => (p.off + L - S + e.1, e.2)) ++
      heightAt k (S + p.S) (L + (p.regPart P k).1) ps

namespace MergeG

variable (m : MergeG)

/-- The local cones of the items. -/
def pieces : Option (List MPiece) := m.items.mapM (MItem.piece P m.back)

/-- The 3-cells of a merge cone, as (offset, generator id). -/
def gens : List (Nat × Nat) :=
  m.items.filterMap fun | .cell o g _ => some (o, g) | .ev .. => none

/-- The source heights of a merge cone, given its pieces. -/
def srcOf (ps : List MPiece) : List (List Event) :=
  (List.range m.n).map fun k => heightAt P k 0 0 ps

/-- The source heights of a merge cone. -/
def src : Option (List (List Event)) := (m.pieces P).map (m.srcOf P)

/-- The regular witness `k`. -/
def _root_.Diagram.Internal.Eval.regOf (ps : List MPiece) (k : Nat) : Rew 1 :=
  splice 0 0 (ps.map fun p => (p.off, p.S, p.regPart P k))

/-- The singular witness of source height `k`. -/
def _root_.Diagram.Internal.Eval.singOf (ps : List MPiece) (k : Nat) : Rew 1 :=
  splice 0 0 (ps.map fun p => (p.off, p.S, p.singPart P k))

/-- The merged height. -/
def _root_.Diagram.Internal.Eval.targetOf (ps : List MPiece) : Cospan (Rew 1) :=
  ⟨splice 0 0 (ps.map fun p => (p.off, p.S, p.S, p.body.target.fwd)),
    splice 0 0 (ps.map fun p => (p.off, p.S, p.T P, p.body.target.bwd))⟩

/-- The body of a merge cone, given its pieces. -/
def bodyOf (ps : List MPiece) : Option (ConeBody (Rew 1)) :=
  (heightsCode P (m.srcOf P ps)).map fun s =>
    { source := s, target := targetOf P ps, reg := (List.range (m.n + 1)).map (regOf P ps),
      sing := (List.range m.n).map (singOf P ps) }

/-- **The code of a merge cone.** -/
def cone : Option (Cone (Rew 1)) :=
  match m.pieces P with
  | some ps => (m.bodyOf P ps).map fun b => ⟨m.j, b⟩
  | none => none

/-- The well-formedness of a merge cone, given its pieces. -/
def DisjointOf (ps : List MPiece) : Prop :=
  ps.Pairwise (fun p q => p.off + p.S ≤ q.off) ∧
    (∀ p ∈ ps, p.hts.Pairwise (· < ·) ∧ p.hts.length = p.lh.length ∧ ∀ h ∈ p.hts, h < m.n) ∧
    ∀ k < m.n, ∃ p ∈ ps, k ∈ p.hts

instance (ps : List MPiece) : Decidable (m.DisjointOf ps) := by
  unfold DisjointOf; infer_instance

/-- **The items of a merge cone are disjoint.** Every item is well formed (its generator has
an atomic cone and a declared boundary). The items' blocks in the source word are disjoint and
left to right. The heights of each item increase, one per local height, and are below `n`.
Every source height carries an event. -/
def Disjoint : Prop := ∃ ps, m.pieces P = some ps ∧ m.DisjointOf ps

instance : Decidable (m.Disjoint P) :=
  match h : m.pieces P with
  | some ps =>
    if hd : m.DisjointOf ps then isTrue ⟨ps, h, hd⟩
    else isFalse (by rintro ⟨ps', h', hd'⟩; rw [h] at h'; cases h'; exact hd hd')
  | none => isFalse (by rintro ⟨ps', h', -⟩; rw [h] at h'; cases h')

end MergeG

/-- A contraction of two one-event heights as a merge cone. -/
def Ctr.toMergeG (c : Ctr) : MergeG :=
  ⟨c.j, 2, false,
    if c.lf then [.ev c.x.1 c.x.2 0, .ev c.y.1 c.y.2 1] else [.ev c.x.1 c.x.2 1, .ev c.y.1 c.y.2 0]⟩

end Code

/-! ## The canonical order of a merged height

The value of a cospan of merge cones goes through two event lists on `W₀`. In `canon`, the
items are applied right to left, so each is at its offset in `W₀`, and each 3-cell's declared
source events are contiguous and in their declared order. In `canon'`, each 3-cell's target
events take the place of its source events. The 3-cells, as 3-events (`cells`), take `canon` to
`canon'`; they are applied right to left. In a cospan of two merge cones with equal targets,
`canon'` of the forward cone is `canon` of the backward cone. -/

section Canon

variable (P : CheckedPres)

/-- The events of items listed right to left, at their offsets in `W₀`. A 3-cell contributes its
declared source events (or, if `tgt`, its declared target events). -/
def canonAux (tgt : Bool) : List MItem → List Event
  | [] => []
  | .ev o i _ :: r => (o, i) :: canonAux tgt r
  | .cell o g _ :: r =>
    match bd3Ev? P g with
    | some d => shiftEvs o (if tgt then d.es' else d.es) ++ canonAux tgt r
    | none => canonAux tgt r

/-- The 3-cells of items listed right to left, as 3-events. `k` events, already past their
3-cells, come before. -/
def cellsAux : Nat → List MItem → List Ev3
  | _, [] => []
  | k, .ev .. :: r => cellsAux (k + 1) r
  | k, .cell o g _ :: r =>
    match bd3Ev? P g with
    | some d => (k, o, g) :: cellsAux (k + d.es'.length) r
    | none => cellsAux k r

namespace MergeG

variable (m : MergeG)

/-- The canonical order of a merged height: the items right to left, each 3-cell's source events
contiguous. In a backward cone the 3-cells' events are their declared target events. -/
def canon : List Event := canonAux P m.back m.items.reverse

/-- The canonical order after the 3-cells. -/
def canon' : List Event := canonAux P true m.items.reverse

/-- The 3-cells of a forward merge cone as 3-events, right to left, from `canon` to `canon'`. -/
def cells : List Ev3 := cellsAux P 0 m.items.reverse

end MergeG

end Canon

/-! ## Contractions of two events -/

/-- An event at offset `0` on its own source word gives its target word. -/
theorem evApply_zero_len {P : CheckedPres} {i : Nat} {s t : Diag 1}
    (h : bd2 P .cell i = some (s, t)) : (evApply P s.cospans (0, i)).length = t.cospans.length := by
  simp [evApply, h]

@[simp] theorem rew_id_one_eq : (Rew.id 1 : Rew 1) = ([] : List (Cone Rew0)) := rfl

@[simp] theorem rew_mk_one_eq (l : List (Cone Rew0)) : (Rew.mk l : Rew 1) = l := rfl

@[simp] theorem rew_shift_nil_one (k : Nat) :
    Rew.shift 1 [k] ([] : List (Cone Rew0)) = ([] : List (Cone Rew0)) := rfl

/-- The merge cone of a contraction of two events is its code. -/
theorem Ctr.code_toMergeG (P : CheckedPres) (c : Ctr) :
    c.code P = (c.toMergeG.cone P).map fun k => Rew.mk [k] := by
  rcases c with ⟨j, ⟨x1, x2⟩, ⟨y1, y2⟩, lf⟩
  rcases hax : atom2 P x2 with _ | ax <;> rcases hbx : bd2 P .cell x2 with _ | ⟨sx, tx⟩ <;>
  rcases hay : atom2 P y2 with _ | ay <;> rcases hby : bd2 P .cell y2 with _ | ⟨sy, ty⟩ <;>
  cases lf <;>
  simp [Ctr.code, Ctr.body, Ctr.toMergeG, MergeG.cone, MergeG.pieces, MItem.piece, MergeG.bodyOf,
    MergeG.srcOf, Ctr.src, Ctr.tgt, heightsCode, heightCode, heightAux, hax, hbx, hay, hby,
    heightAt, MPiece.evAt, MPiece.onHt, MPiece.stage, MPiece.regPart, MPiece.regLen, MPiece.S,
    seqApply, evApply_zero_len, targetOf, splice, regOf, singOf, MPiece.singPart, MPiece.singLen,
    MPiece.T, MPiece.eLen, MPiece.evc, MPiece.evs, MPiece.lhAt, flat, Ctr.sing, Ctr.mid,
    Ctr.y', Ctr.fwdAt, Ctr.bwdAt, srcLen, tgtLen, List.range_succ]
  all_goals (repeat erw [List.append_nil]); rfl

end Diagram.Internal.Eval
