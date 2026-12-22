module

public import Diagram.Internal.Eval.MergeSeg
public import Diagram.Internal.Eval.Ev3Whisker

/-!
# Diagram.Internal.Eval.StepShift — cospan steps shifted into a larger 3-diagram
(PLAN §7.1 K1, `n = 4`)

A 4-generator applied in context sits in a 3-slice whose regular slices contain the source
2-diagram of the generator at `j` heights and `k` letters: its source steps appear there
shifted, every cone index by `j` and every item offset by `k` (`MergeG.shift`, `MStep.shift`).
This file is the combinatorics of that shift.

* `MItem.shift`, `MPiece.shift`, `MergeG.shift`, `MStep.shift`, `shiftH`: the shifts.
* `OffsGe`, `MergeG.OffsOK`: every piece of a cone starts right of the pieces before it. Under
  it the offsets of the source events (`heightAt`, `heightAtK`) are not truncated, so they
  shift with the items (`MergeG.src_shift`, `MergeG.srcK_shift`).
* `MergeG.canon_shift`, `MergeG.cells_shift`, `MergeG.keep_shift`: the canonical orders and the
  3-cells of a shifted cone; these need no hypothesis.
* `sortK_shift`, `SortOK_shift`, `MergeG.Sorts.shift`: the keyed sort commutes with the shift.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

/-! ## Shifts -/

/-- An item shifted by `k` letters. -/
def MItem.shift (k : Nat) : MItem → MItem
  | .ev o i h => .ev (o + k) i h
  | .cell o g hts => .cell (o + k) g hts

/-- A piece shifted by `k` letters. -/
def MPiece.shift (k : Nat) (p : MPiece) : MPiece := { p with off := p.off + k }

/-- A merge cone shifted by `j` heights and `k` letters. -/
def MergeG.shift (j k : Nat) (m : MergeG) : MergeG :=
  { m with j := m.j + j, items := m.items.map (MItem.shift k) }

/-- A cospan step shifted by `j` heights and `k` letters. -/
def MStep.shift (j k : Nat) (s : MStep) : MStep :=
  ⟨s.fwd.map (MergeG.shift j k), s.bwd.map (MergeG.shift j k)⟩

/-- A segment shifted by `j` heights and `k` letters. -/
abbrev segShift (j k : Nat) (q : MergeG × MergeG) : MergeG × MergeG :=
  (q.1.shift j k, q.2.shift j k)

/-- Heights shifted by `k` letters. -/
abbrev shiftH (k : Nat) (hs : List (List Event)) : List (List Event) := hs.map (shiftEvs k)

/-- A keyed event shifted by `k` letters. -/
abbrev shiftKE (k : Nat) (x : KEv) : KEv := ((x.1.1 + k, x.1.2), x.2)

theorem flat_shiftH (k : Nat) : (hs : List (List Event)) → flat (shiftH k hs) = shiftEvs k (flat hs)
  | [] => rfl
  | h :: hs => by
    simp only [List.map_cons, flat_cons, flat_shiftH k hs, shiftEvs_eq_map, List.map_append,
      List.map_reverse]

@[simp] theorem MPiece.shift_S (k : Nat) (p : MPiece) : (p.shift k).S = p.S := rfl

@[simp] theorem MPiece.shift_off (k : Nat) (p : MPiece) : (p.shift k).off = p.off + k := rfl

theorem MPiece.shift_regPart (P : CheckedPres) (k : Nat) (p : MPiece) (h : Nat) :
    (p.shift k).regPart P h = p.regPart P h := rfl

theorem MPiece.shift_evAt (k : Nat) (p : MPiece) (h : Nat) : (p.shift k).evAt h = p.evAt h := rfl

@[simp] theorem MergeG.shift_j (j k : Nat) (m : MergeG) : (m.shift j k).j = m.j + j := rfl

@[simp] theorem MergeG.shift_n (j k : Nat) (m : MergeG) : (m.shift j k).n = m.n := rfl

@[simp] theorem MergeG.shift_back (j k : Nat) (m : MergeG) : (m.shift j k).back = m.back := rfl

section Pieces

variable (P : CheckedPres)

theorem MItem.piece_shift (back : Bool) (k : Nat) (it : MItem) :
    (it.shift k).piece P back = (it.piece P back).map (MPiece.shift k) := by
  cases it with
  | ev o i h =>
    simp only [MItem.shift, MItem.piece]
    split <;> rfl
  | cell o g hts =>
    simp only [MItem.shift, MItem.piece]
    split
    · split <;> rfl
    · rfl

theorem mapM_map_shift (back : Bool) (k : Nat) : (l : List MItem) →
    (l.map (MItem.shift k)).mapM (MItem.piece P back) =
      (l.mapM (MItem.piece P back)).map (List.map (MPiece.shift k))
  | [] => rfl
  | it :: l => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
      MItem.piece_shift, mapM_map_shift back k l]
    rcases it.piece P back with _ | p <;> rcases l.mapM (MItem.piece P back) with _ | ps <;> rfl

theorem MergeG.pieces_shift (j k : Nat) (m : MergeG) :
    (m.shift j k).pieces P = (m.pieces P).map (List.map (MPiece.shift k)) :=
  mapM_map_shift P m.back k m.items

/-- Every piece starts right of the pieces before it: the offset of each piece is at least the
total source length `S` of the pieces before it. -/
def OffsGe : Nat → List MPiece → Prop
  | _, [] => True
  | S, p :: ps => S ≤ p.off ∧ OffsGe (S + p.S) ps

instance : (S : Nat) → (ps : List MPiece) → Decidable (OffsGe S ps)
  | _, [] => isTrue trivial
  | S, p :: ps =>
    have := instDecidableOffsGe (S + p.S) ps
    inferInstanceAs (Decidable (_ ∧ _))

/-- The pieces of a cone start right of the pieces before them. -/
def MergeG.OffsOK (m : MergeG) : Prop :=
  match m.pieces P with
  | some ps => OffsGe 0 ps
  | none => True

instance (m : MergeG) : Decidable (m.OffsOK P) := by
  unfold MergeG.OffsOK; split <;> infer_instance

theorem heightAt_shift (k h : Nat) : (S L : Nat) → (ps : List MPiece) → OffsGe S ps →
    heightAt P h S L (ps.map (MPiece.shift k)) = shiftEvs k (heightAt P h S L ps)
  | _, _, [], _ => rfl
  | S, L, p :: ps, hp => by
    simp only [List.map_cons, heightAt, MPiece.shift_S, MPiece.shift_regPart, MPiece.shift_evAt,
      MPiece.shift_off, shiftEvs_append, heightAt_shift k h (S + p.S) _ ps hp.2]
    congr 1
    rw [shiftEvs_eq_map, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    have := hp.1
    simp only [Function.comp, Prod.mk.injEq, and_true]
    omega

theorem heightAtK_shift (k h : Nat) : (q S L : Nat) → (ps : List MPiece) → OffsGe S ps →
    heightAtK P h q S L (ps.map (MPiece.shift k)) = (heightAtK P h q S L ps).map (shiftKE k)
  | _, _, _, [], _ => rfl
  | q, S, L, p :: ps, hp => by
    simp only [List.map_cons, heightAtK, MPiece.shift_S, MPiece.shift_regPart, MPiece.shift_evAt,
      MPiece.shift_off, List.map_append, heightAtK_shift k h (q + 1) (S + p.S) _ ps hp.2]
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    have := hp.1
    simp only [Function.comp, Prod.mk.injEq, and_true]
    omega

theorem MergeG.src_shift {m : MergeG} (h : m.OffsOK P) (j k : Nat) :
    (m.shift j k).src P = (m.src P).map (shiftH k) := by
  unfold MergeG.OffsOK at h
  simp only [MergeG.src, MergeG.pieces_shift]
  rcases hp : m.pieces P with _ | ps
  · rfl
  · rw [hp] at h
    simp only [Option.map_some, MergeG.srcOf, MergeG.shift_n, List.map_map, Option.some.injEq]
    refine List.map_congr_left fun i _ => ?_
    exact heightAt_shift P k i 0 0 ps h

theorem MergeG.srcK_shift {m : MergeG} (h : m.OffsOK P) (j k : Nat) :
    (m.shift j k).srcK P = (m.srcK P).map (shiftKE k) := by
  unfold MergeG.OffsOK at h
  simp only [MergeG.srcK, MergeG.pieces_shift]
  rcases hp : m.pieces P with _ | ps
  · rfl
  · rw [hp] at h
    simp only [Option.map_some, MergeG.srcKOf, MergeG.shift_n, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, heightAtK_shift P k i 0 0 0 ps h, List.map_reverse]

end Pieces

/-! ## Canonical orders and 3-cells -/

section Canon

variable (P : CheckedPres)

theorem canonAux_shift (tgt : Bool) (k : Nat) : (l : List MItem) →
    canonAux P tgt (l.map (MItem.shift k)) = shiftEvs k (canonAux P tgt l)
  | [] => rfl
  | .ev o i h :: r => by
    simp only [List.map_cons, MItem.shift, canonAux, shiftEvs_cons, canonAux_shift tgt k r]
  | .cell o g hts :: r => by
    simp only [List.map_cons, MItem.shift, canonAux]
    split
    · simp only [shiftEvs_append, shiftEvs_shiftEvs, canonAux_shift tgt k r]
    · exact canonAux_shift tgt k r

theorem cellsAux_shift (k : Nat) : (q : Nat) → (l : List MItem) →
    cellsAux P q (l.map (MItem.shift k)) = (cellsAux P q l).map (Ev3.shift 0 k)
  | _, [] => rfl
  | q, .ev o i h :: r => by
    simp only [List.map_cons, MItem.shift, cellsAux, cellsAux_shift k (q + 1) r]
  | q, .cell o g hts :: r => by
    simp only [List.map_cons, MItem.shift, cellsAux]
    split
    · simp only [List.map_cons, cellsAux_shift k _ r, Ev3.shift, Nat.add_zero]
    · exact cellsAux_shift k q r

theorem MergeG.canon_shift (j k : Nat) (m : MergeG) :
    (m.shift j k).canon P = shiftEvs k (m.canon P) := by
  simp only [MergeG.canon, MergeG.shift, ← List.map_reverse, canonAux_shift]

theorem MergeG.canon'_shift (j k : Nat) (m : MergeG) :
    (m.shift j k).canon' P = shiftEvs k (m.canon' P) := by
  simp only [MergeG.canon', MergeG.shift, ← List.map_reverse, canonAux_shift]

theorem MergeG.cells_shift (j k : Nat) (m : MergeG) :
    (m.shift j k).cells P = (m.cells P).map (Ev3.shift 0 k) := by
  simp only [MergeG.cells, MergeG.shift, ← List.map_reverse, cellsAux_shift]

theorem MergeG.keep_shift (j k i : Nat) (back : Bool) (m : MergeG) :
    (m.shift j k).keep (i + j) back = (m.keep i back).shift j k := by
  simp only [MergeG.keep, MergeG.shift, List.map_map]
  congr 2
  funext it
  cases it <;> rfl

end Canon

/-! ## The keyed sort -/

section Sorting

variable (P : CheckedPres) (k : Nat)

theorem InsOK_shift (x : KEv) : (L : List KEv) →
    (InsOK P (shiftKE k x) (L.map (shiftKE k)) ↔ InsOK P x L)
  | [] => Iff.rfl
  | y :: L => by
    simp only [List.map_cons, InsOK, InsOK_shift x L]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h'⟩
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h'⟩

theorem insK_shift (x : KEv) : (L : List KEv) → InsOK P x L →
    insK P (shiftKE k x) (L.map (shiftKE k)) = (insK P x L).map (shiftKE k)
  | [] => fun _ => rfl
  | y :: L => fun h => by
    simp only [List.map_cons, insK]
    split_ifs with hxy
    · rfl
    · have h' := h.resolve_left hxy
      simp only [List.map_cons, insK_shift x L h'.2]
      have := h'.1
      congr 1
      simp only [unshift, Prod.mk.injEq, and_true]
      omega

theorem sortK_shift : (L : List KEv) → SortOK P L →
    sortK P (L.map (shiftKE k)) = (sortK P L).map (shiftKE k)
  | [] => fun _ => rfl
  | x :: L => fun h => by
    simp only [List.map_cons, sortK, sortK_shift L h.1, insK_shift P k x _ h.2]

theorem SortOK_shift : (L : List KEv) → SortOK P L → SortOK P (L.map (shiftKE k))
  | [] => fun _ => trivial
  | x :: L => fun h => by
    refine ⟨SortOK_shift L h.1, ?_⟩
    rw [sortK_shift P k L h.1]
    exact (InsOK_shift P k x _).mpr h.2

theorem MergeG.Sorts.shift {m : MergeG} (hm : m.Sorts P) (hoff : m.OffsOK P) (j : Nat) :
    (m.shift j k).Sorts P := by
  refine ⟨?_, ?_⟩
  · rw [MergeG.srcK_shift P hoff]; exact SortOK_shift P k _ hm.1
  · rw [MergeG.srcK_shift P hoff, sortK_shift P k _ hm.1, MergeG.canon_shift, ← hm.2,
      List.map_map, shiftEvs_eq_map, List.map_map]
    rfl

end Sorting

end Diagram.Internal.Eval
