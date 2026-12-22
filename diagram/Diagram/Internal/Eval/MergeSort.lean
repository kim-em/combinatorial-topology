module

public import Diagram.Internal.Eval.ReadMerge

/-!
# Diagram.Internal.Eval.MergeSort — the sort of a disjoint merge cone is valid (PLAN §7.1 K1)

`MergeG.sorts_of_disjoint`: **every disjoint merge cone sorts** (`MergeG.Sorts`). The flat source
order of the cone (heights bottom to top, each right to left), sorted by item from right to left,
is valid and ends at the canonical order `canon`.

The proof follows the insertion sort from the end of the flat order. A *state* gives each piece
its stage, the number of its local events already applied. `canonK σ` is the canonical order
from the state `σ`: the pieces right to left, each with its remaining local events, at their
offsets in the word where the pieces to its left are at their stages (`canonK`). Then:

* the sort of the empty suffix is `canonK` at the top, where no events remain;
* inserting the next event `x` of piece `q` into `canonK σ'` gives `canonK σ`, where `σ'` is
  `σ` with `q` one stage further (`insK_canonK`). The event moves past the events of the pieces
  to its right; each of them lies right of its target block, because the pieces are disjoint and
  the local event lies in its local word (`MPiece.LocOK`);
* a height inserts its events left to right (`sort_height`), and the state at the bottom is
  zero, where `canonK` is `canon` (`canonK_zero`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

section SortProof

variable (P : CheckedPres)

/-! ## Local typing of a piece -/

/-- The local events of a piece have declared boundaries, and each lies in its local word. -/
def MPiece.LocOK (p : MPiece) : Prop :=
  ∀ m e, p.evs[m]? = some e →
    ∃ s t, bd2 P .cell e.2 = some (s, t) ∧ e.1 + s.cospans.length ≤ p.eLen P m

variable {P}

theorem evOK_len {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) :
    ∃ s t, bd2 P .cell e.2 = some (s, t) ∧ e.1 + s.cospans.length ≤ w.length := by
  obtain ⟨s, t, x, y, hst, -, -, -, -, h3, -, h5⟩ := h
  refine ⟨s, t, hst, ?_⟩
  have := congrArg List.length h3
  simp only [List.length_take, List.length_drop] at this
  omega

theorem seqOK_get {a b : Nat} : {w : Word} → {es : List Event} → seqOK P a b w es →
    ∀ {m : Nat} {e : Event}, es[m]? = some e → evOK P a b (seqApply P w (es.take m)) e
  | _, [], _, _, _, h => by simp at h
  | w, e' :: es, h, 0, e, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    exact h.1
  | w, e' :: es, h, m + 1, e, he => by
    simp only [List.getElem?_cons_succ] at he
    exact seqOK_get h.2 he

theorem locOK_of_seqOK {p : MPiece} {a b : Nat} (h : seqOK P a b p.w p.evs) : p.LocOK P :=
  fun _ _ he => evOK_len (seqOK_get h he)

theorem MPiece.eLen_succ {p : MPiece} (h : p.LocOK P) {m : Nat} {e : Event}
    (he : p.evs[m]? = some e) :
    p.eLen P (m + 1) + srcLen P e.2 = p.eLen P m + tgtLen P e.2 ∧
      e.1 + srcLen P e.2 ≤ p.eLen P m := by
  obtain ⟨s, t, hst, hle⟩ := h m e he
  rw [srcLen_eq hst, tgtLen_eq hst]
  refine ⟨?_, hle⟩
  simp only [MPiece.eLen, List.take_add_one, he, Option.toList_some, seqApply_append, seqApply,
    evApply, hst, List.length_append, List.length_take, List.length_drop]
  simp only [MPiece.eLen] at hle
  omega

/-! ## Insertion -/

theorem insK_append_gt (x : KEv) : (A B : List KEv) → (∀ y ∈ A, x.2 < y.2) →
    insK P x (A ++ B) = A.map (fun y => (unshift P x.1 y.1, y.2)) ++ insK P x B
  | [], _, _ => rfl
  | y :: A, B, h => by
    have hy := h y (by simp)
    simp only [List.cons_append, insK, show ¬ y.2 ≤ x.2 by omega, ↓reduceIte, List.map_cons]
    rw [insK_append_gt x A B fun z hz => h z (by simp [hz])]

theorem insK_le (x : KEv) : (B : List KEv) → (∀ y ∈ B, y.2 ≤ x.2) → insK P x B = x :: B
  | [], _ => rfl
  | y :: B, h => by simp [insK, h y (by simp)]

theorem insK_append_le (x : KEv) : (A B : List KEv) → (∀ y ∈ B, y.2 ≤ x.2) →
    insK P x (A ++ B) = insK P x A ++ B
  | [], B, h => by rw [List.nil_append, insK_le x B h]; rfl
  | y :: A, B, h => by
    simp only [List.cons_append, insK]
    split_ifs
    · rfl
    · rw [insK_append_le x A B h, List.cons_append]

theorem insOK_append_gt (x : KEv) : (A B : List KEv) →
    (∀ y ∈ A, x.2 < y.2 ∧ x.1.1 + tgtLen P x.1.2 ≤ y.1.1) → InsOK P x B → InsOK P x (A ++ B)
  | [], _, _, hB => hB
  | y :: A, B, h, hB => by
    have hy := h y (by simp)
    exact Or.inr ⟨hy.2, insOK_append_gt x A B (fun z hz => h z (by simp [hz])) hB⟩

theorem insOK_le (x : KEv) : (B : List KEv) → (∀ y ∈ B, y.2 ≤ x.2) → InsOK P x B
  | [], _ => trivial
  | y :: _, h => Or.inl (h y (by simp))

theorem insOK_append_le (x : KEv) : (A B : List KEv) → InsOK P x A → (∀ y ∈ B, y.2 ≤ x.2) →
    InsOK P x (A ++ B)
  | [], B, _, hB => insOK_le x B hB
  | y :: A, B, hA, hB => by
    rcases hA with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, insOK_append_le x A B h2 hB⟩

/-! ## The canonical order from a state -/

variable (P)

/-- **The canonical order from the state `σ`** (`σ q p` is the stage of the piece `p` at
position `q`): the pieces right to left, each with its local events from its stage on, at their
offsets in the word where the pieces to its left are at their stages. `S` and `L` are the
lengths, in `W₀` and in that word, of the pieces to the left; `q` is the position of the first
piece. -/
def canonK (σ : Nat → MPiece → Nat) : Nat → Nat → Nat → List MPiece → List KEv
  | _, _, _, [] => []
  | q, S, L, p :: ps =>
    canonK σ (q + 1) (S + p.S) (L + p.eLen P (σ q p)) ps ++
      (p.evs.drop (σ q p)).map fun e => ((p.off + L - S + e.1, e.2), q)

/-- The length of the pieces in the word at the state `σ`. -/
def accL (σ : Nat → MPiece → Nat) : Nat → List MPiece → Nat
  | _, [] => 0
  | q, p :: ps => p.eLen P (σ q p) + accL σ (q + 1) ps

/-- The length of the pieces in `W₀`. -/
def accS (ps : List MPiece) : Nat := (ps.map MPiece.S).sum

/-- Two states agree on the pieces. -/
def Agree (σ τ : Nat → MPiece → Nat) : Nat → List MPiece → Prop
  | _, [] => True
  | q, p :: ps => σ q p = τ q p ∧ Agree σ τ (q + 1) ps

/-- The blocks of the pieces are disjoint, left to right, and start at `o` or later. -/
def Offs (o : Nat) (ps : List MPiece) : Prop :=
  ps.Pairwise (fun p q => p.off + p.S ≤ q.off) ∧ ∀ p ∈ ps, o ≤ p.off

variable {P}

theorem Offs.tail {o : Nat} {p : MPiece} {ps : List MPiece} (h : Offs o (p :: ps)) :
    Offs (p.off + p.S) ps :=
  ⟨(List.pairwise_cons.mp h.1).2, fun q hq => (List.pairwise_cons.mp h.1).1 q hq⟩

theorem Offs.mono {o o' : Nat} {ps : List MPiece} (h : Offs o ps) (ho : o' ≤ o) : Offs o' ps :=
  ⟨h.1, fun p hp => le_trans ho (h.2 p hp)⟩

theorem Offs.append : {o : Nat} → {A B : List MPiece} → Offs o (A ++ B) → Offs (o + accS A) B
  | o, [], B, h => by simpa [accS] using h
  | o, a :: A, B, h => by
    have h' := Offs.append (A := A) (B := B) (h.tail.mono (o := a.off + a.S) le_rfl)
    refine h'.mono ?_
    have := h.2 a (by simp)
    simp only [accS, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem Agree.refl (σ : Nat → MPiece → Nat) : (q : Nat) → (ps : List MPiece) → Agree σ σ q ps
  | _, [] => trivial
  | q, _ :: ps => ⟨rfl, Agree.refl σ (q + 1) ps⟩

theorem Agree.append {σ τ : Nat → MPiece → Nat} : {q : Nat} → {A B : List MPiece} →
    Agree σ τ q (A ++ B) ↔ Agree σ τ q A ∧ Agree σ τ (q + A.length) B
  | q, [], B => by simp [Agree]
  | q, a :: A, B => by
    have := Agree.append (σ := σ) (τ := τ) (q := q + 1) (A := A) (B := B)
    simp only [List.cons_append, Agree, this, List.length_cons]
    rw [show q + 1 + A.length = q + (A.length + 1) by omega]
    tauto

theorem canonK_congr {σ τ : Nat → MPiece → Nat} : {q S L : Nat} → {ps : List MPiece} →
    Agree σ τ q ps → canonK P σ q S L ps = canonK P τ q S L ps
  | _, _, _, [], _ => rfl
  | q, S, L, p :: ps, h => by
    simp only [canonK, h.1, canonK_congr (L := L + p.eLen P (τ q p)) h.2]

theorem accL_congr {σ τ : Nat → MPiece → Nat} : {q : Nat} → {ps : List MPiece} →
    Agree σ τ q ps → accL P σ q ps = accL P τ q ps
  | _, [], _ => rfl
  | q, p :: ps, h => by simp only [accL, h.1, accL_congr h.2]

theorem canonK_key (σ : Nat → MPiece → Nat) : {q S L : Nat} → {ps : List MPiece} →
    ∀ y ∈ canonK P σ q S L ps, q ≤ y.2 ∧ y.2 < q + ps.length
  | _, _, _, [], y, hy => by simp [canonK] at hy
  | q, S, L, p :: ps, y, hy => by
    simp only [canonK, List.mem_append, List.mem_map] at hy
    rcases hy with hy | ⟨e, -, rfl⟩
    · have := canonK_key σ y hy
      simp only [List.length_cons]
      omega
    · simp

theorem canonK_append (σ : Nat → MPiece → Nat) : (q S L : Nat) → (A B : List MPiece) →
    canonK P σ q S L (A ++ B) =
      canonK P σ (q + A.length) (S + accS A) (L + accL P σ q A) B ++ canonK P σ q S L A
  | q, S, L, [], B => by simp [canonK, accS, accL]
  | q, S, L, a :: A, B => by
    simp only [List.cons_append, canonK]
    rw [canonK_append σ (q + 1) (S + a.S) (L + a.eLen P (σ q a)) A B]
    simp only [accS, accL, List.map_cons, List.sum_cons, List.length_cons, List.append_assoc]
    congr 2 <;> omega

/-- Shift the offset of a keyed event. -/
def addK (c : Nat) (y : KEv) : KEv := ((y.1.1 + c, y.1.2), y.2)

theorem canonK_addL (σ : Nat → MPiece → Nat) : {q S L c : Nat} → {ps : List MPiece} →
    Offs S ps → canonK P σ q S (L + c) ps = (canonK P σ q S L ps).map (addK c)
  | _, _, _, _, [], _ => rfl
  | q, S, L, c, p :: ps, h => by
    have hp := h.2 p (by simp)
    have ih := canonK_addL σ (q := q + 1) (S := S + p.S) (L := L + p.eLen P (σ q p)) (c := c)
      (h.tail.mono (by omega))
    simp only [canonK, List.map_append, List.map_map]
    rw [show L + c + p.eLen P (σ q p) = L + p.eLen P (σ q p) + c by omega, ih]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp, addK, Prod.mk.injEq, and_true]
    omega

theorem canonK_lb (σ : Nat → MPiece → Nat) : {o q S L : Nat} → {ps : List MPiece} →
    Offs o ps → S ≤ o → ∀ y ∈ canonK P σ q S L ps, o + L ≤ y.1.1 + S
  | _, _, _, _, [], _, _, y, hy => by simp [canonK] at hy
  | o, q, S, L, p :: ps, h, hS, y, hy => by
    have hp := h.2 p (by simp)
    simp only [canonK, List.mem_append, List.mem_map] at hy
    rcases hy with hy | ⟨e, -, rfl⟩
    · have := canonK_lb σ h.tail (by omega) y hy
      omega
    · simp only
      omega

/-! ## One insertion -/

/-- **Inserting the next event of the first piece** into the canonical order of the state
where that piece is one stage further gives the canonical order. -/
theorem insK_here {σ σ' : Nat → MPiece → Nat} {q S L : Nat} {p : MPiece} {ps : List MPiece}
    {e : Event} (hA : Agree σ' σ (q + 1) ps) (hq : σ' q p = σ q p + 1) (hp : p.LocOK P)
    (he : p.evs[σ q p]? = some e) (ho : Offs S (p :: ps)) :
    insK P ((p.off + L - S + e.1, e.2), q) (canonK P σ' q S L (p :: ps)) =
        canonK P σ q S L (p :: ps) ∧
      InsOK P ((p.off + L - S + e.1, e.2), q) (canonK P σ' q S L (p :: ps)) := by
  obtain ⟨hlen, hle⟩ := MPiece.eLen_succ hp he
  have hpo := ho.2 p (by simp)
  have hT := ho.tail
  have hd : p.evs.drop (σ q p) = e :: p.evs.drop (σ q p + 1) := by
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp he).1]
    rw [(List.getElem?_eq_some_iff.mp he).2]
  simp only [canonK, hq]
  rw [canonK_congr (L := L + p.eLen P (σ q p + 1)) hA]
  have hR := fun L => canonK_addL (P := P) σ (q := q + 1) (S := S + p.S) (L := 0) (c := L)
    (ps := ps) (hT.mono (by omega))
  simp only [Nat.zero_add] at hR
  have hkey := canonK_key (P := P) σ (q := q + 1) (S := S + p.S) (L := L + p.eLen P (σ q p + 1))
    (ps := ps)
  have hlb := canonK_lb (P := P) σ (q := q + 1) (S := S + p.S) (L := L + p.eLen P (σ q p + 1))
    hT (by omega)
  have hE : ∀ y ∈ (p.evs.drop (σ q p + 1)).map (fun e => ((p.off + L - S + e.1, e.2), q)),
      y.2 ≤ q := by
    intro y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact le_rfl
  constructor
  · rw [insK_append_gt _ _ _ fun y hy => by have := hkey y hy; simp only; omega,
      insK_le _ _ hE, hd, hR (L + p.eLen P (σ q p + 1)), hR (L + p.eLen P (σ q p)),
      List.map_map, List.map_cons]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp, addK, unshift, Prod.mk.injEq, and_true]
    omega
  · refine insOK_append_gt _ _ _ (fun y hy => ⟨by have := hkey y hy; simp only; omega, ?_⟩)
      (insOK_le _ _ hE)
    have := hlb y hy
    simp only
    omega

/-- **One insertion**: inserting the next event of the piece at position `|A|` into the
canonical order of the state where that piece is one stage further gives the canonical order of
the state. -/
theorem insK_canonK {σ σ' : Nat → MPiece → Nat} {A B : List MPiece} {p : MPiece} {e : Event}
    (hA : Agree σ' σ 0 A) (hB : Agree σ' σ (A.length + 1) B)
    (hq : σ' A.length p = σ A.length p + 1) (hp : p.LocOK P)
    (he : p.evs[σ A.length p]? = some e) (ho : Offs 0 (A ++ p :: B)) :
    insK P ((p.off + accL P σ 0 A - accS A + e.1, e.2), A.length)
        (canonK P σ' 0 0 0 (A ++ p :: B)) = canonK P σ 0 0 0 (A ++ p :: B) ∧
      InsOK P ((p.off + accL P σ 0 A - accS A + e.1, e.2), A.length)
        (canonK P σ' 0 0 0 (A ++ p :: B)) := by
  have ho' := Offs.append ho
  simp only [Nat.zero_add] at ho'
  have hkey : ∀ y ∈ canonK P σ 0 0 0 A, y.2 ≤ A.length := fun y hy => by
    have := canonK_key (P := P) σ y hy; omega
  obtain ⟨h1, h2⟩ := insK_here (P := P) (q := A.length) (S := accS A) (L := accL P σ 0 A) hB hq hp
    he ho'
  have e1 := canonK_append (P := P) σ' 0 0 0 A (p :: B)
  have e2 := canonK_append (P := P) σ 0 0 0 A (p :: B)
  simp only [Nat.zero_add] at e1 e2
  rw [accL_congr hA, canonK_congr (ps := A) hA] at e1
  rw [e1, e2]
  exact ⟨by rw [insK_append_le _ _ _ hkey, h1], insOK_append_le _ _ _ h2 hkey⟩

/-! ## Stages of strictly increasing heights -/

theorem stage_succ_aux (k : Nat) : (l : List Nat) → l.Pairwise (· < ·) →
    (l.filter (· < k + 1)).length = (l.filter (· < k)).length +
      (if l[(l.filter (· < k)).length]? = some k then 1 else 0)
  | [], _ => by simp
  | h :: t, hl => by
    have ht := List.pairwise_cons.mp hl
    rcases Nat.lt_trichotomy h k with hk | rfl | hk
    · have ih := stage_succ_aux k t ht.2
      simp only [List.filter_cons, show decide (h < k + 1) = true by simp; omega,
        show decide (h < k) = true by simpa using hk, ↓reduceIte, List.length_cons,
        List.getElem?_cons_succ]
      omega
    · have e1 : t.filter (· < h) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
        have := ht.1 x hx; simp; omega
      have e2 : t.filter (· < h + 1) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
        have := ht.1 x hx; simp; omega
      simp [e1, e2]
    · have e1 : t.filter (· < k) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
        have := ht.1 x hx; simp; omega
      have e2 : t.filter (· < k + 1) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
        have := ht.1 x hx; simp; omega
      simp only [List.filter_cons, show ¬ (h < k + 1) by omega, show ¬ h < k by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte, e1, e2, List.length_nil,
        List.getElem?_cons_zero, Option.some.injEq]
      simp only [show h ≠ k by omega, ↓reduceIte]

theorem MPiece.stage_succ {p : MPiece} (h : p.hts.Pairwise (· < ·)) (k : Nat) :
    p.stage (k + 1) = p.stage k + (if p.onHt k then 1 else 0) := by
  simp only [MPiece.stage, MPiece.onHt, stage_succ_aux k p.hts h]
  congr 1
  by_cases hk : p.hts[(p.hts.filter (· < k)).length]? = some k <;> simp [hk]

theorem MPiece.stage_lt {p : MPiece} {k : Nat} (h : p.onHt k = true) :
    p.stage k < p.hts.length := by
  simp only [MPiece.onHt, beq_iff_eq] at h
  exact (List.getElem?_eq_some_iff.mp h).1

/-! ## A height -/

/-- The state between the heights `k` and `k + 1` after the events of the first `i` pieces at
height `k`. -/
def midSt (k i : Nat) : Nat → MPiece → Nat := fun q p => if q < i then p.est k else p.est (k + 1)

/-- The state below height `k`. -/
def htSt (k : Nat) : Nat → MPiece → Nat := fun _ p => p.est k

/-- The state between the heights `k` and `k + 1` after the events of the first `i` pieces at
height `k`, with the piece `i` at the stage `x`. -/
def chSt (k i x : Nat) : Nat → MPiece → Nat := fun q p =>
  if q < i then p.est k else if q = i then x else p.est (k + 1)

variable (P) in
/-- Well-formed pieces: strictly increasing heights, one per local height, and local typing. -/
def PiecesOK (ps : List MPiece) : Prop :=
  ∀ p ∈ ps, p.hts.Pairwise (· < ·) ∧ p.hts.length = p.lh.length ∧ p.LocOK P

/-! ## The local events of a height -/

theorem flat_take_succ {lh : List (List Event)} {m : Nat} (hm : m < lh.length) :
    flat (lh.take (m + 1)) = flat (lh.take m) ++ lh[m].reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm, flat_append]
  simp [flat]

theorem flat_drop {lh : List (List Event)} {m : Nat} (hm : m < lh.length) :
    flat (lh.drop m) = lh[m].reverse ++ flat (lh.drop (m + 1)) := by
  rw [List.drop_eq_getElem_cons hm, flat_cons]

theorem flat_eq_take_drop (lh : List (List Event)) (m : Nat) :
    flat lh = flat (lh.take m) ++ flat (lh.drop m) := by
  rw [← flat_append, List.take_append_drop]

/-- The events of a piece at height `k`, and the stage above it. -/
theorem MPiece.est_succ {p : MPiece} (h : p.hts.Pairwise (· < ·)) (hl : p.hts.length = p.lh.length)
    (k : Nat) :
    p.est (k + 1) = p.est k + (p.evAt k).length ∧
      (p.evs.drop (p.est k)).take (p.evAt k).length = (p.evAt k).reverse := by
  by_cases hon : p.onHt k = true
  · have hlt : p.stage k < p.lh.length := hl ▸ MPiece.stage_lt hon
    have hst : p.stage (k + 1) = p.stage k + 1 := by simp [MPiece.stage_succ h k, hon]
    have hev : p.evAt k = p.lh[p.stage k] := by
      simp [MPiece.evAt, hon, MPiece.lhAt, List.getElem?_eq_getElem hlt]
    refine ⟨?_, ?_⟩
    · simp only [MPiece.est, MPiece.evc, hst, hev, flat_take_succ hlt, List.length_append,
        List.length_reverse]
    · simp only [MPiece.est, MPiece.evc, MPiece.evs, hev]
      rw [flat_eq_take_drop p.lh (p.stage k), List.drop_left, flat_drop hlt]
      simp
  · have hst : p.stage (k + 1) = p.stage k := by simp [MPiece.stage_succ h k, hon]
    have hev : p.evAt k = [] := by simp [MPiece.evAt, hon]
    simp [MPiece.est, hst, hev]

/-! ## A height -/

theorem agree_of_get {σ τ : Nat → MPiece → Nat} : (q : Nat) → (ps : List MPiece) →
    (∀ i (hi : i < ps.length), σ (q + i) ps[i] = τ (q + i) ps[i]) → Agree σ τ q ps
  | _, [], _ => trivial
  | q, p :: ps, h => ⟨by have := h 0 (by simp); rwa [Nat.add_zero, List.getElem_cons_zero] at this,
      agree_of_get (q + 1) ps fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this⟩

/-- Agreement on `A ++ p :: B`, position by position. -/
theorem agree_split {σ τ : Nat → MPiece → Nat} {A B : List MPiece} {p : MPiece}
    (hA : ∀ i, i < A.length → ∀ x, σ i x = τ i x) (hp : σ A.length p = τ A.length p)
    (hB : ∀ i, A.length < i → ∀ x, σ i x = τ i x) : Agree σ τ 0 (A ++ p :: B) := by
  refine agree_of_get 0 _ fun i hi => ?_
  rw [Nat.zero_add]
  rcases Nat.lt_trichotomy i A.length with h | rfl | h
  · exact hA i h _
  · simpa using hp
  · exact hB i h _

theorem agree_chSt_left (k i x y : Nat) : (q : Nat) → (A : List MPiece) → q + A.length ≤ i →
    Agree (chSt k i x) (chSt k i y) q A
  | _, [], _ => trivial
  | q, a :: A, h => by
    simp only [List.length_cons] at h
    exact ⟨by simp [chSt, show q < i by omega], agree_chSt_left k i x y (q + 1) A (by omega)⟩

theorem agree_chSt_right (k i x y : Nat) : (q : Nat) → (B : List MPiece) → i < q →
    Agree (chSt k i x) (chSt k i y) q B
  | _, [], _ => trivial
  | q, b :: B, h => ⟨by simp [chSt, show ¬ q < i by omega, show q ≠ i by omega],
      agree_chSt_right k i x y (q + 1) B (by omega)⟩

theorem agree_chSt_htSt (k i x : Nat) : (q : Nat) → (A : List MPiece) → q + A.length ≤ i →
    Agree (chSt k i x) (htSt k) q A
  | _, [], _ => trivial
  | q, a :: A, h => by
    simp only [List.length_cons] at h
    exact ⟨by simp [chSt, htSt, show q < i by omega], agree_chSt_htSt k i x (q + 1) A (by omega)⟩

theorem accL_regPart (k : Nat) : (q : Nat) → (A : List MPiece) →
    accL P (htSt k) q A = (A.map fun p => (p.regPart P k).1).sum
  | _, [] => rfl
  | q, a :: A => by simp [accL, accL_regPart k (q + 1) A, htSt, MPiece.regPart, MPiece.est,
      MPiece.regLen]

/-- **The local events of a piece at a height insert one by one**, right to left in the flat
order (so left to right in the height): from the state with the piece `|A|` at stage `s + |l|`
to the state with it at stage `s`. -/
theorem insert_chunk (k : Nat) {A B : List MPiece} {p : MPiece} (hp : p.LocOK P)
    (ho : Offs 0 (A ++ p :: B)) (T : List KEv) (hT : SortOK P T) :
    (l : List Event) → (s : Nat) → (p.evs.drop s).take l.length = l →
    sortK P T = canonK P (chSt k A.length (s + l.length)) 0 0 0 (A ++ p :: B) →
    SortOK P (l.map (fun e => ((p.off + accL P (htSt k) 0 A - accS A + e.1, e.2), A.length)) ++ T) ∧
      sortK P (l.map (fun e => ((p.off + accL P (htSt k) 0 A - accS A + e.1, e.2), A.length)) ++ T) =
        canonK P (chSt k A.length s) 0 0 0 (A ++ p :: B)
  | [], s, _, hs => ⟨by simpa using hT, by simpa using hs⟩
  | x :: l, s, hl, hs => by
    have hs' : s < p.evs.length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at hl
      simp at hl
    rw [List.drop_eq_getElem_cons hs', List.length_cons, List.take_succ_cons] at hl
    obtain ⟨hx, hl'⟩ := List.cons.inj hl
    replace hx : p.evs[s]? = some x := by rw [List.getElem?_eq_getElem hs', hx]
    obtain ⟨ih1, ih2⟩ := insert_chunk k hp ho T hT l (s + 1) hl'
      (by rw [hs]; congr 2; simp; omega)
    have hA1 := agree_chSt_left k A.length (s + 1) s 0 A (by omega)
    have hB1 := agree_chSt_right k A.length (s + 1) s (A.length + 1) B (by omega)
    have hq : chSt k A.length (s + 1) A.length p = chSt k A.length s A.length p + 1 := by
      simp [chSt]
    have he : p.evs[chSt k A.length s A.length p]? = some x := by simpa [chSt] using hx
    have hAcc : accL P (htSt k) 0 A = accL P (chSt k A.length s) 0 A :=
      (accL_congr (agree_chSt_htSt k A.length s 0 A (by omega))).symm
    obtain ⟨h1, h2⟩ := insK_canonK (P := P) hA1 hB1 hq hp he ho
    rw [← hAcc] at h1 h2
    simp only [List.map_cons, List.cons_append, SortOK, sortK, ih2]
    exact ⟨⟨ih1, h2⟩, h1⟩

/-- **A height inserts its events.** From the sorted suffix at the state after the events of
the first `|A|` pieces at height `k`, the remaining events of that height, inserted, give the
canonical order below the height. -/
theorem sort_height (k : Nat) (all : List MPiece) (hok : PiecesOK P all) (ho : Offs 0 all) :
    (B A : List MPiece) → A ++ B = all → (T : List KEv) → SortOK P T →
    sortK P T = canonK P (midSt k A.length) 0 0 0 all →
    SortOK P ((heightAtK P k A.length (accS A) (accL P (htSt k) 0 A) B).reverse ++ T) ∧
      sortK P ((heightAtK P k A.length (accS A) (accL P (htSt k) 0 A) B).reverse ++ T) =
        canonK P (htSt k) 0 0 0 all
  | [], A, hAB, T, hT, hs => by
    simp only [List.append_nil] at hAB
    subst hAB
    refine ⟨by simpa [heightAtK] using hT, ?_⟩
    simp only [heightAtK, List.reverse_nil, List.nil_append, hs]
    refine canonK_congr (agree_of_get 0 _ fun i hi => ?_)
    simp [midSt, htSt, hi]
  | p :: B, A, hAB, T, hT, hs => by
    have hpo := hok p (by rw [← hAB]; simp)
    obtain ⟨hst, hpre⟩ := MPiece.est_succ hpo.1 hpo.2.1 k
    subst hAB
    have hstep := insert_chunk (P := P) k hpo.2.2 ho T hT (p.evAt k).reverse (p.est k)
      (by rw [List.length_reverse, hpre]) (by
        rw [hs, List.length_reverse, ← hst]
        refine canonK_congr (agree_split (fun i hi x => ?_) ?_ (fun i hi x => ?_))
        · simp [midSt, chSt, hi]
        · simp [midSt, chSt]
        · simp [midSt, chSt, show ¬ i < A.length by omega, show i ≠ A.length by omega])
    have hstep2 : canonK P (chSt k A.length (p.est k)) 0 0 0 (A ++ p :: B) =
        canonK P (midSt k (A ++ [p]).length) 0 0 0 (A ++ p :: B) := by
      refine canonK_congr (agree_split (fun i hi x => ?_) ?_ (fun i hi x => ?_))
      · simp [midSt, chSt, hi, show i < A.length + 1 by omega]
      · simp [midSt, chSt]
      · simp [midSt, chSt, show ¬ i < A.length by omega, show i ≠ A.length by omega,
          show ¬ i < A.length + 1 by omega]
    rw [hstep2] at hstep
    have ih := sort_height k (A ++ p :: B) hok ho B (A ++ [p]) (by simp) _ hstep.1 hstep.2
    have e1 : accS (A ++ [p]) = accS A + p.S := by simp [accS]
    have e2 : accL P (htSt k) 0 (A ++ [p]) = accL P (htSt k) 0 A + (p.regPart P k).1 := by
      rw [accL_regPart, accL_regPart]; simp
    rw [List.length_append, List.length_singleton, e1, e2] at ih
    have e3 : heightAtK P k A.length (accS A) (accL P (htSt k) 0 A) (p :: B) =
        (p.evAt k).map (fun e => ((p.off + accL P (htSt k) 0 A - accS A + e.1, e.2),
          A.length)) ++
        heightAtK P k (A.length + 1) (accS A + p.S) (accL P (htSt k) 0 A + (p.regPart P k).1) B :=
      rfl
    rw [e3, List.reverse_append, List.append_assoc, ← List.map_reverse]
    exact ih

/-! ## All heights -/

theorem canonK_top (σ : Nat → MPiece → Nat) : {q S L : Nat} → {ps : List MPiece} →
    (∀ p ∈ ps, ∀ q, p.evs.length ≤ σ q p) → canonK P σ q S L ps = []
  | _, _, _, [], _ => rfl
  | q, S, L, p :: ps, h => by
    simp only [canonK, List.append_eq_nil_iff, List.map_eq_nil_iff, List.drop_eq_nil_iff]
    exact ⟨canonK_top σ fun p' hp' => h p' (by simp [hp']), h p (by simp) q⟩

theorem sortK_append (A T : List KEv) : sortK P (A ++ T) = A.foldr (insK P) (sortK P T) := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [sortK, ih]

theorem midSt_zero (k : Nat) : midSt k 0 = htSt (k + 1) := by
  funext q p; simp [midSt, htSt]

/-- **The sort of all heights from `k` up** is valid and ends at the canonical order below `k`. -/
theorem sort_from (n : Nat) (ps : List MPiece) (hok : PiecesOK P ps) (ho : Offs 0 ps)
    (hn : ∀ p ∈ ps, ∀ h ∈ p.hts, h < n) : (r k : Nat) → k + r = n →
    SortOK P (((List.range' k r).map fun k => (heightAtK P k 0 0 0 ps).reverse).flatten) ∧
      sortK P (((List.range' k r).map fun k => (heightAtK P k 0 0 0 ps).reverse).flatten) =
        canonK P (htSt k) 0 0 0 ps
  | 0, k, hk => by
    refine ⟨trivial, ?_⟩
    simp only [List.range'_zero, List.map_nil, List.flatten_nil, sortK]
    refine (canonK_top _ fun p hp _ => ?_).symm
    have hp' := hok p hp
    simp only [htSt, MPiece.est, MPiece.evc, MPiece.stage, MPiece.evs]
    rw [List.filter_eq_self.mpr (fun h hh => by
      have := hn p hp h hh; simp only [decide_eq_true_eq]; omega),
      hp'.2.1, List.take_length]
  | r + 1, k, hk => by
    obtain ⟨h1, h2⟩ := sort_from n ps hok ho hn r (k + 1) (by omega)
    have := sort_height (P := P) k ps hok ho ps [] (by simp) _ h1 (by rw [h2, List.length_nil,
      midSt_zero])
    simp only [List.length_nil, accS, List.map_nil, List.sum_nil, accL] at this
    simp only [List.range'_succ, List.map_cons, List.flatten_cons]
    exact this

/-! ## The bottom -/

theorem canonK_zero (back : Bool) : (items : List MItem) → (ps : List MPiece) →
    items.mapM (MItem.piece P back) = some ps → (q S : Nat) →
    (canonK P (htSt 0) q S S ps).map Prod.fst = canonAux P back items.reverse
  | [], ps, h, q, S => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | it :: items, ps, h, q, S => by
    obtain ⟨p, ps', hp, hps, rfl⟩ := mapM_cons_some h
    have hst : ∀ p : MPiece, htSt 0 q p = 0 := fun p => by
      simp [htSt, MPiece.est, MPiece.evc, MPiece.stage]
    have hrl : p.eLen P 0 = p.S := rfl
    have ih := canonK_zero back items ps' hps (q + 1) (S + p.S)
    have hcat : ∀ (l r : List MItem), canonAux P back (l ++ r) = canonAux P back l ++
        canonAux P back r := by
      intro l r
      induction l with
      | nil => rfl
      | cons x l ihl =>
        rcases x with ⟨o, i, h⟩ | ⟨o, g, hts⟩
        · simp [canonAux, ihl]
        · simp only [List.cons_append, canonAux]
          rcases bd3Ev? P g with _ | d <;> simp [ihl]
    simp only [canonK, hst, hrl, List.drop_zero, List.map_append, ih, List.reverse_cons, hcat,
      List.map_map]
    congr 1
    simp only [Nat.add_sub_cancel]
    rcases it with ⟨o, i, h⟩ | ⟨o, g, hts⟩
    · simp only [MItem.piece] at hp
      split at hp
      · obtain rfl := Option.some.inj hp
        simp [canonAux, MPiece.evs, flat]
      · cases hp
    · simp only [MItem.piece] at hp
      split at hp
      · rename_i A d hA hd
        split at hp
        · obtain rfl := Option.some.inj hp
          simp only [canonAux, hd, List.append_nil, MPiece.evs]
          rw [show flat (if back = true then d.hs' else d.hs) = if back = true then d.es' else d.es
            by cases back <;> simp [d.hes, d.hes']]
          generalize (if back = true then d.es' else d.es) = es
          induction es with
          | nil => rfl
          | cons e es ihe => simp [shiftEvs, ihe, Nat.add_comm]
        · cases hp
      · cases hp

/-! ## Disjoint merge cones sort -/

theorem mem_mapM_inv {α β : Type} {f : α → Option β} : {l : List α} → {l' : List β} →
    l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], l', h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hy
  | a :: l, l', h, y, hy => by
    obtain ⟨z, r, hz, hr, rfl⟩ := mapM_cons_some h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self .., hz⟩
    · obtain ⟨x, hx, hfx⟩ := mem_mapM_inv hr y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem piece_ok {back : Bool} {it : MItem} {p : MPiece} (h : it.piece P back = some p) :
    p.LocOK P := by
  rcases it with ⟨o, i, hh⟩ | ⟨o, g, hts⟩
  · simp only [MItem.piece] at h
    split at h
    · rename_i c s t hc hst
      obtain rfl := Option.some.inj h
      intro m e he
      change ([(0, i)] : List Event)[m]? = some e at he
      rcases m with _ | m
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        exact ⟨s, t, hst, by simp [MPiece.eLen, seqApply]⟩
      · simp at he
    · cases h
  · simp only [MItem.piece] at h
    split at h
    · rename_i A d hA hd
      split at h
      · obtain rfl := Option.some.inj h
        cases back
        · exact locOK_of_seqOK (a := d.a) (b := d.b) (show seqOK P d.a d.b d.w (flat d.hs) from
            d.hes ▸ d.ok)
        · exact locOK_of_seqOK (a := d.a) (b := d.b) (show seqOK P d.a d.b d.w (flat d.hs') from
            d.hes' ▸ d.ok')
      · cases h
    · cases h

/-- **A merge cone sorts** if its blocks are disjoint and left to right and each piece has
strictly increasing heights below `n`, one per local height. -/
theorem MergeG.sorts_of_pieces {m : MergeG} {ps : List MPiece} (hps : m.pieces P = some ps)
    (hd : ps.Pairwise (fun p q => p.off + p.S ≤ q.off))
    (hw : ∀ p ∈ ps, p.hts.Pairwise (· < ·) ∧ p.hts.length = p.lh.length ∧ ∀ h ∈ p.hts, h < m.n) :
    m.Sorts P := by
  have hok : PiecesOK P ps := fun p hp => by
    obtain ⟨it, -, hit⟩ := mem_mapM_inv hps p hp
    exact ⟨(hw p hp).1, (hw p hp).2.1, piece_ok hit⟩
  have ho : Offs 0 ps := ⟨hd, fun _ _ => Nat.zero_le _⟩
  obtain ⟨h1, h2⟩ := sort_from (P := P) m.n ps hok ho (fun p hp => (hw p hp).2.2) m.n 0 (by omega)
  have hsrc : m.srcK P = ((List.range' 0 m.n).map fun k => (heightAtK P k 0 0 0 ps).reverse).flatten := by
    simp [MergeG.srcK, hps, MergeG.srcKOf, List.range_eq_range']
  refine ⟨hsrc ▸ h1, ?_⟩
  rw [hsrc, h2]
  exact canonK_zero (P := P) m.back m.items ps hps 0 0

/-- **Every disjoint merge cone sorts**: the sort of its flat source order by item is valid and
ends at its canonical order. -/
theorem MergeG.sorts_of_disjoint {m : MergeG} (h : m.Disjoint P) : m.Sorts P := by
  obtain ⟨ps, hps, hd, hw, -⟩ := h
  exact MergeG.sorts_of_pieces hps hd hw

end SortProof

end Diagram.Internal.Eval
