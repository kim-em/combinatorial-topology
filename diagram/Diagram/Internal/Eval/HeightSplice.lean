module

public import Diagram.Internal.Eval.MergeSort
public import Diagram.Typing.ShiftComp

/-!
# Diagram.Internal.Eval.HeightSplice — the code of a source height of a merge cone (PLAN §7.1 K1)

`heightCode_heightAt`: the code of the source height `k` of a merge cone (`heightAt`) is the
splice of the pieces' local height codes (`MPiece.locCode`). The forward leg is spliced on the
pieces' local regular slices below the height, the backward leg on those above it. This is the
source side of the code of a merge cone as a splice, for K2's `MergeCover`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

variable (P : CheckedPres)

/-- The local code of a piece at source height `k`: the code of its local height there, in local
coordinates, or the identity. -/
def MPiece.locCode (p : MPiece) (k : Nat) : Cospan (Rew 1) :=
  (heightCode P (p.evAt k)).getD ⟨Rew.id 1, Rew.id 1⟩

variable {P}

theorem shift1_shift1 (a b : Nat) (r : Rew 1) :
    Rew.shift 1 [a] (Rew.shift 1 [b] r) = Rew.shift 1 [b + a] r := by
  rw [Diagram.Typing.shift_shift]
  simp [Diagram.Typing.addOff, Nat.add_comm]

theorem shL_append (o : Nat) (r r' : List (Cone Rew0)) : shL o (r ++ r') = shL o r ++ shL o r' :=
  List.map_append ..

/-- The source and target lengths of a list of events. -/
def sumSrc (l : List Event) : Nat := (l.map fun e => srcLen P e.2).sum

/-- The target lengths of a list of events. -/
def sumTgt (l : List Event) : Nat := (l.map fun e => tgtLen P e.2).sum

/-- The code of a height split in two. -/
theorem heightAux_append (l₂ : List Event) : (l₁ : List Event) → (S T : Nat) →
    heightAux P S T (l₁ ++ l₂) = (heightAux P S T l₁).bind fun r₁ =>
      (heightAux P (S + sumSrc (P := P) l₁) (T + sumTgt (P := P) l₁) l₂).map
        fun r₂ => (r₁.1 ++ r₂.1, r₁.2 ++ r₂.2)
  | [], S, T => by simp [heightAux, sumSrc, sumTgt]
  | e :: l₁, S, T => by
    simp only [List.cons_append, heightAux]
    split
    · rename_i c s t hc hst
      rw [heightAux_append l₂ l₁]
      simp only [sumSrc, sumTgt, List.map_cons, List.sum_cons, srcLen_eq hst, tgtLen_eq hst,
        Option.map_bind, Option.bind_map]
      rw [show S + (s.cospans.length + (l₁.map fun e => srcLen P e.2).sum) =
          S + s.cospans.length + (l₁.map fun e => srcLen P e.2).sum by omega,
        show T + (t.cospans.length + (l₁.map fun e => tgtLen P e.2).sum) =
          T + t.cospans.length + (l₁.map fun e => tgtLen P e.2).sum by omega]
      cases heightAux P (S + s.cospans.length) (T + t.cospans.length) l₁
      · rfl
      · simp only [Option.bind_some]
        rcases heightAux P (S + s.cospans.length + (l₁.map fun e => srcLen P e.2).sum)
          (T + t.cospans.length + (l₁.map fun e => tgtLen P e.2).sum) l₂ with _ | x
        · rfl
        · exact congrArg some (Prod.ext (List.append_assoc _ _ _).symm
            (List.append_assoc _ _ _).symm)
    · rfl

/-- **A height shifted by `o`**, after `A` and `B` letters of source and target: its code is the
local code, shifted by `o` and by `o + B - A`. -/
theorem heightAux_shift (o A B : Nat) (hAB : A ≤ o + B) : (l : List Event) → (s t x : Nat) →
    HSorted P x l → s ≤ x →
    heightAux P (A + s) (B + t) (l.map fun e => (o + e.1, e.2)) =
      (heightAux P s t l).map fun r => (shL o r.1, shL (o + B - A) r.2)
  | [], _, _, _, _, _ => rfl
  | e :: l, s, t, x, hl, hx => by
    simp only [List.map_cons, heightAux]
    split
    · rename_i c sd td hc hst
      have ih := heightAux_shift o A B hAB l (s + sd.cospans.length) (t + td.cospans.length)
        (e.1 + srcLen P e.2) hl.2 (by rw [srcLen_eq hst]; have := hl.1; omega)
      rw [show A + s + sd.cospans.length = A + (s + sd.cospans.length) by omega,
        show B + t + td.cospans.length = B + (t + td.cospans.length) by omega, ih,
        Option.map_map, Option.map_map]
      congr 1
      funext r
      simp only [Function.comp, Prod.mk.injEq]
      have := hl.1
      constructor
      · erw [shL_append]
        congr 1
        show Rew.shift 1 [o + e.1] c.fwd = Rew.shift 1 [o] (Rew.shift 1 [e.1] c.fwd)
        rw [shift1_shift1, Nat.add_comm e.1 o]
      · erw [shL_append]
        congr 1
        show Rew.shift 1 [o + e.1 + (B + t) - (A + s)] c.bwd =
          Rew.shift 1 [o + B - A] (Rew.shift 1 [e.1 + t - s] c.bwd)
        rw [shift1_shift1,
          show e.1 + t - s + (o + B - A) = o + e.1 + (B + t) - (A + s) by omega]
    · rfl

/-- A height of declared events with atomic cones has a code. -/
theorem heightAux_isSome : (l : List Event) → (S T : Nat) → (∀ e ∈ l, (atom2 P e.2).isSome) →
    (∀ e ∈ l, ∃ s t, bd2 P .cell e.2 = some (s, t)) → (heightAux P S T l).isSome
  | [], _, _, _, _ => rfl
  | e :: l, S, T, ha, hb => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (ha e (by simp))
    obtain ⟨s, t, hst⟩ := hb e (by simp)
    simp only [heightAux, hc, hst, Option.isSome_map]
    exact heightAux_isSome l _ _ (fun e he => ha e (by simp [he])) (fun e he => hb e (by simp [he]))

/-- The local events of a piece at a height change its length by their source and target
lengths. -/
theorem MPiece.eLen_chunk {p : MPiece} (hp : p.LocOK P) : (l : List Event) → (s : Nat) →
    (p.evs.drop s).take l.length = l →
    p.eLen P (s + l.length) + sumSrc (P := P) l = p.eLen P s + sumTgt (P := P) l
  | [], s, _ => by simp [sumSrc, sumTgt]
  | x :: l, s, hl => by
    have hs' : s < p.evs.length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at hl
      simp at hl
    rw [List.drop_eq_getElem_cons hs', List.length_cons, List.take_succ_cons] at hl
    obtain ⟨hx, hl'⟩ := List.cons.inj hl
    have hx' : p.evs[s]? = some x := by rw [List.getElem?_eq_getElem hs', hx]
    obtain ⟨h1, -⟩ := MPiece.eLen_succ hp hx'
    have ih := MPiece.eLen_chunk hp l (s + 1) hl'
    simp only [sumSrc, sumTgt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [show s + (l.length + 1) = s + 1 + l.length by omega]
    omega

theorem sumSrc_reverse (l : List Event) : sumSrc (P := P) l.reverse = sumSrc (P := P) l := by
  simp [sumSrc, List.map_reverse, List.sum_reverse]

theorem sumTgt_reverse (l : List Event) : sumTgt (P := P) l.reverse = sumTgt (P := P) l := by
  simp [sumTgt, List.map_reverse, List.sum_reverse]

theorem sumSrc_shift (o : Nat) (l : List Event) :
    sumSrc (P := P) (l.map fun e => (o + e.1, e.2)) = sumSrc (P := P) l := by
  simp [sumSrc, Function.comp_def]

theorem sumTgt_shift (o : Nat) (l : List Event) :
    sumTgt (P := P) (l.map fun e => (o + e.1, e.2)) = sumTgt (P := P) l := by
  simp [sumTgt, Function.comp_def]

/-- Every local event of a piece is declared. -/
theorem MPiece.bd2_of_evAt {p : MPiece} (hp : p.LocOK P) (k : Nat) (hpo : p.hts.Pairwise (· < ·))
    (hl : p.hts.length = p.lh.length) :
    ∀ e ∈ p.evAt k, ∃ s t, bd2 P .cell e.2 = some (s, t) := by
  intro e he
  obtain ⟨-, hpre⟩ := MPiece.est_succ hpo hl k
  have : e ∈ p.evs := by
    have he' : e ∈ (p.evAt k).reverse := List.mem_reverse.mpr he
    rw [← hpre] at he'
    exact List.mem_of_mem_drop (List.mem_of_mem_take he')
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem this
  obtain ⟨s, t, hst, -⟩ := hp m _ (List.getElem?_eq_getElem hm)
  exact ⟨s, t, hst⟩

theorem heightAux_heightAt (k : Nat) : (ps : List MPiece) → (S L L' A B : Nat) →
    Offs S ps → L' + A = L + B → PiecesOK P ps →
    (∀ p ∈ ps, ∀ e ∈ p.evAt k, (atom2 P e.2).isSome) →
    (∀ p ∈ ps, HSorted P 0 (p.evAt k)) →
    heightAux P A B (heightAt P k S L ps) =
      some (splice S L (ps.map fun p => (p.off, p.S, p.regLen P (p.stage k), (p.locCode P k).fwd)),
        splice S L' (ps.map fun p => (p.off, p.S, p.regLen P (p.stage (k + 1)), (p.locCode P k).bwd)))
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | p :: ps, S, L, L', A, B, ho, hL, hok, hat, hsrt => by
    have hpo := ho.2 p (by simp)
    have hT := ho.tail.mono (o' := S + p.S) (by omega)
    have hp := hok p (by simp)
    have hok' : PiecesOK P ps := fun q hq => hok q (by simp [hq])
    have hat' := fun q (hq : q ∈ ps) => hat q (by simp [hq])
    have hsrt' := fun q (hq : q ∈ ps) => hsrt q (by simp [hq])
    obtain ⟨hst, hpre⟩ := MPiece.est_succ hp.1 hp.2.1 k
    have hlen := MPiece.eLen_chunk hp.2.2 (p.evAt k).reverse (p.est k)
      (by rw [List.length_reverse, hpre])
    rw [List.length_reverse, ← hst, sumSrc_reverse, sumTgt_reverse] at hlen
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (heightAux_isSome (P := P) (p.evAt k) 0 0
      (hat p (by simp)) (MPiece.bd2_of_evAt hp.2.2 k hp.1 hp.2.1))
    have hloc : p.locCode P k = ⟨Rew.mk r.1, Rew.mk r.2⟩ := by
      simp [MPiece.locCode, heightCode, hr]
    have hsh := heightAux_shift (P := P) (p.off + L - S) A B (by omega) (p.evAt k) 0 0 0
      (hsrt p (by simp)) le_rfl
    simp only [Nat.add_zero, hr, Option.map_some] at hsh
    have ih := heightAux_heightAt k ps (S + p.S) (L + p.regLen P (p.stage k))
      (L' + p.regLen P (p.stage (k + 1))) (A + sumSrc (P := P) (p.evAt k))
      (B + sumTgt (P := P) (p.evAt k)) hT
      (by simp only [MPiece.regLen, MPiece.est] at hlen ⊢; omega) hok' hat' hsrt'
    simp only [heightAt, heightAux_append, hsh, Option.bind_some, sumSrc_shift, sumTgt_shift,
      MPiece.regPart, ih, List.map_cons, splice, hloc]
    rw [show p.off + L - S + B - A = p.off + L' - S by omega]
    rfl

/-- **The code of a source height of a merge cone is the splice of the pieces' local codes**,
the forward leg on their local slices below the height, the backward leg above it. -/
theorem heightCode_heightAt (k : Nat) (ps : List MPiece) (ho : Offs 0 ps) (hok : PiecesOK P ps)
    (hat : ∀ p ∈ ps, ∀ e ∈ p.evAt k, (atom2 P e.2).isSome)
    (hsrt : ∀ p ∈ ps, HSorted P 0 (p.evAt k)) :
    heightCode P (heightAt P k 0 0 ps) =
      some ⟨splice 0 0 (ps.map fun p => (p.off, p.S, p.regLen P (p.stage k), (p.locCode P k).fwd)),
        splice 0 0 (ps.map fun p => (p.off, p.S, p.regLen P (p.stage (k + 1)), (p.locCode P k).bwd))⟩ := by
  simp only [heightCode, heightAux_heightAt k ps 0 0 0 0 0 ho rfl hok hat hsrt]
  rfl

theorem atom2_of_seqCode {es : List Event} {cs : List (Cospan (Rew 1))}
    (h : seqCode P es = some cs) : ∀ e ∈ es, (atom2 P e.2).isSome := by
  intro e he
  obtain ⟨y, -, hy⟩ := mem_of_mapM h e he
  simp only [evCode] at hy
  obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp hy
  simp [hc]

theorem atom2_of_heightAux : {S T : Nat} → {es : List Event} →
    {r : List (Cone Rew0) × List (Cone Rew0)} → heightAux P S T es = some r →
    ∀ e ∈ es, (atom2 P e.2).isSome
  | _, _, [], _, _, e, he => absurd he List.not_mem_nil
  | S, T, e' :: es, r, h, e, he => by
    simp only [heightAux] at h
    split at h
    · rename_i c s t hc hst
      obtain ⟨r', hr', -⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp he with rfl | he
      · simp [hc]
      · exact atom2_of_heightAux hr' e he
    · cases h

/-- The events of heights with a code have atomic cones. -/
theorem atom2_of_heightsCode {hs : List (List Event)} {cs : List (Cospan (Rew 1))}
    (h : heightsCode P hs = some cs) : ∀ e ∈ flat hs, (atom2 P e.2).isSome := by
  intro e he
  simp only [flat, List.mem_flatten, List.mem_map] at he
  obtain ⟨_, ⟨es, hes, rfl⟩, he⟩ := he
  obtain ⟨c, -, hc⟩ := mem_of_mapM h es hes
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hc
  exact atom2_of_heightAux hr e (List.mem_reverse.mp he)

/-- The local events of the local cone of an item have atomic cones. -/
theorem piece_atom2 {b : Bool} {it : MItem} {p : MPiece} (h : it.piece P b = some p) :
    ∀ e ∈ p.evs, (atom2 P e.2).isSome := by
  rcases it with ⟨o, i, hh⟩ | ⟨o, g, hts⟩
  · simp only [MItem.piece] at h
    split at h
    · rename_i c s t hc hst
      obtain rfl := Option.some.inj h
      intro e he
      change e ∈ [(0, i)] at he
      simp only [List.mem_singleton] at he
      subst he
      simp [hc]
    · cases h
  · simp only [MItem.piece] at h
    split at h
    · rename_i A d hA hd
      split at h
      · obtain rfl := Option.some.inj h
        obtain ⟨s, t, -, -, -, h1, h2⟩ := bd3Ev?_spec P hd
        cases b
        · exact atom2_of_heightsCode h1
        · exact atom2_of_heightsCode h2
      · cases h
    · cases h

/-- The local heights of the local cone of an item are left to right and disjoint. -/
theorem piece_sorted {b : Bool} {it : MItem} {p : MPiece} (h : it.piece P b = some p) (m : Nat) :
    HSorted P 0 (p.lhAt m) := by
  rcases it with ⟨o, i, hh⟩ | ⟨o, g, hts⟩
  · simp only [MItem.piece] at h
    split at h
    · obtain rfl := Option.some.inj h
      rcases m with _ | m <;> simp [MPiece.lhAt, HSorted]
    · cases h
  · simp only [MItem.piece] at h
    split at h
    · rename_i A d hA hd
      split at h
      · obtain rfl := Option.some.inj h
        simp only [MPiece.lhAt]
        rcases hm : (if b = true then d.hs' else d.hs)[m]? with _ | l
        · exact trivial
        · have hl := List.mem_of_getElem? hm
          cases b
          · exact d.srt l hl
          · exact d.srt' l hl
      · cases h
    · cases h

theorem MPiece.evAt_sorted {p : MPiece} (h : ∀ m, HSorted P 0 (p.lhAt m)) (k : Nat) :
    HSorted P 0 (p.evAt k) := by
  simp only [MPiece.evAt]
  split
  · exact h _
  · exact trivial

/-- **The code of the source height `k` of a disjoint merge cone**, as a splice of the local
codes of its pieces. -/
theorem MergeG.heightCode_heightAt {m : MergeG} {ps : List MPiece} (hps : m.pieces P = some ps)
    (hd : m.DisjointOf ps) (k : Nat) :
    heightCode P (heightAt P k 0 0 ps) =
      some ⟨splice 0 0 (ps.map fun p => (p.off, p.S, p.regLen P (p.stage k), (p.locCode P k).fwd)),
        splice 0 0 (ps.map fun p => (p.off, p.S, p.regLen P (p.stage (k + 1)), (p.locCode P k).bwd))⟩ := by
  refine Diagram.Internal.Eval.heightCode_heightAt k ps ⟨hd.1, fun _ _ => Nat.zero_le _⟩
    (fun p hp => ?_) (fun p hp e he => ?_) (fun p hp => ?_)
  · obtain ⟨it, -, hit⟩ := mem_mapM_inv hps p hp
    exact ⟨(hd.2.1 p hp).1, (hd.2.1 p hp).2.1, piece_ok hit⟩
  · obtain ⟨it, -, hit⟩ := mem_mapM_inv hps p hp
    obtain ⟨-, hpre⟩ := MPiece.est_succ (hd.2.1 p hp).1 (hd.2.1 p hp).2.1 k
    have he' : e ∈ (p.evAt k).reverse := List.mem_reverse.mpr he
    rw [← hpre] at he'
    exact piece_atom2 hit e (List.mem_of_mem_drop (List.mem_of_mem_take he'))
  · obtain ⟨it, -, hit⟩ := mem_mapM_inv hps p hp
    exact MPiece.evAt_sorted (piece_sorted hit) k

end Diagram.Internal.Eval
