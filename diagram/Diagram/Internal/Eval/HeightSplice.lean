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

/-- The local code of a piece at source height `k`: the code of its event there, in local
coordinates, or the identity. -/
def MPiece.locCode (p : MPiece) (k : Nat) : Cospan (Rew 1) :=
  match p.evAt k with
  | some e => (evCode P e).getD ⟨Rew.id 1, Rew.id 1⟩
  | none => ⟨Rew.id 1, Rew.id 1⟩

variable {P}

theorem shift1_shift1 (a b : Nat) (r : Rew 1) :
    Rew.shift 1 [a] (Rew.shift 1 [b] r) = Rew.shift 1 [b + a] r := by
  rw [Diagram.Typing.shift_shift]
  simp [Diagram.Typing.addOff, Nat.add_comm]

theorem heightAux_heightAt (k : Nat) : (ps : List MPiece) → (S L L' A B : Nat) →
    Offs S ps → L' + A = L + B → PiecesOK P ps →
    (∀ p ∈ ps, ∀ e, p.evAt k = some e → (atom2 P e.2).isSome) →
    heightAux P A B (heightAt P k S L ps) =
      some (splice S L (ps.map fun p => (p.off, p.S, p.regLen P (p.stage k), (p.locCode P k).fwd)),
        splice S L' (ps.map fun p => (p.off, p.S, p.regLen P (p.stage (k + 1)), (p.locCode P k).bwd)))
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | p :: ps, S, L, L', A, B, ho, hL, hok, hat => by
    have hpo := ho.2 p (by simp)
    have hT := ho.tail.mono (o' := S + p.S) (by omega)
    have hp := hok p (by simp)
    have hok' : PiecesOK P ps := fun q hq => hok q (by simp [hq])
    have hat' := fun q (hq : q ∈ ps) => hat q (by simp [hq])
    by_cases hon : p.onHt k = true
    · obtain ⟨e, he⟩ : ∃ e, p.evs[p.stage k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hp.2.1]; exact MPiece.stage_lt hon)⟩
      have hev : p.evAt k = some e := by simp [MPiece.evAt, hon, he]
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hat p (by simp) e hev)
      obtain ⟨s, t, hst, -⟩ := hp.2.2 _ e he
      obtain ⟨hlen, -⟩ := MPiece.regLen_succ hp.2.2 he
      rw [srcLen_eq hst, tgtLen_eq hst] at hlen
      have hstg : p.stage (k + 1) = p.stage k + 1 := by simp [MPiece.stage_succ hp.1 k, hon]
      have ih := heightAux_heightAt k ps (S + p.S) (L + p.regLen P (p.stage k))
        (L' + p.regLen P (p.stage k + 1)) (A + s.cospans.length) (B + t.cospans.length) hT
        (by omega) hok' hat'
      have hloc : p.locCode P k = Cospan.shift 1 [e.1] c := by
        simp [MPiece.locCode, hev, evCode, hc]
      simp only [heightAt, hev, heightAux, hc, hst, MPiece.regPart, ih, List.map_cons, splice,
        hloc, Cospan.shift, hstg]
      simp only [rew_mk_one_eq, shift1_shift1]
      rw [show e.1 + (p.off + L - S) = p.off + L - S + e.1 by omega,
        show e.1 + (p.off + L' - S) = p.off + L - S + e.1 + B - A by omega]
      rfl
    · have hev : p.evAt k = none := by simp [MPiece.evAt, hon]
      have hstg : p.stage (k + 1) = p.stage k := by simp [MPiece.stage_succ hp.1 k, hon]
      have ih := heightAux_heightAt k ps (S + p.S) (L + p.regLen P (p.stage k))
        (L' + p.regLen P (p.stage k)) A B hT (by omega) hok' hat'
      simp only [heightAt, hev, MPiece.regPart, ih, List.map_cons, splice, MPiece.locCode, hstg]
      rfl

/-- **The code of a source height of a merge cone is the splice of the pieces' local codes**,
the forward leg on their local slices below the height, the backward leg above it. -/
theorem heightCode_heightAt (k : Nat) (ps : List MPiece) (ho : Offs 0 ps) (hok : PiecesOK P ps)
    (hat : ∀ p ∈ ps, ∀ e, p.evAt k = some e → (atom2 P e.2).isSome) :
    heightCode P (heightAt P k 0 0 ps) =
      some ⟨splice 0 0 (ps.map fun p => (p.off, p.S, p.regLen P (p.stage k), (p.locCode P k).fwd)),
        splice 0 0 (ps.map fun p => (p.off, p.S, p.regLen P (p.stage (k + 1)), (p.locCode P k).bwd))⟩ := by
  simp only [heightCode, heightAux_heightAt k ps 0 0 0 0 0 ho rfl hok hat]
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
        · simpa [d.hes] using atom2_of_heightsCode h1
        · simpa [d.hes'] using atom2_of_heightsCode h2
      · cases h
    · cases h

/-- **The code of the source height `k` of a disjoint merge cone**, as a splice of the local
codes of its pieces. -/
theorem MergeG.heightCode_heightAt {m : MergeG} {ps : List MPiece} (hps : m.pieces P = some ps)
    (hd : m.DisjointOf ps) (k : Nat) :
    heightCode P (heightAt P k 0 0 ps) =
      some ⟨splice 0 0 (ps.map fun p => (p.off, p.S, p.regLen P (p.stage k), (p.locCode P k).fwd)),
        splice 0 0 (ps.map fun p => (p.off, p.S, p.regLen P (p.stage (k + 1)), (p.locCode P k).bwd))⟩ := by
  refine Diagram.Internal.Eval.heightCode_heightAt k ps ⟨hd.1, fun _ _ => Nat.zero_le _⟩
    (fun p hp => ?_) (fun p hp e he => ?_)
  · obtain ⟨it, -, hit⟩ := mem_mapM_inv hps p hp
    exact ⟨(hd.2.1 p hp).1, (hd.2.1 p hp).2.1, piece_ok hit⟩
  · obtain ⟨it, -, hit⟩ := mem_mapM_inv hps p hp
    simp only [MPiece.evAt] at he
    split at he
    · exact piece_atom2 hit e (List.mem_of_getElem? he)
    · cases he

end Diagram.Internal.Eval
