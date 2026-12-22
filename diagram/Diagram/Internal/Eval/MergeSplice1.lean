module

public import Diagram.Internal.Eval.SpliceInv
public import Diagram.Typing.ColWin

/-!
# Diagram.Internal.Eval.MergeSplice1 — a 1-rewrite is the splice of its column windows (K2)

Let the columns `v < NC` of a cone be the heights of its singular height, `fsT` the segments of
its target's forward leg out of the source word `W₀`, and `fsw` a list of segments grouping a
1-rewrite's segments `fs` into one block per column. If every passive column is a `keep` in
`fsT`, `fsw` and `fs`, then K1-eval's `splice` of the windows of `fs` at the active columns, each
at its offset `segStart fsT v` in `W₀`, is the rewrite itself (`splice_cols`). With `fsw` all
`keep`s the blocks are the columns themselves (`splice_cols1`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

theorem winW_keep {fs : List (Seg Rew0)} {v : Nat} (h : fs[v]? = some .keep) : winW fs v 1 = 1 := by
  obtain ⟨hv, e⟩ := List.getElem?_eq_some_iff.mp h
  simp only [winW, List.drop_eq_getElem_cons hv, e, List.take_succ_cons, List.take_zero, segsWidth,
    Seg.width]

theorem segStart_succ' (fs : List (Seg Rew0)) (u : Nat) :
    segStart fs (u + 1) = segStart fs u + winW fs u 1 := segStart_add fs u 1

theorem splice_cols_aux (act : Nat → Prop) [DecidablePred act] (NC : Nat)
    (fsT fsw fs : List (Seg Rew0)) (hw : fsw.length = NC) (hwf : segsWidth fsw = fs.length)
    (hpas : ∀ v < NC, ¬ act v → fsT[v]? = some .keep ∧ fsw[v]? = some .keep ∧
      fs[segStart fsw v]? = some .keep)
    (ent : Nat → Nat × Nat × Nat × Rew 1)
    (hent : ∀ v < NC, act v → (ent v).1 = segStart fsT v ∧ (ent v).2.1 = winW fsT v 1 ∧
      (ent v).2.2.1 = winW fs (segStart fsw v) (winW fsw v 1) ∧
      ((ent v).2.2.2 : List (Cone Rew0)) = winC fs (segStart fsw v) (winW fsw v 1)) :
    ∀ m u S L, u + m = NC → segStart fsT u + L = segStart fs (segStart fsw u) + S →
      S ≤ segStart fsT u →
      (splice S L (((List.range' u m).filter (fun v => decide (act v))).map ent) :
        List (Cone Rew0)) =
        conesOf (segStart fs (segStart fsw u)) (fs.drop (segStart fsw u))
  | 0, u, S, L, hu, _, _ => by
    have : segStart fsw u = fs.length := by
      simp only [segStart]
      rw [List.take_of_length_le (by omega), hwf]
    simp only [List.range'_zero, List.filter_nil, List.map_nil, this, List.drop_length]
    rfl
  | m + 1, u, S, L, hu, hinv, hS => by
    have hu' : u < NC := by omega
    rw [List.range'_succ, List.filter_cons]
    by_cases ha : act u
    · simp only [ha, decide_true, ↓reduceIte, List.map_cons]
      obtain ⟨e1, e2, e3, e4⟩ := hent u hu' ha
      rcases hE : ent u with ⟨o, s, l, r⟩
      rw [hE] at e1 e2 e3 e4
      simp only at e1 e2 e3 e4
      subst e1 e2 e3
      refine (splice_cons S L _ _ _ r _).trans ?_
      dsimp only
      rw [e4]
      have ih := splice_cols_aux act NC fsT fsw fs hw hwf hpas ent hent m (u + 1)
        (S + winW fsT u 1) (L + winW fs (segStart fsw u) (winW fsw u 1)) (by omega)
        (by
          have e5 : winW fs (segStart fsw u) (winW fsw u 1) =
            segStart (fs.drop (segStart fsw u)) (winW fsw u 1) := rfl
          rw [segStart_succ' fsT u, segStart_succ' fsw u, segStart_add fs, e5]; omega)
        (by rw [segStart_succ' fsT u]; omega)
      rw [ih, segStart_succ' fsw u]
      have hd : fs.drop (segStart fsw u) = (fs.drop (segStart fsw u)).take (winW fsw u 1) ++
          fs.drop (segStart fsw u + winW fsw u 1) := by
        rw [← List.drop_drop, List.take_append_drop]
      conv => rhs; rw [hd]
      rw [conesOf_append', winC, ← conesOf_add, Nat.zero_add,
        show segStart fsT u + L - S = segStart fs (segStart fsw u) by omega, segStart_add fs]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3⟩ := hpas u hu' ha
      have hw1 := winW_keep k2
      obtain ⟨hc, ec⟩ := List.getElem?_eq_some_iff.mp k3
      have ih := splice_cols_aux act NC fsT fsw fs hw hwf hpas ent hent m (u + 1) S L (by omega)
        (by
          rw [segStart_succ' fsT u, winW_keep k1, segStart_succ' fsw u, hw1,
            segStart_succ fs _ hc, ec]
          simp only [Seg.width]; omega)
        (by rw [segStart_succ' fsT u]; omega)
      rw [ih, segStart_succ' fsw u, hw1, List.drop_eq_getElem_cons hc, ec, segStart_succ fs _ hc, ec]
      rfl

/-- **A 1-rewrite is the splice of its column windows.** -/
theorem splice_cols (act : Nat → Prop) [DecidablePred act] (NC : Nat)
    (fsT fsw fs : List (Seg Rew0)) (hw : fsw.length = NC) (hwf : segsWidth fsw = fs.length)
    (hpas : ∀ v < NC, ¬ act v → fsT[v]? = some .keep ∧ fsw[v]? = some .keep ∧
      fs[segStart fsw v]? = some .keep)
    (ent : Nat → Nat × Nat × Nat × Rew 1)
    (hent : ∀ v < NC, act v → (ent v).1 = segStart fsT v ∧ (ent v).2.1 = winW fsT v 1 ∧
      (ent v).2.2.1 = winW fs (segStart fsw v) (winW fsw v 1) ∧
      ((ent v).2.2.2 : List (Cone Rew0)) = winC fs (segStart fsw v) (winW fsw v 1)) :
    (splice 0 0 (((List.range NC).filter (fun v => decide (act v))).map ent) :
      List (Cone Rew0)) = conesOf 0 fs := by
  rw [List.range_eq_range']
  exact splice_cols_aux act NC fsT fsw fs hw hwf hpas ent hent NC 0 0 0 (by omega) rfl le_rfl

/-- **A 1-rewrite is the splice of its column windows**, one column per height. -/
theorem splice_cols1 (act : Nat → Prop) [DecidablePred act] (NC : Nat)
    (fsT fs : List (Seg Rew0)) (hl : fs.length = NC)
    (hpas : ∀ v < NC, ¬ act v → fsT[v]? = some .keep ∧ fs[v]? = some .keep)
    (ent : Nat → Nat × Nat × Nat × Rew 1)
    (hent : ∀ v < NC, act v → (ent v).1 = segStart fsT v ∧ (ent v).2.1 = winW fsT v 1 ∧
      (ent v).2.2.1 = winW fs v 1 ∧ ((ent v).2.2.2 : List (Cone Rew0)) = winC fs v 1) :
    (splice 0 0 (((List.range NC).filter (fun v => decide (act v))).map ent) :
      List (Cone Rew0)) = conesOf 0 fs := by
  have hsk : ∀ v, v ≤ NC → segStart (List.replicate NC (Seg.keep : Seg Rew0)) v = v := by
    intro v hv
    simp only [segStart, List.take_replicate, segsWidth_replicate_keep]; omega
  have hwk : ∀ v, v < NC → winW (List.replicate NC (Seg.keep : Seg Rew0)) v 1 = 1 := fun v hv =>
    winW_keep (by simp [hv])
  refine splice_cols act NC fsT (List.replicate NC .keep) fs (by simp)
    (by rw [segsWidth_replicate_keep, hl]) (fun v hv ha => ?_) ent (fun v hv ha => ?_)
  · obtain ⟨k1, k2⟩ := hpas v hv ha
    exact ⟨k1, by simp [hv], by rw [hsk v hv.le]; exact k2⟩
  · rw [hsk v hv.le, hwk v hv]; exact hent v hv ha

end Diagram.Typing
