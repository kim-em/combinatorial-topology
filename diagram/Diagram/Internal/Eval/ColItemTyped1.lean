module

public import Diagram.Internal.Eval.ColItemEv

/-!
# Diagram.Internal.Eval.ColItemTyped1 — heights of a 3-cell piece (K2, MergeCover)

The source heights of a 3-cell item are a strictly increasing list `List.ofFn f`. On a hit height
`f i` the piece is at stage `i`; an unhit height does not change the stage.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal
  Diagram.Internal.Eval

variable {P : CheckedPres}

theorem ofFn_filter_hit : ∀ {n : Nat} (f : Fin n → Nat), StrictMono f → ∀ i : Fin n,
    ((List.ofFn f).filter (· < f i)).length = i.val ∧
      ((List.ofFn f).filter (· < f i + 1)).length = i.val + 1
  | 0, _, _, i => i.elim0
  | n + 1, f, hf, i => by
    rw [List.ofFn_succ]
    have hg : StrictMono (fun j : Fin n => f j.succ) := fun a b h => hf (Fin.succ_lt_succ_iff.mpr h)
    refine Fin.cases ?_ (fun i' => ?_) i
    · have hnil : ∀ k, k ≤ f 0 + 1 → ∀ a ∈ List.ofFn (fun j : Fin n => f j.succ),
          ¬ (decide (a < k) = true) ∨ (k = f 0 + 1 ∧ False) := by
        intro k hk a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        have := hf (Fin.succ_pos j)
        left; simp; omega
      have e1 : (List.ofFn (fun j : Fin n => f j.succ)).filter (· < f 0) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha
        rcases hnil (f 0) (by omega) a ha with h | h
        · exact h
        · exact h.2.elim
      have e2 : (List.ofFn (fun j : Fin n => f j.succ)).filter (· < f 0 + 1) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha
        rcases hnil (f 0 + 1) (le_refl _) a ha with h | h
        · exact h
        · exact h.2.elim
      simp [List.filter_cons, e1, e2]
    · obtain ⟨h1, h2⟩ := ofFn_filter_hit _ hg i'
      have l1 : f 0 < f i'.succ := hf (Fin.succ_pos i')
      have l2 : f 0 < f i'.succ + 1 := by omega
      simp only [List.filter_cons, l1, l2, decide_true, if_true, List.length_cons, h1, h2,
        Fin.val_succ, and_self]

theorem ofFn_filter_unhit {n : Nat} (f : Fin n → Nat) {k : Nat} (hk : ∀ i, f i ≠ k) :
    (List.ofFn f).filter (· < k + 1) = (List.ofFn f).filter (· < k) := by
  apply List.filter_congr
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  have := hk j
  by_cases h : f j < k
  · have : f j < k + 1 := by omega
    simp [h, this]
  · have : ¬ f j < k + 1 := by omega
    simp [h, this]

section Hts

variable (p : MPiece) {n : Nat} {f : Fin n → Nat} (hf : StrictMono f)
  (hh : p.hts = List.ofFn f)
include hf hh

theorem cs_stage (i : Fin n) : p.stage (f i) = i.val := by
  unfold MPiece.stage; rw [hh]; exact (ofFn_filter_hit f hf i).1

theorem cs_stage1 (i : Fin n) : p.stage (f i + 1) = i.val + 1 := by
  unfold MPiece.stage; rw [hh]; exact (ofFn_filter_hit f hf i).2

theorem cs_stage_un {k : Nat} (hk : ∀ i, f i ≠ k) : p.stage (k + 1) = p.stage k := by
  unfold MPiece.stage; rw [hh, ofFn_filter_unhit f hk]

theorem cs_onHt (i : Fin n) : p.onHt (f i) = true := by
  unfold MPiece.onHt
  rw [cs_stage p hf hh i, hh]
  simp [List.getElem?_ofFn, i.isLt]

theorem cs_onHt_un {k : Nat} (hk : ∀ i, f i ≠ k) : p.onHt k = false := by
  unfold MPiece.onHt
  rw [hh]
  cases e : (List.ofFn f)[p.stage k]? with
  | none => rfl
  | some x =>
    obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.mp e
    simp only [List.getElem_ofFn] at hx
    have := hk ⟨_, by simpa using hl⟩
    have hx' : x ≠ k := fun h => this (hx.trans h)
    simp [hx']

theorem cs_singPart (i : Fin n) :
    p.singPart P (f i) = (p.singLen P i.val, p.body.sing.getD i.val (Rew.id 1)) := by
  unfold MPiece.singPart
  rw [cs_onHt p hf hh i, cs_stage p hf hh i]
  rfl

theorem cs_singPart_un {k : Nat} (hk : ∀ i, f i ≠ k) : p.singPart P k = p.regPart P k := by
  unfold MPiece.singPart
  rw [cs_onHt_un p hf hh hk]
  rfl

theorem cs_regPart (i : Fin n) :
    p.regPart P (f i) = (p.regLen P i.val, p.body.reg.getD i.val (Rew.id 1)) := by
  unfold MPiece.regPart; rw [cs_stage p hf hh i]

theorem cs_regPart1 (i : Fin n) :
    p.regPart P (f i + 1) = (p.regLen P (i.val + 1), p.body.reg.getD (i.val + 1) (Rew.id 1)) := by
  unfold MPiece.regPart; rw [cs_stage1 p hf hh i]

theorem cs_regPart_un {k : Nat} (hk : ∀ i, f i ≠ k) : p.regPart P (k + 1) = p.regPart P k := by
  unfold MPiece.regPart; rw [cs_stage_un p hf hh hk]

theorem cs_locCode (i : Fin n) (hi : i.val < p.lh.length) {c : Cospan (Rew 1)}
    (hc : heightCode P p.lh[i.val] = some c) : p.locCode P (f i) = c := by
  unfold MPiece.locCode MPiece.evAt MPiece.lhAt
  rw [cs_onHt p hf hh i, cs_stage p hf hh i]
  simp only [if_true, List.getElem?_eq_getElem hi, hc, Option.getD_some]

theorem cs_locCode_un {k : Nat} (hk : ∀ i, f i ≠ k) :
    p.locCode P k = ⟨Rew.id 1, Rew.id 1⟩ := by
  unfold MPiece.locCode MPiece.evAt
  rw [cs_onHt_un p hf hh hk]
  simp [heightCode, heightAux]

end Hts

end Diagram.Typing
