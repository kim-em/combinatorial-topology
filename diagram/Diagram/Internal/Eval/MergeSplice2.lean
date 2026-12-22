module

public import Diagram.Internal.Eval.MergeSplice1
public import Diagram.Internal.Eval.ColItem
public import Diagram.Typing.CompWin
public import Diagram.Typing.ColCovTyped
public import Diagram.Typing.ConeAtomic3

/-!
# Diagram.Internal.Eval.MergeSplice2 — helpers for `merge_of_items` (K2)

* `segs_len`, `comp_cols`: the segments of a checked 1-rewrite and of a composite, with their
  lengths, and the composite's `keep`s over `keep`s.
* `mapM_map_some`, `piece_off`, `splice_ids`, `locCode_of_not_mem`: list and piece facts.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

theorem mapM_map_some {α γ β : Type} {f : γ → Option β} {h : α → γ} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f (h x) = some (g x)) → (l.map h).mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, hl => by
    have e := mapM_map_some (l := l) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.mapM_cons, hl x (List.mem_cons_self ..), e]
    rfl

/-- The local cone of an item sits at the item's offset. -/
theorem piece_off {P : CheckedPres} {b : Bool} {it : MItem} {p : MPiece}
    (h : it.piece P b = some p) : p.off = it.off := by
  rcases it with ⟨o, i, hh⟩ | ⟨o, g, hts⟩
  · simp only [MItem.piece] at h
    split at h
    · obtain rfl := Option.some.inj h; rfl
    · cases h
  · simp only [MItem.piece] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h; rfl
      · cases h
    · cases h

/-- A splice of identities is the identity. -/
theorem splice_ids : ∀ (S L : Nat) (es : List (Nat × Nat × Nat × Rew 1)),
    (∀ e ∈ es, e.2.2.2 = Rew.id 1) → splice S L es = Rew.id 1
  | _, _, [], _ => rfl
  | S, L, (o, s, l, r) :: es, h => by
    have hr : r = Rew.id 1 := h _ (List.mem_cons_self ..)
    subst hr
    simp only [splice, splice_ids (S + s) (L + l) es (fun e he => h e (List.mem_cons_of_mem _ he))]
    rfl

/-- Off its heights, the local code of a piece is the identity. -/
theorem locCode_of_not_mem {P : CheckedPres} {p : MPiece} {k : Nat} (hk : k ∉ p.hts) :
    p.locCode P k = ⟨Rew.id 1, Rew.id 1⟩ := by
  cases hon : p.onHt k
  · simp [MPiece.locCode, MPiece.evAt, hon, heightCode, heightAux]
  · exfalso
    simp only [MPiece.onHt, beq_iff_eq] at hon
    exact hk (List.mem_of_getElem? hon)

variable {sig : Signature}

/-- The segments of a checked 1-rewrite, one per target height. -/
theorem segs_len {X Y : DiagN Cell0 Rew0} {r : List (Cone Rew0)}
    (h : (ops sig 1).checkR r X = .ok Y) :
    ∃ fs, segsOf 0 X.cospans.length r = some fs ∧ fs.length = Y.cospans.length ∧
      segsWidth fs = X.cospans.length := by
  obtain ⟨sl, fs, -, hfs, hseg, -⟩ := checkR_segsOK (o := ops sig 0) h
  refine ⟨fs, hfs, hseg.length.symm, ?_⟩
  have := segsOf_width hfs
  rw [Nat.zero_add] at this
  exact this

theorem compS_cols {D R : Type} {o : LevelOps D R} {X : DiagN D R} {f g r : List (Cone R)}
    (hc : compS o X f g = .ok r) {fsf fsg : List (Seg R)}
    (hfs : segsOf 0 X.cospans.length f = some fsf) (hgs : segsOf 0 fsf.length g = some fsg) :
    ∃ fsr, segsOf 0 X.cospans.length r = some fsr ∧ fsr.length = fsg.length ∧
      ∀ v (hv : v < fsg.length), fsg[v] = .keep → fsr[v]? = fsf[segStart fsg v]? := by
  obtain ⟨sl0, fs0, gs0, ms, -, hfs0, hgs0, hm, rfl⟩ := compS_parts hc
  obtain rfl := Option.some.inj (hfs.symm.trans hfs0)
  obtain rfl := Option.some.inj (hgs.symm.trans hgs0)
  have hwf : segsWidth fsf = X.cospans.length := by
    have := segsOf_width hfs; omega
  have hwg : segsWidth fsg = fsf.length := by
    have := segsOf_width hgs; omega
  obtain ⟨hl, -⟩ := mergeSegs_col fsg fsf 0 ms hm (by omega)
  have hwm : segsWidth ms = X.cospans.length := (mergeSegs_width hm (by omega) hwg).trans hwf
  have h0 : segsOf 0 (0 + segsWidth ms) (conesOf 0 ms) = some ms := segsOf_conesOf 0 ms
  rw [Nat.zero_add, hwm] at h0
  exact ⟨ms, h0, hl, fun v hv hk => comp_keep_keep hm hv hk⟩

/-- The segments of a composite, one per target height of the second rewrite, and its `keep`s
over `keep`s of both. -/
theorem comp_cols {X : DiagN Cell0 Rew0} {f g r : List (Cone Rew0)}
    (hc : (ops sig 1).comp X f g = .ok r) {fsf fsg : List (Seg Rew0)}
    (hfs : segsOf 0 X.cospans.length f = some fsf) (hgs : segsOf 0 fsf.length g = some fsg) :
    ∃ fsr, segsOf 0 X.cospans.length r = some fsr ∧ fsr.length = fsg.length ∧
      ∀ v (hv : v < fsg.length), fsg[v] = .keep → fsr[v]? = fsf[segStart fsg v]? := by
  let _ := instInhabitedDiag 0
  exact compS_cols (o := ops sig 0) hc hfs hgs

end Diagram.Typing
