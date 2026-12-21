module

public import Diagram.Internal.Eval.StepsLand

/-!
# Diagram.Internal.Eval.MergeCells — the 3-cells of a merge cone are typed on its canonical order (PLAN §7.1 K1)

`MergeG.cells_of_window`: **the 3-cells of a forward merge cone are typed** on its canonical order
(the `cells` condition of `MCospOK`), on a word `W` where the canonical order is typed, if each
3-cell's block of `W` is the source word of its generator, starting at its start point
(`MergeG.Window`). The 3-cells are applied right to left, so the events before each one belong to
the items on its right, all at offsets past its block. They do not change the word up to the end
of the block (`take_seqApply`), so the block is still the generator's source word when the 3-cell
is applied. The end point of the block follows from the typing of the word.

`MergeG.Window` is the part that comes from the checker: the apex cone of each 3-cell in the
target of the code matches the letters of `W`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

variable {P : CheckedPres}

/-- An event at an offset past `K` does not change the word up to `K`. -/
theorem take_evApply {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {K : Nat}
    (hK : K ≤ e.1) : (evApply P w e).take K = w.take K := by
  obtain ⟨s, t, x, y, hst, -, -, -, -, -, -, hle⟩ := h
  simp only [evApply, hst, List.append_assoc]
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left hK]

/-- Events at offsets past `K` do not change the word up to `K`. -/
theorem take_seqApply {a b K : Nat} : {w : Word} → {es : List Event} → seqOK P a b w es →
    (∀ e ∈ es, K ≤ e.1) → (seqApply P w es).take K = w.take K
  | _, [], _, _ => rfl
  | w, e :: es, h, hK => by
    simp only [seqApply]
    rw [take_seqApply h.2 fun e' he' => hK e' (by simp [he']), take_evApply h.1 (hK e (by simp))]

variable (P) in
/-- The length of the block of an item in the source word of the cone. -/
def MItem.blk : MItem → Nat
  | .ev _ i _ => srcLen P i
  | .cell _ g _ =>
    match bd3Ev? P g with
    | some d => d.w.length
    | none => 0

theorem canonAux_off (t : Bool) {B : Nat} : (R : List MItem) → (∀ it ∈ R, B ≤ it.off) →
    ∀ e ∈ canonAux P t R, B ≤ e.1
  | [], _, e, he => by simp [canonAux] at he
  | .ev o i _ :: R, h, e, he => by
    simp only [canonAux, List.mem_cons] at he
    rcases he with rfl | he
    · exact h _ (List.mem_cons_self ..)
    · exact canonAux_off t R (fun it hit => h it (by simp [hit])) e he
  | .cell o g _ :: R, h, e, he => by
    simp only [canonAux] at he
    split at he
    · rename_i d hd
      rcases List.mem_append.mp he with he | he
      · have ho := h _ (List.mem_cons_self ..)
        simp only [MItem.off] at ho
        clear h hd
        generalize (if t = true then d.es' else d.es) = es at he
        induction es with
        | nil => simp [shiftEvs] at he
        | cons x xs ih =>
          simp only [shiftEvs, List.mem_cons] at he
          rcases he with rfl | he
          · exact Nat.le_trans ho (Nat.le_add_left _ _)
          · exact ih he
      · exact canonAux_off t R (fun it hit => h it (by simp [hit])) e he
    · exact canonAux_off t R (fun it hit => h it (by simp [hit])) e he

/-- The block of each 3-cell of `R` in the word `W` is the source word of its generator, which
starts at its start point. -/
def ItemsWindow (a : Nat) (W : Word) (R : List MItem) : Prop :=
  ∀ o g hts d, MItem.cell o g hts ∈ R → bd3Ev? P g = some d →
    o + d.w.length ≤ W.length ∧ (W.drop o).take d.w.length = d.w ∧ wEnd P a (W.take o) = some d.a

theorem seq3OK_cellsAux {a b : Nat} {W : Word} : (R : List MItem) → (A : List Event) →
    seqOK P a b W (A ++ canonAux P false R) →
    R.Pairwise (fun x y => y.off + y.blk P ≤ x.off) →
    (∀ e ∈ A, ∀ y ∈ R, y.off + y.blk P ≤ e.1) → ItemsWindow (P := P) a W R →
    seq3OK P a b W (A ++ canonAux P false R) (cellsAux P A.length R)
  | [], A, _, _, _, _ => by simp [cellsAux, seq3OK]
  | .ev o i h :: R, A, hok, hD, hA, hW => by
    have ih := seq3OK_cellsAux R (A ++ [(o, i)]) (by simpa [canonAux] using hok)
      (List.pairwise_cons.mp hD).2
      (fun e he y hy => by
        rcases List.mem_append.mp he with he | he
        · exact hA e he y (by simp [hy])
        · simp only [List.mem_singleton] at he
          subst he
          exact (List.pairwise_cons.mp hD).1 y hy)
      (fun o g hts d hm hd => hW o g hts d (by simp [hm]) hd)
    simpa [canonAux, cellsAux] using ih
  | .cell o g hts :: R, A, hok, hD, hA, hW => by
    have hD' := List.pairwise_cons.mp hD
    rcases hd : bd3Ev? P g with _ | d
    · simp only [canonAux, cellsAux, hd] at hok ⊢
      exact seq3OK_cellsAux R A hok hD'.2 (fun e he y hy => hA e he y (by simp [hy]))
        (fun o g hts d hm hd => hW o g hts d (by simp [hm]) hd)
    · simp only [canonAux, cellsAux, hd, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hlen, hwin, hpt⟩ := hW o g hts d (by simp) hd
      have hblk : (MItem.cell o g hts).blk P = d.w.length := by simp [MItem.blk, hd]
      have hAo : ∀ e ∈ A, o + d.w.length ≤ e.1 := fun e he => by
        have := hA e he _ (List.mem_cons_self ..)
        rw [hblk] at this; exact this
      have hokA := ((seqOK_append P).mp hok).1
      have htk := take_seqApply hokA hAo
      have e1 : (A ++ (shiftEvs o d.es ++ canonAux P false R)).take A.length = A := by simp
      have e2 : (A ++ (shiftEvs o d.es ++ canonAux P false R)).drop (A.length + d.es.length) =
          canonAux P false R := by
        rw [← shiftEvs_length o d.es, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, Nat.add_sub_cancel_left, List.drop_left]
      set W' := seqApply P W A with hW'
      have hlt : o + d.w.length ≤ W'.length := by
        have := congrArg List.length htk
        simp only [List.length_take] at this
        omega
      have hU : wEnd P a (W'.take o) = some d.a := by
        have e3 : W'.take o = (W'.take (o + d.w.length)).take o := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [e3, htk, List.take_take, Nat.min_eq_left (by omega)]; exact hpt
      have hM : (W'.drop o).take d.w.length = d.w := by
        rw [List.take_drop, htk, ← List.take_drop, hwin]
      have hV : wEnd P d.b (W'.drop (o + d.w.length)) = some b := by
        have hend := seqOK.tgt_end P hokA
        rw [← hW'] at hend
        have hsplit : W' = W'.take o ++ d.w ++ W'.drop (o + d.w.length) := by
          conv_lhs => rw [← List.take_append_drop o W', ← List.take_append_drop d.w.length (W'.drop o)]
          rw [hM, List.drop_drop, List.append_assoc]
        rw [hsplit, wEnd_append_of P _ (by rw [wEnd_append_of P _ hU]; exact d.ok.src_end P)] at hend
        exact hend
      have hat : ev3At P d a b W (A ++ (shiftEvs o d.es ++ canonAux P false R)) (A.length, o, g) := by
        refine ⟨hok, by simp, ?_, ?_, ?_, ?_, ?_⟩
        · simp [shiftEvs_length]
        · simp only [e1]; rw [← hW']; omega
        · simp only [e1]; exact hU
        · simp only [e1]; exact hM
        · simp only [e1]; exact hV
      have happ : ev3Apply P (A ++ (shiftEvs o d.es ++ canonAux P false R)) (A.length, o, g) =
          (A ++ shiftEvs o d.es') ++ canonAux P false R := by
        rw [ev3Apply_eq hd]
        simp only [ev3ApplyAt, e1, e2, List.append_assoc]
      refine ⟨⟨d, hd, hat⟩, ?_⟩
      rw [happ]
      have ih := seq3OK_cellsAux R (A ++ shiftEvs o d.es')
        (by rw [← happ, ev3Apply_eq hd]; exact hat.apply_ok) hD'.2
        (fun e he y hy => by
          rcases List.mem_append.mp he with he | he
          · exact hA e he y (by simp [hy])
          · have := hD'.1 y hy
            rw [show (MItem.cell o g hts).off = o from rfl] at this
            have h2 := canonAux_off (P := P) true (B := o) [.cell o g hts] (by simp [MItem.off]) e
              (by simpa [canonAux, hd] using he)
            omega)
        (fun o g hts d hm hd => hW o g hts d (by simp [hm]) hd)
      simpa [shiftEvs_length] using ih

/-- The blocks of the items of a merge cone in its source word, from its local cones. -/
theorem pairwise_blk {b : Bool} : (items : List MItem) → (ps : List MPiece) →
    items.mapM (MItem.piece P b) = some ps → ps.Pairwise (fun p q => p.off + p.S ≤ q.off) →
    items.Pairwise (fun x y => x.off + x.blk P ≤ y.off)
  | [], _, _, _ => List.Pairwise.nil
  | it :: items, ps, h, hd => by
    obtain ⟨p, r, hp, hr, rfl⟩ := mapM_cons_some h
    have hd' := List.pairwise_cons.mp hd
    have hpb : p.off = it.off ∧ p.S = it.blk P := by
      rcases it with ⟨o, i, hh⟩ | ⟨o, g, hts⟩
      · simp only [MItem.piece] at hp
        split at hp
        · rename_i c s t hc hst
          obtain rfl := Option.some.inj hp
          simp [MPiece.S, MItem.blk, MItem.off, srcLen_eq hst]
        · cases hp
      · simp only [MItem.piece] at hp
        split at hp
        · rename_i A d hA hd3
          split at hp
          · obtain rfl := Option.some.inj hp
            simp [MPiece.S, MItem.blk, MItem.off, hd3]
          · cases hp
        · cases hp
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, pairwise_blk items r hr hd'.2⟩
    obtain ⟨q, hq, hqy⟩ := mem_of_mapM hr y hy
    have hqo : q.off = y.off := by
      rcases y with ⟨o, i, hh⟩ | ⟨o, g, hts⟩
      · simp only [MItem.piece] at hqy
        split at hqy
        · obtain rfl := Option.some.inj hqy; rfl
        · cases hqy
      · simp only [MItem.piece] at hqy
        split at hqy
        · split at hqy
          · obtain rfl := Option.some.inj hqy; rfl
          · cases hqy
        · cases hqy
    have := hd'.1 q hq
    omega

/-- The block of each 3-cell of the merge cone in the word `W` is the source word of its
generator, starting at its start point. This is what the checker gives: the apex cone of each
3-cell in the target matches the letters of `W`. -/
def MergeG.Window (a : Nat) (W : Word) (m : MergeG) : Prop := ItemsWindow (P := P) a W m.items

/-- **The 3-cells of a forward merge cone are typed on its canonical order.** -/
theorem MergeG.cells_of_window {a b : Nat} {W : Word} {m : MergeG} (hb : m.back = false)
    (hd : m.Disjoint P) (hok : seqOK P a b W (m.canon P)) (hW : m.Window (P := P) a W) :
    seq3OK P a b W (m.canon P) (m.cells P) := by
  obtain ⟨ps, hps, hdj, -⟩ := hd
  have hpw := pairwise_blk m.items ps hps hdj
  have := seq3OK_cellsAux (P := P) (W := W) m.items.reverse []
    (by simpa [MergeG.canon, hb] using hok) (List.pairwise_reverse.mpr hpw) (by simp)
    (fun o g hts d hm hd => hW o g hts d (List.mem_reverse.mp hm) hd)
  simpa [MergeG.canon, MergeG.cells, hb] using this

end Diagram.Internal.Eval
