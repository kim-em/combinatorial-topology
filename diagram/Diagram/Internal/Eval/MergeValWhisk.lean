module

public import Diagram.Internal.Eval.MergeWhisk
public import Diagram.Internal.Eval.GrayCohS

/-!
# Diagram.Internal.Eval.MergeValWhisk — the value of a merge cospan whiskered by 1-cells
(PLAN §7.1 K1, `n = 4`)

A merge cospan applied in context sits on heights `pre ++ shiftH k hs ++ post`, with the word
below the block `U' w V'` (`|U'| = k`, `|pre| = J`). The shifted cospan
`(m.shift J k, m'.shift J' k)` replaces the shifted source heights of `m` by the shifted source
heights of `m'` (`mNext_shift`), and its value (`Gens3S.mergeVal`) is the value of `(m, m')` in
the context of the events of `pre` and `post` and the words `U'` and `V'`, up to transports
(`Gens3S.mergeVal_whisk`).

* `cx_unit`, `Gens2S.inCtx_eq_ctx₃`: a 3-cell in an event context (`Gens2S.inCtx`) is the 3-cell
  in the context of the same events with empty words (`ctx₃`).
* `Gens2S.ctx₃_congr`: `ctx₃` in contexts with equal event lists.
* `mNext_shift`: the heights after a shifted merge cospan.
* `Gens3S.mergeVal_whisk`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-- A 2-cell whiskered on both sides by equal 1-cells, up to transports at both ends. -/
theorem gray_whisk_cancel' {C : Type*} [Category C] [GrayCategory C] {a b c d : C}
    {X X' : a ⟶ b} {η θ : b ⟶ c} {Y Y' : c ⟶ d} (hX : X = X') (hY : Y = Y') (Θ : η ⟶ θ)
    {Q₁ Q₂ : a ⟶ d} (p₁ : Q₁ = _) (p₂ : _ = Q₂) (q₁ : Q₁ = _) (q₂ : _ = Q₂) :
    eqToHom p₁ ≫ X ⊲ Θ ⊳ Y ≫ eqToHom p₂ = eqToHom q₁ ≫ X' ⊲ Θ ⊳ Y' ≫ eqToHom q₂ := by
  subst hX hY; simp

section Unit
variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]

/-- A 3-cell in the context of identity 1-cells: whiskered by the 2-cells before and after it,
up to transports. -/
theorem cx_unit {a b : B} {S Z W N N' F : a ⟶ b} (U : a ⟶ a) (V : b ⟶ b) (hU : U = 𝟙 a)
    (hV : V = 𝟙 b) (A : W ⟶ N) (e₁ : N = (U ≫ S) ≫ V) (e₂ : (U ≫ Z) ≫ V = N') (Bq : N' ⟶ F)
    {φ ψ : S ⟶ Z} (Θ : φ ⟶ ψ) (A₀ : W ⟶ S) (B₀ : Z ⟶ F) (c : N = S) (d : N' = Z)
    (hA : A = A₀ ≫ eqToHom c.symm) (hB : Bq = eqToHom d ≫ B₀) :
    EqConj (cx A e₁ e₂ Bq Θ) (A₀ ⊲ Θ ⊳ B₀) := by
  subst hU hV hA hB
  subst e₁ e₂
  refine ⟨?p, ?q, ?_⟩
  case p => simp [id_wl, wr_id]
  case q => simp [id_wl, wr_id]
  unfold cx
  simp only [id_wl₃, wr₃_id, eqToHom_refl, GrayCategory.whiskerRight_id,
    GrayCategory.whiskerLeft_comp, GrayCategory.comp_whiskerRight,
    gray_whiskerLeft_whiskerLeft, gray_whiskerRight_whiskerRight, GrayCategory.whisker_assoc,
    gray_whiskerLeft_eqToHom, gray_eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  apply gray_whisk_cancel' <;> simp

end Unit

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B)

section Ctx

variable {a b : Nat} {w W₁ W₂ F : Word} {E₁ X X' E₂ : List Event}
  (h₁ : seqOK P a b w E₁) (hW₁ : seqApply P w E₁ = W₁) (hX : seqOK P a b W₁ X)
  (hW₂ : seqApply P W₁ X = W₂) (h₂ : seqOK P a b W₂ E₂) (hF : seqApply P W₂ E₂ = F)

/-- **A 3-cell in an event context is the 3-cell in `ctx₃` with empty words.** -/
theorem inCtx_eq_ctx₃ (hX' : seqOK P a b W₁ X') (hW₂' : seqApply P W₁ X' = W₂)
    (Θ : G.evalSeqTo a b W₁ W₂ X hX hW₂ ⟶ G.evalSeqTo a b W₁ W₂ X' hX' hW₂')
    (hs : wEnd P a W₁ = some b) (hZ : wEnd P a W₂ = some b) (hW : seqApply P w E₁ = [] ++ W₁ ++ [])
    (hE₂ : seqOK P a b ([] ++ W₂ ++ []) E₂) (hF' : seqApply P ([] ++ W₂ ++ []) E₂ = F) :
    EqConj (G.inCtx h₁ hW₁ hX hW₂ h₂ hF hX' hW₂' Θ)
      (G.ctx₃ (U := []) (V := []) h₁ (show wEnd P a [] = some a from rfl)
        (show wEnd P b [] = some b from rfl) hs hZ hW hE₂ hF' Θ) := by
  have e : [] ++ W₂ ++ [] = W₂ := by simp
  refine EqConj.trans (EqConj.eqToHom_left _ _ _) (EqConj.symm ?_)
  refine cx_unit _ _ rfl rfl _ _ _ _ Θ (G.evalSeqTo a b w W₁ E₁ h₁ hW₁)
    (G.evalSeqTo a b W₂ F E₂ h₂ hF) (G.evalW_congr hW₁ _ _) (G.evalW_congr e _ _) ?_ ?_
  · simp [evalSeqTo]
  · rw [G.evalSeqTo_congrW e hE₂ h₂ hF' hF]

end Ctx

section Congr

variable {a b x y : Nat} {w s U V Z F : Word}

/-- `ctx₃` in contexts with equal event lists. -/
theorem ctx₃_congr {E₁ E₂ E₁' E₂' : List Event} (e₁ : E₁ = E₁') (e₂ : E₂ = E₂')
    (hE₁ : seqOK P a b w E₁) (hU : wEnd P a U = some x) (hV : wEnd P y V = some b)
    (hs : wEnd P x s = some y) (hZ : wEnd P x Z = some y) (hW : seqApply P w E₁ = U ++ s ++ V)
    (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)
    (hE₁' : seqOK P a b w E₁') (hW' : seqApply P w E₁' = U ++ s ++ V)
    (hE₂' : seqOK P a b (U ++ Z ++ V) E₂') (hF' : seqApply P (U ++ Z ++ V) E₂' = F)
    {φ ψ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} (Θ : φ ⟶ ψ) :
    EqConj (G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF Θ) (G.ctx₃ hE₁' hU hV hs hZ hW' hE₂' hF' Θ) := by
  subst e₁ e₂; exact EqConj.refl _

end Congr

end Gens2S

/-! ## The heights after a shifted merge cospan -/

section Heights

variable (P : CheckedPres)

theorem shiftH_take (k i : Nat) (hs : List (List Event)) :
    (shiftH k hs).take i = shiftH k (hs.take i) := (List.map_take ..).symm

theorem shiftH_drop (k i : Nat) (hs : List (List Event)) :
    (shiftH k hs).drop i = shiftH k (hs.drop i) := (List.map_drop ..).symm

/-- The heights before position `|pre| + i` of `pre ++ shiftH k hs ++ post`, for `i ≤ |hs|`. -/
theorem take_block {pre post hs : List (List Event)} {i : Nat} (k : Nat) (hi : i ≤ hs.length) :
    (pre ++ shiftH k hs ++ post).take (i + pre.length) = pre ++ shiftH k (hs.take i) := by
  rw [List.append_assoc, Nat.add_comm, List.take_length_add_append, List.take_append_of_le_length
    (by simp; omega), shiftH_take]

/-- The heights from position `|pre| + i` of `pre ++ shiftH k hs ++ post`, for `i ≤ |hs|`. -/
theorem drop_block {pre post hs : List (List Event)} {i : Nat} (k : Nat) (hi : i ≤ hs.length) :
    (pre ++ shiftH k hs ++ post).drop (i + pre.length) = shiftH k (hs.drop i) ++ post := by
  rw [List.append_assoc, Nat.add_comm, List.drop_length_add_append, List.drop_append_of_le_length
    (by simp; omega), shiftH_drop]

/-- **The heights after a shifted merge cospan**: the shifted heights after the cospan. -/
theorem mNext_shift {m m' : MergeG} (hoff' : m'.OffsOK P) (J' k : Nat)
    {pre post hs : List (List Event)} (hlen : m.j + m.n ≤ hs.length) :
    mNext P (m.shift pre.length k) (m'.shift J' k) (pre ++ shiftH k hs ++ post) =
      pre ++ shiftH k (mNext P m m' hs) ++ post := by
  unfold mNext
  rw [MergeG.src_shift P hoff', MergeG.shift_j, MergeG.shift_n, take_block k (by omega),
    show m.j + pre.length + m.n = (m.j + m.n) + pre.length by omega, drop_block k hlen]
  rcases m'.src P with _ | s <;> simp [List.map_append]

end Heights

/-! ## The value of a shifted merge cospan -/

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S P B)

/-- **The value of a shifted merge cospan is the value of the cospan in context**: in the
context of the events of `pre` and `post` and of the words `U'` and `V'`, for the heights
`pre ++ shiftH |U'| hs ++ post`. -/
theorem mergeVal_whisk {a b x y : Nat} {U' V' w wb F Fb : Word}
    {hs hsb pre post : List (List Event)} {m m' : MergeG} (hU' : wEnd P a U' = some x)
    (hV' : wEnd P y V' = some b) (J' : Nat) (h : MCospOK P x y w hs m m')
    (hF : seqApply P w (flat hs) = F) (hHb : hsb = pre ++ shiftH U'.length hs ++ post)
    (hb : MCospOK P a b wb hsb (m.shift pre.length U'.length) (m'.shift J' U'.length))
    (hFb : seqApply P wb (flat hsb) = Fb) (hoff : m.OffsOK P) (hoff' : m'.OffsOK P)
    (hpre : seqOK P a b wb (flat pre)) (hW : seqApply P wb (flat pre) = U' ++ w ++ V')
    (hs₀ : wEnd P x w = some y) (hZ : wEnd P x F = some y)
    (hpost : seqOK P a b (U' ++ F ++ V') (flat post))
    (hFp : seqApply P (U' ++ F ++ V') (flat post) = Fb) :
    EqConj (G.mergeVal hb hFb)
      (G.toGens2S.ctx₃ hpre hU' hV' hs₀ hZ hW hpost hFp (G.mergeVal h hF)) := by
  have hlen := h.len
  have htake : flat (hsb.take (m.shift pre.length U'.length).j) =
      flat pre ++ shiftEvs U'.length (flat (hs.take m.j)) := by
    rw [hHb, MergeG.shift_j, take_block _ (by omega), flat_append, flat_shiftH]
  have hX : flat ((hsb.drop
      (m.shift pre.length U'.length).j).take (m.shift pre.length U'.length).n) =
      shiftEvs U'.length (flat ((hs.drop m.j).take m.n)) := by
    rw [hHb, MergeG.shift_j, MergeG.shift_n, drop_block _ (by omega), List.take_append_of_le_length
      (by simp; omega), shiftH_take, flat_shiftH]
  have hdrop : flat (hsb.drop
      ((m.shift pre.length U'.length).j + (m.shift pre.length U'.length).n)) =
      shiftEvs U'.length (flat (hs.drop (m.j + m.n))) ++ flat post := by
    rw [hHb, MergeG.shift_j, MergeG.shift_n,
      show m.j + pre.length + m.n = (m.j + m.n) + pre.length by omega, drop_block _ hlen,
      flat_append, flat_shiftH]
  have hW₁ : seqApply P wb (flat (hsb.take
      (m.shift pre.length U'.length).j)) = U' ++ seqApply P w (flat (hs.take m.j)) ++ V' := by
    rw [htake, seqApply_append, hW, seqApply_whisker P h.ok₁]
  have hW₂ : seqApply P (seqApply P wb (flat (hsb.take
      (m.shift pre.length U'.length).j))) (flat ((hsb.drop
      (m.shift pre.length U'.length).j).take (m.shift pre.length U'.length).n)) =
      U' ++ seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)) ++
        V' := by
    rw [hW₁, hX, seqApply_whisker P h.okX]
  have hS₁ := seqOK.src_end P h.okX
  have hZ₁ := seqOK.tgt_end P h.okX
  have mm := G.mergeMid_whisk hU' hV' pre.length J' h hb hoff hoff' hW₁ hZ₁ hW₂
  have hZb := wEnd_append₃ P hU' hZ₁ hV'
  have hok₂ : seqOK P a b (U' ++ (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) ++ V')
      (flat (hsb.drop (m.j + pre.length + m.n))) := by
    rw [← hW₂]; exact hb.ok₂
  have hF₂ : seqApply P (U' ++ (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) ++ V')
      (flat (hsb.drop (m.j + pre.length + m.n))) = Fb := by
    rw [← hFb, (MCospOK.flat_split (hs := hsb) (m := (m.shift pre.length U'.length))),
      seqApply_append, seqApply_append, ← hW₂]; rfl
  have hFb₂ : seqApply P
      (seqApply P (seqApply P wb (flat (hsb.take (m.j + pre.length))))
      (flat ((hsb.drop (m.j + pre.length)).take m.n)))
      (flat (hsb.drop (m.j + pre.length + m.n))) = Fb := by
    rw [← hFb, (MCospOK.flat_split (hs := hsb) (m := (m.shift pre.length U'.length))),
      seqApply_append, seqApply_append]; rfl
  -- the left side
  have L1 := G.toGens2S.inCtx_eq_ctx₃ hb.ok₁ rfl hb.okX rfl hb.ok₂ hFb₂ hb.okX' (G.mid_tgt hb)
    (G.mergeMid hb) (seqOK.src_end P hb.okX) (seqOK.tgt_end P hb.okX)
    (by rw [List.nil_append, List.append_nil])
    (by rw [List.nil_append, List.append_nil]; exact hb.ok₂)
    (by rw [List.nil_append, List.append_nil]; exact hFb₂)
  unfold mergeVal
  dsimp only
  rw [Gens2S.ctx₃_comp, Gens2S.ctx₃_comp, Gens2S.ctx₃_eqToHom, Gens2S.ctx₃_eqToHom]
  refine EqConj.trans (EqConj.eqToHom_left _ _ _) ?_
  refine EqConj.trans ?_ (EqConj.eqToHom_left _ _ _).symm
  refine L1.trans ((G.toGens2S.ctx₃_conj _ _ _ _ _ _ _ _ mm).trans ?_)
  have hokb₂ : seqOK P a b ([] ++
      (seqApply P (seqApply P wb (flat (hsb.take (m.j + pre.length))))
      (flat ((hsb.drop (m.j + pre.length)).take m.n))) ++ [])
      (flat (hsb.drop (m.j + pre.length + m.n))) := by
    rw [List.nil_append, List.append_nil]; exact hb.ok₂
  have hFb₂' : seqApply P ([] ++
      (seqApply P (seqApply P wb (flat (hsb.take (m.j + pre.length))))
      (flat ((hsb.drop (m.j + pre.length)).take m.n))) ++ [])
      (flat (hsb.drop (m.j + pre.length + m.n))) = Fb := by
    rw [List.nil_append, List.append_nil]; exact hFb₂
  obtain ⟨p₁, q₁, c₁⟩ := G.toGens2S.ctx₃_ctx₃ (U := []) (V := []) (E₁ := []) (E₂ := [])
    (U₁ := U') (V₁ := V') (Ub := U') (Vb := V') hb.ok₁
    (by rw [List.nil_append, List.append_nil]) rfl rfl (seqOK.src_end P hb.okX)
    (seqOK.tgt_end P hb.okX) hokb₂ hFb₂' (Gens2S.nilOK (seqOK.src_end P hb.okX)) hU' hV' hS₁ hZ₁
    (Gens2S.nilApply hW₁) (Gens2S.nilOK hZb) (Gens2S.nilApply hW₂.symm) hb.ok₁ hU' hV' hW₁ hok₂
    hF₂ (by simp) (by simp) (by simp) (by simp) (G.mergeMid h)
  have hFh₂ : seqApply P (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n)))
      (flat (hs.drop (m.j + m.n))) = F := by
    rw [← hF, (MCospOK.flat_split (hs := hs) (m := m)), seqApply_append, seqApply_append]
  have hokh₂ : seqOK P x y ([] ++ (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) ++ [])
      (flat (hs.drop (m.j + m.n))) := by
    rw [List.nil_append, List.append_nil]; exact h.ok₂
  have hFh₂' : seqApply P ([] ++ (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) ++ [])
      (flat (hs.drop (m.j + m.n))) = F := by
    rw [List.nil_append, List.append_nil]; exact hFh₂
  have hWh : seqApply P w (flat (hs.take m.j)) = [] ++ (seqApply P w (flat (hs.take m.j))) ++ [] :=
    by
    rw [List.nil_append, List.append_nil]
  obtain ⟨p₂, q₂, c₂⟩ := G.toGens2S.ctx₃_ctx₃ (U₁ := []) (V₁ := []) (Ub := U') (Vb := V') hpre hW
    hU' hV' hs₀ hZ hpost hFp h.ok₁ (show wEnd P x [] = some x from rfl)
    (show wEnd P y [] = some y from rfl) hS₁ hZ₁ hWh hokh₂ hFh₂' hb.ok₁ hU' hV' hW₁ hok₂ hF₂
    htake (by simp) (by simp) hdrop (G.mergeMid h)
  have R1 := G.toGens2S.ctx₃_conj hpre hU' hV' hs₀ hZ hW hpost hFp
    (G.toGens2S.inCtx_eq_ctx₃ h.ok₁ rfl h.okX rfl h.ok₂ hFh₂ h.okX' (G.mid_tgt h) (G.mergeMid h)
      hS₁ hZ₁ hWh hokh₂ hFh₂')
  exact (EqConj.symm ⟨p₁, q₁, c₁⟩).trans (EqConj.trans ⟨p₂, q₂, c₂⟩ R1.symm)

end Gens3S

end Diagram.Internal.Eval
