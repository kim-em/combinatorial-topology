module

public import Diagram.Internal.Eval.MergeValWhisk

/-!
# Diagram.Internal.Eval.SegsWhisk — segments, cospan steps and lists of steps whiskered by
1-cells (PLAN §7.1 K1, `n = 4`)

The source steps of a 4-generator applied in context are its steps shifted by `J` heights and
`k` letters (`MStep.shift`), on heights `pre ++ shiftH k hs ++ post` with `|pre| = J`, whose word
below the block is `U' w V'` with `|U'| = k`. Their value is the value of the steps in the
context of the events of `pre` and `post` and of the words `U'` and `V'`, up to transports
(`Gens3S.evalSteps_whisk`).

The segments of a shifted step are the shifted segments, except that the index of a backward
cone is not shifted when it is the keep partner of an unpaired forward cone (it is `0`, and is not
used), and the index of the forward keep of an unpaired backward cone is an integer truncated at
zero (`pairGo`, `pairBwd`). `KeepsB` checks that no such index is truncated; it does not depend on
the shift. `MStep.ShiftOK` asks for it and for `MergeG.OffsOK` of every cone of every segment; it
is decidable.

* `SegRel`, `pairCones_shift`, `MStep.segs_shift`: the segments of a shifted step.
* `segsNext_shift`, `MStep.next_shift`, `steps3Apply_shift`: the heights after shifted segments,
  steps and lists of steps.
* `Gens3S.segsVal_whisk`, `Gens3S.mstepVal_whisk`, `Gens3S.evalSteps_whisk`: their values.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-! ## The segments of a shifted step -/

/-- The check of a forward cone `m` against the backward cones, as `pairGo`: no forward keep
index of an unpaired backward cone before the partner of `m` is negative. -/
def keepsGo (m : MergeG) (k : List MergeG → Int → Int → Bool) :
    List MergeG → Int → Int → Bool
  | [], dF, dB => k [] (dF + ((m.n : Int) - 1)) dB
  | m' :: B, dF, dB =>
    if (m.j : Int) - dF = (m'.j : Int) - dB then
      k B (dF + ((m.n : Int) - 1)) (dB + ((m'.n : Int) - 1))
    else if (m.j : Int) - dF < (m'.j : Int) - dB then
      k (m' :: B) (dF + ((m.n : Int) - 1)) dB
    else decide (0 ≤ (m'.j : Int) - dB + dF) && keepsGo m k B dF (dB + ((m'.n : Int) - 1))

/-- The check of the unpaired backward cones, as `pairBwd`. -/
def keepsBwd : List MergeG → Int → Int → Bool
  | [], _, _ => true
  | m' :: B, dF, dB =>
    decide (0 ≤ (m'.j : Int) - dB + dF) && keepsBwd B dF (dB + ((m'.n : Int) - 1))

/-- **No forward keep index is truncated** in the segments of the cones `F` and `B`, as
`pairCones`. -/
def keepsB : List MergeG → List MergeG → Int → Int → Bool
  | [], B, dF, dB => keepsBwd B dF dB
  | m :: F, B, dF, dB => keepsGo m (keepsB F) B dF dB

/-- A segment of a shifted step and the segment it comes from: the forward cone is shifted, and
the backward cone is shifted by `k` letters and by some number of heights. -/
def SegRel (j k : Nat) (q qb : MergeG × MergeG) : Prop :=
  qb.1 = q.1.shift j k ∧ ∃ J', qb.2 = q.2.shift J' k

/-- The keep partner of a shifted cone at index `0`. -/
theorem MergeG.keep_shift₀ (j k : Nat) (back : Bool) (m : MergeG) :
    (m.shift j k).keep 0 back = (m.keep 0 back).shift 0 k := by
  simp only [MergeG.keep, MergeG.shift, List.map_map]
  congr 2
  funext it
  cases it <;> rfl

theorem keepsBwd_shift (j k : Nat) : (B : List MergeG) → (dF dB : Int) →
    keepsBwd B dF dB = true →
    List.Forall₂ (SegRel j k) (pairBwd B dF dB) (pairBwd (B.map (MergeG.shift j k)) dF dB)
  | [], _, _, _ => List.Forall₂.nil
  | m' :: B, dF, dB, h => by
    simp only [keepsBwd, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, pairBwd, MergeG.shift_j, MergeG.shift_n, Int.natCast_add]
    refine List.Forall₂.cons ⟨?_, j, rfl⟩ (keepsBwd_shift j k B dF _ h.2)
    have e : (((m'.j : Int) + (j : Int)) - dB + dF).toNat =
        ((m'.j : Int) - dB + dF).toNat + j := by
      omega
    dsimp only
    rw [e]
    exact MergeG.keep_shift j k _ false m'

theorem keepsGo_shift (j k : Nat) (m : MergeG) (kB : List MergeG → Int → Int → Bool)
    (kp kp' : List MergeG → Int → Int → List (MergeG × MergeG))
    (hk : ∀ B dF dB, kB B dF dB = true →
      List.Forall₂ (SegRel j k) (kp B dF dB) (kp' (B.map (MergeG.shift j k)) dF dB)) :
    (B : List MergeG) → (dF dB : Int) → keepsGo m kB B dF dB = true →
    List.Forall₂ (SegRel j k) (pairGo m kp B dF dB)
      (pairGo (m.shift j k) kp' (B.map (MergeG.shift j k)) dF dB)
  | [], dF, dB, h => by
    simp only [keepsGo] at h
    simp only [List.map_nil, pairGo, MergeG.shift_n]
    exact List.Forall₂.cons ⟨rfl, 0, MergeG.keep_shift₀ j k true m⟩ (hk _ _ _ h)
  | m' :: B, dF, dB, h => by
    simp only [List.map_cons, pairGo, MergeG.shift_j, MergeG.shift_n, Int.natCast_add]
    simp only [keepsGo] at h
    by_cases h₁ : (m.j : Int) - dF = (m'.j : Int) - dB
    · have h₁' : (m.j : Int) + j - dF = (m'.j : Int) + j - dB := by omega
      simp only [h₁, h₁', ↓reduceIte] at h ⊢
      exact List.Forall₂.cons ⟨rfl, j, rfl⟩ (hk _ _ _ h)
    · have h₁' : ¬ (m.j : Int) + j - dF = (m'.j : Int) + j - dB := by omega
      simp only [h₁, h₁', ↓reduceIte] at h ⊢
      by_cases h₂ : (m.j : Int) - dF < (m'.j : Int) - dB
      · have h₂' : (m.j : Int) + j - dF < (m'.j : Int) + j - dB := by omega
        simp only [h₂, h₂', ↓reduceIte] at h ⊢
        exact List.Forall₂.cons ⟨rfl, 0, MergeG.keep_shift₀ j k true m⟩
          (by simpa using hk _ _ _ h)
      · have h₂' : ¬ (m.j : Int) + j - dF < (m'.j : Int) + j - dB := by omega
        simp only [h₂, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [h₂, h₂', ↓reduceIte]
        refine List.Forall₂.cons ⟨?_, j, rfl⟩ (keepsGo_shift j k m kB kp kp' hk B dF _ h.2)
        have e : (((m'.j : Int) + (j : Int)) - dB + dF).toNat =
            ((m'.j : Int) - dB + dF).toNat + j := by
          omega
        dsimp only
        rw [e]
        exact MergeG.keep_shift j k _ false m'

/-- **The segments of shifted cones are the shifted segments**, when no forward keep index is
truncated. -/
theorem pairCones_shift (j k : Nat) : (F B : List MergeG) → (dF dB : Int) →
    keepsB F B dF dB = true →
    List.Forall₂ (SegRel j k) (pairCones F B dF dB)
      (pairCones (F.map (MergeG.shift j k)) (B.map (MergeG.shift j k)) dF dB)
  | [], B, dF, dB, h => keepsBwd_shift j k B dF dB h
  | m :: F, B, dF, dB, h =>
    keepsGo_shift j k m (keepsB F) (pairCones F) (pairCones (F.map (MergeG.shift j k)))
      (fun B dF dB h => pairCones_shift j k F B dF dB h) B dF dB h

/-- No forward keep index of the step is truncated. -/
def MStep.KeepOK (s : MStep) : Prop := keepsB s.fwd s.bwd 0 0 = true

instance (s : MStep) : Decidable s.KeepOK := by unfold MStep.KeepOK; infer_instance

/-- **The segments of a shifted step.** -/
theorem MStep.segs_shift (j k : Nat) {s : MStep} (h : s.KeepOK) :
    List.Forall₂ (SegRel j k) s.segs (s.shift j k).segs := by
  unfold MStep.segs
  rw [List.forall₂_reverse_iff]
  exact pairCones_shift j k s.fwd s.bwd 0 0 h

/-- **A step that can be shifted**: no forward keep index is truncated, and every cone of every
segment starts each piece right of the pieces before it. -/
def MStep.ShiftOK (P : CheckedPres) (s : MStep) : Prop :=
  s.KeepOK ∧ ∀ q ∈ s.segs, q.1.OffsOK P ∧ q.2.OffsOK P

instance (P : CheckedPres) (s : MStep) : Decidable (s.ShiftOK P) := by
  unfold MStep.ShiftOK; infer_instance

/-! ## Heights -/

section Heights

variable {P : CheckedPres}

/-- The events of shifted heights, as one list in three parts. -/
theorem flat_block {pre post : List (List Event)} {k : Nat} (hs : List (List Event)) :
    flat (pre ++ shiftH k hs ++ post) = flat pre ++ (shiftEvs k (flat hs) ++ flat post) := by
  rw [flat_append, flat_append, flat_shiftH, List.append_assoc]

/-- **The heights after shifted segments.** -/
theorem segsNext_shift {x y : Nat} {w : Word} {k : Nat} {pre post : List (List Event)} :
    {L Lb : List (MergeG × MergeG)} → List.Forall₂ (SegRel pre.length k) L Lb →
    (∀ q ∈ L, q.2.OffsOK P) → {hs : List (List Event)} → SegsOK P x y w hs L →
    segsNext P (pre ++ shiftH k hs ++ post) Lb = pre ++ shiftH k (segsNext P hs L) ++ post
  | _, _, List.Forall₂.nil, _, _, _ => rfl
  | (m, m') :: L, (mb, mb') :: Lb, List.Forall₂.cons hq hr, hoff, hs, h => by
    obtain ⟨h₁, J', h₂⟩ := hq
    dsimp only at h₁ h₂
    subst h₁ h₂
    simp only [segsNext]
    rw [mNext_shift P (hoff _ List.mem_cons_self) J' k h.1.len]
    exact segsNext_shift hr (fun q hq => hoff q (List.mem_cons_of_mem _ hq)) h.2

/-- The heights after a shifted step. -/
theorem MStep.next_shift {x y : Nat} {w : Word} {k : Nat} {pre post : List (List Event)}
    {s : MStep} (hs : s.ShiftOK P) {H : List (List Event)} (h : s.OK P x y w H) :
    (s.shift pre.length k).next P (pre ++ shiftH k H ++ post) =
      pre ++ shiftH k (s.next P H) ++ post :=
  segsNext_shift (s.segs_shift _ k hs.1) (fun q hq => (hs.2 q hq).2) h

/-- **The heights after a shifted list of steps.** -/
theorem steps3Apply_shift {x y : Nat} {w : Word} {k : Nat} {pre post : List (List Event)} :
    {L : List MStep} → (∀ s ∈ L, s.ShiftOK P) → {H : List (List Event)} →
    Steps3OK P x y w H L →
    steps3Apply P (pre ++ shiftH k H ++ post) (L.map (MStep.shift pre.length k)) =
      pre ++ shiftH k (steps3Apply P H L) ++ post
  | [], _, _, _ => rfl
  | s :: L, hL, H, h => by
    simp only [List.map_cons, steps3Apply]
    rw [MStep.next_shift (hL s List.mem_cons_self) h.1.1]
    exact steps3Apply_shift (fun t ht => hL t (List.mem_cons_of_mem _ ht)) h.2

end Heights

/-! ## Values -/

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S P B)

/-- `segsVal` of a nonempty list of segments. -/
theorem segsVal_cons {a b : Nat} {w F : Word} {hs : List (List Event)} {m m' : MergeG}
    {r : List (MergeG × MergeG)}
    (h : SegsOK P a b w hs ((m, m') :: r)) (hF : seqApply P w (flat hs) = F) :
    G.segsVal hs ((m, m') :: r) h hF =
      G.mergeVal h.1 hF ≫ G.segsVal (mNext P m m' hs) r h.2 (h.1.tgt.trans hF) := rfl

/-- `evalSteps` of a nonempty list of steps. -/
theorem evalSteps_cons {a b : Nat} {w F : Word} {hs : List (List Event)} {s : MStep}
    {L : List MStep}
    (hE : seqOK P a b w (flat hs)) (hF : seqApply P w (flat hs) = F)
    (h : Steps3OK P a b w hs (s :: L)) :
    G.evalSteps hs hE hF (s :: L) h =
      G.mstepVal s h.1.1 hF ≫
        G.evalSteps (s.next P hs) h.1.1.next_ok (h.1.1.next_tgt.trans hF) L h.2 := rfl

section Ctx

variable {a b x y : Nat} {U' V' w wb F Fb : Word} {pre post : List (List Event)}
  (hU' : wEnd P a U' = some x) (hV' : wEnd P y V' = some b)
  (hpre : seqOK P a b wb (flat pre)) (hW : seqApply P wb (flat pre) = U' ++ w ++ V')
  (hs₀ : wEnd P x w = some y) (hZ : wEnd P x F = some y)
  (hpost : seqOK P a b (U' ++ F ++ V') (flat post))
  (hFp : seqApply P (U' ++ F ++ V') (flat post) = Fb)

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
/-- The identity on shifted heights is the identity in context. -/
theorem id_whisk {hs hsb : List (List Event)} (hE : seqOK P x y w (flat hs))
    (hF : seqApply P w (flat hs) = F) (hHb : hsb = pre ++ shiftH U'.length hs ++ post)
    (hEb : seqOK P a b wb (flat hsb)) (hFb : seqApply P wb (flat hsb) = Fb) :
    EqConj (𝟙 (G.evalSeqTo a b wb Fb (flat hsb) hEb hFb))
      (G.toGens2S.ctx₃ hpre hU' hV' hs₀ hZ hW hpost hFp
        (𝟙 (G.evalSeqTo x y w F (flat hs) hE hF))) := by
  subst hHb
  rw [Gens2S.ctx₃_id]
  exact EqConj.id ((G.evalSeqTo_congr (flat_block hs) _ ((flat_block hs) ▸ hEb) _
    ((flat_block hs) ▸ hFb)).trans (G.evalSeqTo_ctx hpre hU' hV' hs₀ hZ hW hpost hFp hE hF _ _))

/-- **Shifted segments have the value of the segments in context.** -/
theorem segsVal_whisk : {L Lb : List (MergeG × MergeG)} →
    List.Forall₂ (SegRel pre.length U'.length) L Lb →
    (∀ q ∈ L, q.1.OffsOK P ∧ q.2.OffsOK P) → {hs hsb : List (List Event)} →
    (h : SegsOK P x y w hs L) → (hF : seqApply P w (flat hs) = F) →
    (hHb : hsb = pre ++ shiftH U'.length hs ++ post) →
    (hb : SegsOK P a b wb hsb Lb) → (hFb : seqApply P wb (flat hsb) = Fb) →
    EqConj (G.segsVal hsb Lb hb hFb)
      (G.toGens2S.ctx₃ hpre hU' hV' hs₀ hZ hW hpost hFp (G.segsVal hs L h hF))
  | _, _, List.Forall₂.nil, _, _, _, h, hF, hHb, hb, hFb =>
    G.id_whisk hU' hV' hpre hW hs₀ hZ hpost hFp (SegsOK.ok h) hF hHb (SegsOK.ok hb) hFb
  | (m, m') :: L, (mb, mb') :: Lb, List.Forall₂.cons hq hr, hoff, hs, hsb, h, hF, hHb, hb,
      hFb => by
    obtain ⟨h₁, J', h₂⟩ := hq
    dsimp only at h₁ h₂
    subst h₁ h₂
    have hoff₀ := hoff _ List.mem_cons_self
    have hHb' : mNext P (m.shift pre.length U'.length) (m'.shift J' U'.length) hsb =
        pre ++ shiftH U'.length (mNext P m m' hs) ++ post := by
      subst hHb; exact mNext_shift P hoff₀.2 J' _ h.1.len
    rw [G.segsVal_cons, G.segsVal_cons]
    exact ((G.mergeVal_whisk hU' hV' J' h.1 hF hHb hb.1 hFb hoff₀.1 hoff₀.2 hpre hW hs₀ hZ hpost
      hFp).comp (segsVal_whisk hr (fun q hq => hoff q (List.mem_cons_of_mem _ hq)) h.2 _ hHb'
        hb.2 _)).trans (EqConj.of_eq (Gens2S.ctx₃_comp _ _ _ _ _ _ _ _ _ _ _).symm)

/-- **A shifted cospan step has the value of the step in context.** -/
theorem mstepVal_whisk {s : MStep} (hsh : s.ShiftOK P) {hs hsb : List (List Event)}
    (h : s.OK P x y w hs) (hF : seqApply P w (flat hs) = F)
    (hHb : hsb = pre ++ shiftH U'.length hs ++ post)
    (hb : (s.shift pre.length U'.length).OK P a b wb hsb) (hFb : seqApply P wb (flat hsb) = Fb) :
    EqConj (G.mstepVal (s.shift pre.length U'.length) hb hFb)
      (G.toGens2S.ctx₃ hpre hU' hV' hs₀ hZ hW hpost hFp (G.mstepVal s h hF)) :=
  G.segsVal_whisk hU' hV' hpre hW hs₀ hZ hpost hFp (s.segs_shift _ _ hsh.1) hsh.2 h hF hHb hb hFb

/-- **A shifted list of steps has the value of the list in context.** -/
theorem evalSteps_whisk : (L : List MStep) → (∀ s ∈ L, s.ShiftOK P) →
    {hs hsb : List (List Event)} → (hE : seqOK P x y w (flat hs)) →
    (hF : seqApply P w (flat hs) = F) → (h : Steps3OK P x y w hs L) →
    (hHb : hsb = pre ++ shiftH U'.length hs ++ post) → (Lb : List MStep) →
    (hLb : Lb = L.map (MStep.shift pre.length U'.length)) →
    (hEb : seqOK P a b wb (flat hsb)) → (hFb : seqApply P wb (flat hsb) = Fb) →
    (hb : Steps3OK P a b wb hsb Lb) →
    EqConj (G.evalSteps hsb hEb hFb Lb hb)
      (G.toGens2S.ctx₃ hpre hU' hV' hs₀ hZ hW hpost hFp (G.evalSteps hs hE hF L h))
  | [], _, _, _, hE, hF, _, hHb, _, hLb, hEb, hFb, _ => by
    subst hLb
    exact G.id_whisk hU' hV' hpre hW hs₀ hZ hpost hFp hE hF hHb hEb hFb
  | s :: L, _, _, _, _, _, _, _, [], hLb, _, _, _ => absurd hLb (by simp)
  | s :: L, hL, hs, hsb, hE, hF, h, hHb, sb :: Lb, hLb, hEb, hFb, hb => by
    obtain ⟨rfl, hLb'⟩ : sb = s.shift pre.length U'.length ∧
        Lb = L.map (MStep.shift pre.length U'.length) := by simpa using hLb
    have hsh := hL s List.mem_cons_self
    have hHb' : (s.shift pre.length U'.length).next P hsb =
        pre ++ shiftH U'.length (s.next P hs) ++ post := by
      subst hHb; exact MStep.next_shift hsh h.1.1
    rw [G.evalSteps_cons, G.evalSteps_cons]
    exact ((G.mstepVal_whisk hU' hV' hpre hW hs₀ hZ hpost hFp hsh h.1.1 hF hHb hb.1.1 hFb).comp
      (evalSteps_whisk L (fun t ht => hL t (List.mem_cons_of_mem _ ht)) _ _ h.2 hHb' _ hLb' _ _
        hb.2)).trans (EqConj.of_eq (Gens2S.ctx₃_comp _ _ _ _ _ _ _ _ _ _ _).symm)

end Ctx

end Gens3S

end Diagram.Internal.Eval
