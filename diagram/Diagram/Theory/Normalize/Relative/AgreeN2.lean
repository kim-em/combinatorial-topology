module

public import Diagram.Theory.Normalize.Relative.Correct
public import Diagram.Theory.Normalize.Interval

/-!
# Agreement with N2 for the empty sink

In dimension 1 over a lawful level, absolute normalisation (`norm T []` at
`L.zz` from the rigid base) retains exactly the singular heights that N2's
`Diagram.Theory.Normalize.normalize` retains: the non-trivially labelled ones
(`keep_rigid_eq_nonTriv`).  Full equality of the normal forms with N2's `nf` is
checked on instances in `Tests/Normalize/Relative.lean`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape Diagram.Theory.Normalize

variable {L : Level} (hL : Lawful L) (isId : L.Mor → Bool)

include hL in
theorem rigid_P_fwd {T : Zigzag L} {S : List (ZMap L)} (hT : T.OK) (h : Fin T.len) :
    ((NormOps.rigidBase L isId).P T S).fwd h = T.fwd h := by
  show L.comp (L.id (T.reg h.castSucc)) (T.fwd h) = T.fwd h
  rw [← hT.fwd_src h, hL.id_comp _ (hT.fwd_ok h)]

include hL in
theorem rigid_P_bwd {T : Zigzag L} {S : List (ZMap L)} (hT : T.OK) (h : Fin T.len) :
    ((NormOps.rigidBase L isId).P T S).bwd h = T.bwd h := by
  show L.comp (L.id (T.reg h.succ)) (T.bwd h) = T.bwd h
  rw [← hT.bwd_src h, hL.id_comp _ (hT.bwd_ok h)]

theorem ofZigzag_obj_rPos (T : Zigzag L) (i : Fin (T.len + 1)) :
    (LInt.ofZigzag T).obj (rPos i) = T.reg i := by
  have h : (rPos i).val % 2 = 0 := by simp only [rPos_val]; omega
  simp only [LInt.ofZigzag, h, ↓reduceDIte]
  exact congrArg T.reg (Fin.ext (by simp only [rPos_val]; omega))

theorem ofZigzag_obj_sPos (T : Zigzag L) (j : Fin T.len) :
    (LInt.ofZigzag T).obj (sPos j) = T.sing j := by
  have h : ¬ (sPos j).val % 2 = 0 := by simp only [sPos_val]; omega
  simp only [LInt.ofZigzag, h, ↓reduceDIte]
  exact congrArg T.sing (Fin.ext (by simp only [sPos_val]; omega))

include hL in
/-- **Agreement with N2**: for the empty sink, the cospans retained by HRV
normalisation over a lawful level are exactly N2's non-trivially labelled
singulars. -/
theorem keep_rigid_eq_nonTriv [DecidableEq L.Obj] [DecidableEq L.Mor]
    (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f)))
    {T : Zigzag L} (hT : T.OK) (h : Fin T.len) :
    (NormOps.rigidBase L isId).keep T [] h = nonTriv (LInt.ofZigzag T) h := by
  unfold NormOps.keep
  rw [rigid_P_fwd hL isId hT, rigid_P_bwd hL isId hT]
  have hb : hitBy ([] : List (ZMap L)) h.val = false := rfl
  rw [hb]
  change (!(isId (T.fwd h) && isId (T.bwd h)) || false) = _
  rw [Bool.or_false]
  have key : (isId (T.fwd h) = true ∧ isId (T.bwd h) = true) ↔ LInt.Triv (LInt.ofZigzag T) h := by
    unfold LInt.Triv
    rw [ofZigzag_obj_rPos, ofZigzag_obj_rPos, ofZigzag_obj_sPos, hid _ (hT.fwd_ok h),
      hid _ (hT.bwd_ok h), hT.fwd_src, hT.bwd_src]
    change _ ↔ _ ∧ _ ∧ T.fwd h = _ ∧ T.bwd h = _
    constructor
    · rintro ⟨e1, e2⟩
      have s1 : T.reg h.castSucc = T.sing h := by rw [← hT.fwd_tgt h, e1, hL.tgt_id]
      have s2 : T.reg h.succ = T.sing h := by rw [← hT.bwd_tgt h, e2, hL.tgt_id]
      exact ⟨s1, s2, by rw [e1, s1], by rw [e2, s2]⟩
    · rintro ⟨s1, s2, e1, e2⟩
      exact ⟨by rw [e1, s1], by rw [e2, s2]⟩
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, nonTriv_eq_true]
  rw [← key]
  cases isId (T.fwd h) <;> cases isId (T.bwd h) <;> simp

end Diagram.Theory.Normalize.Relative
