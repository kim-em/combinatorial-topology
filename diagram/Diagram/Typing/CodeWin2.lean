module

public import Diagram.Typing.ConeWin1
public import Diagram.Typing.CheckCtx

/-!
# Diagram.Typing.CodeWin2 — checked 2-codes decoding to restrictions

A checked 2-code that decodes to a restriction of a decoded checked 2-diagram `r` along a
window `[lo, hi]` with inner windows `ss` is read off `r`: its slices are windows of `r`'s
slices, and each leg is the window rewrite `conesOf 0 ((fs.drop c).take m)` of the
corresponding leg of `r`, where `[c, c+m]` is the singular window `ss[2i+1]` (`code2_win`).

A segment list that is `keep` outside a window `[c, c+m]` has the cones of the window, moved up
by `c` (`conesOf_keepOut`). This turns window rewrites into shifts.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

section Keep

variable {R : Type}

/-- The segments of a rewrite outside the target window `[c, c+m]` are keeps. -/
def KeepOut (c m : Nat) (fs : List (Seg R)) : Prop :=
  ∀ i (h : i < fs.length), (i < c ∨ c + m ≤ i) → fs[i] = .keep

theorem take_all_keep : ∀ (fs : List (Seg R)) (c : Nat), c ≤ fs.length →
    (∀ i (h : i < fs.length), i < c → fs[i] = .keep) → fs.take c = List.replicate c .keep
  | _, 0, _, _ => rfl
  | [], _ + 1, h, _ => by simp at h
  | s :: fs, c + 1, h, hk => by
    have h0 := hk 0 (by simp) (by omega)
    simp only [List.getElem_cons_zero] at h0
    subst h0
    rw [List.take_succ_cons, List.replicate_succ,
      take_all_keep fs c (by simp at h; omega) (fun i hi hc => by
        have := hk (i + 1) (by simp; omega) (by omega)
        simpa using this)]

theorem all_keep : ∀ (fs : List (Seg R)), (∀ i (h : i < fs.length), fs[i] = .keep) →
    fs = List.replicate fs.length .keep := by
  intro fs h
  have := take_all_keep fs fs.length le_rfl (fun i hi _ => h i hi)
  rwa [List.take_length] at this

/-- **Keeps outside a window**: the cones are those of the window, moved up by its start. -/
theorem conesOf_keepOut {fs : List (Seg R)} {c m : Nat} (hc : c ≤ fs.length)
    (h : KeepOut c m fs) : conesOf 0 fs = shiftC c (conesOf 0 ((fs.drop c).take m)) := by
  have e1 := take_all_keep fs c hc (fun i hi h' => h i hi (Or.inl h'))
  have e2 := all_keep ((fs.drop c).drop m) (fun i hi => by
    simp only [List.getElem_drop]
    exact h _ _ (Or.inr (by omega)))
  conv => lhs; rw [← List.take_append_drop c fs, ← List.take_append_drop m (fs.drop c), e1, e2]
  rw [conesOf_keeps, conesOf_append_keeps, Nat.zero_add, ← conesOf_add, Nat.zero_add]

/-- Before a window with keeps on its left, a segment starts at its own index. -/
theorem segStart_keepOut {fs : List (Seg R)} {c m : Nat} (hc : c ≤ fs.length)
    (h : KeepOut c m fs) : segStart fs c = c := by
  have e1 := take_all_keep fs c hc (fun i hi h' => h i hi (Or.inl h'))
  simp only [segStart, e1]
  clear e1 h hc
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ]; simp [segsWidth, Seg.width, ih]; omega

end Keep

variable {sig : Signature}

/-- **Checked 2-codes decoding to a restriction.** If a checked 2-code `a` decodes to the
restriction of the decoding of a checked 2-code `r` along `.win lo hi ss`, then each regular
slice of `a` and each leg of `a` is the corresponding window of `r`. -/
theorem code2_win (hL : LabelLawful sig) {r a : Diag 2} (hr : (ops sig 2).checkD r = .ok ())
    (ha : (ops sig 2).checkD a = .ok ()) {R N : Zigzag (LL sig 1)} (hR : decD sig 2 r = some R)
    {lo hi : Nat} {ss : List Emb}
    (hN : restrictZ (NbOps.iter (labLevel sig) 1) R (.win lo hi ss) = some N)
    (hdA : decD sig 2 a = some N) {slr sla : List (Diag 1)}
    (hslr : slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from r).source
      (show DiagN (Diag 1) (Rew 1) from r).cospans = .ok slr)
    (hsla : slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from a).source
      (show DiagN (Diag 1) (Rew 1) from a).cospans = .ok sla) :
    (show DiagN (Diag 1) (Rew 1) from a).cospans.length = hi - lo ∧
    ∀ i (hi' : i < (show DiagN (Diag 1) (Rew 1) from a).cospans.length)
      (hr' : lo + i < (show DiagN (Diag 1) (Rew 1) from r).cospans.length),
      ∃ (c m : Nat) (s : List Emb) (fsF fsB : List (Seg Rew0)) (slF slB : List (Diag 0)),
        ss[2 * i + 1]? = some (.win c (c + m) s) ∧
        segsOf 0 (show DiagN Cell0 Rew0 from
          slr.getD (2 * (lo + i)) (instInhabitedDiag 1).default).cospans.length
          (show DiagN (Diag 1) (Rew 1) from r).cospans[lo + i].fwd = some fsF ∧
        segsOf 0 (show DiagN Cell0 Rew0 from
          slr.getD (2 * (lo + i + 1)) (instInhabitedDiag 1).default).cospans.length
          (show DiagN (Diag 1) (Rew 1) from r).cospans[lo + i].bwd = some fsB ∧
        c + m ≤ fsF.length ∧ c + m ≤ fsB.length ∧
        slicesAux (ops sig 0) (show DiagN Cell0 Rew0 from
          slr.getD (2 * (lo + i)) (instInhabitedDiag 1).default).source
          (show DiagN Cell0 Rew0 from
          slr.getD (2 * (lo + i)) (instInhabitedDiag 1).default).cospans = .ok slF ∧
        slicesAux (ops sig 0) (show DiagN Cell0 Rew0 from
          slr.getD (2 * (lo + i + 1)) (instInhabitedDiag 1).default).source
          (show DiagN Cell0 Rew0 from
          slr.getD (2 * (lo + i + 1)) (instInhabitedDiag 1).default).cospans = .ok slB ∧
        sla.getD (2 * i) (instInhabitedDiag 1).default =
          (⟨slF.getD (2 * segStart fsF c) (instInhabitedDiag 0).default,
            ((show DiagN Cell0 Rew0 from slr.getD (2 * (lo + i)) (instInhabitedDiag 1).default
              ).cospans.drop (segStart fsF c)).take (segsWidth ((fsF.drop c).take m))⟩ :
            DiagN Cell0 Rew0) ∧
        sla.getD (2 * (i + 1)) (instInhabitedDiag 1).default =
          (⟨slB.getD (2 * segStart fsB c) (instInhabitedDiag 0).default,
            ((show DiagN Cell0 Rew0 from slr.getD (2 * (lo + i + 1))
              (instInhabitedDiag 1).default).cospans.drop (segStart fsB c)).take
                (segsWidth ((fsB.drop c).take m))⟩ : DiagN Cell0 Rew0) ∧
        (show DiagN (Diag 1) (Rew 1) from a).cospans[i] =
          ⟨conesOf 0 ((fsF.drop c).take m), conesOf 0 ((fsB.drop c).take m)⟩ := by
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  obtain ⟨-, hNok⟩ := (decD_sound hL 2 ha)
  obtain ⟨N', hN', hNok⟩ := decD_sound hL 2 ha
  rw [hdA] at hN'
  obtain rfl := Option.some.inj hN'
  obtain ⟨-, -, -, hNl, -, hS⟩ := restrictZ_one hN
  obtain ⟨sla', hsla', hka, hrega, -, hfwda, hbwda⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from a)) hdA
  rw [hsla] at hsla'
  obtain rfl := Except.ok.inj hsla'
  obtain ⟨slr', hslr', hkr, hregr, -, hfwdr, hbwdr⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from r)) hR
  rw [hslr] at hslr'
  obtain rfl := Except.ok.inj hslr'
  obtain ⟨sl₁, hsl₁, hokr⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hr
  rw [hslr] at hsl₁
  obtain rfl := Except.ok.inj hsl₁
  obtain ⟨sl₂, hsl₂, hoka⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) ha
  rw [hsla] at hsl₂
  obtain rfl := Except.ok.inj hsl₂
  refine ⟨hka.symm.trans hNl, fun i hi' hr' => ?_⟩
  have hiN : i < N.len := by rw [hka]; exact hi'
  have hiR : lo + i < R.len := by rw [hkr]; exact hr'
  obtain ⟨hx, c, b, s, hss, -, ⟨eF, hpF⟩, ⟨eB, hpB⟩⟩ := hS i hiN
  have hxe : (⟨lo + i, hx⟩ : Fin R.len) = ⟨lo + i, hiR⟩ := rfl
  -- one leg at a time
  have leg : ∀ (x y : DiagN Cell0 Rew0) (lr la : List (Cone Rew0)) (fR fN : ZMap (labLevel sig))
      (e' : Emb) (sx sy : DiagN Cell0 Rew0),
      Diag.check (n := 1) sig x = .ok () → (ops sig 1).checkR lr x = .ok sx →
      decR sig 1 x lr = some fR →
      pullbackZ (NbOps.base (labLevel sig)) fR (.win c b s) = some (e', fN) →
      Diag.check (n := 1) sig y = .ok () → (ops sig 1).checkR la y = .ok sy →
      decR sig 1 y la = some fN →
      ∃ (m : Nat) (fs : List (Seg Rew0)) (sl : List (Diag 0)), b = c + m ∧
        segsOf 0 x.cospans.length lr = some fs ∧ c + m ≤ fs.length ∧
        slicesAux (ops sig 0) x.source x.cospans = .ok sl ∧
        y = (⟨sl.getD (2 * segStart fs c) default,
          (x.cospans.drop (segStart fs c)).take
            (segsWidth ((fs.drop c).take m))⟩ : DiagN Cell0 Rew0) ∧
        la = conesOf 0 ((fs.drop c).take m) := by
    intro x y lr la fR fN e' sx sy cx hlr dlr hp cy hla dla
    obtain ⟨-, hY⟩ := pullbackZ_dom hp
    obtain ⟨hcb, hbl, -⟩ := restrictZ_spec _ hY
    obtain ⟨slx, fs, hslx, hfs, -, -, -, -, hlen, -⟩ := decR1_facts hlr dlr
    obtain ⟨m, rfl⟩ : ∃ m, b = c + m := ⟨b - c, by omega⟩
    have hcm : c + m ≤ fs.length := by rw [hlen]; exact hbl
    have hW := decR1_win hL cx hlr dlr hfs hslx hcm hp
    have hsx := codOK_ops sig 1 _ _ _ cx hlr
    obtain ⟨sl0, hsl0, -⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) cx
    rw [hslx] at hsl0
    obtain rfl := Except.ok.inj hsl0
    have hPW : segStart fs c + segsWidth ((fs.drop c).take m) ≤ x.cospans.length := by
      have hw : segsWidth fs = x.cospans.length := by
        have := segsOf_width hfs; omega
      rw [← hw, ← segStart_add]
      simp only [segStart]
      conv => rhs; rw [← List.take_append_drop (c + m) fs]
      rw [segsWidth_append]; omega
    have cW := checkD_win (fwdSound_ops sig 0) cx hslx hPW
    have hcW := checkR_win (o := ops sig 0) hlr hslx hfs c m
    obtain ⟨G, hG, -, hGd, -⟩ := decR_sound hL 1 cW hcW
    obtain rfl := Option.some.inj (hG.symm.trans hW)
    obtain ⟨G', hG', -, hGd', -⟩ := decR_sound hL 1 cy hla
    rw [dla] at hG'
    obtain rfl := Option.some.inj hG'
    have ey := (sound_ops hL 1).injO _ _ _ cy cW hGd' hGd
    subst ey
    exact ⟨m, fs, slx, rfl, hfs, hcm, hslx, rfl,
      (sound_ops hL 1).injM _ _ _ _ _ _ cy hla hcW dla hW⟩
  -- the forward leg
  have cxF := hokr.reg_ok (lo + i) (Nat.le_of_lt hr')
  have hlF := hokr.fwd_ok (lo + i) hr'
  have dlF : decR sig 1 (slr.getD (2 * (lo + i)) default)
      (show DiagN (Diag 1) (Rew 1) from r).cospans[lo + i].fwd = some (R.fwd ⟨lo + i, hiR⟩) :=
    hfwdr ⟨lo + i, hiR⟩
  have cyF := hoka.reg_ok i (Nat.le_of_lt hi')
  have hlaF := hoka.fwd_ok i hi'
  have dlaF : decR sig 1 (sla.getD (2 * i) default)
      (show DiagN (Diag 1) (Rew 1) from a).cospans[i].fwd = some (N.fwd ⟨i, hiN⟩) :=
    hfwda ⟨i, hiN⟩
  obtain ⟨m, fsF, slF, hbF, hfsF, hcmF, hslF, hyF, hlegF⟩ :=
    leg _ _ _ _ _ _ eF _ _ cxF hlF dlF hpF cyF hlaF dlaF
  -- the backward leg
  have cxB := hokr.reg_ok (lo + i + 1) hr'
  have hlB := hokr.bwd_ok (lo + i) hr'
  have dlB : decR sig 1 (slr.getD (2 * (lo + i + 1)) default)
      (show DiagN (Diag 1) (Rew 1) from r).cospans[lo + i].bwd = some (R.bwd ⟨lo + i, hiR⟩) :=
    hbwdr ⟨lo + i, hiR⟩
  have cyB := hoka.reg_ok (i + 1) hi'
  have hlaB := hoka.bwd_ok i hi'
  have dlaB : decR sig 1 (sla.getD (2 * (i + 1)) default)
      (show DiagN (Diag 1) (Rew 1) from a).cospans[i].bwd = some (N.bwd ⟨i, hiN⟩) :=
    hbwda ⟨i, hiN⟩
  obtain ⟨m', fsB, slB, hm, hfsB, hcmB, hslB, hyB, hlegB⟩ :=
    leg _ _ _ _ _ _ eB _ _ cxB hlB dlB hpB cyB hlaB dlaB
  have hmm : m' = m := by omega
  rw [hmm] at hyB hlegB hcmB
  rw [hbF] at hss
  refine ⟨c, m, s, fsF, fsB, slF, slB, hss, hfsF, hfsB, hcmF, hcmB, hslF, hslB, hyF, hyB, ?_⟩
  show (⟨(show DiagN (Diag 1) (Rew 1) from a).cospans[i].fwd,
    (show DiagN (Diag 1) (Rew 1) from a).cospans[i].bwd⟩ : Cospan (Rew 1)) = _
  rw [hlegF, hlegB]
  rfl

end Diagram.Typing
