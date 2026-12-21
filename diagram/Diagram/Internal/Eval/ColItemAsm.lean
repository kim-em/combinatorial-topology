module

public import Diagram.Internal.Eval.ColItem
public import Diagram.Typing.ColAssemble

/-!
# Diagram.Internal.Eval.ColItemAsm — the windows of a cone at one column (K2, MergeCover)

`colWin_assemble`: at a column `v` of a cone `body`, given the window of the target's forward leg,
and at every source height either the windows of the singular witness and of the backward source
leg with their local composite (a hit height), or source legs whose windows decode to identities
(an unhit height), the windows of all regular witnesses follow, and so do the windows of the
singular witnesses at unhit heights.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- **The windows of a cone at a column, assembled.** -/
theorem colWin_assemble (hL : LabelLawful sig) {A S : Diag 2} {cones : Rew 2}
    (hA : (ops sig 2).checkD A = .ok ()) (hcR : (ops sig 2).checkR cones A = .ok S)
    {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body))
    {sA : List (Diag 1)}
    (hsA : slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from A).source
      (show DiagN (Diag 1) (Rew 1) from A).cospans = .ok sA)
    {v : Nat} (R Sg : Nat → Nat × Rew 1) (Lc : Nat → Cospan (Rew 1))
    (h0 : WinAt (lenAt sA (2 * segStart fs t)) body.target.fwd v 1 (R 0).1 (R 0).2)
    (hk : ∀ k, k < body.source.length → ∃ fsw : List (Seg Rew0),
      segsOf 0 (lenAt sA (2 * (segStart fs t + k) + 1))
        (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) = some fsw ∧ v < fsw.length ∧
      ∃ GF GB GS : ZMap (labLevel sig),
        WinPart sig (sA.getD (2 * (segStart fs t + k)) (instInhabitedDiag 1).default)
          (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd)
          (segStart fsw v) (winW fsw v 1) GF ∧
        WinPart sig (sA.getD (2 * (segStart fs t + k + 1)) (instInhabitedDiag 1).default)
          (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd)
          (segStart fsw v) (winW fsw v 1) GB ∧
        WinPart sig (sA.getD (2 * (segStart fs t + k) + 1) (instInhabitedDiag 1).default)
          (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) v 1 GS ∧
        GF.cod = GS.dom ∧ GB.cod = GS.dom ∧
        ((winC fsw v 1 = (show List (Cone Rew0) from (Sg k).2) ∧ winW fsw v 1 = (Sg k).1 ∧
          WinAt (lenAt sA (2 * (segStart fs t + k)))
            (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd (segStart fsw v) (winW fsw v 1)
            (R k).1 (Lc k).fwd ∧
          WinAt (lenAt sA (2 * (segStart fs t + k + 1)))
            (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd (segStart fsw v) (winW fsw v 1)
            (R (k + 1)).1 (Lc k).bwd ∧
          ∀ (fsb : List (Seg Rew0)) (sl0 : List (Diag 0)),
            segsOf 0 (lenAt sA (2 * (segStart fs t + k + 1)))
              (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd) =
              some fsb →
            slicesAux (ops sig 0)
              (show DiagN Cell0 Rew0 from
                sA.getD (2 * (segStart fs t + k + 1)) (instInhabitedDiag 1).default).source
              (show DiagN Cell0 Rew0 from
                sA.getD (2 * (segStart fs t + k + 1)) (instInhabitedDiag 1).default).cospans =
              .ok sl0 →
            (ops sig 1).comp (winD (sA.getD (2 * (segStart fs t + k + 1))
                (instInhabitedDiag 1).default) sl0 fsb (segStart fsw v) (winW fsw v 1))
              (show List (Cone Rew0) from (Lc k).bwd) (show List (Cone Rew0) from (Sg k).2) =
              .ok (show List (Cone Rew0) from (R (k + 1)).2)) ∨
         ((∃ W, GF = ZMap.id W) ∧ (∃ W, GB = ZMap.id W) ∧ Sg k = R k ∧ R (k + 1) = R k ∧
          Lc k = ⟨Rew.id 1, Rew.id 1⟩))) :
    (∀ k, k ≤ body.source.length →
      WinAt (lenAt sA (2 * (segStart fs t + k))) (body.reg.getD k (Rew.id 1)) v 1 (R k).1
        (R k).2) ∧
    (∀ k, k < body.source.length → ∃ fsw : List (Seg Rew0),
      segsOf 0 (lenAt sA (2 * (segStart fs t + k) + 1))
        (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) = some fsw ∧ v < fsw.length ∧
      winC fsw v 1 = (show List (Cone Rew0) from (Sg k).2) ∧ winW fsw v 1 = (Sg k).1 ∧
      WinAt (lenAt sA (2 * (segStart fs t + k))) (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd
        (segStart fsw v) (winW fsw v 1) (R k).1 (Lc k).fwd ∧
      WinAt (lenAt sA (2 * (segStart fs t + k + 1)))
        (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd
        (segStart fsw v) (winW fsw v 1) (R (k + 1)).1 (Lc k).bwd) := by
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  obtain ⟨sl1, fs', hsl1, hfs', hseg, -⟩ := checkR_segsOK hcR
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl1)
  obtain rfl := Option.some.inj (hfs.symm.trans hfs')
  obtain ⟨sl2, hsl2, hokA⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hA
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl2)
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp htb
  obtain ⟨hcone, -, htake, hbound⟩ := (segsOK_at hseg t htl).2 body hft
  simp only [Nat.zero_add] at hcone htake hbound
  obtain ⟨ts, hts, -⟩ := checkCone_ok hcone
  obtain ⟨hh, -, l1, l2, hsw, hst⟩ := checkCone_facts hcone hts
  have kf : ∀ k, k < body.source.length →
      Diag.check (n := 1) sig (sA.getD (2 * (segStart fs t + k)) default) = .ok () ∧
      Diag.check (n := 1) sig (sA.getD (2 * (segStart fs t + k + 1)) default) = .ok () ∧
      (ops sig 1).checkR (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd
        (sA.getD (2 * (segStart fs t + k)) default) =
        .ok (sA.getD (2 * (segStart fs t + k) + 1) default) ∧
      (ops sig 1).checkR (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd
        (sA.getD (2 * (segStart fs t + k + 1)) default) =
        .ok (sA.getD (2 * (segStart fs t + k) + 1) default) ∧
      (ops sig 1).checkR (body.sing.getD k (Rew.id 1))
        (sA.getD (2 * (segStart fs t + k) + 1) default) = .ok ts ∧
      (ops sig 1).comp (sA.getD (2 * (segStart fs t + k)) default)
        (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd (body.sing.getD k (Rew.id 1)) =
        .ok (body.reg.getD k (Rew.id 1)) ∧
      (ops sig 1).comp (sA.getD (2 * (segStart fs t + k + 1)) default)
        (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd (body.sing.getD k (Rew.id 1)) =
        .ok (body.reg.getD (k + 1) (Rew.id 1)) := by
    intro k hk
    have hAk : segStart fs t + k < (show DiagN (Diag 1) (Rew 1) from A).cospans.length := by
      exact lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbound
    have hAc : (show DiagN (Diag 1) (Rew 1) from A).cospans[segStart fs t + k] =
        body.source[k] := by
      have e : (show DiagN (Diag 1) (Rew 1) from A).cospans[segStart fs t + k]? =
          body.source[k]? := by
        rw [← htake, List.getElem?_take_of_lt hk, List.getElem?_drop]
      rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hAk] at e
      exact Option.some.inj e
    have hks : k < body.sing.length := by omega
    have hkr : k + 1 < body.reg.length := by omega
    rw [getD_of_lt _ hk, getD_of_lt _ hks, getD_of_lt _ (show k < body.reg.length by omega),
      getD_of_lt _ hkr]
    have cF := hokA.fwd_ok _ hAk
    have cB := hokA.bwd_ok _ hAk
    rw [hAc] at cF cB
    obtain ⟨h1, h2⟩ := hst k _ _ _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hks)
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hkr)
    exact ⟨hokA.reg_ok _ (Nat.le_of_lt hAk), hokA.reg_ok _ hAk, cF, cB,
      hsw k _ (List.getElem?_eq_getElem hks), h1, h2⟩
  have step : ∀ k, k < body.source.length →
      WinAt (lenAt sA (2 * (segStart fs t + k))) (body.reg.getD k (Rew.id 1)) v 1 (R k).1
        (R k).2 →
      WinAt (lenAt sA (2 * (segStart fs t + (k + 1)))) (body.reg.getD (k + 1) (Rew.id 1)) v 1
        (R (k + 1)).1 (R (k + 1)).2 ∧
      ∃ fsw : List (Seg Rew0),
        segsOf 0 (lenAt sA (2 * (segStart fs t + k) + 1))
          (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) = some fsw ∧ v < fsw.length ∧
        winC fsw v 1 = (show List (Cone Rew0) from (Sg k).2) ∧ winW fsw v 1 = (Sg k).1 ∧
        WinAt (lenAt sA (2 * (segStart fs t + k)))
          (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd
          (segStart fsw v) (winW fsw v 1) (R k).1 (Lc k).fwd ∧
        WinAt (lenAt sA (2 * (segStart fs t + k + 1)))
          (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd
          (segStart fsw v) (winW fsw v 1) (R (k + 1)).1 (Lc k).bwd := by
    intro k hkn hP
    obtain ⟨cX, cXb, hf, hb, hs, hcf, hcb⟩ := kf k hkn
    obtain ⟨fsw, hfsw, hvw, GF, GB, GS, WF, WB, WS, eF, eB, hcase⟩ := hk k hkn
    obtain ⟨sl0, hsl0, -⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) cX
    obtain ⟨sl0b, hsl0b, -⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) cXb
    obtain ⟨slf, fsf, hslf, hfsf, hsegf, -⟩ := checkR_segsOK hf
    obtain ⟨slb, fsb, hslb, hfsb, hsegb, -⟩ := checkR_segsOK hb
    rw [show segStart fs t + (k + 1) = segStart fs t + k + 1 by omega]
    rcases hcase with ⟨eW, eWw, hWF, hWB, hloc⟩ | ⟨⟨W, rfl⟩, ⟨W', rfl⟩, eS, eR, eL⟩
    · obtain ⟨fsb', hfsb', hcm, hwc, hww⟩ := hWB
      obtain rfl := Option.some.inj (hfsb.symm.trans hfsb')
      obtain ⟨fsr, hfsr, hvr, hwr, hcr⟩ := comp_win' hL cXb hsl0b hb hs hcb hfsb hfsw hvw
      have hl := hloc fsb sl0b hfsb hsl0b
      have key : ∀ x y : List (Cone Rew0), x = (show List (Cone Rew0) from (Lc k).bwd) →
          y = (show List (Cone Rew0) from (Sg k).2) →
          (ops sig 1).comp (winD (sA.getD (2 * (segStart fs t + k + 1)) default) sl0b fsb
            (segStart fsw v) (winW fsw v 1)) x y = .ok (winC fsr v 1) →
          winC fsr v 1 = (show List (Cone Rew0) from (R (k + 1)).2) := by
        rintro x y rfl rfl h; exact Except.ok.inj (h.symm.trans hl)
      refine ⟨⟨fsr, hfsr, by omega, key _ _ hwc eW hcr, hwr.trans hww⟩, fsw, hfsw, hvw, eW, eWw,
        hWF, fsb, hfsb, hcm, hwc, hww⟩
    · obtain ⟨fr, hfr, -, hcr, hwr, hc0f, hw0f⟩ :=
        unhit_win hL cX hsl0 hf hs hcf hfsf hfsw hvw WF WS eF.symm
      obtain ⟨fr2, hfr2, hvr2, hcr2, hwr2, hc0b, hw0b⟩ :=
        unhit_win hL cXb hsl0b hb hs hcb hfsb hfsw hvw WB WS eB.symm
      obtain ⟨fr', hfr', -, hcP, hwP⟩ := hP
      obtain rfl := Option.some.inj (hfr.symm.trans hfr')
      have eW : winC fsw v 1 = (show List (Cone Rew0) from (R k).2) := hcr.symm.trans hcP
      have eWw : winW fsw v 1 = (R k).1 := hwr.symm.trans hwP
      have bF := (winPart_unpack WF hfsf hsl0).choose_spec.2.2.2.1
      have bB := (winPart_unpack WB hfsb hsl0b).choose_spec.2.2.2.1
      rw [eR, eS, eL]
      exact ⟨⟨fr2, hfr2, by omega, hcr2.trans eW, hwr2.trans eWw⟩, fsw, hfsw, hvw, eW, eWw,
        ⟨fsf, hfsf, bF, hc0f, hw0f.trans eWw⟩, ⟨fsb, hfsb, bB, hc0b, hw0b.trans eWw⟩⟩
  have base : WinAt (lenAt sA (2 * (segStart fs t + 0))) (body.reg.getD 0 (Rew.id 1)) v 1
      (R 0).1 (R 0).2 := by
    have e : body.reg.getD 0 (Rew.id 1) = body.target.fwd := by
      rcases hr : body.reg with _ | ⟨r0, rs⟩
      · rw [hr] at hh; cases hh
      · rw [hr] at hh; exact Option.some.inj hh
    rw [e, Nat.add_zero]; exact h0
  have all : ∀ k, k ≤ body.source.length →
      WinAt (lenAt sA (2 * (segStart fs t + k))) (body.reg.getD k (Rew.id 1)) v 1 (R k).1
        (R k).2 := by
    intro k
    induction k with
    | zero => intro _; exact base
    | succ k ih => intro hk; exact (step k (by omega) (ih (by omega))).1
  exact ⟨all, fun k hk => (step k hk (all k (by omega))).2⟩

end Diagram.Typing
