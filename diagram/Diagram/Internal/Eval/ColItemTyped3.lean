module

public import Diagram.Internal.Eval.ColItemTyped2

/-!
# Diagram.Internal.Eval.ColItemTyped3 — a column of a cone at a 3-cell (K2, MergeCover)

`colItem_cell`: a column whose stripped neighbourhood is the atomic cone of a 3-generator is a
3-cell item `cell off g hts`. Its source heights are the heights hit by the regular component of
the degeneracy on the leg's side.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal
  Diagram.Internal.Eval

variable {P : CheckedPres}

theorem len0_of_dec {y : DiagN Cell0 Rew0} {Z : Zigzag (labLevel P.sig)}
    (h : decD P.sig 1 y = some Z) : Z.len = y.cospans.length := by
  obtain ⟨-, -, hk, -⟩ := decZ_some (o := ops P.sig 0) (L := LL P.sig 0)
    (dO := (dec P.sig 0).1) (dM := (dec P.sig 0).2) (d := y) h
  exact hk

/-- **A column at a 3-cell is a `cell` item.** -/
theorem colItem_cell (hL : LabelLawful P.sig) (hC : ConesNormal P)
    (hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome)
    (hS : Bd3Single P) {d : Diag 3}
    {D : (LL P.sig 3).Obj} (hD : decD P.sig 3 d = some D) (b : Bool)
    {j t v : Nat} {A S : Diag 2} {cones : Rew 2}
    (hA : (ops P.sig 2).checkD A = .ok ()) (hcR : (ops P.sig 2).checkR cones A = .ok S)
    {F : ZMap (LL P.sig 1)} (hF : decR P.sig 2 A cones = some F) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body)) {sA : List (Diag 1)}
    (hsA : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from A).source
      (show DiagN (Diag 1) (Rew 1) from A).cospans = .ok sA)
    {e0 e2 E' : Emb} {pA pB : ZMap (LL P.sig 1)}
    (hp : pullbackZ (NbOps.iter (labLevel P.sig) 1) F
      (.win t (t + 1) [e0, .win v (v + 1) [.pt, .pt, .pt], e2]) = some (E', if b then pB else pA))
    (hgok : (if b then pB else pA).OK) {c : Cell0}
    (hlab : labD P.sig 3 D [.singular j, .singular t, .singular v] = some c) {a : Diag 3}
    (hcone : coneOf P c.gen = some ⟨3, a⟩) {δ : ZMap (LL P.sig 2)}
    (hda : decD P.sig 3 a = some δ.dom) (hδok : δ.OK) (hc1 : δ.cod.len = 1)
    (hNf : δ.cod.fwd ⟨0, by omega⟩ = pA) (hNb : δ.cod.bwd ⟨0, by omega⟩ = pB)
    (hRg : ∀ i, TopDeg (δ.regC i)) (hSg : ∀ j, TopDeg (δ.singC j)) :
    ∃ it, ColItem P d j t b sA (segStart fs t) body v it := by
  let _ := instInhabitedDiag 2
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  have hL0 := lawful_labLevel hL
  have hL1 := hL0.iter 1
  generalize hgdef : (if b then pB else pA) = g at hp hgok
  obtain ⟨hgc1, hgd, ⟨slS, hslS, tF, tB⟩, sl, hsl, wit, -, src⟩ := pb2_win hL hA hcR hF hfs htb hp
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl)
  obtain ⟨eW0, eW1⟩ := cone_ends hL hA hcR hF hfs htb hsA hslS
  -- the atomic 3-cone
  obtain ⟨⟨s3, t3, ls, lt, xf, xb, sig0, hxf, hxb, rfl⟩, -⟩ := coneOf_shape (n := 2) hcone
  obtain ⟨kf, hkf, -⟩ := coneOver_succ_shape hxf
  obtain ⟨kb, hkb, -⟩ := coneOver_succ_shape hxb
  have hat : atom3 P c.gen.id = some ⟨xf, xb⟩ := atom3_of_coneOf hcone rfl
  obtain ⟨dEv, hdEv⟩ := Option.isSome_iff_exists.mp (hB3 _ (by rw [hat]; rfl))
  obtain ⟨s, t', hbd, hsl3⟩ := coneOf_bd3 hcone
  obtain ⟨hachk, -⟩ := hC _ _ _ hcone
  obtain ⟨sla, hsla, hoka⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hachk
  obtain ⟨hs0, ht0⟩ := hsl3 sla hsla
  obtain ⟨sla', hsla', hka, -, -, hfwda, hbwda⟩ := decZ_some (o := ops P.sig 2) (L := LL P.sig 2)
    (dO := (dec P.sig 2).1) (dM := (dec P.sig 2).2)
    (d := (show DiagN (Diag 2) (Rew 2) from (Diag.mk s3 [⟨xf, xb⟩] : Diag 3))) hda
  obtain rfl := Except.ok.inj (hsla.symm.trans hsla')
  have hd1 : δ.dom.len = 1 := hka
  have h00 : 0 < (show DiagN (Diag 2) (Rew 2) from (Diag.mk s3 [⟨xf, xb⟩] : Diag 3)).cospans.length :=
    by simp [Diag.mk]
  have hs00 : (δ.sing ⟨0, by omega⟩) = ⟨0, by omega⟩ := Fin.ext (by
    have := (δ.sing ⟨0, by omega⟩).isLt; omega)
  have hr0 : δ.reg ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    rw [hδok.reg_eq]; exact regDual_zero _
  have hr1 : δ.reg ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    rw [hδok.reg_eq]
    have e1 : (⟨1, by omega⟩ : Fin (δ.cod.len + 1)) = Fin.last _ := Fin.ext (by simp [hc1])
    rw [e1, regDual_last]; exact Fin.ext (by simp [hd1])
  -- the leg on side `b`
  obtain ⟨X, kc, la, α, hXe, hXck, hXR, hXd, hleg, hlaok, hlaC, hα, hαd, hαc, hsq, hgC⟩ :
      ∃ (X : Diag 2) (kc : ConeBody (Rew 1)) (la α : ZMap (LL P.sig 1)),
      X = (if b then t' else s) ∧ (ops P.sig 2).checkD X = .ok () ∧
      (ops P.sig 2).checkR [⟨0, kc⟩] X = .ok (sla.getD 1 default) ∧
      decR P.sig 2 X [⟨0, kc⟩] = some la ∧
      (show List (Cone (Rew 1)) from if b then xb else xf) = [⟨0, kc⟩] ∧
      la.OK ∧ la.cod = δ.dom.sing ⟨0, by omega⟩ ∧
      TopDeg α ∧ α.dom = la.dom ∧ α.cod = g.dom ∧
      ZMap.comp α g = ZMap.comp la (δ.singC ⟨0, by omega⟩) ∧
      g.cod = δ.cod.sing ⟨0, by omega⟩ := by
    subst hgdef
    cases b
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨sla.getD 0 default, kf, _, _, hs0, hoka.reg_ok 0 (Nat.zero_le _), ?_, ?_, hkf,
        hδok.dom_ok.fwd_ok ⟨0, by omega⟩, hδok.dom_ok.fwd_tgt _, hRg ⟨0, by omega⟩, ?_, ?_, ?_, ?_⟩
      · have := hoka.fwd_ok 0 h00; rw [← hkf]; exact this
      · have := hfwda ⟨0, by omega⟩; rw [← hkf]; exact this
      · refine (hδok.regC_src _).trans ?_
        rw [hr0]; exact (hδok.dom_ok.fwd_src ⟨0, by omega⟩).symm
      · refine (hδok.regC_tgt _).trans ?_
        rw [← hNf]; exact (hδok.cod_ok.fwd_src ⟨0, by omega⟩).symm
      · have := hδok.left ⟨0, by omega⟩ ⟨0, by omega⟩ (by rw [Fin.castSucc_mk, hr0]; rfl) hs00
        rw [← hNf]; exact this.symm
      · rw [← hNf]; exact hδok.cod_ok.fwd_tgt _
    · simp only [if_true]
      refine ⟨sla.getD 2 default, kb, _, _, ht0, hoka.reg_ok 1 h00, ?_, ?_, hkb,
        hδok.dom_ok.bwd_ok ⟨0, by omega⟩, hδok.dom_ok.bwd_tgt _, hRg ⟨1, by omega⟩, ?_, ?_, ?_, ?_⟩
      · have := hoka.bwd_ok 0 h00; rw [← hkb]; exact this
      · have := hbwda ⟨0, by omega⟩; rw [← hkb]; exact this
      · refine (hδok.regC_src _).trans ?_
        rw [hr1]; exact (hδok.dom_ok.bwd_src ⟨0, by omega⟩).symm
      · refine (hδok.regC_tgt _).trans ?_
        rw [← hNb]; exact (hδok.cod_ok.bwd_src ⟨0, by omega⟩).symm
      · have := hδok.right ⟨0, by omega⟩ ⟨0, by omega⟩ (by rw [Fin.succ_mk, hr1]; rfl) hs00
        rw [← hNb]; exact this.symm
      · rw [← hNb]; exact hδok.cod_ok.bwd_tgt _
  -- the singular component
  have hβ := hSg ⟨0, by omega⟩
  generalize hβdef : δ.singC ⟨0, by omega⟩ = β at hsq hβ
  have hβd : β.dom = la.cod := by
    rw [hlaC, ← hβdef]; exact hδok.singC_src _
  have hβc : β.cod = g.cod := by
    rw [hgC, ← hβdef]
    refine (hδok.singC_tgt _).trans ?_
    rw [hs00]
  have hβ1 : β.dom.len ≤ 1 := by
    by_contra hcon
    have h01 := hβ.strict (show (⟨0, by omega⟩ : Fin β.dom.len) < ⟨1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    have := (β.sing ⟨1, by omega⟩).isLt
    have e : β.cod.len = 1 := by rw [hβc]; exact hgc1
    have := Fin.lt_def.mp h01
    omega
  obtain ⟨sX, hsX, hsrc, hcc, hmc, hdX, hdm, hlc1, hldl, hsingD, hrcI, hregV⟩ :=
    full_cone hXR hXd (by rw [← hβd]; exact hβ1)
  obtain ⟨ts, hts, -⟩ := checkCone_ok hcc
  obtain ⟨hhead, hlast, hsgl, hrgl, hsck, hcomp⟩ := checkCone_facts hcc hts
  -- decoding X and m
  obtain ⟨sX', hsX', hkX, hregX, -, hfwdX, hbwdX⟩ := decZ_some (o := ops P.sig 1)
    (L := LL P.sig 1) (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from X)) hdX
  obtain rfl := Except.ok.inj (hsX.symm.trans hsX')
  obtain ⟨sX'', hsX'', hokX⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hXck
  obtain rfl := Except.ok.inj (hsX.symm.trans hsX'')
  have hmck : (ops P.sig 2).checkD (sla.getD 1 default) = .ok () :=
    codOK_ops P.sig 2 _ _ _ hXck hXR
  obtain ⟨sm, hsm, hkm, hregm, -, hfwdm, hbwdm⟩ := decZ_some (o := ops P.sig 1)
    (L := LL P.sig 1) (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from sla.getD 1 default)) hdm
  obtain ⟨sm', hsm', hokm⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hmck
  obtain rfl := Except.ok.inj (hsm.symm.trans hsm')
  have hm0 : 0 < (show DiagN (Diag 1) (Rew 1) from sla.getD 1 default).cospans.length := by
    rw [hmc]; simp
  have hmt : (show DiagN (Diag 1) (Rew 1) from sla.getD 1 default).cospans[0] = kc.target := by
    simp only [hmc, List.getElem_cons_zero]
  -- the piece
  obtain ⟨hlen, hregL, hsingL⟩ := cell_local hbd hdEv (hS _ _ hdEv) b hXe hXck hsX
    ⟨0, kc, dEv.w, if b then dEv.hs' else dEv.hs, []⟩ rfl rfl
  -- regular slices of the leg's target are regular slices of `X`
  have regEq : ∀ i : Fin (la.cod.len + 1), la.cod.reg i = la.dom.reg (la.reg i) := by
    intro i; rw [← hlaok.regC_tgt i, hrcI, hL1.tgt_id]
  have lenX : ∀ i (hi : i < la.dom.len + 1),
      (la.dom.reg ⟨i, hi⟩).len = lenAt sX (2 * i) := fun i hi => len0_of_dec (hregX ⟨i, hi⟩)
  have lenM : ∀ i (hi : i < la.cod.len + 1),
      (la.cod.reg ⟨i, hi⟩).len = lenAt sm (2 * i) := fun i hi => len0_of_dec (hregm ⟨i, hi⟩)
  have hla0 : la.reg ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by rw [hregV 0]; simp)
  have hla1 : la.reg ⟨1, by omega⟩ = ⟨X.cospans.length, by omega⟩ :=
    Fin.ext (by rw [hregV 1]; simp)
  have wm0 : lenAt sm 0 = lenAt sX 0 := by
    rw [← lenM 0 (by omega), regEq, hla0, lenX 0 (by omega)]
  have wm1 : lenAt sm 2 = lenAt sX (2 * X.cospans.length) := by
    rw [← lenM 1 (by omega), regEq, hla1, lenX _ (by omega)]
  -- the target windows
  have hg0 : 0 < g.cod.len := by omega
  have hβ0 : 0 < β.dom.len := by rw [hβd]; omega
  obtain ⟨gF, gB, -⟩ := topDeg_hit hL1 hβ hβc ⟨0, hβ0⟩ ⟨0, hg0⟩ (by
    have := (β.sing ⟨0, hβ0⟩).isLt
    have e : β.cod.len = 1 := by rw [hβc]; exact hgc1
    omega)
  obtain ⟨bF, bB, -⟩ := zz_parts hβd ⟨0, hβ0⟩ ⟨0, by omega⟩ rfl
  have dTF : decR P.sig 1 (sm.getD 0 default) kc.target.fwd = some (g.cod.fwd ⟨0, hg0⟩) := by
    rw [gF, bF, ← hmt]; exact hfwdm ⟨0, by omega⟩
  have dTB : decR P.sig 1 (sm.getD 2 default) kc.target.bwd = some (g.cod.bwd ⟨0, hg0⟩) := by
    rw [gB, bB, ← hmt]; exact hbwdm ⟨0, by omega⟩
  have cFm : (ops P.sig 1).checkR kc.target.fwd (sm.getD 0 default) = .ok (sm.getD 1 default) := by
    have := hokm.fwd_ok 0 hm0; rw [hmt] at this; exact this
  have cBm : (ops P.sig 1).checkR kc.target.bwd (sm.getD 2 default) = .ok (sm.getD 1 default) := by
    have := hokm.bwd_ok 0 hm0; rw [hmt] at this; exact this
  have c0m : (ops P.sig 1).checkD (sm.getD 0 default) = .ok () := hokm.reg_ok 0 (Nat.zero_le _)
  have c2m : (ops P.sig 1).checkD (sm.getD 2 default) = .ok () := hokm.reg_ok 1 hm0
  have tF' := tF
  obtain ⟨fsT, slT, XT, hfsT, -, hslT, -⟩ := tF'
  obtain ⟨XT', hckT, hcrT, hdrT, hcmT, -, hlT, -, -⟩ := winPart_unpack tF hfsT hslT
  obtain ⟨eDT, eCT⟩ := same_dec hL hckT hcrT hdrT c0m cFm dTF
  have tB' := tB
  obtain ⟨fsTB, slTB, XTB, hfsTB, -, hslTB, -⟩ := tB'
  obtain ⟨XTB', hckTB, hcrTB, hdrTB, hcmTB, -, hlTB, -, -⟩ := winPart_unpack tB hfsTB hslTB
  obtain ⟨eDTB, eCTB⟩ := same_dec hL hckTB hcrTB hdrTB c2m cBm dTB
  have hfsT' : segsOf 0 (lenAt sA (2 * segStart fs t))
      (show List (Cone Rew0) from body.target.fwd) = some fsT := by
    unfold lenAt; rw [← eW0]; exact hfsT
  have hfsTB' : segsOf 0 (lenAt sA (2 * (segStart fs t + body.source.length)))
      (show List (Cone Rew0) from body.target.bwd) = some fsTB := by
    unfold lenAt; rw [← eW1]; exact hfsTB
  have wT : winW fsT v 1 = lenAt sX 0 := by
    rw [← hlT, eDT]; exact wm0
  have wTB : winW fsTB v 1 = lenAt sX (2 * X.cospans.length) := by
    rw [← hlTB, eDTB]; exact wm1
  -- the piece
  let f : Fin α.dom.len → Nat := fun i => (α.sing i).val
  have hf : StrictMono f := fun _ _ h => hα.strict h
  let p : MPiece := ⟨segStart fsT v, kc, dEv.w, if b then dEv.hs' else dEv.hs, List.ofFn f⟩
  have hpc : (MItem.cell (segStart fsT v) c.gen.id (List.ofFn f)).piece P b = some p := by
    simp only [MItem.piece, hat, hdEv]
    cases b
    · simp only [Bool.false_eq_true, if_false] at hleg ⊢
      rw [hleg]; rfl
    · simp only [if_true] at hleg ⊢
      rw [hleg]; rfl
  have hh : p.hts = List.ofFn f := rfl
  have hreg0 : p.regLen P 0 = lenAt sX 0 := (hregL 0 (Nat.zero_le _)).symm
  have hS : p.S = lenAt sX 0 := by
    rw [← hreg0]; simp [MPiece.regLen, MPiece.eLen, MPiece.evc, MPiece.S, seqApply, p]
  have hT : p.T P = lenAt sX (2 * X.cospans.length) := by
    rw [hregL _ (le_of_eq hlen.symm), MPiece.T_eq, hlen]; rfl
  -- the column's cone
  obtain ⟨sl1, fs', hsl1, hfs', hseg0, -⟩ := checkR_segsOK hcR
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl1)
  obtain rfl := Option.some.inj (hfs.symm.trans hfs')
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp htb
  obtain ⟨hcone0, -, -, -⟩ := (segsOK_at hseg0 t htl).2 body hft
  obtain ⟨ts0, hts0, -⟩ := checkCone_ok hcone0
  obtain ⟨-, -, l1, l2, -, -⟩ := checkCone_facts hcone0 hts0
  have hk : ∀ k, k < body.source.length → ∃ fsw : List (Seg Rew0),
      segsOf 0 (lenAt sA (2 * (segStart fs t + k) + 1))
        (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) = some fsw ∧ v < fsw.length ∧
      ∃ GF GB GS : ZMap (labLevel P.sig),
        WinPart P.sig (sA.getD (2 * (segStart fs t + k)) (instInhabitedDiag 1).default)
          (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd)
          (segStart fsw v) (winW fsw v 1) GF ∧
        WinPart P.sig (sA.getD (2 * (segStart fs t + k + 1)) (instInhabitedDiag 1).default)
          (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd)
          (segStart fsw v) (winW fsw v 1) GB ∧
        WinPart P.sig (sA.getD (2 * (segStart fs t + k) + 1) (instInhabitedDiag 1).default)
          (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) v 1 GS ∧
        GF.cod = GS.dom ∧ GB.cod = GS.dom ∧
        ((winC fsw v 1 = (show List (Cone Rew0) from (p.singPart P k).2) ∧
          winW fsw v 1 = (p.singPart P k).1 ∧
          WinAt (lenAt sA (2 * (segStart fs t + k)))
            (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd (segStart fsw v) (winW fsw v 1)
            (p.regPart P k).1 (p.locCode P k).fwd ∧
          WinAt (lenAt sA (2 * (segStart fs t + k + 1)))
            (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd (segStart fsw v) (winW fsw v 1)
            (p.regPart P (k + 1)).1 (p.locCode P k).bwd ∧
          ∀ (fsb : List (Seg Rew0)) (sl0 : List (Diag 0)),
            segsOf 0 (lenAt sA (2 * (segStart fs t + k + 1)))
              (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd) =
              some fsb →
            slicesAux (ops P.sig 0)
              (show DiagN Cell0 Rew0 from
                sA.getD (2 * (segStart fs t + k + 1)) (instInhabitedDiag 1).default).source
              (show DiagN Cell0 Rew0 from
                sA.getD (2 * (segStart fs t + k + 1)) (instInhabitedDiag 1).default).cospans =
              .ok sl0 →
            (ops P.sig 1).comp (winD (sA.getD (2 * (segStart fs t + k + 1))
                (instInhabitedDiag 1).default) sl0 fsb (segStart fsw v) (winW fsw v 1))
              (show List (Cone Rew0) from (p.locCode P k).bwd)
              (show List (Cone Rew0) from (p.singPart P k).2) =
              .ok (show List (Cone Rew0) from (p.regPart P (k + 1)).2)) ∨
         ((∃ W, GF = ZMap.id W) ∧ (∃ W, GB = ZMap.id W) ∧ p.singPart P k = p.regPart P k ∧
          p.regPart P (k + 1) = p.regPart P k ∧ p.locCode P k = ⟨Rew.id 1, Rew.id 1⟩)) := by
    intro k hkn
    have hkg : k < g.dom.len := by omega
    have hks : body.sing[k]? = some (body.sing.getD k (Rew.id 1)) := getElem?_getD _ (by omega)
    have hkc : body.source[k]? = some (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩) :=
      getElem?_getD _ hkn
    have WS := wit k hkg _ hks
    have WS' := WS
    obtain ⟨fsw, slw, Xw, hfsw, hcmw, hslw, -⟩ := WS'
    obtain ⟨WF, WB⟩ := src k hkg _ _ hkc hks fsw hfsw
    refine ⟨fsw, hfsw, by omega, _, _, _, WF, WB, WS,
      (hgok.dom_ok.fwd_tgt _).trans (hgok.singC_src _).symm,
      (hgok.dom_ok.bwd_tgt _).trans (hgok.singC_src _).symm, ?_⟩
    by_cases hkh : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := hkh
      left
      have hi' : i.val < la.dom.len := by rw [← hαd]; exact i.isLt
      have hiX : i.val < X.cospans.length := by rw [← hldl]; exact hi'
      have hie : i.val < p.lh.length := lt_of_lt_of_eq hiX hlen.symm
      have hcX : heightCode P p.lh[i.val] = some X.cospans[i.val] :=
        ((hsingL i.val hie).2).trans (List.getElem?_eq_getElem hiX)
      have hsrcl : kc.source.length = X.cospans.length := by rw [hsrc]
      -- the singular window
      have eS : g.singC ⟨f i, hkg⟩ = la.singC ⟨i.val, hi'⟩ :=
        (topDeg_square hL1 hα hβ hgok hlaok hαc hβd.symm hsq i ⟨i.val, hi'⟩ rfl).2
      obtain ⟨XS, hckS, hcrS, hdrS, -, -, hlS, -, -⟩ := winPart_unpack WS hfsw hslw
      rw [eS] at hdrS
      have hsi : kc.sing[i.val]? = some (kc.sing.getD i.val (Rew.id 1)) :=
        getElem?_getD _ (by omega)
      have crS := hsck i.val _ hsi
      simp only [Nat.zero_add] at crS
      have ckS : (ops P.sig 1).checkD (sX.getD (2 * i.val + 1) default) = .ok () :=
        codOK_ops P.sig 1 _ _ _ (hokX.reg_ok i.val (le_of_lt hiX)) (hokX.fwd_ok i.val hiX)
      obtain ⟨eDS, eCS⟩ := same_dec hL hckS hcrS hdrS ckS crS (hsingD i.val hi')
      -- the source windows
      have hFk := topDeg_hit hL1 hα hαc i ⟨f i, hkg⟩ rfl
      have zz := zz_parts hαd i ⟨i.val, hi'⟩ rfl
      have WF' := WF
      obtain ⟨fsF, slF, XF, hfsF, -, hslF, -⟩ := WF'
      obtain ⟨XF', hckF, hcrF, hdrF, hcmF, -, hlF, -, -⟩ := winPart_unpack WF hfsF hslF
      rw [hFk.1, zz.1] at hdrF
      obtain ⟨eDF, eCF⟩ := same_dec hL hckF hcrF hdrF (hokX.reg_ok i.val (le_of_lt hiX))
        (hokX.fwd_ok i.val hiX) (hfwdX ⟨i.val, hi'⟩)
      have WB' := WB
      obtain ⟨fsB, slB, XB, hfsB, -, hslB, -⟩ := WB'
      obtain ⟨XB', hckB, hcrB, hdrB, hcmB, -, hlB, -, -⟩ := winPart_unpack WB hfsB hslB
      rw [hFk.2.1, zz.2.1] at hdrB
      obtain ⟨eDB, eCB⟩ := same_dec hL hckB hcrB hdrB (hokX.reg_ok (i.val + 1) hiX)
        (hokX.bwd_ok i.val hiX) (hbwdX ⟨i.val, hi'⟩)
      have hloc := cs_locCode (P := P) p hf hh i hie hcX
      refine ⟨?_, ?_, ⟨fsF, hfsF, hcmF, ?_, ?_⟩, ⟨fsB, hfsB, hcmB, ?_, ?_⟩, ?_⟩
      · rw [cs_singPart p hf hh i]; exact eCS
      · rw [cs_singPart p hf hh i, ← hlS, eDS]; exact (hsingL i.val hie).1
      · rw [hloc]; exact eCF
      · rw [cs_regPart p hf hh i, ← hlF, eDF]; exact hregL i.val (le_of_lt hie)
      · rw [hloc]; exact eCB
      · rw [cs_regPart1 p hf hh i, ← hlB, eDB]; exact hregL (i.val + 1) hie
      · intro fsb sl0 hfsb hsl0
        obtain rfl := Option.some.inj (hfsb.symm.trans hfsB)
        obtain rfl := Except.ok.inj (hsl0.symm.trans hslB)
        rw [hloc, cs_singPart p hf hh i, cs_regPart1 p hf hh i, eDB]
        have hsrci : kc.source[i.val]? = some X.cospans[i.val] := by
          rw [hsrc]; exact List.getElem?_eq_getElem hiX
        have hri : kc.reg[i.val]? = some (kc.reg.getD i.val (Rew.id 1)) :=
          getElem?_getD _ (by omega)
        have hri1 : kc.reg[i.val + 1]? = some (kc.reg.getD (i.val + 1) (Rew.id 1)) :=
          getElem?_getD _ (by omega)
        have := (hcomp i.val _ _ _ _ hsrci hsi hri hri1).2
        simp only [Nat.zero_add] at this
        exact this
    · right
      have hun : ∀ i, f i ≠ k := fun i e => hkh ⟨i, e⟩
      obtain ⟨uF, uB⟩ := topDeg_unhit hα hαc ⟨k, hkg⟩ hun
      exact ⟨⟨_, uF⟩, ⟨_, uB⟩, cs_singPart_un p hf hh hun, cs_regPart_un p hf hh hun,
        cs_locCode_un p hf hh hun⟩
  have hr0' : kc.reg.getD 0 (Rew.id 1) = kc.target.fwd := by
    cases e : kc.reg with
    | nil => rw [e] at hhead; cases hhead
    | cons x xs => rw [e] at hhead; exact Option.some.inj hhead
  have hR0 : p.regPart P 0 = (p.regLen P 0, kc.target.fwd) := by
    unfold MPiece.regPart
    have : p.stage 0 = 0 := by simp [MPiece.stage]
    rw [this]; exact congrArg _ hr0'
  have h0 : WinAt (lenAt sA (2 * segStart fs t)) body.target.fwd v 1 (p.regPart P 0).1
      (p.regPart P 0).2 := by
    rw [hR0]
    exact ⟨fsT, hfsT', hcmT, eCT, by rw [wT, hreg0]⟩
  obtain ⟨asm1, asm2⟩ := colWin_assemble hL hA hcR hfs htb hsA (p.regPart P) (p.singPart P)
    (p.locCode P) h0 hk
  refine ⟨MItem.cell (segStart fsT v) c.gen.id (List.ofFn f), p, hpc,
    ⟨fsT, hfsT', by omega, rfl, eCT, by rw [wT, hS]⟩, ⟨fsTB, hfsTB', hcmTB, eCTB, by rw [wTB, hT]⟩,
    asm1, asm2, List.pairwise_ofFn.mpr (fun _ _ h => hf h), ?_, ?_, ?_⟩
  · show (List.ofFn f).length = p.lh.length
    rw [List.length_ofFn, congrArg Zigzag.len hαd, hldl]; exact hlen.symm
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := (α.sing i).isLt
    have e : α.cod.len = body.source.length := by rw [hαc]; exact hgd
    show (α.sing i).val < _
    omega
  · intro o g' hts' e
    exact ⟨D, c, hD, hlab, by rw [coneOf_dim hcone]⟩

end Diagram.Typing
