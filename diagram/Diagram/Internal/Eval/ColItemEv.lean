module

public import Diagram.Internal.Eval.ColItemAsm
public import Diagram.Internal.Eval.PieceLocal
public import Diagram.Typing.ColAtomicShape
public import Diagram.Internal.Eval.ResolveTyped

/-!
# Diagram.Internal.Eval.ColItemEv — a column of a cone at a passive 2-cell (K2, MergeCover)

`colItem_ev`: a column whose stripped neighbourhood is the identity on the atomic cone of a
2-generator is a passive item `ev off i h`: one source height `h` carries the 2-cell, and every
other source height is unhit.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal
  Diagram.Internal.Eval

variable {P : CheckedPres}

section OneHt

variable (p : MPiece) {h : Nat} (hh : p.hts = [h])
include hh

theorem one_stage (k : Nat) : p.stage k = if k ≤ h then 0 else 1 := by
  unfold MPiece.stage
  rw [hh]
  simp only [List.filter_cons, List.filter_nil]
  by_cases hk : k ≤ h
  · have : ¬ h < k := by omega
    simp [hk, this]
  · have : h < k := by omega
    simp [hk, this]

theorem one_onHt (k : Nat) : p.onHt k = decide (k = h) := by
  unfold MPiece.onHt
  rw [one_stage p hh, hh]
  by_cases hk : k ≤ h
  · by_cases e : k = h
    · subst e; simp
    · simp [hk, e, Ne.symm e]
  · have e : k ≠ h := by omega
    simp [hk, e]

end OneHt

/-- **A column at a passive 2-cell is an `ev` item.** -/
theorem colItem_ev (hL : LabelLawful P.sig) (hC : ConesNormal P) {d : Diag 3} (b : Bool)
    {j t v : Nat} {A S : Diag 2} {cones : Rew 2}
    (hA : (ops P.sig 2).checkD A = .ok ()) (hcR : (ops P.sig 2).checkR cones A = .ok S)
    {F : ZMap (LL P.sig 1)} (hF : decR P.sig 2 A cones = some F) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body)) {sA : List (Diag 1)}
    (hsA : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from A).source
      (show DiagN (Diag 1) (Rew 1) from A).cospans = .ok sA)
    {e0 e2 E' : Emb} {g : ZMap (LL P.sig 1)}
    (hp : pullbackZ (NbOps.iter (labLevel P.sig) 1) F
      (.win t (t + 1) [e0, .win v (v + 1) [.pt, .pt, .pt], e2]) = some (E', g))
    (hgok : g.OK) {gl : Gen} {a2 : Diag 2} (hcone : coneOf P gl = some ⟨2, a2⟩)
    {α : ZMap (LL P.sig 1)} (hda : decD P.sig 2 a2 = some α.dom) (hα : TopDeg α)
    (hαc : α.cod = g.dom) (hγ : TopDeg (ZMap.comp α g)) :
    ∃ it, ColItem P d j t b sA (segStart fs t) body v it := by
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  have hL0 := lawful_labLevel hL
  have hL1 := hL0.iter 1
  have hL2 := hL0.iter 2
  obtain ⟨hgc1, hgd, ⟨slS, hslS, tF, tB⟩, sl, hsl, wit, -, src⟩ := pb2_win hL hA hcR hF hfs htb hp
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl)
  obtain ⟨eW0, eW1⟩ := cone_ends hL hA hcR hF hfs htb hsA hslS
  -- the cone's own facts
  obtain ⟨sl1, fs', hsl1, hfs', hseg, -⟩ := checkR_segsOK hcR
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl1)
  obtain rfl := Option.some.inj (hfs.symm.trans hfs')
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp htb
  obtain ⟨hcone0, -, -, -⟩ := (segsOK_at hseg t htl).2 body hft
  obtain ⟨ts, hts, -⟩ := checkCone_ok hcone0
  obtain ⟨-, -, l1, l2, -, -⟩ := checkCone_facts hcone0 hts
  -- the atomic 2-cone
  obtain ⟨⟨s2, t2, ls, lt, fwd, bwd, sig0, -, -, rfl⟩, -⟩ := coneOf_shape (n := 1) hcone
  have hat : atom2 P gl.id = some ⟨fwd, bwd⟩ := atom2_of_coneOf P hcone rfl
  obtain ⟨s', t', hbd, hsl2⟩ := coneOf_bd2 hcone
  obtain ⟨hachk, -⟩ := hC _ _ _ hcone
  obtain ⟨sla, hsla, hoka⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hachk
  obtain ⟨hs0, ht0⟩ := hsl2 sla hsla
  obtain ⟨sla', hsla', hka, -, -, hfwda, hbwda⟩ := decZ_some (o := ops P.sig 1) (L := LL P.sig 1)
    (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from (Diag.mk s2 [⟨fwd, bwd⟩] : Diag 2))) hda
  obtain rfl := Except.ok.inj (hsla.symm.trans hsla')
  have ha1 : α.dom.len = 1 := hka
  have hα0 : 0 < α.dom.len := by omega
  obtain ⟨eγd, eγc⟩ := comp_dom_cod (f := α) (g := g) hαc
  have hg0 : 0 < g.cod.len := by omega
  have hγ0 : 0 < (ZMap.comp α g).dom.len := by rw [eγd]; exact hα0
  have hγs : (((ZMap.comp α g).sing ⟨0, hγ0⟩).val) = 0 := by
    have := ((ZMap.comp α g).sing ⟨0, hγ0⟩).isLt
    have e : (ZMap.comp α g).cod.len = 1 := by rw [eγc]; exact hgc1
    omega
  obtain ⟨gF, gB, gS⟩ := topDeg_hit hL1 hγ eγc ⟨0, hγ0⟩ ⟨0, hg0⟩ hγs.symm
  obtain ⟨aF, aB, aS⟩ := zz_parts eγd ⟨0, hγ0⟩ ⟨0, hα0⟩ rfl
  have h00 : 0 < (show DiagN (Diag 1) (Rew 1) from (Diag.mk s2 [⟨fwd, bwd⟩] : Diag 2)).cospans.length :=
    by simp [Diag.mk]
  have dF : decR P.sig 1 (sla.getD 0 default) fwd = some (g.cod.fwd ⟨0, hg0⟩) := by
    rw [gF, aF]; exact hfwda ⟨0, hα0⟩
  have dB : decR P.sig 1 (sla.getD 2 default) bwd = some (g.cod.bwd ⟨0, hg0⟩) := by
    rw [gB, aB]; exact hbwda ⟨0, hα0⟩
  have cF : (ops P.sig 1).checkR fwd (sla.getD 0 default) = .ok (sla.getD 1 default) :=
    hoka.fwd_ok 0 h00
  have cB : (ops P.sig 1).checkR bwd (sla.getD 2 default) = .ok (sla.getD 1 default) :=
    hoka.bwd_ok 0 h00
  have c0 : (ops P.sig 1).checkD (sla.getD 0 default) = .ok () := hoka.reg_ok 0 (Nat.zero_le _)
  have c2 : (ops P.sig 1).checkD (sla.getD 2 default) = .ok () := hoka.reg_ok 1 h00
  -- the target windows
  have tF' := tF
  obtain ⟨fsT, slT, XT, hfsT, -, hslT, -⟩ := tF'
  obtain ⟨XT', hckT, hcrT, hdrT, hcmT, -, hlT, -, hgT⟩ := winPart_unpack tF hfsT hslT
  obtain ⟨eDT, eCT⟩ := same_dec hL hckT hcrT hdrT c0 cF dF
  have tB' := tB
  obtain ⟨fsTB, slTB, XTB, hfsTB, -, hslTB, -⟩ := tB'
  obtain ⟨XTB', hckTB, hcrTB, hdrTB, hcmTB, -, hlTB, -, -⟩ := winPart_unpack tB hfsTB hslTB
  obtain ⟨eDTB, eCTB⟩ := same_dec hL hckTB hcrTB hdrTB c2 cB dB
  have eαn : α.cod.len = body.source.length := by rw [hαc]; exact hgd
  have hhn : (α.sing ⟨0, hα0⟩).val < body.source.length := by
    have := (α.sing ⟨0, hα0⟩).isLt; omega
  generalize hh : (α.sing ⟨0, hα0⟩).val = h at hhn
  have hfsT' : segsOf 0 (lenAt sA (2 * segStart fs t))
      (show List (Cone Rew0) from body.target.fwd) = some fsT := by
    unfold lenAt; rw [← eW0]; exact hfsT
  have hfsTB' : segsOf 0 (lenAt sA (2 * (segStart fs t + body.source.length)))
      (show List (Cone Rew0) from body.target.bwd) = some fsTB := by
    unfold lenAt; rw [← eW1]; exact hfsTB
  let p : MPiece := ⟨segStart fsT v,
    { source := [⟨fwd, bwd⟩], target := ⟨fwd, bwd⟩, reg := [fwd, bwd], sing := [Rew.id 1] },
    s'.cospans, [[(0, gl.id)]], [h]⟩
  have hpc : (MItem.ev (segStart fsT v) gl.id h).piece P b = some p := by
    simp [MItem.piece, hat, hbd, p]
  obtain ⟨hr0, hr1, hs1, hev⟩ := ev_local hbd hat p rfl rfl
  have hst := one_stage p (h := h) rfl
  have hon := one_onHt p (h := h) rfl
  have hR : ∀ k, p.regPart P k =
      if k ≤ h then (s'.cospans.length, fwd) else (t'.cospans.length, bwd) := by
    intro k
    unfold MPiece.regPart
    rw [hst k]
    by_cases hk : k ≤ h
    · simp only [hk, if_true]; rw [hr0]; rfl
    · simp only [hk, if_false]; rw [hr1]; rfl
  have hSh : p.singPart P h = (1, Rew.id 1) := by
    unfold MPiece.singPart
    rw [hon h, hst h]
    simp only [decide_true, if_true, Nat.le_refl]
    rw [hs1]; rfl
  have hSk : ∀ k, k ≠ h → p.singPart P k = p.regPart P k := by
    intro k hk
    unfold MPiece.singPart
    rw [hon k]
    simp [hk]
  have hLh : p.locCode P h = ⟨fwd, bwd⟩ := by
    unfold MPiece.locCode MPiece.evAt
    rw [hon h, hst h]
    simp only [decide_true, if_true, Nat.le_refl]
    show ((heightCode P [(0, gl.id)]).getD _) = _
    rw [heightCode_single P hbd, hev]; rfl
  have hLk : ∀ k, k ≠ h → p.locCode P k = ⟨Rew.id 1, Rew.id 1⟩ := by
    intro k hk
    unfold MPiece.locCode MPiece.evAt
    rw [hon k]
    simp [hk, heightCode, heightAux]
  -- the singular component at the hit height is an identity
  have hsqS : g.singC (Fin.cast (congrArg Zigzag.len hαc) (α.sing ⟨0, hα0⟩)) =
      ZMap.id (α.dom.sing ⟨0, hα0⟩) := by
    have hsq : ZMap.comp α g = ZMap.comp (ZMap.id α.dom) (ZMap.comp α g) := by
      have := hL2.id_comp _ hγ.ok
      rw [show (LL P.sig 2).src (ZMap.comp α g) = α.dom from eγd] at this
      exact this.symm
    exact (topDeg_square hL1 hα hγ hgok (hL2.id_ok _ hα.ok.dom_ok) hαc eγd.symm hsq
      ⟨0, hα0⟩ ⟨0, hα0⟩ rfl).2
  have hY1 : (α.dom.sing ⟨0, hα0⟩).len = 1 := by
    rw [← aS, ← gS, ← hgok.cod_ok.fwd_tgt]; exact hgT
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
    by_cases hkh : k = h
    · subst hkh
      left
      have eS : g.singC ⟨k, hkg⟩ = ZMap.id (α.dom.sing ⟨0, hα0⟩) := by
        rw [← hsqS]; congr 1; exact Fin.ext hh.symm
      obtain ⟨XS, hckS, hcrS, hdrS, -, -, -, hwS, -⟩ := winPart_unpack WS hfsw hslw
      rw [eS] at hdrS hwS
      have e0 : winC fsw v 1 = [] := id_code hL hckS hcrS hdrS
      have hFk := topDeg_hit hL1 hα hαc ⟨0, hα0⟩ ⟨k, hkg⟩ hh.symm
      have WF' := WF
      obtain ⟨fsF, slF, XF, hfsF, -, hslF, -⟩ := WF'
      obtain ⟨XF', hckF, hcrF, hdrF, hcmF, -, hlF, -, -⟩ := winPart_unpack WF hfsF hslF
      rw [hFk.1] at hdrF
      obtain ⟨eDF, eCF⟩ := same_dec hL hckF hcrF hdrF c0 cF (hfwda ⟨0, hα0⟩)
      have WB' := WB
      obtain ⟨fsB, slB, XB, hfsB, -, hslB, -⟩ := WB'
      obtain ⟨XB', hckB, hcrB, hdrB, hcmB, -, hlB, -, -⟩ := winPart_unpack WB hfsB hslB
      rw [hFk.2.1] at hdrB
      obtain ⟨eDB, eCB⟩ := same_dec hL hckB hcrB hdrB c2 cB (hbwda ⟨0, hα0⟩)
      refine ⟨?_, ?_, ⟨fsF, hfsF, hcmF, ?_, ?_⟩, ⟨fsB, hfsB, hcmB, ?_, ?_⟩, ?_⟩
      · rw [hSh, e0]; rfl
      · rw [hSh]; show _ = 1; rw [← hwS]; exact hY1
      · rw [hLh]; exact eCF
      · rw [hR, if_pos (Nat.le_refl k), ← hlF, eDF, hs0]; rfl
      · rw [hLh]; exact eCB
      · rw [hR, if_neg (by omega), ← hlB, eDB, ht0]; rfl
      · intro fsb sl0 hfsb hsl0
        obtain rfl := Option.some.inj (hfsb.symm.trans hfsB)
        obtain rfl := Except.ok.inj (hsl0.symm.trans hslB)
        rw [hLh, hSh, hR, if_neg (by omega)]
        show (ops P.sig 1).comp _ bwd [] = .ok bwd
        rw [← eCB]; exact comp_nil_right hckB hcrB
    · right
      have hun : ∀ i : Fin α.dom.len, (α.sing i).val ≠ (⟨k, hkg⟩ : Fin g.dom.len).val := by
        intro i
        obtain rfl : i = ⟨0, hα0⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hh]; exact Ne.symm hkh
      obtain ⟨uF, uB⟩ := topDeg_unhit hα hαc ⟨k, hkg⟩ hun
      refine ⟨⟨_, uF⟩, ⟨_, uB⟩, hSk k hkh, ?_, hLk k hkh⟩
      rw [hR, hR]
      by_cases h1 : k + 1 ≤ h
      · have h2 : k ≤ h := by omega
        simp [h1, h2]
      · have h2 : ¬ k ≤ h := by omega
        simp [h1, h2]
  have h0 : WinAt (lenAt sA (2 * segStart fs t)) body.target.fwd v 1 (p.regPart P 0).1
      (p.regPart P 0).2 := by
    rw [hR 0, if_pos (Nat.zero_le _)]
    exact ⟨fsT, hfsT', hcmT, eCT, by rw [← hlT, eDT, hs0]; rfl⟩
  obtain ⟨asm1, asm2⟩ := colWin_assemble hL hA hcR hfs htb hsA (p.regPart P) (p.singPart P)
    (p.locCode P) h0 hk
  refine ⟨MItem.ev (segStart fsT v) gl.id h, p, hpc, ⟨fsT, hfsT', by omega, rfl, eCT, ?_⟩,
    ⟨fsTB, hfsTB', hcmTB, eCTB, ?_⟩, asm1, asm2, by simp [p], rfl, ?_, ?_⟩
  · rw [← hlT, eDT, hs0]; rfl
  · rw [← hlTB, eDTB, ht0]; exact hr1.symm
  · intro x hx
    simp only [p, List.mem_singleton] at hx
    rw [hx]; exact hhn
  · intro o g' hts e; cases e

end Diagram.Typing
