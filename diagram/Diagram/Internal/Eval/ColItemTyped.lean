module

public import Diagram.Internal.Eval.PieceLocal
public import Diagram.Typing.CompWin
public import Diagram.Typing.ColAtomicShape
public import Diagram.Typing.ColCovTyped
public import Diagram.Typing.ConeAtomic3
public import Diagram.Typing.ColDense
public import Diagram.Internal.Eval.ColItemTyped3

/-!
# Diagram.Internal.Eval.ColItemTyped — every active column of a typed cone is an item (K2)

The column's stripped neighbourhood is a degeneracy onto the atomic cone of its label
(`colAtomic_full`): a 3-cell gives a `cell` item (`colItem_cell`), a 2-cell an `ev` item
(`colItem_ev`), and the identity of an identity is impossible at an active column.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal
  Diagram.Internal.Eval

variable {P : CheckedPres}

/-- **Every active column of a cone of a typed 3-code is an item of a merge cone.** -/
theorem colItem_of_typed (hL : LabelLawful P.sig) (hC : ConesNormal P) (hCU : ConesUF P)
    (hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome)
    (hS : Bd3Single P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d)
    {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c) (b : Bool)
    {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from if b then c.bwd else c.fwd) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body))
    {sA : List (Diag 1)}
    (hsA : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).source
      (show DiagN (Diag 1) (Rew 1) from
        sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans = .ok sA)
    {v : Nat} (hv : actCols (R := Rew0) body.target v) :
    ∃ it, ColItem P d j t b sA (segStart fs t) body v it := by
  let _ := instInhabitedDiag 2
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  obtain ⟨D, hD, hDok⟩ := decD_sound hL 3 hd
  obtain ⟨sl', hsl', hkD, -, hsingD, hfwd, hbwd⟩ := decZ_some (o := ops P.sig 2)
    (L := LL P.sig 2) (dO := (dec P.sig 2).1) (dM := (dec P.sig 2).2)
    (d := (show DiagN (Diag 2) (Rew 2) from d)) hD
  change slicesAux (ops P.sig 2) _ _ = _ at hsl
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  rw [hsl] at hsl''
  obtain rfl := Except.ok.inj hsl''
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hj : j < D.len := by rw [hkD]; exact hjl
  -- the leg
  have hA : (ops P.sig 2).checkD (sl.getD (if b then 2 * (j + 1) else 2 * j) default) = .ok () := by
    cases b
    · exact hok.reg_ok j (Nat.le_of_lt hjl)
    · exact hok.reg_ok (j + 1) hjl
  have hcR : (ops P.sig 2).checkR (if b then c.bwd else c.fwd)
      (sl.getD (if b then 2 * (j + 1) else 2 * j) default) = .ok (sl.getD (2 * j + 1) default) := by
    cases b
    · have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
    · have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
  have hF : decR P.sig 2 (sl.getD (if b then 2 * (j + 1) else 2 * j) default)
      (if b then c.bwd else c.fwd) =
      some (if b then D.bwd ⟨j, hj⟩ else D.fwd ⟨j, hj⟩) := by
    cases b
    · have := hfwd ⟨j, hj⟩; simp only at this; rw [hcj] at this; exact this
    · have := hbwd ⟨j, hj⟩; simp only at this; rw [hcj] at this; exact this
  have hFc : (if b then D.bwd ⟨j, hj⟩ else D.fwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := by
    cases b
    · exact hDok.fwd_tgt ⟨j, hj⟩
    · exact hDok.bwd_tgt ⟨j, hj⟩
  have cS : (ops P.sig 2).checkD (sl.getD (2 * j + 1) default) = .ok () :=
    codOK_ops P.sig 2 _ _ _ hA hcR
  -- the point is in range
  obtain ⟨slA, fsA', hslA, hfsA', hseg, -, hdA, hdSA, hlenA, hwidA, hregA, hsingA, hscA, hrcA⟩ := decRS_facts (n := 1) hcR hF
  obtain rfl := Option.some.inj (hfsA'.symm.trans hfs)
  rw [hFc] at hdSA hlenA
  have ht' : t < (D.sing ⟨j, hj⟩).len := by
    rw [← hlenA]; exact (List.getElem?_eq_some_iff.mp htb).1
  obtain ⟨slS, hslS, hkS, -, hsingS, -⟩ := decZ_some (o := ops P.sig 1) (L := LL P.sig 1)
    (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from sl.getD (2 * j + 1) default)) hdSA
  obtain ⟨slS', hslS', hokS⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) cS
  rw [hslS] at hslS'
  obtain rfl := Except.ok.inj hslS'
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp htb
  obtain ⟨-, hEt, -, -⟩ := (segsOK_at hseg t htl).2 body hft
  have htS : t < (show DiagN (Diag 1) (Rew 1) from sl.getD (2 * j + 1) default).cospans.length :=
    (List.getElem?_eq_some_iff.mp hEt).1
  have hSt : (show DiagN (Diag 1) (Rew 1) from sl.getD (2 * j + 1) default).cospans[t] =
      body.target := (List.getElem?_eq_some_iff.mp hEt).2
  have cTF := hokS.fwd_ok t htS
  have cTB := hokS.bwd_ok t htS
  rw [hSt] at cTF cTB
  obtain ⟨slW0, fsT, hslW0, hfsT, hsegT, -⟩ := checkR_segsOK cTF
  obtain ⟨slW1, fsTB, hslW1, hfsTB, hsegTB, -⟩ := checkR_segsOK cTB
  have hvM : v < (show DiagN Cell0 Rew0 from slS.getD (2 * t + 1) default).cospans.length := by
    rcases not_and_or.mp hv with h | h
    · exact lt_of_lt_of_eq (lt_of_not_keepAt h hfsT) hsegT.length.symm
    · exact lt_of_lt_of_eq (lt_of_not_keepAt h hfsTB) hsegTB.length.symm
  obtain ⟨sl0, -, hk0, -⟩ := decZ_some (o := ops P.sig 0) (L := LL P.sig 0)
    (dO := (dec P.sig 0).1) (dM := (dec P.sig 0).2)
    (d := (show DiagN Cell0 Rew0 from slS.getD (2 * t + 1) default)) (hsingS ⟨t, ht'⟩)
  have hv' : v < ((D.sing ⟨j, hj⟩).sing ⟨t, ht'⟩).len := by rw [hk0]; exact hvM
  have hle : (PtOps.iter (labLevel P.sig) 3).le D [.singular j, .singular t, .singular v]
      [.singular j, .singular t, .singular v] :=
    (le_sing_iff (P := P) (n := 2) D j _).mpr
      ⟨hj, (le_sing_iff (P := P) (n := 1) _ t _).mpr ⟨ht', le1_sing _ v hv'⟩⟩
  obtain ⟨N, δ, hNr, hδ, hδN, -, -, hcase, hRg, hSg, hunhit⟩ :=
    colAtomic_full hL hC hCU hd ht hU hD hle
  obtain ⟨hj', E, eA, eB, pA, pB, hE, hpA, hpB, hcodAB, hNe⟩ := nbRes_sing_legs (n := 1) hDok hNr
  obtain ⟨-, -, eA', eB', -, -, -, -, rfl⟩ := nbhd2_sing hE
  have hp : pullbackZ (NbOps.iter (labLevel P.sig) 1) (if b then D.bwd ⟨j, hj⟩ else D.fwd ⟨j, hj⟩)
      (.win t (t + 1) [eA', .win v (v + 1) [.pt, .pt, .pt], eB']) =
      some (if b then eB else eA, if b then pB else pA) := by
    cases b
    · exact hpA
    · exact hpB
  change δ.cod = N at hδN
  subst hδN
  change NormOps.DegZ ((labOps P.sig).iter 2).Deg δ at hδ
  have hδok : δ.OK := hδ.ok
  have tr : ∀ Z : Zigzag (LL P.sig 2), Z = legsN pA pB →
      ∃ h1 : Z.len = 1, Z.fwd ⟨0, by omega⟩ = pA ∧ Z.bwd ⟨0, by omega⟩ = pB ∧
        Z.reg ⟨0, by omega⟩ = pA.dom ∧ Z.reg ⟨1, by omega⟩ = pB.dom := by
    rintro Z rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hc1, hNf, hNb, hNr0, hNr1⟩ := tr _ hNe
  have hcB : (if b then pB else pA).cod = pA.cod := by cases b <;> simp [hcodAB]
  have hgok : (if b then pB else pA).OK := by
    cases b
    · have := hδok.cod_ok.fwd_ok ⟨0, by omega⟩; rw [hNf] at this; exact this
    · have := hδok.cod_ok.bwd_ok ⟨0, by omega⟩; rw [hNb] at this; exact this
  rcases hcase with ⟨gl, a, hlab, hcone, hda⟩ | ⟨A2, hsrcA, hrest⟩
  · exact colItem_cell hL hC hB3 hS hD b hA hcR hF hfs htb hsA hp hgok hlab hcone hda hδok hc1 hNf
      hNb hRg hSg
  · have trA : ∀ (Z : Zigzag (LL P.sig 2)), Z = Zigzag.identity A2 → ∀ x, Z.reg x = A2 := by
      rintro Z rfl x; rfl
    have hd0 : δ.dom.len = 0 := by rw [show δ.dom = Zigzag.identity A2 from hsrcA]; rfl
    have hun := hunhit ⟨0, by omega⟩ (fun k => absurd k.isLt (by omega))
    obtain ⟨α, hα, hαd, hαc, hγ⟩ : ∃ α : ZMap (LL P.sig 1), TopDeg α ∧ α.dom = A2 ∧
        α.cod = (if b then pB else pA).dom ∧ TopDeg (ZMap.comp α (if b then pB else pA)) := by
      cases b
      · refine ⟨_, hRg ⟨0, by omega⟩, ?_, ?_, ?_⟩
        · exact (hδok.regC_src _).trans (trA _ hsrcA _)
        · exact (hδok.regC_tgt _).trans hNr0
        · have := hun.1; rw [hNf] at this; exact this
      · refine ⟨_, hRg ⟨1, by omega⟩, ?_, ?_, ?_⟩
        · exact (hδok.regC_src _).trans (trA _ hsrcA _)
        · exact (hδok.regC_tgt _).trans hNr1
        · have := hun.2; rw [hNb] at this; exact this
    rcases hrest with ⟨gl, a2, hlab, hdim, hcone, hda⟩ | ⟨B, rfl⟩
    · exact colItem_ev hL hC b hA hcR hF hfs htb hsA hp hgok hcone (by rw [hαd]; exact hda)
        hα hαc hγ
    · exfalso
      obtain ⟨hgc1, -, ⟨slS2, hslS2, tF, tB⟩, -⟩ := pb2_win hL hA hcR hF hfs htb hp
      have hγd := comp_dom_cod (f := α) (g := if b then pB else pA) hαc
      have h0 : (ZMap.comp α (if b then pB else pA)).dom.len = 0 := by rw [hγd.1, hαd]; rfl
      obtain ⟨eF, eB⟩ := topDeg_nil_legs hγ h0 _ hγd.2 ⟨0, by omega⟩
      rw [eF] at tF
      rw [eB] at tB
      exact hv ⟨keepAt_of_winPart_id hL tF, keepAt_of_winPart_id hL tB⟩

end Diagram.Typing
