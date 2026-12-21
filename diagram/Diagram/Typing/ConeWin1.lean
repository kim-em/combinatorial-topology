module

public import Diagram.Typing.CodeWin

/-!
# Diagram.Typing.ConeWin1 — windows of decoded 1-rewrites

The pullback of a decoded checked 1-rewrite along a window `[c, c+m]` of target heights is
the decoding of the window rewrite (`decR1_win`). Its cones are `conesOf 0 ((segs.drop c).take m)`,
and it goes out of the source window `[segStart c, segStart (c+m)]`. This generalises
`cone_win_code`, which is the case of one cone (`m = 1`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

section Segs

variable {R : Type}

theorem flatSing_append (idR : R) (a b : List (Seg R)) :
    flatSing idR (a ++ b) = flatSing idR a ++ flatSing idR b := by
  induction a with
  | nil => rfl
  | cons s a ih => simp [flatSing, ih]

/-- Every source position of a segment list lies in exactly one segment. -/
theorem seg_decomp : ∀ (fs : List (Seg R)) (j : Nat), j < segsWidth fs →
    ∃ t u, ∃ ht : t < fs.length, u < fs[t].width ∧ j = segStart fs t + u
  | [], j, h => by simp [segsWidth] at h
  | s :: fs, j, h => by
    simp only [segsWidth] at h
    by_cases hj : j < s.width
    · exact ⟨0, j, by simp, by simpa using hj, by simp [segStart, segsWidth]⟩
    · obtain ⟨t, u, ht, hu, he⟩ := seg_decomp fs (j - s.width) (by omega)
      refine ⟨t + 1, u, by simpa using ht, by simpa using hu, ?_⟩
      simp only [segStart, List.take_succ_cons, segsWidth] at he ⊢
      omega

theorem segStart_add (fs : List (Seg R)) (c t : Nat) :
    segStart fs (c + t) = segStart fs c + segStart (fs.drop c) t := by
  simp only [segStart, List.take_add, segsWidth_append]

end Segs

variable {sig : Signature}

theorem zwin_congr {L : Level} {X : Zigzag L} {lo lo' n n' : Nat} (e1 : lo = lo') (e2 : n = n')
    (h : lo + n ≤ X.len) (h' : lo' + n' ≤ X.len) : zwin X lo n h = zwin X lo' n' h' := by
  subst e1 e2; rfl

/-- **The pullback of a decoded 1-rewrite along a window** is the decoding of the window
rewrite, out of the source window. -/
theorem decR1_win (hL : LabelLawful sig) {r s : DiagN Cell0 Rew0} {cones : List (Cone Rew0)}
    (hr : Diag.check (n := 1) sig r = .ok ()) (hcR : (ops sig 1).checkR cones r = .ok s)
    {f : ZMap (labLevel sig)} (hf : decR sig 1 r cones = some f) {fs : List (Seg Rew0)}
    (hfs : segsOf 0 r.cospans.length cones = some fs) {sl : List (Diag 0)}
    (hsl : slicesAux (ops sig 0) r.source r.cospans = .ok sl) {c m : Nat}
    (hcm : c + m ≤ fs.length) {ss : List Emb} {E' : Emb} {g : ZMap (labLevel sig)}
    (hp : pullbackZ (NbOps.base (labLevel sig)) f (.win c (c + m) ss) = some (E', g)) :
    decR sig 1 ⟨sl.getD (2 * segStart fs c) (Diagram.Internal.instInhabitedDiag 0).default,
        (r.cospans.drop (segStart fs c)).take (segsWidth ((fs.drop c).take m))⟩
      (conesOf 0 ((fs.drop c).take m)) = some g := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  -- the rewrite and its window
  obtain ⟨f', hf', hfo, -, -⟩ := decR_sound hL 1 hr hcR
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  obtain ⟨sl', fs', hsl', hfs', hseg, -, hdr, hds, hlen, hwid, hreg, hsing, hsc, hrc⟩ :=
    decR1_facts hcR hf
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  rw [hfs] at hfs'
  obtain rfl := Option.some.inj hfs'
  have hw : segsWidth fs = r.cospans.length := by
    have := segsOf_width hfs
    rw [Nat.zero_add] at this
    exact this
  have hwin : segStart fs (c + m) = segStart fs c + segsWidth ((fs.drop c).take m) := by
    rw [segStart_add]
  have hle : segStart fs (c + m) ≤ segsWidth fs := by
    simp only [segStart]
    conv => rhs; rw [← List.take_append_drop (c + m) fs]
    rw [segsWidth_append]; omega
  have hPW : segStart fs c + segsWidth ((fs.drop c).take m) ≤ r.cospans.length := by omega
  have ha : Diag.check (n := 1) sig
      (⟨sl.getD (2 * segStart fs c) default,
        (r.cospans.drop (segStart fs c)).take (segsWidth ((fs.drop c).take m))⟩ :
        DiagN Cell0 Rew0) = .ok () :=
    checkD_win (fwdSound_ops sig 0) hr hsl hPW
  have hcR0 := checkR_win (o := ops sig 0) hcR hsl hfs c m
  obtain ⟨F, hF, hFo, -, -⟩ := decR_sound hL 1 ha hcR0
  refine hF.trans (congrArg some ?_)
  obtain ⟨slF, fsF, hslF, hfsF, hsegF, -, hdF, hdyF, hlenF, hwF, hregF, hsingF, hscF, hrcF⟩ :=
    decR1_facts hcR0 hF
  set P := segStart fs c
  set W := segsWidth ((fs.drop c).take m)
  have eP : segStart fs c = P := rfl
  have eW : segsWidth ((fs.drop c).take m) = W := rfl
  have eW' : segStart fs c + segsWidth ((fs.drop c).take m) = P + W := rfl
  have hlenW : ((r.cospans.drop P).take W).length = W := by simp; omega
  have hfsF' : fsF = ((fs.drop c).take m) := by
    have e : segsOf 0 W (conesOf 0 ((fs.drop c).take m)) = some ((fs.drop c).take m) := by
      have := segsOf_conesOf 0 ((fs.drop c).take m)
      rwa [Nat.zero_add] at this
    have e2 : segsOf 0 ((r.cospans.drop P).take W).length (conesOf 0 ((fs.drop c).take m)) = some fsF := hfsF
    rw [hlenW] at e2
    exact (Option.some.inj (e2.symm.trans e))
  subst hfsF'
  have hslW := slicesAux_win hsl hPW
  obtain rfl := Except.ok.inj (hslF.symm.trans hslW)
  have gd : ∀ i, i < 2 * W + 1 →
      ((sl.drop (2 * P)).take (2 * W + 1)).getD i default = sl.getD (2 * P + i) default := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
      List.getElem?_drop]
  -- the pullback
  obtain ⟨hlo, hhi, ⟨hh1, hX1⟩, ⟨hh2, hX2⟩, hgreg, hS, hR⟩ := pullbackZ_base hp
  have hst : (f.reg ⟨c, hlo⟩).val = P := hreg c hlo
  have hst1 : (f.reg ⟨c + m, hhi⟩).val = P + W := by rw [hreg _ hhi, hwin]
  -- domains
  have hd : F.dom = g.dom := by
    have e1 := decZ_win (o := ops sig 0) (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
      hdr hsl (P := P) (W := W) (by omega)
    have e2 : decD sig 1 ⟨sl.getD (2 * P) default, (r.cospans.drop P).take W⟩ = some F.dom := hdF
    rw [hX1, winZ_eq_zwin]
    refine (Option.some.inj (e2.symm.trans e1)).trans (zwin_congr hst.symm ?_ _ _)
    rw [hst, hst1]; omega
  -- codomains
  have hsrc0 : f.cod.reg ⟨c, by omega⟩ = f.dom.reg ⟨(f.reg ⟨c, hlo⟩).val, by omega⟩ := by
    have e := hfo.regC_tgt ⟨c, hlo⟩
    have e' := hfo.regC_src ⟨c, hlo⟩
    rw [← e, ← e', hrc]
    rfl
  have hsrc : f.cod.reg ⟨c, by omega⟩ = f.dom.reg ⟨P, by omega⟩ :=
    hsrc0.trans (congrArg f.dom.reg (Fin.ext hst))
  have hc : F.cod = g.cod := by
    obtain ⟨slS, hslS, hkS, hregS, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
      (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := s) hds
    obtain ⟨slR, hslR, hkR, hregR, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
      (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r) hdr
    have hm : c + m ≤ f.cod.len := by rw [← hlen]; exact hcm
    have e1 := decZ_win (o := ops sig 0) (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
      hds hslS (P := c) (W := m) hm
    rw [hsl] at hslR
    obtain rfl := Except.ok.inj hslR
    have hy : slS.getD (2 * c) default = sl.getD (2 * P) default := by
      have a := hregS ⟨c, by omega⟩
      have b := hregR ⟨P, by omega⟩
      exact (Option.some.inj a).trans (hsrc.trans (Option.some.inj b).symm)
    have e2 : decD sig 1 ⟨sl.getD (2 * P) default, (s.cospans.drop c).take m⟩ = some F.cod := hdyF
    rw [← hy] at e2
    rw [hX2, winZ_eq_zwin]
    exact (Option.some.inj (e2.symm.trans e1)).trans (zwin_congr rfl (by omega) _ _)
  -- the singular maps agree
  have hdl : F.dom.len = W := by rw [← hwF]
  have hsg : ∀ j : Fin F.dom.len, (F.sing j).val = (g.sing (Fin.cast (congrArg Zigzag.len hd) j)).val := by
    intro j
    obtain ⟨t, u, ht, hu, hj⟩ := seg_decomp ((fs.drop c).take m) j.val (show j.val < W by have := j.isLt; omega)
    have a := hsingF t u ht hu (by have := j.isLt; omega)
    have e : F.sing j = F.sing ⟨segStart ((fs.drop c).take m) t + u, by rw [← hj]; exact j.isLt⟩ := by
      congr 1; exact Fin.ext hj
    rw [e, a]
    obtain ⟨hp', hv, -⟩ := hS (Fin.cast (congrArg Zigzag.len hd) j)
    have htm : t < m := by simp at ht; omega
    have hct : c + t < fs.length := by omega
    have hwt : ((fs.drop c).take m)[t] = fs[c + t] := by simp [List.getElem_take, List.getElem_drop]
    have b := hsing (c + t) u hct (by rw [← hwt]; exact hu)
      (by rw [segStart_add, ← segStart_take _ htm.le]; omega)
    have e2 : f.sing ⟨segStart fs (c + t) + u, by rw [segStart_add, ← segStart_take _ htm.le]; omega⟩ =
        f.sing ⟨(f.reg ⟨c, hlo⟩).val + (Fin.cast (congrArg Zigzag.len hd) j).val, hp'⟩ := by
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast]
      rw [hst, segStart_add, ← segStart_take _ htm.le, hj, ← eP]; omega
    rw [e2, hv] at b
    omega
  refine ZMap.ext' hd hc hsg (fun i => ?_) (fun j => ?_) (fun i => ?_)
  · -- regular maps, through the singular maps
    rw [hFo.reg_eq, hgreg, regDual_val_countP, regDual_val_countP]
    have e : List.ofFn (fun j => (F.sing j).val) = List.ofFn (fun j => (g.sing j).val) := by
      apply List.ext_getElem (by simp [congrArg Zigzag.len hd])
      intro k h1 h2
      simp only [List.getElem_ofFn]
      exact hsg ⟨k, by simpa using h1⟩
    rw [e]
    rfl
  · -- singular components
    obtain ⟨hp', -, hgc⟩ := hS (Fin.cast (congrArg Zigzag.len hd) j)
    rw [hgc]
    have hj : j.val < W := by have := j.isLt; omega
    have a := hscF j.val j.isLt
    have hp2 : P + j.val < f.dom.len := by rw [← hwid]; omega
    have b := hsc (P + j.val) hp2
    have hfl : (flatSing Rew0.id fs).getD (P + j.val) .id = (flatSing Rew0.id ((fs.drop c).take m)).getD j.val .id := by
      have hsgs := segsOK_sings hseg
      have l1 : (flatSing Rew0.id (fs.take c)).length = P :=
        length_flatSing _ _ (fun s hs => hsgs s (List.mem_of_mem_take hs))
      have l2 : (flatSing Rew0.id ((fs.drop c).take m)).length = W :=
        length_flatSing _ _ (fun s hs => hsgs s (List.mem_of_mem_drop (List.mem_of_mem_take hs)))
      conv => lhs; rw [← List.take_append_drop c fs, ← List.take_append_drop m (fs.drop c)]
      rw [flatSing_append, flatSing_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), l1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega)]
    rw [hfl, show 2 * (P + j.val) + 1 = 2 * P + (2 * j.val + 1) by omega, ← gd _ (by omega)] at b
    have e : f.singC ⟨P + j.val, hp2⟩ =
        f.singC ⟨(f.reg ⟨c, hlo⟩).val + (Fin.cast (congrArg Zigzag.len hd) j).val, hp'⟩ := by
      congr 1; exact Fin.ext (by simp [hst])
    rw [← e]
    exact Option.some.inj (a.symm.trans b)
  · -- regular components: identities
    obtain ⟨hk, hgk⟩ := hR (Fin.cast (by rw [hc]) i)
    rw [hgk, regC_id_cod hfo hrc, regC_id_cod hFo hrcF]
    exact congrArg _ ((reg_cast hc i).trans (reg_cast hX2 _))

end Diagram.Typing
