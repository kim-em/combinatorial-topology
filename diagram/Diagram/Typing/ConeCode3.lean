module

public import Diagram.Typing.ConeWin2
public import Diagram.Typing.WhiskerDecL

/-!
# Diagram.Typing.ConeCode3 — the code of a 3-cone, through its window

A checked 2-rewrite `fa` out of a checked code of the pullback `g` of a decoded 2-rewrite at a
point `[t, u]` of one of its cones `b`, into a code of its target, and decoding to `g`, is one
cone; under coverage of `b` by the column `u` it moves up to `b`:
`Rew.shift 2 [p, u] fa = [⟨p, b⟩]` (`cone3_code`).

The regular witnesses follow from the composites that define them, since composition commutes
with whiskering a 1-diagram on both sides (`comp_whisk`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- **Composites in a window**, moved up by the start of the window, are composites in the
whole 1-diagram. -/
theorem comp_whisk {src : Diag 0} {cs : List (Cospan (Rew 0))} {sl : List (Diag 0)}
    (hsl : slicesAux (ops sig 0) src cs = .ok sl) {u w : Nat} (huw : u + w ≤ cs.length)
    {f g h : List (Cone (Rew 0))}
    (hc : (ops sig 1).comp (⟨sl.getD (2 * u) (instInhabitedDiag 0).default, (cs.drop u).take w⟩ :
      DiagN (Diag 0) (Rew 0)) f g = .ok h) :
    (ops sig 1).comp (⟨src, cs⟩ : DiagN (Diag 0) (Rew 0)) (shiftC u f) (shiftC u g) =
      .ok (shiftC u h) := by
  let _ := instInhabitedDiag 0
  change compS (ops sig 0) _ _ _ = _ at hc
  change compS (ops sig 0) _ _ _ = _
  have hX := slicesAux_win hsl huw
  have hlw : ((cs.drop u).take w).length = w := by
    rw [List.length_take, List.length_drop]; omega
  have hq1 : walkEnd (ops sig 0) (sl.getD (2 * u) default) ((cs.drop u).take w) =
      .ok (sl.getD (2 * (u + w)) default) := by
    have e := walkEnd_take hX w (by rw [hlw])
    rw [List.take_of_length_le (by rw [hlw])] at e
    refine e.trans (congrArg _ ?_)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    congr 2; omega
  have hR := slicesAux_win hsl (P := u + w) (W := cs.length - (u + w)) (by omega)
  have hdr : (cs.drop (u + w)).take (cs.length - (u + w)) = cs.drop (u + w) :=
    List.take_of_length_le (by rw [List.length_drop])
  rw [hdr] at hR
  have h1 := compS_append (o := ops sig 0)
    (w := (⟨sl.getD (2 * (u + w)) default, cs.drop (u + w)⟩ : DiagN (Diag 0) (Rew 0))) hq1 hR hc
  have hq2 : walkEnd (ops sig 0) src (cs.take u) = .ok (sl.getD (2 * u) default) :=
    walkEnd_take hsl u (by omega)
  have h2 := compS_prepend (o := ops sig 0)
    (w := (⟨src, cs.take u⟩ : DiagN (Diag 0) (Rew 0))) hq2 h1
  have hl : (cs.take u).length = u := by rw [List.length_take]; omega
  have hcs : cs.take u ++ ((cs.drop u).take w ++ cs.drop (u + w)) = cs := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  simp only [hl, hcs] at h2
  exact h2

/-- **The code of a 3-cone through its window.** -/
theorem cone3_code (hL : LabelLawful sig) {A S : Diag 2} {cones : Rew 2}
    (hA : (ops sig 2).checkD A = .ok ()) (hcR : (ops sig 2).checkR cones A = .ok S)
    {F : ZMap (LL sig 1)} (hF : decR sig 2 A cones = some F) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} {b : ConeBody (Rew 1)} (ht : fs[t]? = some (.cone b)) {u : Nat} {e0 e2 E' : Emb}
    {g : ZMap (LL sig 1)}
    (hp : pullbackZ (NbOps.iter (labLevel sig) 1) F
      (.win t (t + 1) [e0, .win u (u + 1) [.pt, .pt, .pt], e2]) = some (E', g))
    (hcov : Cov3 u b) {x y : Diag 2} {fa : Rew 2} (hx : (ops sig 2).checkD x = .ok ())
    (hfa : (ops sig 2).checkR fa x = .ok y) (hdfa : decR sig 2 x fa = some g) (p : Nat) :
    Rew.shift 2 [p, u] fa = Rew.mk [⟨p, b⟩] := by
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  have hne := cone_win_ne_id2 hL hA hcR hF hfs ht hp hcov
  obtain ⟨hc1, hW, ⟨Y, Y', Yb, Yb', tf, tb, y1, y2, y3, y4, y5, y6, y7, y8⟩, wit, sl, hsl, hcomp,
    src⟩ := pb2_parts hL hA hcR hF hfs ht hp hcov
  have inj1 := (sound_ops hL 1).injO
  have injM1 := (sound_ops hL 1).injM
  -- two checked 1-rewrites with the same decoding out of checked codes of one object
  have same : ∀ (X X' Z Z' : DiagN Cell0 Rew0) (r r' : List (Cone Rew0)) (G : ZMap (labLevel sig)),
      Diag.check (n := 1) sig X = .ok () → (ops sig 1).checkR r X = .ok X' →
      decR sig 1 X r = some G →
      Diag.check (n := 1) sig Z = .ok () → (ops sig 1).checkR r' Z = .ok Z' →
      decR sig 1 Z r' = some G → X = Z ∧ r = r' := by
    intro X X' Z Z' r r' G c1 c2 c3 d1 d2 d3
    obtain ⟨G1, hG1, -, hd1, -⟩ := decR_sound hL 1 c1 c2
    obtain ⟨G2, hG2, -, hd2, -⟩ := decR_sound hL 1 d1 d2
    rw [c3] at hG1; rw [d3] at hG2
    obtain rfl := Option.some.inj hG1
    obtain rfl := Option.some.inj hG2
    have e := inj1 _ _ _ c1 d1 hd1 hd2
    subst e
    exact ⟨rfl, injM1 _ _ _ _ _ _ c1 c2 d2 c3 d3⟩
  -- the shape of `fa`
  obtain ⟨slx, fs0, hslx, hfs0, hseg0, -, hdx, hdy, hlen0, hwid0, -, -, hsc0, -⟩ :=
    decRS_facts (n := 1) hfa hdfa
  have hl0 : fs0.length = 1 := hlen0.trans hc1
  obtain ⟨s0, rfl⟩ : ∃ s0, fs0 = [s0] := by
    match fs0, hl0 with
    | [s0], _ => exact ⟨s0, rfl⟩
  obtain _ | b0 := s0
  · exfalso
    have e : fa = [] := by
      have := conesOf_segsOf hfs0; rw [← this]; rfl
    subst e
    have hid := (sound_ops hL 2).decId _ _ hx hdx
    exact hne (Option.some.inj (hdfa.symm.trans hid))
  have hfa0 : fa = [⟨0, b0⟩] := by
    have := conesOf_segsOf hfs0; rw [← this]; rfl
  obtain ⟨hcone0, hEt0, htake0, hbound0⟩ := (segsOK_at hseg0 0 (by simp)).2 b0 rfl
  simp only [Nat.zero_add, segStart, List.take_zero, segsWidth] at hcone0 hEt0 htake0 hbound0
  have hsx := codOK_ops sig 2 _ _ _ hx hfa
  obtain ⟨slx', hslx', hokx⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hx
  rw [hslx] at hslx'
  obtain rfl := Except.ok.inj hslx'
  obtain ⟨slx'', hslx'', hkx, -, -, hfwdx, hbwdx⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from x)) hdx
  rw [hslx] at hslx''
  obtain rfl := Except.ok.inj hslx''
  obtain ⟨sly, hsly, hoky⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hsx
  obtain ⟨sly', hsly', hky, -, -, hfwdy, hbwdy⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from y)) hdy
  rw [hsly] at hsly'
  obtain rfl := Except.ok.inj hsly'
  have hwx : b0.source.length = (show DiagN (Diag 1) (Rew 1) from x).cospans.length := by
    simpa [segsWidth, Seg.width] using segsOf_width hfs0
  have hsrc0 : b0.source = (show DiagN (Diag 1) (Rew 1) from x).cospans := by
    rw [← htake0, List.drop_zero]; exact List.take_of_length_le (le_of_eq hwx.symm)
  have hWb : b0.source.length = b.source.length := by
    rw [hwx, ← hW]; exact hkx.symm
  -- the facts of the two cones
  obtain ⟨ts0, hts0, -⟩ := checkCone_ok hcone0
  obtain ⟨hh0, -, l10, l20, hsw0, hst0⟩ := checkCone_facts hcone0 hts0
  obtain ⟨sl1, fs', -, hfs', hseg, -⟩ := decRS_facts (n := 1) hcR hF
  rw [hfs] at hfs'
  obtain rfl := Option.some.inj hfs'
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  obtain ⟨hcone, -⟩ := (segsOK_at hseg t htl).2 b hft
  obtain ⟨ts, hts, -⟩ := checkCone_ok hcone
  obtain ⟨hh, -, l1, l2, -⟩ := checkCone_facts hcone hts
  -- the target
  have hy0 : 0 < (show DiagN (Diag 1) (Rew 1) from y).cospans.length := by rw [← hky, hc1]; omega
  have hyt : (show DiagN (Diag 1) (Rew 1) from y).cospans[0]'hy0 = b0.target := by
    have := hEt0; rw [List.getElem?_eq_getElem hy0] at this; exact Option.some.inj this
  have htf : shiftC u (show List (Cone Rew0) from b0.target.fwd) = b.target.fwd := by
    have d := hfwdy ⟨0, by omega⟩
    simp only at d
    rw [hyt] at d
    have c := hoky.fwd_ok 0 hy0
    rw [hyt] at c
    obtain ⟨-, e⟩ := same _ _ _ _ _ _ _ (hoky.reg_ok 0 (Nat.zero_le _)) c d y1 y2 y3
    rw [e]; exact y4
  have htb : shiftC u (show List (Cone Rew0) from b0.target.bwd) = b.target.bwd := by
    have d := hbwdy ⟨0, by omega⟩
    simp only at d
    rw [hyt] at d
    have c := hoky.bwd_ok 0 hy0
    rw [hyt] at c
    obtain ⟨-, e⟩ := same _ _ _ _ _ _ _ (hoky.reg_ok 1 hy0) c d y5 y6 y7
    rw [e]; exact y8
  -- the source and the singular witnesses
  have hsrcI : ∀ i (hi : i < b.source.length),
      shiftC u (show List (Cone Rew0) from (b0.source[i]'(by omega)).fwd) = b.source[i].fwd ∧
      shiftC u (show List (Cone Rew0) from (b0.source[i]'(by omega)).bwd) = b.source[i].bwd ∧
      shiftC u (show List (Cone Rew0) from (b0.sing[i]'(by omega))) = b.sing[i]'(by omega) ∧
      ∀ r0, b0.reg[i + 1]? = some r0 → shiftC u (show List (Cone Rew0) from r0) =
        b.reg[i + 1]'(by omega) := by
    intro i hi
    have hix : i < (show DiagN (Diag 1) (Rew 1) from x).cospans.length := by omega
    have hig : i < g.dom.len := by omega
    have hxc : (show DiagN (Diag 1) (Rew 1) from x).cospans[i] = b0.source[i]'(by omega) := by
      simp only [hsrc0]
    obtain ⟨X, X', Xb, Xb', cf, cb, x1, x2, x3, x4, x5, x6, x7, x8, slB, w, hslB, hXb, huw⟩ :=
      src i hig _ (List.getElem?_eq_getElem hi)
    have dF := hfwdx ⟨i, by omega⟩
    have dB := hbwdx ⟨i, by omega⟩
    simp only at dF dB
    have cF := hokx.fwd_ok i hix
    have cB := hokx.bwd_ok i hix
    rw [hxc] at dF dB cF cB
    obtain ⟨-, eF⟩ := same _ _ _ _ _ _ _ (hokx.reg_ok i (Nat.le_of_lt hix)) cF dF x1 x2 x3
    obtain ⟨eXb, eB⟩ := same _ _ _ _ _ _ _ (hokx.reg_ok (i + 1) hix) cB dB x5 x6 x7
    -- the singular witness
    have hsi : b0.sing[i]? = some (b0.sing[i]'(by omega)) := List.getElem?_eq_getElem _
    have cW := hsw0 i _ hsi
    have dW := hsc0 i hig
    rw [show (flatSing (ops sig 1).idR [Seg.cone b0]).getD i (ops sig 1).idR =
        b0.sing[i]'(by omega) from by
      have := flatSing_getD_cone (ops sig 1).idR (fs := [Seg.cone b0])
        (segsOK_sings hseg0) (t := 0) rfl (j := i) (by omega) (ops sig 1).idR
      simpa [segStart, segsWidth] using this] at dW
    have hxs : Diag.check (n := 1) sig (slx.getD (2 * i + 1) default) = .ok () :=
      codOK_ops sig 1 _ _ _ (hokx.reg_ok i (Nat.le_of_lt hix)) (hokx.fwd_ok i hix)
    obtain ⟨Z, Z', w', z1, z2, z3, z4⟩ := wit i hig _ (List.getElem?_eq_getElem (by omega))
    simp only [Nat.zero_add] at cW
    obtain ⟨-, eW⟩ := same _ _ _ _ _ _ _ hxs cW dW z1 z2 z3
    refine ⟨eF ▸ x4, eB ▸ x8, eW ▸ z4, fun r0 hr0 => ?_⟩
    -- the regular witness, as a composite
    have hc0 := (hst0 i _ _ _ r0 (List.getElem?_eq_getElem (by omega)) hsi
      (List.getElem?_eq_getElem (by omega)) hr0).2
    simp only [Nat.zero_add] at hc0
    rw [eXb, hXb, eB, eW] at hc0
    have hw := comp_whisk hslB huw hc0
    have hcb := hcomp i _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem (by omega))
    have e := congrArg₂ (fun a b => (ops sig 1).comp
      (sl.getD (2 * (segStart fs t + i + 1)) default) a b) x8 z4
    exact Except.ok.inj (hw.symm.trans (e.trans hcb))
  -- assembling
  have hs1 : ∀ r : Rew 1, Rew.shift 1 [u] r = shiftC u (show List (Cone Rew0) from r) :=
    fun r => shift1_eq u r
  have key : Rew.shift 2 [p, u] fa = [(⟨0 + p, ⟨b0.source.map (fun c =>
      (⟨Rew.shift 1 [u] c.fwd, Rew.shift 1 [u] c.bwd⟩ : Cospan (Rew 1))),
      ⟨Rew.shift 1 [u] b0.target.fwd, Rew.shift 1 [u] b0.target.bwd⟩,
      b0.reg.map (Rew.shift 1 [u]), b0.sing.map (Rew.shift 1 [u])⟩⟩ : Cone (Rew 1))] := by
    rw [hfa0]; rfl
  rw [key, Nat.zero_add]
  show [(⟨p, _⟩ : Cone (Rew 1))] = [⟨p, b⟩]
  congr 2
  obtain ⟨bs, bt, br, bsg⟩ := b
  congr 1
  · apply List.ext_getElem (by rw [List.length_map]; exact hWb)
    intro i h1 h2
    rw [List.getElem_map]
    obtain ⟨e1, e2, -⟩ := hsrcI i h2
    show (⟨_, _⟩ : Cospan (Rew 1)) = ⟨bs[i].fwd, bs[i].bwd⟩
    rw [hs1, hs1, e1, e2]
  · show (⟨_, _⟩ : Cospan (Rew 1)) = ⟨bt.fwd, bt.bwd⟩
    rw [hs1, hs1, htf, htb]
  · apply List.ext_getElem (by rw [List.length_map]; exact l20.trans (by rw [hWb]; exact l2.symm))
    intro i h1 h2
    rw [List.getElem_map, hs1]
    rcases i with _ | i
    · have e1 : b0.reg[0]'(by rw [List.length_map] at h1; exact h1) = b0.target.fwd := by
        have := hh0
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < b0.reg.length by omega)]
          at this
        exact Option.some.inj this
      have e2 : br[0] = bt.fwd := by
        have := hh; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h2] at this
        exact Option.some.inj this
      rw [e1, e2]; exact htf
    · rw [List.length_map] at h1
      have hi : i < bs.length := by
        have := l2; simp only at this; omega
      exact (hsrcI i hi).2.2.2 _ (List.getElem?_eq_getElem h1)
  · apply List.ext_getElem (by rw [List.length_map]; exact l10.trans (by rw [hWb]; exact l1.symm))
    intro i h1 h2
    rw [List.getElem_map, hs1]
    have hi : i < bs.length := by have := l1; simp only at this; omega
    exact (hsrcI i hi).2.2.1

end Diagram.Typing
