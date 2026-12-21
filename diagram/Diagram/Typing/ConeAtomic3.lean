module

public import Diagram.Typing.ConeCode3

/-!
# Diagram.Typing.ConeAtomic3 — atomic cones of typed 3-diagrams

In a checked, locally typed 3-diagram without weak units in its slices (`UF3`), let the two legs
of a cospan have cones `b` and `b'` at the same target height `t`, both covered by the column
`u` (`Cov3`). Then the point `[sⱼ, sₜ, sᵤ]` is labelled by a positive generator whose atomic
3-cone `a` has one cospan `⟨fa, ba⟩`, and `fa` and `ba` move up to the two cones:
`Rew.shift 2 [p, u] fa = [⟨p, b⟩]` and `Rew.shift 2 [p', u] ba = [⟨p', b'⟩]`
(`cone_atomic3`).

The neighbourhood of the point is unit-free (`uf_pb2`, `uf3_legs`): its slices are windows of
unit-free slices, a cospan with identity legs in it would give a weak unit in `d` by coverage,
and its forward leg is not an identity (`cone_win_ne_id2`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- **No weak units in the slices of a 3-diagram, nor in their 1-dimensional slices.** -/
def UF3 (P : CheckedPres) (d : Diag 3) : Prop :=
  ∀ sl, d.slices P.sig = .ok sl → ∀ s ∈ sl,
    (∀ x ∈ (show DiagN (Diag 1) (Rew 1) from s).cospans, x ≠ ⟨[], []⟩) ∧
    ∀ sl1, slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from s).source
      (show DiagN (Diag 1) (Rew 1) from s).cospans = .ok sl1 →
      ∀ r ∈ sl1, ∀ x ∈ (show DiagN Cell0 Rew0 from r).cospans, x ≠ ⟨.id, .id⟩

/-- A checked 1-rewrite decoding to an identity is the identity. -/
theorem id_code (hL : LabelLawful sig) {X X' : DiagN Cell0 Rew0} {r : List (Cone Rew0)}
    (hX : Diag.check (n := 1) sig X = .ok ()) (hr : (ops sig 1).checkR r X = .ok X')
    {Y : Zigzag (labLevel sig)} (hd : decR sig 1 X r = some (ZMap.id Y)) : r = [] := by
  obtain ⟨G, hG, -, hdX, -⟩ := decR_sound hL 1 hX hr
  rw [hd] at hG
  obtain rfl := Option.some.inj hG
  have hid := (sound_ops hL 1).decId _ _ hX hdX
  exact (sound_ops hL 1).injM _ _ _ _ _ _ hX hr ((sound_ops hL 1).idOK _ hX) hd hid

theorem getD_mem {α : Type} [Inhabited α] {l : List α} {i : Nat} (h : i < l.length) :
    l.getD i default ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- The slices of a checked 2-code without weak units in its 1-dimensional slices decode to
unit-free 1-diagrams. -/
theorem uf_slices {x : Diag 2} (hx : (ops sig 2).checkD x = .ok ()) {X : Zigzag (LL sig 1)}
    (hdx : decD sig 2 x = some X)
    (hU : ∀ sl1, slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from x).source
      (show DiagN (Diag 1) (Rew 1) from x).cospans = .ok sl1 →
      ∀ r ∈ sl1, ∀ y ∈ (show DiagN Cell0 Rew0 from r).cospans, y ≠ ⟨.id, .id⟩) :
    (∀ i, UF (labLevel sig) 1 (X.reg i)) ∧ ∀ j, UF (labLevel sig) 1 (X.sing j) := by
  let _ := instInhabitedDiag 1
  obtain ⟨sl, hsl, hk, hreg, hsing, -, -⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from x)) hdx
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hx
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hlen := (slicesAux_spec hsl).1
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hi : i.val ≤ (show DiagN (Diag 1) (Rew 1) from x).cospans.length := by
      have := i.isLt; omega
    exact uf1_dec (hok.reg_ok i.val hi) (hreg i) (hU sl hsl _ (getD_mem (by omega)))
  · have hj : j.val < (show DiagN (Diag 1) (Rew 1) from x).cospans.length := by
      have := j.isLt; omega
    exact uf1_dec (codOK_ops sig 1 _ _ _ (hok.reg_ok j.val (Nat.le_of_lt hj)) (hok.fwd_ok _ hj))
      (hsing j) (hU sl hsl _ (getD_mem (by omega)))

/-- **The ends of the pullback of a decoded 2-rewrite at a point of a covered cone are
unit-free.** -/
theorem uf_pb2 (hL : LabelLawful sig) {A S : Diag 2} {cones : Rew 2}
    (hA : (ops sig 2).checkD A = .ok ()) (hcR : (ops sig 2).checkR cones A = .ok S)
    {F : ZMap (LL sig 1)} (hF : decR sig 2 A cones = some F) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} {b : ConeBody (Rew 1)} (ht : fs[t]? = some (.cone b)) {u : Nat} {e0 e2 E' : Emb}
    {g : ZMap (LL sig 1)}
    (hp : pullbackZ (NbOps.iter (labLevel sig) 1) F
      (.win t (t + 1) [e0, .win u (u + 1) [.pt, .pt, .pt], e2]) = some (E', g))
    (hcov : Cov3 u b)
    (hU2A : ∀ x ∈ (show DiagN (Diag 1) (Rew 1) from A).cospans, x ≠ ⟨[], []⟩)
    (hU1A : ∀ sl1, slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from A).source
      (show DiagN (Diag 1) (Rew 1) from A).cospans = .ok sl1 →
      ∀ r ∈ sl1, ∀ y ∈ (show DiagN Cell0 Rew0 from r).cospans, y ≠ ⟨.id, .id⟩)
    (hU2S : ∀ x ∈ (show DiagN (Diag 1) (Rew 1) from S).cospans, x ≠ ⟨[], []⟩)
    (hU1S : ∀ sl1, slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from S).source
      (show DiagN (Diag 1) (Rew 1) from S).cospans = .ok sl1 →
      ∀ r ∈ sl1, ∀ y ∈ (show DiagN Cell0 Rew0 from r).cospans, y ≠ ⟨.id, .id⟩) :
    UF (labLevel sig) 2 g.dom ∧ UF (labLevel sig) 2 g.cod := by
  obtain ⟨hc1, hW, ⟨Y, Y', Yb, Yb', tf, tb, y1, y2, y3, y4, y5, y6, y7, y8⟩, -, sl0, hsl0, -,
    src⟩ := pb2_parts hL hA hcR hF hfs ht hp hcov
  obtain ⟨sl, fs', hsl, hfs', hseg, -, hdA, hdS, -⟩ := decRS_facts (n := 1) hcR hF
  rw [hfs] at hfs'
  obtain rfl := Option.some.inj hfs'
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  obtain ⟨-, hEt, htake, -⟩ := (segsOK_at hseg t htl).2 b hft
  simp only [Nat.zero_add] at hEt htake
  obtain ⟨hlo, hhi, D, hE', hX, hY, -⟩ := pullbackZ_inv _ hp
  rw [hE'] at hX
  have hsS := codOK_ops sig 2 _ _ _ hA hcR
  obtain ⟨ufAr, ufAs⟩ := uf_slices hA hdA hU1A
  obtain ⟨ufSr, ufSs⟩ := uf_slices hsS hdS hU1S
  obtain ⟨-, -, -, -, hRd, hSd⟩ := restrictZ_one hX
  obtain ⟨-, -, -, -, hRc, hSc⟩ := restrictZ_one hY
  refine ⟨⟨fun i => ?_, fun j => ?_, fun h ⟨h1, h2⟩ => ?_⟩, ⟨fun i => ?_, fun j => ?_,
    fun h ⟨h1, h2⟩ => ?_⟩⟩
  · obtain ⟨hx, a, b', s, -, hh, hw⟩ := hRd i.val i.isLt
    exact hw ▸ uf1_win (ufAr _) hh
  · obtain ⟨hx, a, b', s, -, ⟨hh, hw⟩, -⟩ := hSd j.val j.isLt
    exact hw ▸ uf1_win (ufAs _) hh
  · have hj : h.val < b.source.length := by have := h.isLt; omega
    obtain ⟨X, X', Xb, Xb', cf, cb, x1, x2, x3, x4, x5, x6, x7, x8, -⟩ :=
      src h.val h.isLt _ (List.getElem?_eq_getElem hj)
    have e1 : cf = [] := id_code hL x1 x2 (x3.trans (congrArg some h1))
    have e2 : cb = [] := id_code hL x5 x6 (x7.trans (congrArg some h2))
    subst e1 e2
    have hm : ∀ x ∈ b.source, x ∈ (show DiagN (Diag 1) (Rew 1) from A).cospans := by
      rw [← htake]; intro x hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
    apply hU2A (b.source[h.val]) (hm _ (List.getElem_mem hj))
    have ef : b.source[h.val].fwd = ([] : List (Cone Rew0)) := x4.symm
    have eb : b.source[h.val].bwd = ([] : List (Cone Rew0)) := x8.symm
    show (⟨b.source[h.val].fwd, b.source[h.val].bwd⟩ : Cospan (Rew 1)) = ⟨[], []⟩
    exact congrArg₂ Cospan.mk ef eb
  · obtain ⟨hx, a, b', s, -, hh, hw⟩ := hRc i.val i.isLt
    exact hw ▸ uf1_win (ufSr _) hh
  · obtain ⟨hx, a, b', s, -, ⟨hh, hw⟩, -⟩ := hSc j.val j.isLt
    exact hw ▸ uf1_win (ufSs _) hh
  · match h, h1, h2 with
    | ⟨0, _⟩, h1, h2 =>
      have e1 : tf = [] := id_code hL y1 y2 (y3.trans (congrArg some h1))
      have e2 : tb = [] := id_code hL y5 y6 (y7.trans (congrArg some h2))
      subst e1 e2
      apply hU2S b.target (List.mem_of_getElem? hEt)
      have ef : b.target.fwd = ([] : List (Cone Rew0)) := y4.symm
      have eb : b.target.bwd = ([] : List (Cone Rew0)) := y8.symm
      show (⟨b.target.fwd, b.target.bwd⟩ : Cospan (Rew 1)) = ⟨[], []⟩
      exact congrArg₂ Cospan.mk ef eb
    | ⟨_ + 1, hk⟩, _, _ => omega

/-- The one-cospan neighbourhood of two legs one level up, the forward one not an identity, is
unit-free. -/
theorem uf3_legs {pA pB : ZMap (LL sig 1)} (hA : UF (labLevel sig) 2 pA.dom)
    (hB : UF (labLevel sig) 2 pB.dom) (hS : UF (labLevel sig) 2 pA.cod)
    (hne : pA ≠ ZMap.id pA.dom) : UF (labLevel sig) 3 (legsN pA pB) := by
  refine ⟨fun i => ?_, fun _ => hS, fun h ⟨h1, _⟩ => ?_⟩
  · by_cases hi : i.val = 0
    · have e : (legsN pA pB).reg i = pA.dom := by simp [legsN, hi]; rfl
      exact e ▸ hA
    · have e : (legsN pA pB).reg i = pB.dom := by simp [legsN, hi]; rfl
      exact e ▸ hB
  · match h with
    | ⟨0, _⟩ => exact hne h1

variable {P : CheckedPres}

/-- **Atomic cones of typed 3-diagrams.** In a checked, locally typed 3-diagram without weak
units in its slices, let both legs of cospan `j` have cones `b` and `b'` at target height `t`,
covered by the column `u`, a singular height of the singular 1-slice at `t`. Then the point
`[sⱼ, sₜ, sᵤ]` is labelled by a positive generator whose atomic 3-cone `a` is one cospan
`⟨fa, ba⟩`, and `fa`, `ba` moved up by `u` and to the cones' positions are the two cones. -/
theorem cone_atomic3 (hL : LabelLawful P.sig) (hC : ConesNormal P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d)
    {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c)
    {fsA fsB : List (Seg (Rew 1))}
    (hfA : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from c.fwd) = some fsA)
    (hfB : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (2 * (j + 1)) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from c.bwd) = some fsB)
    {t : Nat} {b b' : ConeBody (Rew 1)} (htA : fsA[t]? = some (.cone b))
    (htB : fsB[t]? = some (.cone b')) {u : Nat} (hcA : Cov3 u b) (hcB : Cov3 u b')
    (hu : ∀ sl1, slicesAux (ops P.sig 1)
      (show DiagN (Diag 1) (Rew 1) from sl.getD (2 * j + 1) (instInhabitedDiag 2).default).source
      (show DiagN (Diag 1) (Rew 1) from sl.getD (2 * j + 1) (instInhabitedDiag 2).default).cospans
        = .ok sl1 →
      u < (show DiagN Cell0 Rew0 from sl1.getD (2 * t + 1) (instInhabitedDiag 1).default).cospans.length) :
    ∃ (D : (LL P.sig 3).Obj) (g : Cell0) (a : Diag 3) (fa ba : Rew 2),
      decD P.sig 3 d = some D ∧
      labD P.sig 3 D [.singular j, .singular t, .singular u] = some g ∧ g.ori = .pos ∧
      coneOf P g.gen = some ⟨3, a⟩ ∧
      (show DiagN (Diag 2) (Rew 2) from a).cospans = [⟨fa, ba⟩] ∧
      Rew.shift 2 [segStart fsA t, u] fa = Rew.mk [⟨segStart fsA t, b⟩] ∧
      Rew.shift 2 [segStart fsB t, u] ba = Rew.mk [⟨segStart fsB t, b'⟩] := by
  let _ := instInhabitedDiag 2
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  obtain ⟨D, hD, hDok⟩ := decD_sound hL 3 hd
  have hT := (localTyped_iff_D P 3 hD).mp ht
  obtain ⟨sl', hsl', hkD, -, hsingD, hfwd, hbwd⟩ := decZ_some (o := ops P.sig 2)
    (L := LL P.sig 2) (dO := (dec P.sig 2).1) (dM := (dec P.sig 2).2)
    (d := (show DiagN (Diag 2) (Rew 2) from d)) hD
  change slicesAux (ops P.sig 2) _ _ = _ at hsl
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  rw [hsl] at hsl''
  obtain rfl := Except.ok.inj hsl''
  have hlen := (slicesAux_spec hsl).1
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hj : j < D.len := by rw [hkD]; exact hjl
  have cA := hok.reg_ok j (Nat.le_of_lt hjl)
  have cB := hok.reg_ok (j + 1) hjl
  have hfA' : (ops P.sig 2).checkR c.fwd (sl.getD (2 * j) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
  have hfB' : (ops P.sig 2).checkR c.bwd (sl.getD (2 * (j + 1)) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
  have dA : decR P.sig 2 (sl.getD (2 * j) default) c.fwd = some (D.fwd ⟨j, hj⟩) := by
    have := hfwd ⟨j, hj⟩; simp only at this; rw [hcj] at this; exact this
  have dB : decR P.sig 2 (sl.getD (2 * (j + 1)) default) c.bwd = some (D.bwd ⟨j, hj⟩) := by
    have := hbwd ⟨j, hj⟩; simp only at this; rw [hcj] at this; exact this
  have cS : (ops P.sig 2).checkD (sl.getD (2 * j + 1) default) = .ok () :=
    codOK_ops P.sig 2 _ _ _ cA hfA'
  -- the point is in range
  obtain ⟨-, fsA', -, hfsA', -, -, -, hdSA, hlenA, -⟩ := decRS_facts (n := 1) hfA' dA
  rw [hfA] at hfsA'
  obtain rfl := Option.some.inj hfsA'
  have hcod : (D.fwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hDok.fwd_tgt ⟨j, hj⟩
  have ht' : t < (D.sing ⟨j, hj⟩).len := by
    rw [← hcod, ← hlenA]; exact (List.getElem?_eq_some_iff.mp htA).1
  obtain ⟨sl1, hsl1, hk1, -, hsing1, -⟩ := decZ_some (o := ops P.sig 1) (L := LL P.sig 1)
    (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from sl.getD (2 * j + 1) default)) (hcod ▸ hdSA)
  have hu1 := hu sl1 hsl1
  obtain ⟨sl0, -, hk0, -⟩ := decZ_some (o := ops P.sig 0) (L := LL P.sig 0)
    (dO := (dec P.sig 0).1) (dM := (dec P.sig 0).2)
    (d := (show DiagN Cell0 Rew0 from sl1.getD (2 * t + 1) default)) (hsing1 ⟨t, ht'⟩)
  have hu' : u < ((D.sing ⟨j, hj⟩).sing ⟨t, ht'⟩).len := by rw [hk0]; exact hu1
  have hle : (PtOps.iter (labLevel P.sig) 3).le D [.singular j, .singular t, .singular u]
      [.singular j, .singular t, .singular u] :=
    (le_sing_iff (P := P) (n := 2) D j _).mpr
      ⟨hj, (le_sing_iff (P := P) (n := 1) _ t _).mpr ⟨ht', le1_sing _ u hu'⟩⟩
  have hpt := hT _ hle
  obtain ⟨-, -, -, -, -, N, hNr, -⟩ := (pointTypedD_iff P 3 D _).mp hpt
  obtain ⟨hj', E, eA, eB, pA, pB, hE, hpA, hpB, -, hNe⟩ := nbRes_sing_legs (n := 1) hDok hNr
  obtain ⟨-, -, eA', eB', -, -, -, -, rfl⟩ := nbhd2_sing hE
  subst hNe
  -- unit-freeness of the neighbourhood
  have memS : ∀ i, i < sl.length → sl.getD i default ∈ sl := fun i hi => getD_mem hi
  have hlen' : sl.length = 2 * D.len + 1 := by rw [hlen]; exact congrArg (2 * · + 1) hkD.symm
  obtain ⟨uA2, uA1⟩ := hU sl hsl _ (memS (2 * j) (by omega))
  obtain ⟨uB2, uB1⟩ := hU sl hsl _ (memS (2 * (j + 1)) (by omega))
  obtain ⟨uS2, uS1⟩ := hU sl hsl _ (memS (2 * j + 1) (by omega))
  have hne := cone_win_ne_id2 hL cA hfA' dA hfA htA hpA hcA
  obtain ⟨ufA, ufS⟩ := uf_pb2 hL cA hfA' dA hfA htA hpA hcA uA2 uA1 uS2 uS1
  obtain ⟨ufB, -⟩ := uf_pb2 hL cB hfB' dB hfB htB hpB hcB uB2 uB1 uS2 uS1
  have hu3 := uf3_legs ufA ufB ufS hne
  obtain ⟨g, hg, hpos, a, ha, hda⟩ := cone_pointN (m := 2) hL hC hDok hpt hNr
    (by simp [legsN]) hu3
  -- the atomic cone
  obtain ⟨hachk, -⟩ := hC _ _ _ ha
  obtain ⟨sla, hsla, hka, -, -, hfwda, hbwda⟩ := decZ_some (o := ops P.sig 2)
    (L := LL P.sig 2) (dO := (dec P.sig 2).1) (dM := (dec P.sig 2).2)
    (d := (show DiagN (Diag 2) (Rew 2) from a)) hda
  obtain ⟨sla', hsla', hoka⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hachk
  rw [hsla] at hsla'
  obtain rfl := Except.ok.inj hsla'
  have ha1 : (show DiagN (Diag 2) (Rew 2) from a).cospans.length = 1 := by
    rw [← hka]; rfl
  have h0 : 0 < (show DiagN (Diag 2) (Rew 2) from a).cospans.length := by omega
  have hN0 : 0 < (legsN pA pB).len := by rw [hka]; exact h0
  have dfa : decR P.sig 2 (sla.getD 0 default)
      (show DiagN (Diag 2) (Rew 2) from a).cospans[0].fwd = some pA := by
    exact hfwda ⟨0, hN0⟩
  have dba : decR P.sig 2 (sla.getD 2 default)
      (show DiagN (Diag 2) (Rew 2) from a).cospans[0].bwd = some pB := by
    exact hbwda ⟨0, hN0⟩
  have eF := cone3_code hL cA hfA' dA hfA htA hpA hcA (hoka.reg_ok 0 (Nat.zero_le _))
    (hoka.fwd_ok 0 h0) dfa (segStart fsA t)
  have eB := cone3_code hL cB hfB' dB hfB htB hpB hcB (hoka.reg_ok 1 h0)
    (hoka.bwd_ok 0 h0) dba (segStart fsB t)
  refine ⟨D, g, a, _, _, hD, hg, hpos, ha, ?_, eF, eB⟩
  apply List.ext_getElem (by rw [ha1]; rfl)
  intro i h1 h2
  obtain rfl : i = 0 := by simp at h2; omega
  rfl

end Diagram.Typing
