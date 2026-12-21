module

public import Diagram.Typing.CodeWin2

/-!
# Diagram.Typing.ConeWin2 — decoded rewrites by segment, in every dimension

`decRS_facts` is `decR1_facts` at every level: for a checked rewrite of `n + 1`-diagrams and its
decoding, the segments, the dense singular and regular maps by segment, and the singular
components as decoded witnesses.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

theorem ofFn_sing_eqL {L : Level} {f : ZMap L} {l : List Nat} (hl : l.length = f.dom.len)
    (h : ∀ j : Fin f.dom.len, l[j.val]? = some (f.sing j).val) :
    List.ofFn (fun j => (f.sing j).val) = l := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_ofFn] at h1
  have := h ⟨i, h1⟩
  rw [List.getElem?_eq_getElem h2, Option.some.injEq] at this
  simp [this]

/-- **The shape of a checked 1-rewrite and of its decoding**: segments, the singular slice, and
the dense singular map, regular map and singular components by segment. -/
theorem decRS_facts {n : Nat} {r s : DiagN (Diag n) (Rew n)} {cones : List (Cone (Rew n))}
    (hc : (ops sig (n + 1)).checkR cones r = .ok s) {f : ZMap (LL sig n)}
    (hf : decR sig (n + 1) r cones = some f) :
    ∃ sl fs, slicesAux (ops sig n) r.source r.cospans = .ok sl ∧
      segsOf 0 r.cospans.length cones = some fs ∧
      SegsOK (ops sig n) sl r.cospans 0 fs s.cospans ∧ s.source = r.source ∧
      decD sig (n + 1) r = some f.dom ∧ decD sig (n + 1) s = some f.cod ∧
      fs.length = f.cod.len ∧ segsWidth fs = f.dom.len ∧
      (∀ t (ht : t < f.cod.len + 1), (f.reg ⟨t, ht⟩).val = segStart fs t) ∧
      (∀ t u (ht : t < fs.length), u < fs[t].width → ∀ (hj : segStart fs t + u < f.dom.len),
        (f.sing ⟨segStart fs t + u, hj⟩).val = t) ∧
      (∀ j (hj : j < f.dom.len), decR sig n (sl.getD (2 * j + 1) (Diagram.Internal.instInhabitedDiag n).default)
        ((flatSing ((ops sig n).idR) fs).getD j ((ops sig n).idR)) = some (f.singC ⟨j, hj⟩)) ∧
      (∀ i, f.regC i = (LL sig n).id (f.dom.reg (f.reg i))) := by
  let _ := Diagram.Internal.instInhabitedDiag n
  obtain ⟨sl, fs, hsl, hfs, hseg, hs⟩ := checkR_segsOK hc
  obtain ⟨sl', cs', bs, hsl', hcs', hbs, hX, hY, hsing, hreg, hsc, hrc⟩ :=
    decZM_some (o := ops sig n) (L := LL sig n) (dO := (dec sig n).1) (dM := (dec sig n).2)
      (d := r) (cones := cones) hf
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  obtain ⟨_, -, hcs, -, -⟩ := checkR_parts hc
  rw [hcs] at hcs'
  obtain rfl := Except.ok.inj hcs'
  have hbs' : bs = expandSegs (R := Rew n) ((ops sig n).idR) r.cospans fs := by
    unfold sparseToDense at hbs
    rw [hfs] at hbs
    exact (Option.some.inj hbs).symm
  subst hbs'
  have hw : segsWidth fs = r.cospans.length := by
    have := segsOf_width hfs
    rw [Nat.zero_add] at this
    exact this
  obtain ⟨hbm, -⟩ := bodiesMap_expandSegs (R := Rew n) ((ops sig n).idR) 0 r.cospans fs (by exact le_of_eq hw)
  obtain ⟨_, -, hkX, -⟩ := decZ_some hX
  obtain ⟨_, -, hkY, -⟩ := decZ_some hY
  have hlenY : fs.length = f.cod.len := by rw [hkY]; exact (SegsOK.length hseg).symm
  have hlenX : segsWidth fs = f.dom.len := by rw [hw]; exact hkX.symm
  have hsing' : List.ofFn (fun j => (f.sing j).val) = segMap 0 fs := by
    refine ofFn_sing_eqL (by rw [length_segMap]; exact hlenX) (fun j => ?_)
    have := hsing j
    rw [hbm] at this
    exact this
  refine ⟨sl, fs, hsl, hfs, hseg, by rw [hs], hX, ?_, hlenY, hlenX, fun t ht => ?_,
    fun t u ht hu hj => ?_, fun j hj => ?_, hrc⟩
  · rw [hs]; exact hY
  · rw [hreg, regDual_val_countP, hsing']
    have := countP_segMap 0 fs t (by omega)
    simp only [Nat.zero_add] at this
    exact this
  · have h1 := segMap_at 0 fs t u ht hu
    rw [← hsing'] at h1
    simp only [List.getElem?_ofFn, Nat.zero_add] at h1
    split at h1
    · exact Option.some.inj h1
    · contradiction
  · have := hsc ⟨j, hj⟩
    rw [flatMap_sing_expandSegs (R := Rew n) ((ops sig n).idR) r.cospans fs (by exact le_of_eq hw)] at this
    exact this


/-! ## Windows of 1-rewrites with keeps outside -/

section Keep

variable {R : Type}

/-- Every segment list of `r`, over any source, is `keep` outside the target window `[c, c+m]`. -/
def KeepOutR (c m : Nat) (r : List (Cone R)) : Prop :=
  ∀ n fs, segsOf 0 n r = some fs → KeepOut c m fs

end Keep

/-- **A window of a decoded 1-rewrite that is `keep` outside it**: the pullback along the window
is the decoding of a checked rewrite out of the source window, which moves up by `c` to `r`. -/
theorem win1_shift (hL : LabelLawful sig) {x y : DiagN Cell0 Rew0} {r : List (Cone Rew0)}
    (hx : Diag.check (n := 1) sig x = .ok ()) (hr : (ops sig 1).checkR r x = .ok y)
    {f : ZMap (labLevel sig)} (hf : decR sig 1 x r = some f) {c m : Nat} {ss : List Emb}
    {e' : Emb} {g : ZMap (labLevel sig)}
    (hp : pullbackZ (NbOps.base (labLevel sig)) f (.win c (c + m) ss) = some (e', g))
    (hk : KeepOutR c m r) :
    ∃ (X X' : DiagN Cell0 Rew0) (r' : List (Cone Rew0)) (fs : List (Seg Rew0)) (sl : List (Diag 0)),
      Diag.check (n := 1) sig X = .ok () ∧ (ops sig 1).checkR r' X = .ok X' ∧
      decR sig 1 X r' = some g ∧ shiftC c r' = r ∧
      segsOf 0 x.cospans.length r = some fs ∧ c + m ≤ fs.length ∧
      slicesAux (ops sig 0) x.source x.cospans = .ok sl ∧
      X = ⟨sl.getD (2 * c) (instInhabitedDiag 0).default,
        (x.cospans.drop c).take (segsWidth ((fs.drop c).take m))⟩ ∧
      c + segsWidth ((fs.drop c).take m) ≤ x.cospans.length ∧
      ∃ D', e' = .win c (c + segsWidth ((fs.drop c).take m)) D' := by
  let _ := instInhabitedDiag 0
  obtain ⟨sl, fs, hsl, hfs, -, -, -, -, hlen, -, hreg, -⟩ := decR1_facts hr hf
  obtain ⟨hlo, hhi, -⟩ := pullbackZ_base hp
  have hcm : c + m ≤ fs.length := by omega
  have hW := decR1_win hL hx hr hf hfs hsl hcm hp
  have hko := hk _ _ hfs
  have hs0 : segStart fs c = c := segStart_keepOut (by omega) hko
  have hw : segsWidth fs = x.cospans.length := by have := segsOf_width hfs; omega
  have hwin : segStart fs (c + m) = segStart fs c + segsWidth ((fs.drop c).take m) := by
    rw [segStart_add]
  have hle : segStart fs (c + m) ≤ segsWidth fs := by
    simp only [segStart]
    conv => rhs; rw [← List.take_append_drop (c + m) fs]
    rw [segsWidth_append]; omega
  have hPW : segStart fs c + segsWidth ((fs.drop c).take m) ≤ x.cospans.length := by omega
  have cW := checkD_win (fwdSound_ops sig 0) hx hsl hPW
  have hcW : (ops sig 1).checkR (conesOf 0 ((fs.drop c).take m))
      (⟨sl.getD (2 * segStart fs c) default,
        (x.cospans.drop (segStart fs c)).take (segsWidth ((fs.drop c).take m))⟩ :
        DiagN Cell0 Rew0) = .ok ⟨sl.getD (2 * segStart fs c) default, (y.cospans.drop c).take m⟩ :=
    checkR_win (o := ops sig 0) hr hsl hfs c m
  rw [hs0] at hW cW hcW hPW
  refine ⟨_, _, _, fs, sl, cW, hcW, hW, ?_, hfs, hcm, hsl, rfl, hPW, ?_⟩
  · exact (conesOf_keepOut (R := Rew0) (by omega) hko).symm.trans (conesOf_segsOf hfs)
  · obtain ⟨hlo', hhi', D, hE, -⟩ := pullbackZ_inv _ hp
    refine ⟨D, ?_⟩
    rw [hE, hreg c hlo', hreg (c + m) hhi', hwin, hs0]

/-! ## The pullback of a decoded 2-rewrite at one of its cones -/

section Seg

variable {R : Type}

theorem flatSing_getD_cone (idR : R) {fs : List (Seg R)}
    (hl : ∀ s ∈ fs, (s.sings idR).length = s.width) {t : Nat} {b : ConeBody R}
    (ht : fs[t]? = some (.cone b)) {j : Nat} (hj : j < b.sing.length) (d : R) :
    (flatSing idR fs).getD (segStart fs t + j) d = b.sing[j] := by
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  have e : fs = fs.take t ++ Seg.cone b :: fs.drop (t + 1) := by
    conv => lhs; rw [← List.take_append_drop t fs]
    rw [List.drop_eq_getElem_cons htl, hft]
  have l1 : (flatSing idR (fs.take t)).length = segStart fs t :=
    length_flatSing _ _ (fun s hs => hl s (List.mem_of_mem_take hs))
  have e2 : flatSing idR fs =
      flatSing idR (fs.take t) ++ (b.sing ++ flatSing idR (fs.drop (t + 1))) := by
    conv => lhs; rw [e]
    rw [flatSing_append]; rfl
  rw [e2, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l1,
    Nat.add_sub_cancel_left, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
    Option.getD_some]

end Seg

/-- **Coverage of a 2-level cone body by the column `u`**: the target legs and the singular
witnesses are `keep` outside `[u, u+1]`, and the legs of each source cospan are `keep` outside
the source window `[u, u+w]` of the witness at that height, read off any segment list of the
witness that reaches `u`. -/
def Cov3 (u : Nat) (b : ConeBody (Rew 1)) : Prop :=
  KeepOutR u 1 (show List (Cone Rew0) from b.target.fwd) ∧
  KeepOutR u 1 (show List (Cone Rew0) from b.target.bwd) ∧
  ∀ (j : Nat) (s : Rew 1) (c : Cospan (Rew 1)), b.sing[j]? = some s → b.source[j]? = some c →
    KeepOutR u 1 (show List (Cone Rew0) from s) ∧
    ∀ n (fs : List (Seg Rew0)), segsOf 0 n (show List (Cone Rew0) from s) = some fs →
      u < fs.length → KeepOutR u (segsWidth ((fs.drop u).take 1)) (show List (Cone Rew0) from c.fwd) ∧
      KeepOutR u (segsWidth ((fs.drop u).take 1)) (show List (Cone Rew0) from c.bwd)

/-- **The parts of the pullback of a decoded 2-rewrite at a point of one of its cones `b`**,
under coverage: each leg of the source and target and each singular component is the decoding
of a checked 1-rewrite out of a window, which moves up by `u` to the corresponding part of `b`.
The regular witnesses of `b` are composites of its source legs and singular witnesses. -/
theorem pb2_parts (hL : LabelLawful sig) {A S : Diag 2} {cones : Rew 2}
    (hA : (ops sig 2).checkD A = .ok ()) (hcR : (ops sig 2).checkR cones A = .ok S)
    {F : ZMap (LL sig 1)} (hF : decR sig 2 A cones = some F) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} {b : ConeBody (Rew 1)} (ht : fs[t]? = some (.cone b)) {u : Nat} {e0 e2 E' : Emb}
    {g : ZMap (LL sig 1)}
    (hp : pullbackZ (NbOps.iter (labLevel sig) 1) F
      (.win t (t + 1) [e0, .win u (u + 1) [.pt, .pt, .pt], e2]) = some (E', g))
    (hcov : Cov3 u b) :
    ∃ (hc1 : g.cod.len = 1), g.dom.len = b.source.length ∧
      (∃ (Y Y' Yb Yb' : DiagN Cell0 Rew0) (tf tb : List (Cone Rew0)),
        Diag.check (n := 1) sig Y = .ok () ∧ (ops sig 1).checkR tf Y = .ok Y' ∧
        decR sig 1 Y tf = some (g.cod.fwd ⟨0, by omega⟩) ∧
        shiftC u tf = (show List (Cone Rew0) from b.target.fwd) ∧
        Diag.check (n := 1) sig Yb = .ok () ∧ (ops sig 1).checkR tb Yb = .ok Yb' ∧
        decR sig 1 Yb tb = some (g.cod.bwd ⟨0, by omega⟩) ∧
        shiftC u tb = (show List (Cone Rew0) from b.target.bwd)) ∧
      (∀ j (hj : j < g.dom.len) (s : Rew 1), b.sing[j]? = some s →
        ∃ (Z Z' : DiagN Cell0 Rew0) (w : List (Cone Rew0)),
          Diag.check (n := 1) sig Z = .ok () ∧ (ops sig 1).checkR w Z = .ok Z' ∧
          decR sig 1 Z w = some (g.singC ⟨j, hj⟩) ∧ shiftC u w = (show List (Cone Rew0) from s)) ∧
      ∃ (sl : List (Diag 1)),
        slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from A).source
          (show DiagN (Diag 1) (Rew 1) from A).cospans = .ok sl ∧
        (∀ j (c : Cospan (Rew 1)) (s r' : Rew 1), b.source[j]? = some c → b.sing[j]? = some s →
          b.reg[j + 1]? = some r' →
          (ops sig 1).comp (sl.getD (2 * (segStart fs t + j + 1)) (instInhabitedDiag 1).default)
            c.bwd s = .ok r') ∧
        (∀ j (hj : j < g.dom.len) (c : Cospan (Rew 1)), b.source[j]? = some c →
          ∃ (X X' Xb Xb' : DiagN Cell0 Rew0) (cf cb : List (Cone Rew0)),
            Diag.check (n := 1) sig X = .ok () ∧ (ops sig 1).checkR cf X = .ok X' ∧
            decR sig 1 X cf = some (g.dom.fwd ⟨j, hj⟩) ∧
            shiftC u cf = (show List (Cone Rew0) from c.fwd) ∧
            Diag.check (n := 1) sig Xb = .ok () ∧ (ops sig 1).checkR cb Xb = .ok Xb' ∧
            decR sig 1 Xb cb = some (g.dom.bwd ⟨j, hj⟩) ∧
            shiftC u cb = (show List (Cone Rew0) from c.bwd) ∧
            ∃ (slB : List (Diag 0)) (w : Nat),
              slicesAux (ops sig 0)
                (show DiagN Cell0 Rew0 from sl.getD (2 * (segStart fs t + j + 1))
                  (instInhabitedDiag 1).default).source
                (show DiagN Cell0 Rew0 from sl.getD (2 * (segStart fs t + j + 1))
                  (instInhabitedDiag 1).default).cospans = .ok slB ∧
              Xb = ⟨slB.getD (2 * u) (instInhabitedDiag 0).default,
                ((show DiagN Cell0 Rew0 from sl.getD (2 * (segStart fs t + j + 1))
                  (instInhabitedDiag 1).default).cospans.drop u).take w⟩ ∧
              u + w ≤ (show DiagN Cell0 Rew0 from sl.getD (2 * (segStart fs t + j + 1))
                  (instInhabitedDiag 1).default).cospans.length) := by
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  obtain ⟨sl, fs', hsl, hfs', hseg, hSsrc, hdA, hdS, hlen, hwid, hreg, -, hsc, -⟩ :=
    decRS_facts (n := 1) hcR hF
  rw [hfs] at hfs'
  obtain rfl := Option.some.inj hfs'
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  obtain ⟨hcone, hEt, htake, hbound⟩ := (segsOK_at hseg t htl).2 b hft
  simp only [Nat.zero_add] at hcone hEt htake hbound
  obtain ⟨hlo, hhi, D, hE', hX, hY, -, hS, -⟩ := pullbackZ_inv _ hp
  have hP : (F.reg ⟨t, hlo⟩).val = segStart fs t := hreg t hlo
  have hP1 : (F.reg ⟨t + 1, hhi⟩).val = segStart fs t + b.source.length := by
    rw [hreg _ hhi, segStart_succ fs t htl, hft]; rfl
  have hsS : (ops sig 2).checkD S = .ok () := codOK_ops sig 2 _ _ _ hA hcR
  obtain ⟨slS, hslS, hokS⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hsS
  obtain ⟨slS', hslS', hkS, -, -, hfwdS, hbwdS⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from S)) hdS
  rw [hslS] at hslS'
  obtain rfl := Except.ok.inj hslS'
  obtain ⟨slA, hslA, hokA⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hA
  rw [hsl] at hslA
  obtain rfl := Except.ok.inj hslA
  obtain ⟨slA', hslA', hkA, -, -, hfwdA, hbwdA⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from A)) hdA
  rw [hsl] at hslA'
  obtain rfl := Except.ok.inj hslA'
  -- the codomain
  obtain ⟨-, -, -, hNc, -, hSc⟩ := restrictZ_one hY
  have hc1 : g.cod.len = 1 := by rw [hNc]; omega
  have htS : t < (show DiagN (Diag 1) (Rew 1) from S).cospans.length :=
    (List.getElem?_eq_some_iff.mp hEt).1
  have hSt : (show DiagN (Diag 1) (Rew 1) from S).cospans[t] = b.target :=
    (List.getElem?_eq_some_iff.mp hEt).2
  have tgt : ∃ (Y Y' Yb Yb' : DiagN Cell0 Rew0) (tf tb : List (Cone Rew0)),
      Diag.check (n := 1) sig Y = .ok () ∧ (ops sig 1).checkR tf Y = .ok Y' ∧
      decR sig 1 Y tf = some (g.cod.fwd ⟨0, by omega⟩) ∧
      shiftC u tf = (show List (Cone Rew0) from b.target.fwd) ∧
      Diag.check (n := 1) sig Yb = .ok () ∧ (ops sig 1).checkR tb Yb = .ok Yb' ∧
      decR sig 1 Yb tb = some (g.cod.bwd ⟨0, by omega⟩) ∧
      shiftC u tb = (show List (Cone Rew0) from b.target.bwd) := by
    obtain ⟨hx, a, b', s, hss, -, ⟨eF, hpF⟩, ⟨eB, hpB⟩⟩ := hSc 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Emb.win.injEq] at hss
    obtain ⟨rfl, rfl, rfl⟩ := hss
    have ht' : t < (F.cod).len := by rw [hkS]; exact htS
    have dF : decR sig 1 (slS.getD (2 * t) default) b.target.fwd = some (F.cod.fwd ⟨t, ht'⟩) := by
      have := hfwdS ⟨t, ht'⟩; simp only at this; rw [hSt] at this; exact this
    have dB : decR sig 1 (slS.getD (2 * (t + 1)) default) b.target.bwd =
        some (F.cod.bwd ⟨t, ht'⟩) := by
      have := hbwdS ⟨t, ht'⟩; simp only at this; rw [hSt] at this; exact this
    have cF := hokS.fwd_ok t htS
    have cB := hokS.bwd_ok t htS
    rw [hSt] at cF cB
    obtain ⟨Y, Y', tf, -, -, c1, c2, c3, c4, -⟩ :=
      win1_shift hL (hokS.reg_ok t (Nat.le_of_lt htS)) cF dF hpF hcov.1
    obtain ⟨Yb, Yb', tb, -, -, d1, d2, d3, d4, -⟩ :=
      win1_shift hL (hokS.reg_ok (t + 1) htS) cB dB hpB hcov.2.1
    exact ⟨Y, Y', Yb, Yb', tf, tb, c1, c2, c3, c4, d1, d2, d3, d4⟩
  -- the singular components
  have hsgs := segsOK_sings hseg
  have wit : ∀ j (hj : j < g.dom.len) (s : Rew 1), b.sing[j]? = some s →
      ∃ (Z Z' : DiagN Cell0 Rew0) (w : List (Cone Rew0)) (fsw : List (Seg Rew0)) (n : Nat)
        (D' : List Emb),
        Diag.check (n := 1) sig Z = .ok () ∧ (ops sig 1).checkR w Z = .ok Z' ∧
        decR sig 1 Z w = some (g.singC ⟨j, hj⟩) ∧ shiftC u w = (show List (Cone Rew0) from s) ∧
        segsOf 0 n (show List (Cone Rew0) from s) = some fsw ∧ u < fsw.length ∧
        D[2 * j + 1]? = some (.win u (u + segsWidth ((fsw.drop u).take 1)) D') := by
    intro j hj s hs
    obtain ⟨hp', e₀, e₁, -, he₀, he₁, hpb⟩ := hS ⟨j, hj⟩
    have h0 : (g.sing ⟨j, hj⟩).val = 0 := by have := (g.sing ⟨j, hj⟩).isLt; omega
    rw [h0] at he₀
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at he₀
    subst he₀
    have hjs : j < b.sing.length := (List.getElem?_eq_some_iff.mp hs).1
    have hse : b.sing[j] = s := (List.getElem?_eq_some_iff.mp hs).2
    have hpj : segStart fs t + j < F.dom.len := by rw [← hP]; exact hp'
    have dW : decR sig 1 (sl.getD (2 * (segStart fs t + j) + 1) default) s =
        some (F.singC ⟨segStart fs t + j, hpj⟩) := by
      have := hsc (segStart fs t + j) hpj
      rw [flatSing_getD_cone _ hsgs ht hjs, hse] at this
      exact this
    obtain ⟨ts, hts, -, -, -, hsteps⟩ := checkCone_ok hcone
    have cW : (ops sig 1).checkR s (sl.getD (2 * (segStart fs t + j) + 1) default) = .ok ts := by
      obtain ⟨-, -, -, -, h5, -⟩ := checkCone_facts hcone hts
      exact h5 j s hs
    have hjA : segStart fs t + j < (show DiagN (Diag 1) (Rew 1) from A).cospans.length := by
      have := b.source.length; omega
    have cS : Diag.check (n := 1) sig (sl.getD (2 * (segStart fs t + j) + 1) default) = .ok () :=
      codOK_ops sig 1 _ _ _ (hokA.reg_ok _ (Nat.le_of_lt hjA)) (hokA.fwd_ok _ hjA)
    have e : F.singC ⟨(F.reg ⟨t, hlo⟩).val + j, hp'⟩ = F.singC ⟨segStart fs t + j, hpj⟩ := by
      congr 1; exact Fin.ext (by simp [hP])
    rw [e] at hpb
    have hjc : j < b.source.length := by
      obtain ⟨-, -, l1, -⟩ := checkCone_facts hcone hts; omega
    obtain ⟨Z, Z', w, fsw, -, c1, c2, c3, c4, c5, c6, -, -, -, D', hD'⟩ :=
      win1_shift hL cS cW dW hpb ((hcov.2.2 j s _ hs (List.getElem?_eq_getElem hjc)).1)
    refine ⟨Z, Z', w, fsw, _, D', c1, c2, c3, c4, c5, by omega, ?_⟩
    rw [he₁, hD']
  refine ⟨hc1, ?_, tgt, fun j hj s hs => ?_, sl, hsl, ?_, ?_⟩
  · rw [hE'] at hX
    obtain ⟨-, -, -, hNl, -⟩ := restrictZ_spec _ hX
    omega
  · obtain ⟨Z, Z', w, -, -, -, c1, c2, c3, c4, -⟩ := wit j hj s hs
    exact ⟨Z, Z', w, c1, c2, c3, c4⟩
  · intro j c s r' hc hs hr'
    obtain ⟨ts, hts, -⟩ := checkCone_ok hcone
    obtain ⟨-, -, -, l2, -, h6⟩ := checkCone_facts hcone hts
    have hj : j < b.source.length := (List.getElem?_eq_some_iff.mp hc).1
    exact (h6 j c s _ r' hc hs (List.getElem?_eq_getElem (by omega)) hr').2
  · intro j hj c hc
    obtain ⟨ts, hts, -⟩ := checkCone_ok hcone
    obtain ⟨-, -, l1, -⟩ := checkCone_facts hcone hts
    have hjc : j < b.source.length := (List.getElem?_eq_some_iff.mp hc).1
    have hce : b.source[j] = c := (List.getElem?_eq_some_iff.mp hc).2
    have hs : b.sing[j]? = some b.sing[j] := List.getElem?_eq_getElem (by omega)
    obtain ⟨-, -, -, fsw, n, D', -, -, -, -, hfsw, hun, hDj⟩ := wit j hj _ hs
    have hk := (hcov.2.2 j _ c hs hc).2 n fsw hfsw hun
    rw [hE'] at hX
    obtain ⟨-, -, -, -, -, hSd⟩ := restrictZ_one hX
    obtain ⟨hx, a, b', s', hss, -, ⟨eF, hpF⟩, ⟨eB, hpB⟩⟩ := hSd j hj
    rw [hDj] at hss
    simp only [Option.some.injEq, Emb.win.injEq] at hss
    obtain ⟨rfl, rfl, rfl⟩ := hss
    have hjA : segStart fs t + j < (show DiagN (Diag 1) (Rew 1) from A).cospans.length := by omega
    have hjD : segStart fs t + j < F.dom.len := by rw [hkA]; exact hjA
    have hAc : (show DiagN (Diag 1) (Rew 1) from A).cospans[segStart fs t + j] = c := by
      have e : (show DiagN (Diag 1) (Rew 1) from A).cospans[segStart fs t + j]? = b.source[j]? := by
        rw [← htake, List.getElem?_take_of_lt hjc,
          List.getElem?_drop]
      rw [hc, List.getElem?_eq_getElem hjA] at e
      exact Option.some.inj e
    have eF' : F.dom.fwd ⟨(F.reg ⟨t, hlo⟩).val + j, hx⟩ = F.dom.fwd ⟨segStart fs t + j, hjD⟩ := by
      congr 1; exact Fin.ext (by simp [hP])
    have eB' : F.dom.bwd ⟨(F.reg ⟨t, hlo⟩).val + j, hx⟩ = F.dom.bwd ⟨segStart fs t + j, hjD⟩ := by
      congr 1; exact Fin.ext (by simp [hP])
    rw [eF'] at hpF
    rw [eB'] at hpB
    have dF : decR sig 1 (sl.getD (2 * (segStart fs t + j)) default) c.fwd =
        some (F.dom.fwd ⟨segStart fs t + j, hjD⟩) := by
      have := hfwdA ⟨segStart fs t + j, hjD⟩; simp only at this; rw [hAc] at this; exact this
    have dB : decR sig 1 (sl.getD (2 * (segStart fs t + j + 1)) default) c.bwd =
        some (F.dom.bwd ⟨segStart fs t + j, hjD⟩) := by
      have := hbwdA ⟨segStart fs t + j, hjD⟩; simp only at this; rw [hAc] at this; exact this
    have cF := hokA.fwd_ok _ hjA
    have cB := hokA.bwd_ok _ hjA
    rw [hAc] at cF cB
    obtain ⟨X, X', cf, -, -, c1, c2, c3, c4, -⟩ :=
      win1_shift hL (hokA.reg_ok _ (Nat.le_of_lt hjA)) cF dF hpF hk.1
    obtain ⟨Xb, Xb', cb, fsb, slB, d1, d2, d3, d4, -, -, hslB, hXb, hwB, -⟩ :=
      win1_shift hL (hokA.reg_ok _ hjA) cB dB hpB hk.2
    exact ⟨X, X', Xb, Xb', cf, cb, c1, c2, c3, c4, d1, d2, d3, d4, slB, _, hslB, hXb, hwB⟩

theorem fwd_cast {L : Level} {A B : Zigzag L} (h : A = B) (i : Fin A.len) :
    A.fwd i = B.fwd (Fin.cast (congrArg Zigzag.len h) i) := by
  subst h; rfl

theorem bwd_cast {L : Level} {A B : Zigzag L} (h : A = B) (i : Fin A.len) :
    A.bwd i = B.bwd (Fin.cast (congrArg Zigzag.len h) i) := by
  subst h; rfl

/-- **The pullback of a decoded 2-rewrite at a point of one of its cones is not an identity**,
under coverage: an identity there would make the cone an identity body. -/
theorem cone_win_ne_id2 (hL : LabelLawful sig) {A S : Diag 2} {cones : Rew 2}
    (hA : (ops sig 2).checkD A = .ok ()) (hcR : (ops sig 2).checkR cones A = .ok S)
    {F : ZMap (LL sig 1)} (hF : decR sig 2 A cones = some F) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} {b : ConeBody (Rew 1)} (ht : fs[t]? = some (.cone b)) {u : Nat} {e0 e2 E' : Emb}
    {g : ZMap (LL sig 1)}
    (hp : pullbackZ (NbOps.iter (labLevel sig) 1) F
      (.win t (t + 1) [e0, .win u (u + 1) [.pt, .pt, .pt], e2]) = some (E', g))
    (hcov : Cov3 u b) : g ≠ ZMap.id g.dom := by
  intro hid
  obtain ⟨hc1, hW, ⟨Y, Y', Yb, Yb', tf, tb, y1, y2, y3, y4, y5, y6, y7, y8⟩, wit, sl0, hsl0, -, src⟩ :=
    pb2_parts hL hA hcR hF hfs ht hp hcov
  have hcd : g.cod = g.dom := congrArg ZMap.cod hid
  have hsc : ∀ j, g.singC j = (LL sig 1).id (g.dom.sing j) := by
    obtain ⟨dom, cod, sing, reg, singC, regC⟩ := g
    simp only [ZMap.id, ZMap.mk.injEq] at hid
    obtain ⟨_, _, _, _, h, _⟩ := hid
    intro j; rw [eq_of_heq h]
  have hd1 : g.dom.len = 1 := by rw [← hcd]; exact hc1
  have hb1 : b.source.length = 1 := by omega
  obtain ⟨sl1, fs', -, hfs', hseg, -⟩ := decRS_facts (n := 1) hcR hF
  rw [hfs] at hfs'
  obtain rfl := Option.some.inj hfs'
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  obtain ⟨hcone, -⟩ := (segsOK_at hseg t htl).2 b hft
  obtain ⟨hni, ts, hts, -, -, -, hch⟩ := checkCone_iff.mp hcone
  have hsl1 : b.sing.length = 1 := (Chain.lengths hch).1.trans hb1
  have inj1 := (sound_ops hL 1).injO
  have injM1 := (sound_ops hL 1).injM
  -- the singular witness is the identity
  have hs0 : b.sing[0]? = some b.sing[0] := List.getElem?_eq_getElem (by omega)
  obtain ⟨Z, Z', w, cZ, hw, dw, hsw⟩ := wit 0 (by omega) _ hs0
  have hw0 : w = [] := by
    obtain ⟨G, hG, -, hdZ, -⟩ := decR_sound hL 1 cZ hw
    rw [dw] at hG
    obtain rfl := Option.some.inj hG
    have hid0 := (sound_ops hL 1).decId _ _ cZ hdZ
    rw [hsc] at dw hid0
    exact injM1 _ _ _ _ _ _ cZ hw ((sound_ops hL 1).idOK _ cZ) dw hid0
  have hsg : b.sing = [[]] := by
    apply List.ext_getElem (by rw [hsl1]; rfl)
    intro i h1 h2
    obtain rfl : i = 0 := by simp at h2; omega
    have := hsw; rw [hw0] at this
    exact this.symm
  -- the source cospan is the target
  have hc0 : b.source[0]? = some b.source[0] := List.getElem?_eq_getElem (by omega)
  obtain ⟨X, X', Xb, Xb', cf, cb, x1, x2, x3, x4, x5, x6, x7, x8, -⟩ := src 0 (by omega) _ hc0
  have hF0 : g.cod.fwd ⟨0, by omega⟩ = g.dom.fwd ⟨0, by omega⟩ := fwd_cast hcd _
  have hB0 : g.cod.bwd ⟨0, by omega⟩ = g.dom.bwd ⟨0, by omega⟩ := bwd_cast hcd _
  rw [hF0] at y3
  rw [hB0] at y7
  have eF : cf = tf := by
    obtain ⟨G, hG, -, hdX, -⟩ := decR_sound hL 1 x1 x2
    obtain ⟨G', hG', -, hdY, -⟩ := decR_sound hL 1 y1 y2
    rw [x3] at hG; rw [y3] at hG'
    obtain rfl := Option.some.inj hG
    obtain rfl := Option.some.inj hG'
    have e := inj1 _ _ _ x1 y1 hdX hdY
    subst e
    exact injM1 _ _ _ _ _ _ x1 x2 y2 x3 y3
  have eB : cb = tb := by
    obtain ⟨G, hG, -, hdX, -⟩ := decR_sound hL 1 x5 x6
    obtain ⟨G', hG', -, hdY, -⟩ := decR_sound hL 1 y5 y6
    rw [x7] at hG; rw [y7] at hG'
    obtain rfl := Option.some.inj hG
    obtain rfl := Option.some.inj hG'
    have e := inj1 _ _ _ x5 y5 hdX hdY
    subst e
    exact injM1 _ _ _ _ _ _ x5 x6 y6 x7 y7
  have hsrc : b.source = [b.target] := by
    apply List.ext_getElem (by simp [hb1])
    intro i h1 h2
    obtain rfl : i = 0 := by simp at h2; omega
    show b.source[0] = b.target
    have e1 : b.source[0].fwd = b.target.fwd := x4.symm.trans (eF ▸ y4)
    have e2 : b.source[0].bwd = b.target.bwd := x8.symm.trans (eB ▸ y8)
    show (⟨b.source[0].fwd, b.source[0].bwd⟩ : Cospan (Rew 1)) = ⟨b.target.fwd, b.target.bwd⟩
    rw [e1, e2]
  have hidR : (ops sig 1).idR = ([] : List (Cone Rew0)) := rfl
  revert hni
  simp [isIdentityBody, isIdBody, hsrc, hsg, hidR]
  rfl

end Diagram.Typing
