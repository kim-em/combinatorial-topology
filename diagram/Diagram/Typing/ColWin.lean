module

public import Diagram.Typing.ConeWin2

/-!
# Diagram.Typing.ColWin — the parts of a column pullback, without coverage (K2, MergeCover)

`pb2_parts` (ConeWin2) reads the pullback of a decoded 2-rewrite at a point `[t, u]` of one of
its cones under `Cov3 u`, which says that `u` is the only active column. A general cone has
several active columns, so here the parts are read without any coverage hypothesis. Each part of
the pullback is the decoding of the *window* of the corresponding code: the cones of its
segments at the target window, out of the source window that starts at the segments' start
(`WinPart`, `winD`, `winC`).

* `win1_gen`: `win1_shift` without `KeepOutR`. The pullback of a decoded 1-rewrite along the
  target window `[c, c + m)` is the decoding of `winC fs c m` out of `winD x sl fs c m`, and the
  source embedding is the window `[segStart fs c, segStart fs c + W)`.
* `pb2_win`: the target legs and singular witnesses of the cone, at the column `u`, and its
  source legs at the source block of the witness at that height, are window parts of the
  pullback.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

section Win

variable {R : Type}

/-- The cones of the target window `[c, c + m)` of a segment list. -/
def winC (fs : List (Seg R)) (c m : Nat) : List (Cone R) := conesOf 0 ((fs.drop c).take m)

/-- The width of the target window `[c, c + m)` of a segment list in the source. -/
def winW (fs : List (Seg R)) (c m : Nat) : Nat := segsWidth ((fs.drop c).take m)

end Win

/-- The source window of the target window `[c, c + m)` of a segment list `fs` over the
1-diagram `x` with 0-slices `sl`. -/
def winD (x : DiagN Cell0 Rew0) (sl : List (Diag 0)) (fs : List (Seg Rew0)) (c m : Nat) :
    DiagN Cell0 Rew0 :=
  ⟨sl.getD (2 * segStart fs c) (instInhabitedDiag 0).default,
    (x.cospans.drop (segStart fs c)).take (winW fs c m)⟩

/-- **A window part**: `G` is the decoding of the cones of the 1-rewrite `r` (out of `x`) at the
target window `[c, c + m)`, out of the source window. -/
def WinPart (sig : Signature) (x : DiagN Cell0 Rew0) (r : List (Cone Rew0)) (c m : Nat)
    (G : ZMap (labLevel sig)) : Prop :=
  ∃ (fs : List (Seg Rew0)) (sl : List (Diag 0)) (X' : DiagN Cell0 Rew0),
    segsOf 0 x.cospans.length r = some fs ∧ c + m ≤ fs.length ∧
    slicesAux (ops sig 0) x.source x.cospans = .ok sl ∧
    Diag.check (n := 1) sig (winD x sl fs c m) = .ok () ∧
    (ops sig 1).checkR (winC fs c m) (winD x sl fs c m) = .ok X' ∧
    decR sig 1 (winD x sl fs c m) (winC fs c m) = some G ∧
    segStart fs c + winW fs c m ≤ x.cospans.length

/-- **A window of a decoded 1-rewrite** (`win1_shift` without keeps): the pullback along the
target window `[c, c + m)` is the decoding of the window's cones out of the source window, and
the source embedding is that window. -/
theorem win1_gen (hL : LabelLawful sig) {x y : DiagN Cell0 Rew0} {r : List (Cone Rew0)}
    (hx : Diag.check (n := 1) sig x = .ok ()) (hr : (ops sig 1).checkR r x = .ok y)
    {f : ZMap (labLevel sig)} (hf : decR sig 1 x r = some f) {c m : Nat} {ss : List Emb}
    {e' : Emb} {g : ZMap (labLevel sig)}
    (hp : pullbackZ (NbOps.base (labLevel sig)) f (.win c (c + m) ss) = some (e', g)) :
    WinPart sig x r c m g ∧ ∃ (fs : List (Seg Rew0)) (D' : List Emb),
      segsOf 0 x.cospans.length r = some fs ∧
      e' = .win (segStart fs c) (segStart fs c + winW fs c m) D' := by
  let _ := instInhabitedDiag 0
  obtain ⟨sl, fs, hsl, hfs, -, -, -, -, hlen, -, hreg, -⟩ := decR1_facts hr hf
  obtain ⟨hlo, hhi, -⟩ := pullbackZ_base hp
  have hcm : c + m ≤ fs.length := by omega
  have hW := decR1_win hL hx hr hf hfs hsl hcm hp
  have hw : segsWidth fs = x.cospans.length := by have := segsOf_width hfs; omega
  have hwin : segStart fs (c + m) = segStart fs c + segsWidth ((fs.drop c).take m) := by
    rw [segStart_add]
  have hle : segStart fs (c + m) ≤ segsWidth fs := by
    simp only [segStart]
    conv => rhs; rw [← List.take_append_drop (c + m) fs]
    rw [segsWidth_append]; omega
  have hPW : segStart fs c + segsWidth ((fs.drop c).take m) ≤ x.cospans.length := by omega
  have cW := checkD_win (fwdSound_ops sig 0) hx hsl hPW
  have hcW := checkR_win (o := ops sig 0) hr hsl hfs c m
  refine ⟨⟨fs, sl, _, hfs, hcm, hsl, cW, hcW, hW, hPW⟩, fs, ?_⟩
  obtain ⟨hlo', hhi', D, hE, -⟩ := pullbackZ_inv _ hp
  exact ⟨D, hfs, by rw [hE, hreg c hlo', hreg (c + m) hhi', hwin]; rfl⟩

/-- **The parts of the pullback of a decoded 2-rewrite at a point `[t, u]` of one of its cones
`b`**, without coverage. The target legs and the singular witnesses of `b` at the column `u`, and
the source legs of `b` at the source block of the witness at their height, are window parts of
the pullback. The regular witnesses of `b` are composites of its source legs and singular
witnesses. -/
theorem pb2_win (hL : LabelLawful sig) {A S : Diag 2} {cones : Rew 2}
    (hA : (ops sig 2).checkD A = .ok ()) (hcR : (ops sig 2).checkR cones A = .ok S)
    {F : ZMap (LL sig 1)} (hF : decR sig 2 A cones = some F) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} {b : ConeBody (Rew 1)} (ht : fs[t]? = some (.cone b)) {u : Nat} {e0 e2 E' : Emb}
    {g : ZMap (LL sig 1)}
    (hp : pullbackZ (NbOps.iter (labLevel sig) 1) F
      (.win t (t + 1) [e0, .win u (u + 1) [.pt, .pt, .pt], e2]) = some (E', g)) :
    ∃ (hc1 : g.cod.len = 1), g.dom.len = b.source.length ∧
      (∃ slS : List (Diag 1),
        slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from S).source
          (show DiagN (Diag 1) (Rew 1) from S).cospans = .ok slS ∧
        WinPart sig (slS.getD (2 * t) (instInhabitedDiag 1).default)
          (show List (Cone Rew0) from b.target.fwd) u 1 (g.cod.fwd ⟨0, by omega⟩) ∧
        WinPart sig (slS.getD (2 * (t + 1)) (instInhabitedDiag 1).default)
          (show List (Cone Rew0) from b.target.bwd) u 1 (g.cod.bwd ⟨0, by omega⟩)) ∧
      ∃ (sl : List (Diag 1)),
        slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from A).source
          (show DiagN (Diag 1) (Rew 1) from A).cospans = .ok sl ∧
        (∀ j (hj : j < g.dom.len) (s : Rew 1), b.sing[j]? = some s →
          WinPart sig (sl.getD (2 * (segStart fs t + j) + 1) (instInhabitedDiag 1).default)
            (show List (Cone Rew0) from s) u 1 (g.singC ⟨j, hj⟩)) ∧
        (∀ j (c : Cospan (Rew 1)) (s r r' : Rew 1), b.source[j]? = some c → b.sing[j]? = some s →
          b.reg[j]? = some r → b.reg[j + 1]? = some r' →
          (ops sig 1).comp (sl.getD (2 * (segStart fs t + j)) (instInhabitedDiag 1).default)
            c.fwd s = .ok r ∧
          (ops sig 1).comp (sl.getD (2 * (segStart fs t + j + 1)) (instInhabitedDiag 1).default)
            c.bwd s = .ok r') ∧
        (∀ j (hj : j < g.dom.len) (c : Cospan (Rew 1)) (s : Rew 1), b.source[j]? = some c →
          b.sing[j]? = some s → ∀ fsw : List (Seg Rew0),
          segsOf 0 (show DiagN Cell0 Rew0 from
            sl.getD (2 * (segStart fs t + j) + 1) (instInhabitedDiag 1).default).cospans.length
            (show List (Cone Rew0) from s) = some fsw →
          WinPart sig (sl.getD (2 * (segStart fs t + j)) (instInhabitedDiag 1).default)
            (show List (Cone Rew0) from c.fwd) (segStart fsw u) (winW fsw u 1)
            (g.dom.fwd ⟨j, hj⟩) ∧
          WinPart sig (sl.getD (2 * (segStart fs t + j + 1)) (instInhabitedDiag 1).default)
            (show List (Cone Rew0) from c.bwd) (segStart fsw u) (winW fsw u 1)
            (g.dom.bwd ⟨j, hj⟩)) := by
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
  have tgt : WinPart sig (slS.getD (2 * t) default)
        (show List (Cone Rew0) from b.target.fwd) u 1 (g.cod.fwd ⟨0, by omega⟩) ∧
      WinPart sig (slS.getD (2 * (t + 1)) default)
        (show List (Cone Rew0) from b.target.bwd) u 1 (g.cod.bwd ⟨0, by omega⟩) := by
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
    exact ⟨(win1_gen hL (hokS.reg_ok t (Nat.le_of_lt htS)) cF dF hpF).1,
      (win1_gen hL (hokS.reg_ok (t + 1) htS) cB dB hpB).1⟩
  -- the singular components
  have hsgs := segsOK_sings hseg
  have wit : ∀ j (hj : j < g.dom.len) (s : Rew 1), b.sing[j]? = some s →
      WinPart sig (sl.getD (2 * (segStart fs t + j) + 1) default)
          (show List (Cone Rew0) from s) u 1 (g.singC ⟨j, hj⟩) ∧
      ∃ (fsw : List (Seg Rew0)) (D' : List Emb),
        segsOf 0 (show DiagN Cell0 Rew0 from
          sl.getD (2 * (segStart fs t + j) + 1) default).cospans.length
          (show List (Cone Rew0) from s) = some fsw ∧
        D[2 * j + 1]? = some (.win (segStart fsw u) (segStart fsw u + winW fsw u 1) D') := by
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
    have hjc : j < b.source.length := by
      obtain ⟨-, -, l1, -⟩ := checkCone_facts hcone hts; omega
    have hjA : segStart fs t + j < (show DiagN (Diag 1) (Rew 1) from A).cospans.length := by
      omega
    have cS : Diag.check (n := 1) sig (sl.getD (2 * (segStart fs t + j) + 1) default) = .ok () :=
      codOK_ops sig 1 _ _ _ (hokA.reg_ok _ (Nat.le_of_lt hjA)) (hokA.fwd_ok _ hjA)
    have e : F.singC ⟨(F.reg ⟨t, hlo⟩).val + j, hp'⟩ = F.singC ⟨segStart fs t + j, hpj⟩ := by
      congr 1; exact Fin.ext (by simp [hP])
    rw [e] at hpb
    obtain ⟨w1, fsw, D', hfsw, hD'⟩ := win1_gen hL cS cW dW hpb
    exact ⟨w1, fsw, D', hfsw, by rw [he₁, hD']⟩
  refine ⟨hc1, ?_, ⟨slS, hslS, tgt⟩, sl, hsl, fun j hj s hs => (wit j hj s hs).1, ?_, ?_⟩
  · rw [hE'] at hX
    obtain ⟨-, -, -, hNl, -⟩ := restrictZ_spec _ hX
    omega
  · intro j c s r r' hc hs hr hr'
    obtain ⟨ts, hts, -⟩ := checkCone_ok hcone
    obtain ⟨-, -, -, -, -, h6⟩ := checkCone_facts hcone hts
    exact h6 j c s r r' hc hs hr hr'
  · intro j hj c s hc hs fsw hfsw
    obtain ⟨ts, hts, -⟩ := checkCone_ok hcone
    obtain ⟨-, -, l1, -⟩ := checkCone_facts hcone hts
    have hjc : j < b.source.length := (List.getElem?_eq_some_iff.mp hc).1
    have hce : b.source[j] = c := (List.getElem?_eq_some_iff.mp hc).2
    obtain ⟨-, fsw', D', hfsw', hDj⟩ := wit j hj s hs
    rw [hfsw] at hfsw'
    obtain rfl := Option.some.inj hfsw'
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
    exact ⟨(win1_gen hL (hokA.reg_ok _ (Nat.le_of_lt hjA)) cF dF hpF).1,
      (win1_gen hL (hokA.reg_ok _ hjA) cB dB hpB).1⟩

end Diagram.Typing
