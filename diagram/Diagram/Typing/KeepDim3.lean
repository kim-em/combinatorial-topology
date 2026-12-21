module

public import Diagram.Typing.ConeAtomic3

/-!
# Diagram.Typing.KeepDim3 — the two legs of a cospan of a typed 3-diagram, height by height

Let `c` be a cospan of a checked, locally typed 3-diagram, and `t` a height of its singular
2-slice. Each leg has a segment at `t`, a `keep` or a cone.

* **Two cones** at `t` have the same target, the singular slice's height `t`
  (`cone_cone_target`).
* **A keep opposite a cone** is possible. A pure contraction against an identity is a typed
  homotopy (`Tests/Typing/HalfInterchanger.lean`). The column of the keep is then passive:
  every point `[sⱼ, sₜ, …]` is labelled by a generator of dimension at most 2
  (`keep_dim3`). The decoded leg is an identity at the kept height (`keep_singC`), so the
  singular slice's height `t` is a height of the regular slice, which is typed in dimension 2
  (`refSide_dim`).

So a cone whose target carries a 3-cell has a cone opposite it at the same height, with the
same target.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-! ## Points of a typed diagram -/

/-- A point at which `labD` is defined is in range. -/
theorem le_of_labD {P : CheckedPres} : ∀ (n : Nat) (X : (LL P.sig n).Obj) (p : List Height)
    {c : Cell0}, labD P.sig n X p = some c → (PtOps.iter (labLevel P.sig) n).le X p p
  | 0, _, [], _, _ => by simp [PtOps.iter, PtOps.base]
  | 0, _, _ :: _, _, h => by simp [labD] at h
  | _ + 1, _, [], _, h => by simp [labD] at h
  | n + 1, X, .regular i :: q, c, h => by
    simp only [labD] at h
    split at h
    · rename_i hi
      exact (le_reg_iff (P := P) X i q).mpr ⟨hi, le_of_labD n _ q h⟩
    · cases h
  | n + 1, X, .singular j :: q, c, h => by
    simp only [labD] at h
    split at h
    · rename_i hj
      exact (le_sing_iff (P := P) X j q).mpr ⟨hj, le_of_labD n _ q h⟩
    · cases h

/-- **Points of a typed diagram are labelled in dimension at most its own.** -/
theorem lab_dim_le {P : CheckedPres} {n : Nat} {X : (LL P.sig n).Obj} (hT : LocalTypedD P n X)
    {p : List Height} {c : Cell0} (h : labD P.sig n X p = some c) : c.gen.dim ≤ n := by
  obtain ⟨c', hc', -, G, hG, -⟩ := (pointTypedD_iff P n X p).mp (hT p (le_of_labD n X p h))
  rw [h] at hc'
  obtain rfl := Option.some.inj hc'
  exact refSide_dim hG

/-! ## Target heights of cones -/

section Excess

variable {R : Type}

/-- The excess of a list of cones: the sum of their source lengths less one each. A cone with
no source heights counts `-1`. -/
def coneExcess (ks : List (Cone R)) : Int :=
  (ks.map fun k => (k.body.source.length : Int) - 1).sum

theorem segStart_excess : ∀ (p : Nat) (fs : List (Seg R)) (t : Nat), t ≤ fs.length →
    (segStart fs t : Int) = t + coneExcess ((conesOf p fs).take (nCones (fs.take t)))
  | _, [], t, h => by
    obtain rfl : t = 0 := by simpa using h
    simp [segStart, segsWidth, coneExcess, nCones]
  | _, _ :: _, 0, _ => by simp [segStart, segsWidth, coneExcess, nCones]
  | p, .keep :: fs, t + 1, h => by
    have ih := segStart_excess (p + 1) fs t (by simpa using h)
    rw [show conesOf p (.keep :: fs) = conesOf (p + 1) fs from rfl]
    simp only [segStart, List.take_succ_cons, segsWidth, Seg.width, nCones] at ih ⊢
    push_cast
    omega
  | p, .cone b :: fs, t + 1, h => by
    have ih := segStart_excess (p + b.source.length) fs t (by simpa using h)
    rw [show conesOf p (.cone b :: fs) = ⟨p, b⟩ :: conesOf (p + b.source.length) fs from rfl]
    simp only [segStart, List.take_succ_cons, segsWidth, Seg.width, nCones] at ih ⊢
    simp only [coneExcess, List.map_cons, List.sum_cons] at ih ⊢
    push_cast
    omega

/-- **The target height of the `q`-th cone** is its index less the excess of the cones before
it: the segment position of the cone. -/
theorem tgtHt_conesOf {fs : List (Seg R)} {q : Nat} {k : Cone R}
    (h : (conesOf 0 fs)[q]? = some k) :
    ∃ t, ∃ ht : t < fs.length, fs[t] = .cone k.body ∧
      (k.index : Int) - coneExcess ((conesOf 0 fs).take q) = t := by
  obtain ⟨t, ht, h1, h2, h3⟩ := (conesOf_getElem? 0 fs q k).mp h
  refine ⟨t, ht, h1, ?_⟩
  have := segStart_excess 0 fs t (Nat.le_of_lt ht)
  rw [h3] at this
  rw [h2, Nat.zero_add]
  omega

end Excess

/-! ## A decoded leg at a kept height -/

section Seg

variable {R : Type}

theorem flatSing_getD_keep (idR : R) {fs : List (Seg R)}
    (hl : ∀ s ∈ fs, (s.sings idR).length = s.width) {t : Nat}
    (ht : fs[t]? = some (.keep : Seg R)) (d : R) :
    (flatSing idR fs).getD (segStart fs t) d = idR := by
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  have := flatSing_at idR fs hl t 0 htl (by rw [hft]; exact Nat.one_pos)
  rw [Nat.add_zero, hft] at this
  rw [List.getD_eq_getElem?_getD, this]
  rfl

end Seg

/-- **A decoded 2-rewrite at a kept height** is an identity: the source height
`segStart fs t` goes to `t`, and its singular component is the identity. -/
theorem keep_singC (hL : LabelLawful sig) {r s : Diag 2} {cones : Rew 2}
    (hr : (ops sig 2).checkD r = .ok ()) (hc : (ops sig 2).checkR cones r = .ok s)
    {f : ZMap (LL sig 1)} (hf : decR sig 2 r cones = some f) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from r).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} (ht : fs[t]? = some .keep) :
    ∃ hj : segStart fs t < f.dom.len, (f.sing ⟨segStart fs t, hj⟩).val = t ∧
      f.singC ⟨segStart fs t, hj⟩ = (LL sig 1).id (f.dom.sing ⟨segStart fs t, hj⟩) := by
  let _ := instInhabitedDiag 1
  obtain ⟨sl, fs', hsl, hfs', hseg, -, hdr, -, -, hw, -, hsing, hsc, -⟩ :=
    decRS_facts (n := 1) hc hf
  rw [hfs] at hfs'
  obtain rfl := Option.some.inj hfs'
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  have hj : segStart fs t < f.dom.len := by
    rw [← hw]
    have e := segStart_succ fs t htl
    have : segStart fs (t + 1) ≤ segsWidth fs := by
      unfold segStart
      have := List.take_append_drop (t + 1) fs
      conv => rhs; rw [← this]
      rw [segsWidth_append]; omega
    rw [hft] at e
    simp only [Seg.width] at e
    omega
  refine ⟨hj, ?_, ?_⟩
  · have := hsing t 0 htl (by rw [hft]; exact Nat.one_pos) (by simpa using hj)
    simpa using this
  · have h1 := hsc (segStart fs t) hj
    rw [flatSing_getD_keep _ (segsOK_sings hseg) ht] at h1
    obtain ⟨sl', hsl', -, -, hsingX, -⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
      (dO := (dec sig 1).1) (dM := (dec sig 1).2)
      (d := (show DiagN (Diag 1) (Rew 1) from r)) hdr
    rw [hsl] at hsl'
    obtain rfl := Except.ok.inj hsl'
    obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hr
    rw [hsl] at hsl''
    obtain rfl := Except.ok.inj hsl''
    have hjc : segStart fs t < (show DiagN (Diag 1) (Rew 1) from r).cospans.length := by
      have := (decZ_some (o := ops sig 1) (L := LL sig 1) (dO := (dec sig 1).1)
        (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from r)) hdr)
      obtain ⟨_, -, hk, -⟩ := this
      rw [← hk]; exact hj
    have cS := codOK_ops sig 1 _ _ _ (hok.reg_ok _ (Nat.le_of_lt hjc)) (hok.fwd_ok _ hjc)
    have hid := (sound_ops hL 1).decId _ _ cS (hsingX ⟨segStart fs t, hj⟩)
    exact Option.some.inj (h1.symm.trans hid)

/-- At a height where a decoded leg is an identity, the target's singular slice is the
source's. -/
theorem cod_sing_of_id {f : ZMap (LL sig 1)} (hf : (LL sig 2).MorOK f) {j : Fin f.dom.len}
    (h : f.singC j = (LL sig 1).id (f.dom.sing j)) : f.cod.sing (f.sing j) = f.dom.sing j := by
  have := hf.singC_tgt j
  rw [h] at this
  exact this.symm

variable {P : CheckedPres}

/-- **The column of a kept height is passive.** Let `F` be a decoded 2-rewrite into the
singular slice `W`, out of a typed regular slice, kept at height `t`. Then every point of `W`
at `[sₜ, …]` is labelled in dimension at most 2. -/
theorem keep_col_dim (hL : LabelLawful P.sig) {r s : Diag 2} {cones : Rew 2}
    (hr : (ops P.sig 2).checkD r = .ok ()) (hc : (ops P.sig 2).checkR cones r = .ok s)
    {f : ZMap (LL P.sig 1)} (hf : decR P.sig 2 r cones = some f) (hfo : (LL P.sig 2).MorOK f)
    (hT : LocalTypedD P 2 f.dom) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from r).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} (ht : fs[t]? = some .keep) (q : List Height) {c : Cell0}
    (hl : labD P.sig 2 f.cod (.singular t :: q) = some c) : c.gen.dim ≤ 2 := by
  obtain ⟨hj, hsj, hid⟩ := keep_singC hL hr hc hf hfs ht
  have e := cod_sing_of_id hfo hid
  have ht' : t < f.cod.len := by rw [← hsj]; exact (f.sing _).isLt
  have hfin : f.sing ⟨segStart fs t, hj⟩ = ⟨t, ht'⟩ := Fin.ext hsj
  rw [hfin] at e
  rw [labD_sing' (P := P) f.cod ⟨t, ht'⟩, e, ← labD_sing' (P := P) f.dom] at hl
  exact lab_dim_le hT hl

/-- **A keep opposite a cone leaves a passive column.** In a checked, locally typed 3-diagram,
if a leg of cospan `j` keeps height `t` of the singular slice, every point `[sⱼ, sₜ, …]` is
labelled by a generator of dimension at most 2. In particular the other leg's cone at `t`, if
any, carries no 3-cell. -/
theorem keep_dim3 (hL : LabelLawful P.sig) (hN : ConesNondeg P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) {D : (LL P.sig 3).Obj}
    (hD : decD P.sig 3 d = some D) {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl)
    {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c) (b : Bool)
    {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from if b then c.bwd else c.fwd) = some fs)
    {t : Nat} (hkt : fs[t]? = some .keep) (q : List Height) {g : Cell0}
    (hl : labD P.sig 3 D (.singular j :: .singular t :: q) = some g) : g.gen.dim ≤ 2 := by
  let _ := instInhabitedDiag 2
  obtain ⟨D', hD', hDok⟩ := decD_sound hL 3 hd
  rw [hD] at hD'
  obtain rfl := Option.some.inj hD'
  have hT := (localTyped_iff_D P 3 hD).mp ht
  obtain ⟨sl', hsl', hkD, -, -, hfwd, hbwd⟩ := decZ_some (o := ops P.sig 2)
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
  have hlS : labD P.sig 2 (D.sing ⟨j, hj⟩) (.singular t :: q) = some g := by
    rw [← labD_sing' (P := P) D ⟨j, hj⟩]; exact hl
  cases b with
  | false =>
    have hfA : (ops P.sig 2).checkR c.fwd (sl.getD (2 * j) default) =
        .ok (sl.getD (2 * j + 1) default) := by
      have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
    have dA : decR P.sig 2 (sl.getD (2 * j) default) c.fwd = some (D.fwd ⟨j, hj⟩) := by
      have := hfwd ⟨j, hj⟩; simp only at this; rw [hcj] at this; exact this
    have hTd : LocalTypedD P 2 (D.fwd ⟨j, hj⟩).dom := by
      have e : (D.fwd ⟨j, hj⟩).dom = D.reg (Fin.castSucc ⟨j, hj⟩) := hDok.fwd_src ⟨j, hj⟩
      rw [e]; exact localTypedD_reg hN hT _
    have e' : (D.fwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hDok.fwd_tgt ⟨j, hj⟩
    rw [← e'] at hlS
    exact keep_col_dim hL (hok.reg_ok j (Nat.le_of_lt hjl)) hfA dA (hDok.fwd_ok _) hTd hfs hkt q
      hlS
  | true =>
    have hfB : (ops P.sig 2).checkR c.bwd (sl.getD (2 * (j + 1)) default) =
        .ok (sl.getD (2 * j + 1) default) := by
      have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
    have dB : decR P.sig 2 (sl.getD (2 * (j + 1)) default) c.bwd = some (D.bwd ⟨j, hj⟩) := by
      have := hbwd ⟨j, hj⟩; simp only at this; rw [hcj] at this; exact this
    have hTd : LocalTypedD P 2 (D.bwd ⟨j, hj⟩).dom := by
      have e : (D.bwd ⟨j, hj⟩).dom = D.reg (Fin.succ ⟨j, hj⟩) := hDok.bwd_src ⟨j, hj⟩
      rw [e]; exact localTypedD_reg hN hT _
    have e' : (D.bwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hDok.bwd_tgt ⟨j, hj⟩
    rw [← e'] at hlS
    exact keep_col_dim hL (hok.reg_ok (j + 1) hjl) hfB dB (hDok.bwd_ok _) hTd hfs hkt q hlS

/-- **Two cones at one height have the same target**, the singular slice's height. -/
theorem cone_cone_target {D' : Type} {R : Type} [Inhabited D'] {o : LevelOps D' R}
    {slA slB : List D'} {dA dB : List (Cospan R)} {fsA fsB : List (Seg R)} {E : List (Cospan R)}
    (hA : SegsOK o slA dA 0 fsA E) (hB : SegsOK o slB dB 0 fsB E) {t : Nat}
    {bA bB : ConeBody R} (htA : fsA[t]? = some (.cone bA)) (htB : fsB[t]? = some (.cone bB)) :
    bA.target = bB.target := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp htA
  obtain ⟨h1', h2'⟩ := List.getElem?_eq_some_iff.mp htB
  have eA := ((segsOK_at hA t h1).2 bA h2).2.1
  have eB := ((segsOK_at hB t h1').2 bB h2').2.1
  rw [eA] at eB
  exact Option.some.inj eB

/-- **The partner of a cone, by target height.** Let two checked legs `rA`, `rB` have the same
codomain cospans `E`, and let `k` be the `q`-th cone of `rA`, at target height `t`. Either `rB`
has a cone at the same target height with the same target, or `rB` keeps `t` and none of its
cones has target height `t`. -/
theorem partner_pos {D' R : Type} [Inhabited D'] {o : LevelOps D' R} {slA slB : List D'}
    {dA dB E : List (Cospan R)} {rA rB : List (Cone R)} {nA nB : Nat} {fsA fsB : List (Seg R)}
    (hfA : segsOf 0 nA rA = some fsA) (hfB : segsOf 0 nB rB = some fsB)
    (hA : SegsOK o slA dA 0 fsA E) (hB : SegsOK o slB dB 0 fsB E) {q : Nat} {k : Cone R}
    (hk : rA[q]? = some k) :
    ∃ t, ∃ ht : t < fsA.length, fsA[t] = .cone k.body ∧
      (k.index : Int) - coneExcess (rA.take q) = t ∧
      ((∃ q' k', rB[q']? = some k' ∧ k'.body.target = k.body.target ∧
          (k'.index : Int) - coneExcess (rB.take q') = t) ∨
        (fsB[t]? = some .keep ∧
          ∀ q' k', rB[q']? = some k' → (k'.index : Int) - coneExcess (rB.take q') ≠ t)) := by
  rw [← conesOf_segsOf hfA] at hk ⊢
  rw [← conesOf_segsOf hfB]
  obtain ⟨t, ht, h1, h2⟩ := tgtHt_conesOf hk
  refine ⟨t, ht, h1, h2, ?_⟩
  have hlen : fsB.length = fsA.length := by rw [← hA.length, ← hB.length]
  have htB : t < fsB.length := by omega
  rcases hB' : fsB[t] with _ | bB
  · refine Or.inr ⟨by rw [List.getElem?_eq_getElem htB, hB'], fun q' k' hk' => ?_⟩
    obtain ⟨t', ht', h1', h2'⟩ := tgtHt_conesOf hk'
    rw [h2']
    intro e
    obtain rfl : t' = t := by omega
    rw [hB'] at h1'
    cases h1'
  · left
    have hq' : (conesOf 0 fsB)[nCones (fsB.take t)]? = some ⟨0 + segStart fsB t, bB⟩ :=
      (conesOf_getElem? 0 fsB _ _).mpr ⟨t, htB, hB', rfl, rfl⟩
    have e := segStart_excess 0 fsB t (Nat.le_of_lt htB)
    refine ⟨_, _, hq', ?_, by simp only [Nat.zero_add]; omega⟩
    exact cone_cone_target hB hA (by rw [List.getElem?_eq_getElem htB, hB'])
      (by rw [List.getElem?_eq_getElem ht, h1])

variable {P : CheckedPres} in
/-- **Partners of cones of typed 3-diagrams, by target height.** Let `k` be the `q`-th cone of
a leg of cospan `j` of a checked, locally typed 3-diagram, at target height `t`. Either the
other leg has a cone at target height `t` with the same target, or no cone of the other leg
has target height `t`, and every point `[sⱼ, sₜ, …]` is labelled in dimension at most 2. -/
theorem partner3 (hL : LabelLawful P.sig) (hN : ConesNondeg P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c) (b : Bool) {q : Nat}
    {k : Cone (Rew 1)}
    (hk : (show List (Cone (Rew 1)) from if b then c.bwd else c.fwd)[q]? = some k) :
    ∃ t : Nat, (k.index : Int) -
        coneExcess ((show List (Cone (Rew 1)) from if b then c.bwd else c.fwd).take q) = t ∧
      ((∃ q' k', (show List (Cone (Rew 1)) from if b then c.fwd else c.bwd)[q']? = some k' ∧
          k'.body.target = k.body.target ∧ (k'.index : Int) -
            coneExcess ((show List (Cone (Rew 1)) from if b then c.fwd else c.bwd).take q') = t) ∨
        ((∀ q' k', (show List (Cone (Rew 1)) from if b then c.fwd else c.bwd)[q']? = some k' →
            (k'.index : Int) -
              coneExcess ((show List (Cone (Rew 1)) from if b then c.fwd else c.bwd).take q') ≠ t) ∧
          ∀ D, decD P.sig 3 d = some D → ∀ (p : List Height) (g : Cell0),
            labD P.sig 3 D (.singular j :: .singular t :: p) = some g → g.gen.dim ≤ 2)) := by
  let _ := instInhabitedDiag 2
  obtain ⟨sl, hsl, hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  have hsl' : d.slices P.sig = .ok sl := hsl
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hfA : (ops P.sig 2).checkR c.fwd (sl.getD (2 * j) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
  have hfB : (ops P.sig 2).checkR c.bwd (sl.getD (2 * (j + 1)) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
  obtain ⟨slA, fsA, -, hfsA, hsA, -⟩ := checkR_segsOK hfA
  obtain ⟨slB, fsB, -, hfsB, hsB, -⟩ := checkR_segsOK hfB
  cases b with
  | false =>
    obtain ⟨t, -, -, h2, hp⟩ := partner_pos hfsA hfsB hsA hsB hk
    refine ⟨t, h2, hp.imp id fun ⟨hkt, hne⟩ => ⟨hne, fun D hD p g hl => ?_⟩⟩
    exact keep_dim3 hL hN hd ht hD hsl' hc true hfsB hkt p hl
  | true =>
    obtain ⟨t, -, -, h2, hp⟩ := partner_pos hfsB hfsA hsB hsA hk
    refine ⟨t, h2, hp.imp id fun ⟨hkt, hne⟩ => ⟨hne, fun D hD p g hl => ?_⟩⟩
    exact keep_dim3 hL hN hd ht hD hsl' hc false hfsA hkt p hl

end Diagram.Typing
