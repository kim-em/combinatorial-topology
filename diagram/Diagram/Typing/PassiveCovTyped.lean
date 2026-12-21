module

public import Diagram.Typing.ColCov
public import Diagram.Typing.Lawful

/-!
# Diagram.Typing.PassiveCovTyped — passive columns of typed 3-diagrams (`PassiveCov`)

`passiveCov_of_typed`: in a checked, locally typed, unit-free 3-diagram over a lawful presentation
with normal cones, `PassiveCov` holds. It is `colCov` with its two hypotheses discharged by
typing.

* **Wires** (`wire_dim`): outside the column `u`, the target legs of the cone keep the height,
  so its cell is a cell of the regular slice `[sⱼ, rₜ, …]`, labelled in dimension at most 1
  (`lab_sing_reg_dim'`).
* **Legs raise 2-cells** (`cone_tgt2`): the source cospans of the cone are cospans of a regular
  slice of `d`, a typed unit-free 2-code, whose cones are atomic cones of 2-cells
  (`cone_atomic_lawful`). A backward cone has the target of the forward cone at the same index,
  since the atomic cone is checked.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

/-- A checked one-cone rewrite starting at height 0 puts the cone's target at height 0. -/
theorem checkR_cone0 {D R : Type} [Inhabited D] {o : LevelOps D R} {b : ConeBody R}
    {d d' : DiagN D R} (h : (succOps o).checkR [⟨0, b⟩] d = .ok d') :
    d'.cospans[0]? = some b.target := by
  obtain ⟨sl, segs, -, hsegs, hseg, -⟩ := checkR_segsOK h
  simp only [segsOf] at hsegs
  split at hsegs
  · obtain ⟨s', -, rfl⟩ := Option.map_eq_some_iff.mp hsegs
    exact ((segsOK_at hseg 0 (by simp)).2 b (by simp)).2.1
  · cases hsegs

variable {P : CheckedPres}

/-- **Regular slices of a checked, locally typed code are typed.** -/
theorem localTyped_regSlice (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat}
    {d : Diag (n + 1)} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P (n + 1) d)
    {sl : List (Diag n)} (hsl : d.slices P.sig = .ok sl) {i : Nat}
    (hi : i ≤ (show DiagN (Diag n) (Rew n) from d).cospans.length) :
    LocalTyped P n (sl.getD (2 * i) (instInhabitedDiag n).default) := by
  let _ := instInhabitedDiag n
  obtain ⟨D, hD, -⟩ := decD_sound hL (n + 1) hd
  have hT := (localTyped_iff_D P _ hD).mp ht
  obtain ⟨sl', hsl', hk, hreg, -⟩ := decZ_some (o := ops P.sig n) (L := LL P.sig n)
    (dO := (dec P.sig n).1) (dM := (dec P.sig n).2)
    (d := (show DiagN (Diag n) (Rew n) from d)) hD
  change slicesAux (ops P.sig n) _ _ = _ at hsl
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hi' : i < D.len + 1 := by rw [hk]; omega
  exact (localTyped_iff_D P n (hreg ⟨i, hi'⟩)).mpr (localTypedD_reg hN hT _)

/-- **The cones of the legs of a typed unit-free 2-code make 2-cells**: each target cospan's
forward leg is an incidence into a generator of dimension 2. -/
theorem cone_tgt2 (hL : LabelLawful P.sig) (hC : ConesNormal P) {A : Diag 2}
    (hA : A.check P.sig = .ok ()) (ht : LocalTyped P 2 A) {sl : List (Diag 1)}
    (hsl : A.slices P.sig = .ok sl)
    (hU : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    {i : Nat} {c : Cospan (Rew 1)} (hc : A.cospans[i]? = some c) :
    ∀ κ, κ ∈ (show List (Cone Rew0) from c.fwd) ∨ κ ∈ (show List (Cone Rew0) from c.bwd) →
      ∃ x g l, κ.body.target.fwd = .step x g l ∧ 2 ≤ g.gen.dim := by
  let _ := instInhabitedDiag 1
  have fwd : ∀ (q : Nat) (k : Cone Rew0), (show List (Cone Rew0) from c.fwd)[q]? = some k →
      (∃ (x g : Cell0) (l : Option FrameLabel), k.body.target.fwd = .step x g l ∧
        2 ≤ g.gen.dim) ∧
      ∀ kb : Cone Rew0, (show List (Cone Rew0) from c.bwd)[q]? = some kb → kb.body.target = k.body.target := by
    intro q k hk
    obtain ⟨x, g, l, a, kb, hst, ha, hkb, -, hacs⟩ := cone_atomic_lawful hL hC hA ht hsl hU hc hk
    refine ⟨⟨x, g, l, hst, by rw [coneOf_dim ha]⟩, fun kb' hkb' => ?_⟩
    rw [hkb] at hkb'
    obtain rfl := Option.some.inj hkb'
    have hach := coneOf_check ha
    obtain ⟨sla, -, hoka⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hach
    have hl : 0 < (show DiagN (Diag 1) (Rew 1) from a).cospans.length := by
      rw [show (show DiagN (Diag 1) (Rew 1) from a).cospans = _ from hacs]; simp
    have f0 := hoka.fwd_ok 0 hl
    have b0 := hoka.bwd_ok 0 hl
    simp only [show (show DiagN (Diag 1) (Rew 1) from a).cospans = _ from hacs,
      List.getElem_cons_zero] at f0 b0
    have e1 := checkR_cone0 (o := ops P.sig 0) f0
    have e2 := checkR_cone0 (o := ops P.sig 0) b0
    rw [e1] at e2
    exact (Option.some.inj e2).symm
  intro κ hκ
  rcases hκ with hκ | hκ
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hκ
    exact (fwd q κ hq).1
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hκ
    have hlen := cone_count_lawful hL hC hA ht hsl hU hc
    have hql : q < (show List (Cone Rew0) from c.fwd).length := by
      have := (List.getElem?_eq_some_iff.mp hq).1; omega
    obtain ⟨⟨x, g, l, hst, h2⟩, ht'⟩ := fwd q _ (List.getElem?_eq_getElem hql)
    exact ⟨x, g, l, by rw [ht' κ hq]; exact hst, h2⟩

theorem getElem?_getD {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) :
    l[i]? = some (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **One leg**: a cone of a leg of a cospan of a typed 3-code, kept outside `u` by its target
legs, is covered by `u`. -/
theorem pcov_leg (hL : LabelLawful P.sig) (hC : ConesNormal P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d)
    {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {j iA : Nat}
    (hj : j < (show DiagN (Diag 2) (Rew 2) from d).cospans.length)
    (hiA : iA ≤ (show DiagN (Diag 2) (Rew 2) from d).cospans.length) {leg : Rew 2}
    (hleg : (ops P.sig 2).checkR leg (sl.getD (2 * iA) (instInhabitedDiag 2).default) =
      .ok (sl.getD (2 * j + 1) (instInhabitedDiag 2).default))
    {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (2 * iA) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from leg) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body)) {u : Nat}
    (hkf : KeepOutR u 1 (show List (Cone Rew0) from body.target.fwd))
    (hkb : KeepOutR u 1 (show List (Cone Rew0) from body.target.bwd)) : Cov3 u body := by
  let _ := instInhabitedDiag 2
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  have hN := conesNondeg_of_lawful hL
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  have e : sl' = sl := Except.ok.inj (hsl'.symm.trans hsl)
  subst e
  have hlen : sl'.length = 2 * (show DiagN (Diag 2) (Rew 2) from d).cospans.length + 1 :=
    (slicesAux_spec hsl').1
  have hAc : (ops P.sig 2).checkD (sl'.getD (2 * iA) default) = .ok () := hok.reg_ok iA hiA
  have hAt : LocalTyped P 2 (sl'.getD (2 * iA) default) := localTyped_regSlice hL hN hd ht hsl hiA
  have hSc : (ops P.sig 2).checkD (sl'.getD (2 * j + 1) default) = .ok () :=
    codOK_ops P.sig 2 _ _ _ hAc hleg
  obtain ⟨slA, fs', hslA, hfs', hseg, hSA⟩ := checkR_segsOK hleg
  have e2 : fs' = fs := Option.some.inj (hfs'.symm.trans hfs)
  subst fs'
  have hUA := (hU sl' hsl _ (getD_mem (by omega))).2 slA hslA
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp htb
  obtain ⟨hcone, hE, htake, hbound⟩ := (segsOK_at hseg t htl).2 body hft
  simp only [Nat.zero_add] at hcone hE htake hbound
  obtain ⟨slA2, hslA2, hokA⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hAc
  have e3 : slA2 = slA := Except.ok.inj (hslA2.symm.trans hslA)
  subst slA2
  obtain ⟨slS, hslS, hokS⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hSc
  refine colCov hcone (fun i c hc => ?_) (fun T slT hT hslT v hvu hv => ?_) hkf hkb
  · have hi : i < body.source.length := (List.getElem?_eq_some_iff.mp hc).1
    have hAc' : (show DiagN (Diag 1) (Rew 1) from sl'.getD (2 * iA) default).cospans[
        segStart fs t + i]? = some c := by
      rw [← hc, ← htake, List.getElem?_take_of_lt hi, List.getElem?_drop]
    obtain ⟨hil, hci⟩ := List.getElem?_eq_some_iff.mp hAc'
    refine ⟨hokA.reg_ok _ (by omega), hokA.reg_ok _ (by omega), ?_, ?_,
      cone_tgt2 hL hC hAc hAt hslA hUA hAc'⟩
    · have := hokA.fwd_ok _ hil; rw [hci] at this; exact this
    · have := hokA.bwd_ok _ hil; rw [hci] at this; exact this
  · -- the target slice and the regular slice under it
    have hsd := slicesAux_spec hslA
    have hse := slicesAux_spec hslS
    have h0 : slS.getD (2 * 0) default = slA.getD (2 * 0) default := by
      rw [Nat.mul_zero, slicesAux_head hslA, slicesAux_head hslS, hSA]
    obtain ⟨r1, -⟩ := segsOK_slices (fwdSound_ops P.sig 1) (bwd_cod_ops P.sig 1).1 hsd hse hseg 0
      (by simp) h0
    have eR := r1 t (Nat.le_of_lt htl)
    simp only [Nat.zero_add] at eR
    have hRc : Diag.check (n := 1) P.sig (slA.getD (2 * segStart fs t) default) = .ok () :=
      hokA.reg_ok _ (by omega)
    obtain ⟨slR, slT', fsT, hslR, hslT', hfsT, hsegT, cellT⟩ := checkR_cells hRc hT
    have e4 : slT' = slT := Except.ok.inj (hslT'.symm.trans hslT)
    subst e4
    have lT : T.cospans.length = fsT.length := hsegT.length
    have hvT : v < fsT.length := by omega
    have hkv : fsT[v] = .keep := hkf _ _ hfsT v hvT (by omega)
    have ec := (cellT v hvT).1 hkv
    have hw : segStart fsT v < (show DiagN Cell0 Rew0 from
        slA.getD (2 * segStart fs t) default).cospans.length := by
      have h1 : segStart fsT v + 0 < segsWidth fsT :=
        segStart_lt fsT hvT (u := 0) (by rw [hkv]; exact Nat.one_pos)
      have h2 : 0 + segsWidth fsT = (show DiagN Cell0 Rew0 from
          slA.getD (2 * segStart fs t) default).cospans.length := segsOf_width hfsT
      omega
    -- the label at `[sⱼ, rₜ, s_w]`
    have l1 : slS.length = 2 * (show DiagN (Diag 1) (Rew 1) from
        sl'.getD (2 * j + 1) default).cospans.length + 1 := hse.1
    have l2 : (show DiagN (Diag 1) (Rew 1) from sl'.getD (2 * j + 1) default).cospans.length =
        fs.length := hseg.length
    have l3 : slR.length = 2 * (show DiagN Cell0 Rew0 from
        slA.getD (2 * segStart fs t) default).cospans.length + 1 := (slicesAux_spec hslR).1
    have hlab : labelAt P.sig 3 d [.singular j, .regular t, .singular (segStart fsT v)] =
        some (slR.getD (2 * segStart fsT v + 1) default) := by
      have s1 : sliceAt P.sig d (.singular j) = some (sl'.getD (2 * j + 1) default) := by
        simp only [sliceAt, hsl, Height.toNat]
        exact getElem?_getD _ (by omega)
      have s2 : sliceAt P.sig (sl'.getD (2 * j + 1) default) (.regular t) =
          some (slA.getD (2 * segStart fs t) default) := by
        simp only [sliceAt, Height.toNat]
        rw [show Diag.slices P.sig (sl'.getD (2 * j + 1) default) = .ok slS from hslS, ← eR]
        exact getElem?_getD _ (by omega)
      have s3 : sliceAt P.sig (slA.getD (2 * segStart fs t) default) (.singular (segStart fsT v)) =
          some (slR.getD (2 * segStart fsT v + 1) default) := by
        simp only [sliceAt, Height.toNat]
        rw [show Diag.slices P.sig (slA.getD (2 * segStart fs t) default) = .ok slR from hslR]
        exact getElem?_getD _ (by omega)
      simp only [labelAt, s1, s2, s3, Option.bind_some]
      rfl
    obtain ⟨D, hD, -⟩ := decD_sound hL 3 hd
    rw [labelAt_eq_labD 3 hD] at hlab
    have := lab_sing_reg_dim' (n := 1) hL hN hd ht hD hlab
    show (show Cell0 from slT'.getD (2 * v + 1) default).gen.dim ≤ 1
    rw [ec]; exact this

/-- **Passive columns of typed 3-diagrams.** In a checked, locally typed, unit-free 3-diagram over
a presentation with lawful labels and normal cones, every cone whose target legs keep every
height outside a column `u` is covered by `u`. -/
theorem passiveCov_of_typed (hL : LabelLawful P.sig) (hC : ConesNormal P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d) : PassiveCov P d := by
  intro sl hsl j c hc b fs hfs t body htb u hkf hkb
  let _ := instInhabitedDiag 2
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  have e : sl' = sl := Except.ok.inj (hsl'.symm.trans hsl)
  subst e
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  cases b with
  | false =>
    have hleg : (ops P.sig 2).checkR c.fwd (sl'.getD (2 * j) default) =
        .ok (sl'.getD (2 * j + 1) default) := by
      have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
    exact pcov_leg hL hC hd ht hU hsl hjl (Nat.le_of_lt hjl) hleg hfs htb hkf hkb
  | true =>
    have hleg : (ops P.sig 2).checkR c.bwd (sl'.getD (2 * (j + 1)) default) =
        .ok (sl'.getD (2 * j + 1) default) := by
      have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
    exact pcov_leg hL hC hd ht hU hsl hjl hjl hleg hfs htb hkf hkb

/-- **Atomic cones of typed 3-diagrams**, with coverage from typing: `cone_atomic3T` with
`PassiveCov` discharged by `passiveCov_of_typed`. -/
theorem cone_atomic3_typed (hL : LabelLawful P.sig) (hC : ConesNormal P) {d : Diag 3}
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
    (htB : fsB[t]? = some (.cone b')) {u : Nat}
    (hkf : KeepOutR u 1 (show List (Cone Rew0) from b.target.fwd))
    (hkb : KeepOutR u 1 (show List (Cone Rew0) from b.target.bwd))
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
      Rew.shift 2 [segStart fsB t, u] ba = Rew.mk [⟨segStart fsB t, b'⟩] :=
  cone_atomic3T hL hC hd ht hU (passiveCov_of_typed hL hC hd ht hU) hsl hc hfA hfB htA htB hkf hkb hu

end Diagram.Typing
