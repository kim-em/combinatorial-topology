module

public import Diagram.Typing.ColCovSet
public import Diagram.Typing.PassiveCovTyped

/-!
# Diagram.Typing.ColCovTyped — the column decomposition of the cones of typed 3-diagrams

`covSet_typed`: in a checked, locally typed, unit-free 3-diagram over a lawful presentation with
normal cones, every cone is covered by its *active* columns, the heights where a target leg does
not keep (`actCols`). Outside them the witnesses keep and the source legs keep the witnesses'
blocks. This generalises `passiveCov_of_typed` (one active column) and needs no further
hypothesis: the wire bound outside the active columns follows from the kept target legs.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

section Keep

variable {R : Type}

/-- Every segment list of `r` keeps the target height `v`. -/
def KeepAt (v : Nat) (r : List (Cone R)) : Prop :=
  ∀ n fs, segsOf 0 n r = some fs → ∀ h : v < fs.length, fs[v] = .keep

/-- The active columns of a cospan: the heights that one of its legs does not keep. -/
def actCols (c : Cospan (List (Cone R))) (v : Nat) : Prop := ¬ (KeepAt v c.fwd ∧ KeepAt v c.bwd)

theorem keepOff_actCols (c : Cospan (List (Cone R))) :
    KeepOff (actCols c) c.fwd ∧ KeepOff (actCols c) c.bwd := by
  refine ⟨fun n fs h v hv hva => ?_, fun n fs h v hv hva => ?_⟩
  · exact (not_not.mp hva).1 n fs h hv
  · exact (not_not.mp hva).2 n fs h hv

end Keep

variable {P : CheckedPres}

/-- **One leg, any set of columns**: a cone of a leg of a cospan of a typed 3-code, kept outside
`act` by its target legs, is covered by `act`. -/
theorem covSet_leg (hL : LabelLawful P.sig) (hC : ConesNormal P) {d : Diag 3}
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
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body)) {act : Nat → Prop}
    (hkf : KeepOff act (show List (Cone Rew0) from body.target.fwd))
    (hkb : KeepOff act (show List (Cone Rew0) from body.target.bwd)) : CovSet act body := by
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
  refine colCovSet hcone (fun i c hc => ?_) (fun T slT hT hslT v hvu hv => ?_) hkf hkb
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
    have hkv : fsT[v] = .keep := hkf _ _ hfsT v hvT hvu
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

/-- **The column decomposition of the cones of typed 3-diagrams.** Every cone of a leg of a
cospan of a checked, locally typed, unit-free 3-code is covered by its active columns. -/
theorem covSet_typed (hL : LabelLawful P.sig) (hC : ConesNormal P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d)
    {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c) (b : Bool)
    {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from if b then c.bwd else c.fwd) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body)) :
    CovSet (actCols (R := Rew0) body.target) body := by
  let _ := instInhabitedDiag 2
  obtain ⟨hkf, hkb⟩ := keepOff_actCols (R := Rew0) body.target
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  have e : sl' = sl := Except.ok.inj (hsl'.symm.trans hsl)
  subst e
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  cases b with
  | false =>
    have hleg : (ops P.sig 2).checkR c.fwd (sl'.getD (2 * j) default) =
        .ok (sl'.getD (2 * j + 1) default) := by
      have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
    exact covSet_leg hL hC hd ht hU hsl hjl (Nat.le_of_lt hjl) hleg hfs htb hkf hkb
  | true =>
    have hleg : (ops P.sig 2).checkR c.bwd (sl'.getD (2 * (j + 1)) default) =
        .ok (sl'.getD (2 * j + 1) default) := by
      have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
    exact covSet_leg hL hC hd ht hU hsl hjl hjl hleg hfs htb hkf hkb

end Diagram.Typing
