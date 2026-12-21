module

public import Diagram.Internal.Eval.ResolveTyped
public import Diagram.Typing.Decide

/-!
# Diagram.Internal.Eval.Normal — N4 equivalence and evaluation on normal codes (PLAN §7.1 K1, §7.2 N4)

A checked 2-code with no weak unit in any slice and no identity level (`levelFree`) decodes to a
unit-free dense diagram (`uf2_dec`). Unit-free diagrams are their own normal forms
(`nf_of_uf`), and the normal form of K2's typing is the normal form `nfZ` of N4
(`nfZ_eq_nf`). So two such codes that are `Equivalent` in the sense of N4 are equal
(`eq_of_equivalent`): on this class N4 equivalence is equality of codes. On a tagged
presentation equal codes have the same evaluation in every model (`evalCellH_eq_of_equivalent`).

The converse fails: the interchanger has equal evaluation in every strict 2-category, but its two
sides are not `Equivalent` (`Tests/Internal/EvalNormal.lean`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Decide Diagram.Theory.Shape
  Diagram.Theory.Normalize.Relative CategoryTheory

/-- No cospan of a 2-code is an identity level `⟨[], []⟩`. -/
def levelFree (d : Diag 2) : Bool :=
  d.cospans.all fun c => decide (c ≠ ⟨Rew.mk [], Rew.mk []⟩)

theorem levelFree_sound {d : Diag 2} (h : levelFree d = true) :
    ∀ c ∈ d.cospans, c ≠ ⟨Rew.mk [], Rew.mk []⟩ := by
  intro c hc
  simp only [levelFree, List.all_eq_true, decide_eq_true_eq] at h
  exact h c hc

variable {sig : Signature}

/-- **Unit-free codes decode to unit-free diagrams.** A checked 2-code with no weak unit in any
slice and no identity level decodes to a dense diagram that is unit-free in every dimension. -/
theorem uf2_dec (hL : LabelLawful sig) {d : Diag 2} (hd : d.check sig = .ok ())
    {sl : List (Diag 1)} (hsl : d.slices sig = .ok sl)
    (hU : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    (hI : ∀ c ∈ d.cospans, c ≠ ⟨Rew.mk [], Rew.mk []⟩) {D : (LL sig 2).Obj}
    (hD : decD sig 2 d = some D) : UF (labLevel sig) 2 D := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  obtain ⟨sl', hsl', hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from d)) hD
  change slicesAux (ops sig 1) _ _ = _ at hsl
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hd
  rw [hsl] at hsl''
  obtain rfl := Except.ok.inj hsl''
  have hlen := (slicesAux_spec hsl).1
  have mem : ∀ i, i < sl.length → sl.getD i default ∈ sl := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hk' : D.len = (show DiagN (Diag 1) (Rew 1) from d).cospans.length := hk
  have hk2 : (show DiagN (Diag 1) (Rew 1) from d).cospans.length = d.cospans.length := rfl
  refine ⟨fun i => ?_, fun h => ?_, fun h ⟨h1, h2⟩ => ?_⟩
  · have hi := i.isLt
    exact uf1_dec (hok.reg_ok i.val (by omega)) (hreg i) (hU _ (mem _ (by omega)))
  · have hh := h.isLt
    have cS := codOK_ops sig 1 _ _ _ (hok.reg_ok h.val (by omega)) (hok.fwd_ok h.val (by omega))
    exact uf1_dec cS (hsing h) (hU _ (mem _ (by omega)))
  · have hh := h.isLt
    have hS := sound_ops hL 1
    have cA := hok.reg_ok h.val (by omega)
    have cB := hok.reg_ok (h.val + 1) (by omega)
    have dA := hreg h.castSucc
    have dB := hreg h.succ
    have eF := hS.injM _ _ _ _ _ _ cA (hok.fwd_ok h.val (by omega)) (hS.idOK _ cA)
      ((hfwd h).trans (by rw [h1])) (hS.decId _ _ cA dA)
    have eB := hS.injM _ _ _ _ _ _ cB (hok.bwd_ok h.val (by omega)) (hS.idOK _ cB)
      ((hbwd h).trans (by rw [h2])) (hS.decId _ _ cB dB)
    have hc : ∀ c : Cospan (Rew 1), c.fwd = Rew.mk [] → c.bwd = Rew.mk [] →
        c = ⟨Rew.mk [], Rew.mk []⟩ := by
      rintro ⟨f, b⟩ h1 h2
      simp only at h1 h2
      rw [h1, h2]
    exact hI _ (List.getElem_mem _) (hc _ eF eB)

/-- The normal form of N4 is the normal form of K2's typing. -/
theorem nfZ_eq_nf (hL : LabelLawful sig) (X : VDiag (labLevel sig) 1) : nfZ X = nf sig 2 X.1 :=
  (normZ_rigid_eq_normalizeZ (lawful_labLevel hL) _ labOps_isId 1 X.1 X.2).symm

theorem decD_of_decV {d : Diag 2} {X : VDiag (labLevel sig) 1} (h : decV? sig 1 d = some X) :
    decD sig 2 d = some X.1 := by
  unfold decV? at h
  split at h
  · rename_i Y hY
    split at h
    · obtain rfl := Option.some.inj h
      exact hY
    · cases h
  · cases h

/-- **On unit-free, level-free codes, N4 equivalence is equality.** -/
theorem eq_of_equivalent (hL : LabelLawful sig) {d e : Diag 2} (hd : d.check sig = .ok ())
    (he : e.check sig = .ok ()) {sl sl' : List (Diag 1)} (hsl : d.slices sig = .ok sl)
    (hsl' : e.slices sig = .ok sl')
    (hUd : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    (hUe : ∀ s ∈ sl', ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    (hId : levelFree d = true) (hIe : levelFree e = true) {X Y : VDiag (labLevel sig) 1}
    (hX : decV? sig 1 d = some X) (hY : decV? sig 1 e = some Y)
    (h : Equivalent (labLevel sig) 1 X Y) : d = e := by
  have dX := decD_of_decV hX
  have dY := decD_of_decV hY
  have nX := nf_of_uf hL 2 X.2 (uf2_dec hL hd hsl hUd (levelFree_sound hId) dX)
  have nY := nf_of_uf hL 2 Y.2 (uf2_dec hL he hsl' hUe (levelFree_sound hIe) dY)
  have e1 := Equivalent.nfZ_eq (lawful_labLevel hL) h
  rw [nfZ_eq_nf hL, nfZ_eq_nf hL, nX, nY] at e1
  rw [e1] at dX
  exact (sound_ops hL 2).injO d e Y.1 hd he dX dY

variable {P : CheckedPres}

theorem Cell.ext_code {s t : Cell.Bdry 2} {c c' : Cell P 2 s t} (h : c.code = c'.code) : c = c' := by
  rcases c with ⟨code, ok, bdry⟩
  rcases c' with ⟨code', ok', bdry'⟩
  simp only at h
  subst h
  rfl

universe w v u

/-- **N4 equivalence implies equal evaluation** on checked cells with no weak unit in any slice
and no identity level, over a tagged presentation, in every strict 2-category model. -/
theorem evalCellH_eq_of_equivalent (hT : Tagged P) (hL : LabelLawful P.sig)
    {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B) {s t : Diag 1}
    {c c' : Cell P 2 s t} (r : ResolutionH c) (r' : ResolutionH c')
    (hU : unitFree P.sig c.code = true) (hU' : unitFree P.sig c'.code = true)
    (hI : levelFree c.code = true) (hI' : levelFree c'.code = true)
    {X Y : VDiag (labLevel P.sig) 1} (hX : decV? P.sig 1 c.code = some X)
    (hY : decV? P.sig 1 c'.code = some Y) (h : Equivalent (labLevel P.sig) 1 X Y) :
    HEq (evalCellH G r) (evalCellH G r') := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  have hd' : c'.code.check P.sig = .ok () := (isOk_unit_iff _).mp c'.ok
  obtain ⟨sl, hsl, -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd
  obtain ⟨sl', hsl', -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd'
  have e := eq_of_equivalent hL hd hd' hsl hsl' (unitFree_sound hU hsl) (unitFree_sound hU' hsl')
    hI hI' hX hY h
  obtain rfl := Cell.ext_code e
  exact evalCellH_unique G hT r r'

end Diagram.Internal.Eval
