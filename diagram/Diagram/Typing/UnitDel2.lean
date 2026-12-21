module

public import Diagram.Typing.UnitDelM
public import Diagram.Typing.RegMin

/-!
# Diagram.Typing.UnitDel2 — normal 2-diagrams have no weak unit in any slice

Let `N` be a valid dense 2-diagram with globular legs whose regular slices have 0-cells as
regular points (`RegMinD`). Deleting the weak units of every slice and leg gives `unitDel2 N`
(`unitDel2_ok`), and re-inserting them is a degeneracy `unitIns2 N : unitDel2 N → N`
(`unitIns2_deg`). So `nf N = nf (unitDel2 N)`.

If `N` is normal, the normalisation of `unitDel2 N` is then a degeneracy `N → unitDel2 N`. Its
components are degeneracies into 1-diagrams without weak units, so they are identities
(`rigid_iter`). So every slice of `N` is a slice of `unitDel2 N`, and has no weak unit
(`slices_uf_of_normal`). The normal form preserves `RegMinD` (`regMinD_nf`): degeneracies keep
the points of their target.
-/

@[expose] public section

namespace Diagram.Typing.UnitDel

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

variable {sig : Signature}

/-! ## Degeneracies keep points -/

/-- Every regular point of the source of a degeneracy satisfies what the regular points of its
target satisfy, if the components carry it backwards. -/
theorem deg_reg_pts {L : Level} {Dg : L.Mor → Prop} {d : ZMap L} (hd : NormOps.DegZ Dg d)
    (P : L.Obj → Prop) (hP : ∀ i, P (d.cod.reg i))
    (hb : ∀ f, Dg f → P (L.tgt f) → P (L.src f)) : ∀ p, P (d.dom.reg p) := by
  intro p
  obtain ⟨i, hi⟩ := regDual_surj hd.strict p
  rw [← hd.ok.reg_eq] at hi
  rw [← hi, ← hd.ok.regC_src]
  exact hb _ (hd.regC i) (by rw [hd.ok.regC_tgt]; exact hP i)

theorem base_deg_pt {g : LMor} (hg : (labOps sig).Deg g) :
    (labLevel sig).tgt g = (labLevel sig).src g := by
  have e := hg.2
  rw [e]

theorem reg_transfer {L : Level} {A B : Zigzag L} (h : A = B) (Q : L.Obj → Prop)
    (hA : ∀ p, Q (A.reg p)) : ∀ p, Q (B.reg p) := by
  subst h; exact hA

theorem sing_transfer {L : Level} {A B : Zigzag L} (h : A = B) (Q : L.Obj → Prop)
    (hA : ∀ p, Q (A.sing p)) : ∀ p, Q (B.sing p) := by
  subst h; exact hA

/-- **The normal form keeps `RegMinD`.** -/
theorem regMinD_nf (hL : LabelLawful sig) {X : Zigzag (LL sig 1)} (hX : X.OK)
    (hR : RegMinD X) : RegMinD (nf sig 2 X) := by
  have hO := labOps_correct hL 2
  have hS : SinkOK (LL sig 2) X [] := fun _ hf => by cases hf
  have hD : NormOps.DegZ ((labOps sig).iter 1).Deg (((labOps sig).iter 2).norm X []) :=
    hO.norm_deg X [] hX hS
  have ht : (((labOps sig).iter 2).norm X []).cod = X := hO.norm_tgt X [] hX hS
  have := deg_reg_pts hD (fun A : Zigzag (labLevel sig) => ∀ h, (A.reg h).gen.dim = 0)
    (reg_transfer ht.symm (fun A : Zigzag (labLevel sig) => ∀ h, (A.reg h).gen.dim = 0)
      (fun i => hR i))
    (fun f hf hP => deg_reg_pts hf (fun a : Cell0 => a.gen.dim = 0) hP
      (fun g hg hg' => by
        have e : ((labLevel sig).iter 0).src g = ((labLevel sig).iter 0).tgt g :=
          (base_deg_pt hg).symm
        rw [e]; exact hg'))
  exact this

/-! ## Deleting the weak units of every slice -/

/-- The legs of a 2-diagram are globular. -/
def LegsGlob (N : Zigzag (LL sig 1)) : Prop :=
  ∀ j, (N.fwd j).Globular ∧ (N.bwd j).Globular

/-- Delete the weak units of every slice and leg of a 2-diagram. -/
def unitDel2 (N : Zigzag (LL sig 1)) : Zigzag (LL sig 1) where
  len := N.len
  reg i := unitDel (N.reg i)
  sing j := unitDel (N.sing j)
  fwd j := unitDelM (N.fwd j)
  bwd j := unitDelM (N.bwd j)

/-- Re-insert the weak units of every slice. -/
def unitIns2 (N : Zigzag (LL sig 1)) : ZMap (LL sig 1) where
  dom := unitDel2 N
  cod := N
  sing j := j
  reg i := i
  singC j := unitIns (N.sing j)
  regC i := unitIns (N.reg i)

section Two

variable {N : Zigzag (LL sig 1)} (hN : N.OK) (hG : LegsGlob N) (hR : RegMinD N)
include hN hG hR

theorem dim_fwd (j : Fin N.len) : ∀ i, ((N.fwd j).cod.reg i).gen.dim = 0 := fun i => by
  rw [((hG j).1 i).1]
  have e : N.reg j.castSucc = (N.fwd j).dom := (hN.fwd_src j).symm
  exact reg_transfer e (fun a : Cell0 => a.gen.dim = 0) (hR _) _

theorem dim_bwd (j : Fin N.len) : ∀ i, ((N.bwd j).cod.reg i).gen.dim = 0 := fun i => by
  rw [((hG j).2 i).1]
  have e : N.reg j.succ = (N.bwd j).dom := (hN.bwd_src j).symm
  exact reg_transfer e (fun a : Cell0 => a.gen.dim = 0) (hR _) _

/-- **Deleting the weak units of every slice gives a valid 2-diagram.** -/
theorem unitDel2_ok : (unitDel2 N).OK where
  reg_ok i := unitDel_ok (hN.reg_ok i)
  sing_ok j := unitDel_ok (hN.sing_ok j)
  fwd_ok j := unitDelM_ok (hN.fwd_ok j) (hG j).1 (dim_fwd hN hG hR j)
  bwd_ok j := unitDelM_ok (hN.bwd_ok j) (hG j).2 (dim_bwd hN hG hR j)
  fwd_src j := by
    have e : (N.fwd j).dom = N.reg j.castSucc := hN.fwd_src j
    show (unitDelM (N.fwd j)).dom = unitDel (N.reg j.castSucc)
    rw [unitDelM_dom (hN.fwd_ok j) (dim_fwd hN hG hR j), e]
  fwd_tgt j := by
    have e : (N.fwd j).cod = N.sing j := hN.fwd_tgt j
    show (unitDelM (N.fwd j)).cod = unitDel (N.sing j)
    rw [unitDelM_cod (hN.fwd_ok j) (dim_fwd hN hG hR j), e]
  bwd_src j := by
    have e : (N.bwd j).dom = N.reg j.succ := hN.bwd_src j
    show (unitDelM (N.bwd j)).dom = unitDel (N.reg j.succ)
    rw [unitDelM_dom (hN.bwd_ok j) (dim_bwd hN hG hR j), e]
  bwd_tgt j := by
    have e : (N.bwd j).cod = N.sing j := hN.bwd_tgt j
    show (unitDelM (N.bwd j)).cod = unitDel (N.sing j)
    rw [unitDelM_cod (hN.bwd_ok j) (dim_bwd hN hG hR j), e]

theorem nat_fwd (j : Fin N.len) :
    ZMap.comp (unitDelM (N.fwd j)) (unitIns (N.sing j)) =
      ZMap.comp (unitIns (N.reg j.castSucc)) (N.fwd j) := by
  have e1 : (N.fwd j).dom = N.reg j.castSucc := hN.fwd_src j
  have e2 : (N.fwd j).cod = N.sing j := hN.fwd_tgt j
  have := unitDelM_nat (hN.fwd_ok j) (hG j).1 (dim_fwd hN hG hR j)
  rwa [e1, e2] at this

theorem nat_bwd (j : Fin N.len) :
    ZMap.comp (unitDelM (N.bwd j)) (unitIns (N.sing j)) =
      ZMap.comp (unitIns (N.reg j.succ)) (N.bwd j) := by
  have e1 : (N.bwd j).dom = N.reg j.succ := hN.bwd_src j
  have e2 : (N.bwd j).cod = N.sing j := hN.bwd_tgt j
  have := unitDelM_nat (hN.bwd_ok j) (hG j).2 (dim_bwd hN hG hR j)
  rwa [e1, e2] at this

/-- **Re-inserting the weak units of every slice is a valid map.** -/
theorem unitIns2_ok : (unitIns2 N).OK where
  dom_ok := unitDel2_ok hN hG hR
  cod_ok := hN
  mono := fun _ _ h => h
  reg_eq := (regDual_self).symm
  singC_ok j := unitIns_ok (hN.sing_ok j)
  regC_ok i := unitIns_ok (hN.reg_ok i)
  singC_src _ := rfl
  singC_tgt _ := rfl
  regC_src _ := rfl
  regC_tgt _ := rfl
  left i j hr hs := by
    subst hs
    exact nat_fwd hN hG hR j
  right i j hr hs := by
    subst hs
    exact nat_bwd hN hG hR j
  inner j j' h e := by
    have : j = j' := e
    subst this; omega
  empty i h := by
    change i.castSucc = i.succ at h
    exact absurd h Fin.castSucc_lt_succ.ne

/-- **Re-inserting the weak units of every slice is a degeneracy.** -/
theorem unitIns2_deg : ((labOps sig).iter 2).Deg (unitIns2 N) where
  ok := unitIns2_ok hN hG hR
  strict := fun _ _ h => h
  singC j := unitIns_deg (hN.sing_ok j)
  regC i := unitIns_deg (hN.reg_ok i)
  unhit h hh := absurd rfl (hh h)

end Two

/-! ## Normal 2-diagrams -/

/-- **A normal 2-diagram has no weak unit in any slice.** -/
theorem slices_uf_of_normal (hL : LabelLawful sig) {N : Zigzag (LL sig 1)} (hN : N.OK)
    (hG : LegsGlob N) (hR : RegMinD N) (hn : nf sig 2 N = N) :
    (∀ i, UF (labLevel sig) 1 (N.reg i)) ∧ ∀ j, UF (labLevel sig) 1 (N.sing j) := by
  have hU := unitDel2_ok hN hG hR
  have e : nf sig 2 N = nf sig 2 (unitDel2 N) := nf_deg hL 2 (unitIns2_deg hN hG hR)
  have hO := labOps_correct hL 2
  have hS : SinkOK (LL sig 2) (unitDel2 N) [] := fun _ hf => by cases hf
  have hD : NormOps.DegZ ((labOps sig).iter 1).Deg
      (((labOps sig).iter 2).norm (unitDel2 N) []) := hO.norm_deg _ [] hU hS
  have ht : (((labOps sig).iter 2).norm (unitDel2 N) []).cod = unitDel2 N :=
    hO.norm_tgt _ [] hU hS
  have hs : (((labOps sig).iter 2).norm (unitDel2 N) []).dom = N := by
    have : nf sig 2 (unitDel2 N) = N := e.symm.trans hn
    exact this
  have hrig := rigid_iter (lawful_labLevel hL) (fun f => decide ((f : LMor).1 = (f : LMor).2.2)) 1
  -- a component of the normalisation is an identity, so its source is a slice of `unitDel2 N`
  have back : ∀ f, ((labOps sig).iter 1).Deg f → UF (labLevel sig) 1 ((LL sig 1).tgt f) →
      UF (labLevel sig) 1 ((LL sig 1).src f) := fun f hf hu => by
    have e := hrig f hf hu
    have : (LL sig 1).src f = (LL sig 1).tgt f := by
      rw [e]; rfl
    rw [this]; exact hu
  constructor
  · have := deg_reg_pts hD (UF (labLevel sig) 1)
      (reg_transfer ht.symm _ (fun i => unitDel_uf (hN.reg_ok i))) back
    exact reg_transfer hs _ this
  · have : ∀ j, UF (labLevel sig) 1
        ((((labOps sig).iter 2).norm (unitDel2 N) []).dom.sing j) := fun j => by
      rw [← hD.ok.singC_src]
      refine back _ (hD.singC j) ?_
      rw [hD.ok.singC_tgt]
      have : ∀ k, UF (labLevel sig) 1 ((unitDel2 N).sing k) := fun k =>
        unitDel_uf (hN.sing_ok k)
      exact sing_transfer ht.symm _ this _
    exact sing_transfer hs _ this

end Diagram.Typing.UnitDel
