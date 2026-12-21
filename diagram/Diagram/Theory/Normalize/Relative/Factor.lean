module

public import Diagram.Theory.Normalize.Relative.DegZ

/-!
# The factorisation criterion at `L.zz`

A valid map `f : A → T` factors through a degeneracy `d : N → T` of `L.zz` as soon
as (i) every singular height of `f` lands in the image of `d`, (ii) every regular
component of `f` factors through the corresponding regular component of `d`, and
(iii) every singular component of `f` factors through the singular component of
`d` over it.  The factor's regular components are well defined across the
regular heights of `T` between hits of `d` because the unhit composites are
degeneracies, hence monic (block induction).

This is the workhorse of both halves of the correctness proof: soundness (the
sink factors through the output) and leastness (the output factors through any
degeneracy through which the sink factors).
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level} {O : NormOps L} (hL : Lawful L) (hO : O.Correct)
include hL hO

set_option linter.unusedSectionVars false

set_option hygiene false in
local macro "ty" : tactic => `(tactic| (simp only [tγ, sγ, tρ, sρ, Dst, Dss, Drt, Drs, Fst, Fss, Frt, Frs,
  hA.fwd_src, hA.fwd_tgt, hA.bwd_src, hA.bwd_tgt, hN.fwd_src, hN.fwd_tgt, hN.bwd_src, hN.bwd_tgt,
  hT.fwd_src, hT.fwd_tgt, hT.bwd_src, hT.bwd_tgt]; done))

theorem zz_factors_of (d f : ZMap L) (hd : NormOps.DegZ O.Deg d) (hf : f.OK) (hc : f.cod = d.cod)
    (h1 : ∀ t : Fin f.dom.len, ∃ k : Fin d.dom.len, (d.sing k).val = (f.sing t).val)
    (h2 : ∀ i : Fin (d.cod.len + 1), Factors L (f.regCN i.val) (d.regC i))
    (h3 : ∀ (t : Fin f.dom.len) (k : Fin d.dom.len), (d.sing k).val = (f.sing t).val →
      Factors L (f.singC t) (d.singC k)) :
    Factors L.zz f d := by
  obtain ⟨N, T, D, Dr, Ds, Drc⟩ := d
  obtain ⟨A, T', F, Fr, Fs, Frc⟩ := f
  simp only at hc
  have hc' := hc.symm; subst hc'
  have h2' : ∀ i, Factors L (Frc i) (Drc i) := fun i => by
    have := h2 i; rwa [ZMap.regCN_val (ZMap.mk A T F Fr Fs Frc) i] at this
  have hT : T.OK := hd.ok.cod_ok
  have hN : N.OK := hd.ok.dom_ok
  have hA : A.OK := hf.dom_ok
  have hDr : Dr = regDual D := hd.ok.reg_eq
  have hFr : Fr = regDual F := hf.reg_eq
  have hDs : StrictMono D := hd.strict
  have Dst : ∀ j, L.tgt (Ds j) = T.sing (D j) := hd.ok.singC_tgt
  have Dss : ∀ j, L.src (Ds j) = N.sing j := hd.ok.singC_src
  have Drt : ∀ i, L.tgt (Drc i) = T.reg i := hd.ok.regC_tgt
  have Drs : ∀ i, L.src (Drc i) = N.reg (Dr i) := hd.ok.regC_src
  have Fst : ∀ j, L.tgt (Fs j) = T.sing (F j) := hf.singC_tgt
  have Fss : ∀ j, L.src (Fs j) = A.sing j := hf.singC_src
  have Frt : ∀ i, L.tgt (Frc i) = T.reg i := hf.regC_tgt
  have Frs : ∀ i, L.src (Frc i) = A.reg (Fr i) := hf.regC_src
  choose σ hσ using h1
  have hσ' : ∀ t, D (σ t) = F t := fun t => Fin.ext (hσ t)
  have hσm : Monotone σ := fun a b hab => hDs.le_iff_le.mp (by rw [hσ', hσ']; exact hf.mono hab)
  have hFσ : F = fun t => D (σ t) := funext fun t => (hσ' t).symm
  have hFrσ : ∀ i, Fr i = regDual σ (Dr i) := fun i => by
    rw [hFr, hDr, ← regDual_comp hd.ok.mono σ i, hFσ]
  have hrep : ∀ p, Dr (rep D p) = p := fun p => by rw [hDr]; exact regDual_rep hDs p
  have hcs : ∀ k, Dr (D k).castSucc = k.castSucc := fun k => by rw [hDr]; exact regDual_castSucc_hit hDs k
  have hsu : ∀ k, Dr (D k).succ = k.succ := fun k => by rw [hDr]; exact regDual_succ_hit hDs k
  -- singular components of the factor
  obtain ⟨γ, hγd⟩ : ∃ γ : Fin A.len → L.Mor, γ = fun t => O.fac (Ds (σ t)) (Fs t) := ⟨_, rfl⟩
  have hγ : ∀ t, L.MorOK (γ t) ∧ L.tgt (γ t) = L.src (Ds (σ t)) ∧ L.comp (γ t) (Ds (σ t)) = Fs t :=
    fun t => hγd ▸ fac_spec hL hO (hd.singC _) (h3 t (σ t) (hσ t))
  have tγ : ∀ t, L.tgt (γ t) = N.sing (σ t) := fun t => by rw [(hγ t).2.1, Dss]
  have sγ : ∀ t, L.src (γ t) = A.sing t := fun t => by
    rw [← Fss, ← (hγ t).2.2, hL.src_comp _ _ (hγ t).2.1]
  -- regular components of the factor
  obtain ⟨ρ, hρd⟩ : ∃ ρ : Fin (N.len + 1) → L.Mor,
      ρ = fun p => O.fac (Drc (rep D p)) (Frc (rep D p)) := ⟨_, rfl⟩
  have hρ : ∀ p, L.MorOK (ρ p) ∧ L.tgt (ρ p) = L.src (Drc (rep D p)) ∧
      L.comp (ρ p) (Drc (rep D p)) = Frc (rep D p) :=
    fun p => hρd ▸ fac_spec hL hO (hd.regC _) (h2' _)
  have tρ : ∀ p, L.tgt (ρ p) = N.reg p := fun p => by rw [(hρ p).2.1, Drs, hrep]
  have sρ : ∀ p, L.src (ρ p) = A.reg (regDual σ p) := fun p => by
    rw [← hL.src_comp _ _ (hρ p).2.1, (hρ p).2.2, Frs, hFrσ, hrep]
  have oρ : ∀ p, L.MorOK (ρ p) := fun p => (hρ p).1
  have oγ : ∀ t, L.MorOK (γ t) := fun t => (hγ t).1
  -- the regular factorisation holds at every regular height of `T`
  have R : ∀ i, L.comp (ρ (Dr i)) (Drc i) = Frc i := by
    apply block_induction hDs (fun i => L.comp (ρ (Dr i)) (Drc i) = Frc i)
    · have := (hρ 0).2.2
      rw [rep_zero] at this
      rw [show Dr 0 = 0 by rw [hDr]; exact regDual_zero D]; exact this
    · intro k
      have := (hρ k.succ).2.2
      rw [rep_succ] at this
      rw [hsu]; exact this
    · intro h hh IH
      have hp : Dr h.castSucc = Dr h.succ := by rw [hDr]; exact regDual_unhit hd.ok.mono h hh
      obtain ⟨ρ', oρ', tρ', eρ'⟩ := h2' h.succ
      have hdeg := hd.unhit h hh
      change O.Deg (L.comp (Drc h.castSucc) (T.fwd h)) at hdeg
      have ed := hd.ok.empty h hp
      dsimp only at ed
      have ef := hf.empty h (by dsimp only; rw [hFrσ, hFrσ, hp])
      dsimp only at ef
      have claim : ρ' = ρ (Dr h.castSucc) := by
        apply hO.deg_mono _ _ _ oρ' (oρ _) hdeg
        · rw [tρ', hL.src_comp _ _ (by rw [Drt, hT.fwd_src]), Drs, Drs, hp]
        · rw [tρ, hL.src_comp _ _ (by rw [Drt, hT.fwd_src]), Drs]
        · rw [ed, ← hL.assoc _ _ _ oρ' (hd.ok.regC_ok _) (hT.bwd_ok h) tρ' (by ty), eρ', ← ef, ← IH,
            hL.assoc _ _ _ (oρ _) (hd.ok.regC_ok _) (hT.fwd_ok h) (by ty) (by ty), ed]
      change L.comp (ρ (Dr h.succ)) (Drc h.succ) = Frc h.succ
      rw [← hp, ← claim]; exact eρ'
  -- the two leg squares of the factor, pushed down to `T`
  have Lfwd : ∀ k, L.comp (L.comp (ρ k.castSucc) (N.fwd k)) (Ds k) =
      L.comp (Frc (D k).castSucc) (T.fwd (D k)) := fun k => by
    have hl := hd.ok.left (D k) k (hcs k) rfl
    dsimp only at hl
    have Rk := R (D k).castSucc
    rw [hcs] at Rk
    rw [hL.assoc _ _ _ (oρ _) (hN.fwd_ok k) (hd.ok.singC_ok k) (by ty) (by ty), hl,
      ← hL.assoc _ _ _ (oρ _) (hd.ok.regC_ok _) (hT.fwd_ok _) (by rw [tρ, Drs, hcs]) (by ty), Rk]
  have Lbwd : ∀ k, L.comp (L.comp (ρ k.succ) (N.bwd k)) (Ds k) =
      L.comp (Frc (D k).succ) (T.bwd (D k)) := fun k => by
    have hl := hd.ok.right (D k) k (hsu k) rfl
    dsimp only at hl
    have Rk := R (D k).succ
    rw [hsu] at Rk
    rw [hL.assoc _ _ _ (oρ _) (hN.bwd_ok k) (hd.ok.singC_ok k) (by ty) (by ty), hl,
      ← hL.assoc _ _ _ (oρ _) (hd.ok.regC_ok _) (hT.bwd_ok _) (by rw [tρ, Drs, hsu]) (by ty), Rk]
  have okA : ∀ t, L.MorOK (L.comp (A.fwd t) (γ t)) := fun t => hL.comp_ok _ _ (hA.fwd_ok t) (oγ t) (by ty)
  have okB : ∀ t, L.MorOK (L.comp (A.bwd t) (γ t)) := fun t => hL.comp_ok _ _ (hA.bwd_ok t) (oγ t) (by ty)
  have okF : ∀ k, L.MorOK (L.comp (ρ k.castSucc) (N.fwd k)) := fun k =>
    hL.comp_ok _ _ (oρ _) (hN.fwd_ok k) (by ty)
  have okG : ∀ k, L.MorOK (L.comp (ρ k.succ) (N.bwd k)) := fun k =>
    hL.comp_ok _ _ (oρ _) (hN.bwd_ok k) (by ty)
  have hg : (ZMap.mk A N σ (regDual σ) γ ρ).OK :=
  { dom_ok := hA
    cod_ok := hN
    mono := hσm
    reg_eq := rfl
    singC_ok := oγ
    regC_ok := oρ
    singC_src := sγ
    singC_tgt := tγ
    regC_src := sρ
    regC_tgt := tρ
    left := fun k t e1 e2 => by
      change σ t = k at e2
      subst e2
      change L.comp (A.fwd t) (γ t) = L.comp (ρ (σ t).castSucc) (N.fwd (σ t))
      apply hO.deg_mono _ _ (Ds (σ t)) (okA t) (okF _) (hd.singC _)
        (by rw [hL.tgt_comp _ _ (by ty)]; ty) (by rw [hL.tgt_comp _ _ (by ty)]; ty)
      rw [Lfwd, hL.assoc _ _ _ (hA.fwd_ok t) (oγ t) (hd.ok.singC_ok _) (by ty) (by ty), (hγ t).2.2]
      have hl := hf.left (F t) t (by dsimp only; rw [hFrσ, ← hσ', hcs]; exact e1) rfl
      dsimp only at hl
      rw [hl, hσ']
    right := fun k t e1 e2 => by
      change σ t = k at e2
      subst e2
      change L.comp (A.bwd t) (γ t) = L.comp (ρ (σ t).succ) (N.bwd (σ t))
      apply hO.deg_mono _ _ (Ds (σ t)) (okB t) (okG _) (hd.singC _)
        (by rw [hL.tgt_comp _ _ (by ty)]; ty) (by rw [hL.tgt_comp _ _ (by ty)]; ty)
      rw [Lbwd, hL.assoc _ _ _ (hA.bwd_ok t) (oγ t) (hd.ok.singC_ok _) (by ty) (by ty), (hγ t).2.2]
      have hl := hf.right (F t) t (by dsimp only; rw [hFrσ, ← hσ', hsu]; exact e1) rfl
      dsimp only at hl
      rw [hl, hσ']
    inner := fun t t' e1 e2 => by
      change σ t = σ t' at e2
      change L.comp (A.bwd t) (γ t) = L.comp (A.fwd t') (γ t')
      apply hO.deg_mono _ _ (Ds (σ t)) (okB t) (okA t') (hd.singC _)
        (by rw [hL.tgt_comp _ _ (by ty)]; ty) (by rw [hL.tgt_comp _ _ (by ty), tγ, e2, Dss])
      rw [hL.assoc _ _ _ (hA.bwd_ok t) (oγ t) (hd.ok.singC_ok _) (by ty) (by ty), (hγ t).2.2, e2,
        hL.assoc _ _ _ (hA.fwd_ok t') (oγ t') (hd.ok.singC_ok _) (by ty) (by ty), (hγ t').2.2]
      have hi := hf.inner t t' e1 (by change F t = F t'; rw [← hσ', ← hσ', e2])
      exact hi
    empty := fun k e => by
      change L.comp (ρ k.castSucc) (N.fwd k) = L.comp (ρ k.succ) (N.bwd k)
      apply hO.deg_mono _ _ (Ds k) (okF k) (okG k) (hd.singC _)
        (by rw [hL.tgt_comp _ _ (by ty)]; ty) (by rw [hL.tgt_comp _ _ (by ty)]; ty)
      rw [Lfwd, Lbwd]
      have he := hf.empty (D k) (by dsimp only; rw [hFrσ, hFrσ, hcs, hsu]; exact e)
      exact he }
  refine ⟨ZMap.mk A N σ (regDual σ) γ ρ, hg, rfl, ?_⟩
  change ZMap.comp (ZMap.mk A N σ (regDual σ) γ ρ) (ZMap.mk N T D Dr Ds Drc) = ZMap.mk A T F Fr Fs Frc
  rw [ZMap.comp_mk]
  congr
  · exact hFσ.symm
  · funext i; exact (hFrσ i).symm
  · funext t; exact (hγ t).2.2
  · funext i; exact R i

end Diagram.Theory.Normalize.Relative
