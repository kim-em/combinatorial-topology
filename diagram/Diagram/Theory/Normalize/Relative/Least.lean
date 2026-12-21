module

public import Diagram.Theory.Normalize.Relative.Sound

/-!
# Leastness of the construction at `L.zz`

If every map of the sink factors through a degeneracy `d' : N' → T`, so does the
relative normalisation `d = ins ≫ dPar` (HRV Prop `lemma:normalisation-correctness`).

The proof applies the factorisation criterion to `d` and `d'`.  Regular and
singular components factor by leastness one level down.  The singular heights
retained by `d` are all hit by `d'`: if `d'` misses a height `h`, then no sink map
hits `h`, and normalisation commuting with post-composition by degeneracies shows
that both leg composites `legA h`, `legB h` are, up to units, the same degeneracy
`δ = ν ≫ (d'(r_h) ≫ T.fwd h)`; so `dS h` is `δ` up to a unit and both legs of `P`
at `h` are units, and `h` was deleted.  This replaces HRV's pullback argument
(Prop `degeneracy-pullback`).
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level} {O : NormOps L} (hL : Lawful L) (hO : O.Correct)

set_option linter.unusedSectionVars false

theorem comp_regCN (g d : ZMap L) (h : g.cod = d.dom) (i : Fin (d.cod.len + 1)) :
    (ZMap.comp g d).regCN i.val = L.comp (g.regCN (d.reg i).val) (d.regC i) := by
  obtain ⟨A, Y, s, r, sc, rc⟩ := g
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := d
  simp only at h; subst h
  rw [ZMap.comp_mk, ZMap.regCN_val (ZMap.mk A Z _ _ _ _) i, ZMap.regCN_val (ZMap.mk A Y s r sc rc) (r' i)]

theorem comp_sing_hit (g d : ZMap L) (h : g.cod = d.dom) :
    ∀ t : Fin (ZMap.comp g d).dom.len, ∃ j : Fin d.dom.len, ((ZMap.comp g d).sing t).val = (d.sing j).val := by
  obtain ⟨A, Y, s, r, sc, rc⟩ := g
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := d
  simp only at h; subst h
  rw [ZMap.comp_mk]
  intro t; exact ⟨s t, rfl⟩

theorem normZ_eq (T : Zigzag L) (S : List (ZMap L)) :
    O.normZ T S = ⟨(O.P T S).restrict (O.σ T S) O.inv, T, fun k => O.σ T S k, fun i => regDual (O.σ T S) i,
      fun k => L.comp (L.id ((O.P T S).sing (O.σ T S k))) (O.dS T S (O.σ T S k)),
      fun i => L.comp (chain (O.P T S) (O.σ T S) O.inv i) (O.dR T S i)⟩ := by
  unfold NormOps.normZ insMap NormOps.dPar
  exact ZMap.comp_mk _ _ _ _ _ _ _ _ _ _ _

section Construction

variable {T : Zigzag L} (hT : T.OK) {S : List (ZMap L)} (hS : ZSinkOK T S)
include hL hO hT hS

theorem facZ_spec' {d' f : ZMap L} (hd' : NormOps.DegZ O.Deg d') (h : Factors L.zz f d') :
    (O.facZ d' f).OK ∧ (O.facZ d' f).cod = d'.dom ∧ ZMap.comp (O.facZ d' f) d' = f := by
  obtain ⟨g, go, gc, ge⟩ := h
  have e := zz_fac_comp hL hO g d' go hd' gc
  change ZMap.comp g d' = f at ge
  subst ge
  rw [e]
  exact ⟨go, gc, rfl⟩

/-- **Leastness** at `L.zz`. -/
theorem normZ_least (d' : ZMap L) (hd' : NormOps.DegZ O.Deg d') (hd'c : d'.cod = T)
    (hfac : ∀ f ∈ S, Factors L.zz f d') : Factors L.zz (O.normZ T S) d' := by
  have hok := (normZ_deg hL hO hT hS).ok
  have hcod := normZ_cod (O := O) hL hO hT hS
  obtain ⟨N', T', D, Dr, Ds, Drc⟩ := d'
  simp only at hd'c
  have e := hd'c.symm; subst e
  have hN' : N'.OK := hd'.ok.dom_ok
  have hDr : Dr = regDual D := hd'.ok.reg_eq
  have hDs : StrictMono D := hd'.strict
  have Drt : ∀ i, L.tgt (Drc i) = T.reg i := hd'.ok.regC_tgt
  have Drs : ∀ i, L.src (Drc i) = N'.reg (Dr i) := hd'.ok.regC_src
  have Dst : ∀ j, L.tgt (Ds j) = T.sing (D j) := hd'.ok.singC_tgt
  have Dss : ∀ j, L.src (Ds j) = N'.sing j := hd'.ok.singC_src
  -- every regular slice of the output factors through the regular slice of `(ZMap.mk N' T D Dr Ds Drc)`
  have hreg : ∀ i : Fin (T.len + 1), Factors L (O.dR T S i) (Drc i) := by
    intro i
    apply hO.norm_least _ _ (hT.reg_ok i) (regSink_ok hL hO hT hS i) _ (hd'.regC i) (Drt i)
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain ⟨go, gc, ge⟩ := facZ_spec' hL hO hT hS hd' (hfac f hf)
    rw [← ge, comp_regCN _ _ gc i]
    obtain ⟨o, t⟩ := regCN_ok _ go gc (Dr i)
    exact ⟨_, o, by rw [t, Drs], rfl⟩
  rw [normZ_eq]
  refine zz_factors_of hL hO (ZMap.mk N' T D Dr Ds Drc) _ hd' (by rw [← normZ_eq]; exact hok) rfl ?_ ?_ ?_
  · -- (i) retained heights are hit by `d'`
    intro (k : Fin (O.kept T S).length)
    by_contra hnone
    push Not at hnone
    set h : Fin T.len := O.σ T S k with hh
    have hun : ∀ j, D j ≠ h := fun j hj => hnone j (by change (D j).val = (O.σ T S k).val; rw [hj])
    have hkeep := (mem_range_σ (O := O) (T := T) (S := S) h).mp ⟨k, rfl⟩
    -- no sink map hits `h`
    have hnohit : hitBy S h.val = false := by
      by_contra hc
      obtain ⟨f, hf, t, ht⟩ := hitBy_iff.mp (by simpa using hc)
      obtain ⟨g, go, gc, ge⟩ := hfac f hf
      change ZMap.comp g (ZMap.mk N' T D Dr Ds Drc) = f at ge
      subst ge
      obtain ⟨j, hj⟩ := comp_sing_hit (g : ZMap L) (ZMap.mk N' T D Dr Ds Drc) gc t
      exact hun j (Fin.ext (by rw [← hj]; exact ht))
    -- normalisation of the two regular sinks through `(ZMap.mk N' T D Dr Ds Drc)`
    have hp : Dr h.castSucc = Dr h.succ := by rw [hDr]; exact regDual_unhit hDs.monotone h hun
    let S₀ := S.map (fun f => (O.facZ (ZMap.mk N' T D Dr Ds Drc) f).regCN (Dr h.castSucc).val)
    have hS₀ : SinkOK L (N'.reg (Dr h.castSucc)) S₀ := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      obtain ⟨go, gc, _⟩ := facZ_spec' hL hO hT hS hd' (hfac f hf)
      exact regCN_ok _ go gc _
    have hsink : ∀ i : Fin (T.len + 1), Dr i = Dr h.castSucc →
        regSink S i.val = S₀.map (fun s => L.comp s (Drc i)) := by
      intro i hi
      simp only [regSink, S₀, List.map_map]
      apply List.map_congr_left
      intro f hf
      obtain ⟨go, gc, ge⟩ := facZ_spec' hL hO hT hS hd' (hfac f hf)
      conv_lhs => rw [← ge]
      rw [comp_regCN _ _ gc i]
      simp only [Function.comp]
      rw [hi]
    obtain ⟨ν, hνd⟩ : ∃ ν, ν = O.norm (N'.reg (Dr h.castSucc)) S₀ := ⟨_, rfl⟩
    have νdeg : O.Deg ν := by rw [hνd]; exact hO.norm_deg _ _ (hN'.reg_ok _) hS₀
    have νt : L.tgt ν = N'.reg (Dr h.castSucc) := by rw [hνd]; exact hO.norm_tgt _ _ (hN'.reg_ok _) hS₀
    have oν := hO.deg_ok _ νdeg
    have hν : ∀ i : Fin (T.len + 1), Dr i = Dr h.castSucc →
        ∃ w, O.IsUnit w ∧ L.tgt w = L.src ν ∧ L.comp w (L.comp ν (Drc i)) = O.dR T S i := by
      intro i hi
      have hS₀' : SinkOK L (L.src (Drc i)) S₀ := by rw [Drs, hi]; exact hS₀
      obtain ⟨w, hw, hwt, hwe⟩ := norm_comp_deg hL hO (hd'.regC i) hS₀'
      rw [Drt, ← hsink i hi, Drs, hi, ← hνd] at hwe
      rw [Drs, hi, ← hνd, hL.src_comp _ _ (by rw [νt, Drs, hi])] at hwt
      exact ⟨w, hw, hwt, hwe⟩
    have edeg := hd'.unhit h hun
    change O.Deg (L.comp (Drc h.castSucc) (T.fwd h)) at edeg
    have eemp := hd'.ok.empty h hp
    have te : L.src (L.comp (Drc h.castSucc) (T.fwd h)) = N'.reg (Dr h.castSucc) := by
      rw [hL.src_comp _ _ (by rw [Drt, hT.fwd_src]), Drs]
    obtain ⟨δ, hδd⟩ : ∃ δ, δ = L.comp ν (L.comp (Drc h.castSucc) (T.fwd h)) := ⟨_, rfl⟩
    have δdeg : O.Deg δ := by rw [hδd]; exact hO.deg_comp _ _ νdeg edeg (by rw [νt, te])
    have δt : L.tgt δ = T.sing h := by
      rw [hδd, hL.tgt_comp _ _ (by rw [νt, te]), hL.tgt_comp _ _ (by rw [Drt, hT.fwd_src]), hT.fwd_tgt]
    have δs : L.src δ = L.src ν := by rw [hδd]; exact hL.src_comp _ _ (by rw [νt, te])
    obtain ⟨w₁, hw₁, hw₁t, hw₁e⟩ := hν _ rfl
    obtain ⟨w₂, hw₂, hw₂t, hw₂e⟩ := hν _ hp.symm
    have oX : ∀ i : Fin (T.len + 1), Dr i = Dr h.castSucc → L.MorOK (L.comp ν (Drc i)) :=
      fun i hi => hL.comp_ok _ _ oν (hd'.ok.regC_ok _) (by rw [νt, Drs, hi])
    have hA : O.legA T S h = L.comp w₁ δ := by
      unfold NormOps.legA
      rw [← hw₁e, hL.assoc _ _ _ hw₁.1 (oX _ rfl) (hT.fwd_ok h) (by rw [hw₁t, hL.src_comp _ _ (by rw [νt, Drs])])
        (by rw [hL.tgt_comp _ _ (by rw [νt, Drs]), Drt, hT.fwd_src]),
        hL.assoc _ _ _ oν (hd'.ok.regC_ok _) (hT.fwd_ok h) (by rw [νt, Drs]) (by rw [Drt, hT.fwd_src]), hδd]
    have hB : O.legB T S h = L.comp w₂ δ := by
      unfold NormOps.legB
      rw [← hw₂e, hL.assoc _ _ _ hw₂.1 (oX _ hp.symm) (hT.bwd_ok h)
        (by rw [hw₂t, hL.src_comp _ _ (by rw [νt, Drs, hp])])
        (by rw [hL.tgt_comp _ _ (by rw [νt, Drs, hp]), Drt, hT.bwd_src]),
        hL.assoc _ _ _ oν (hd'.ok.regC_ok _) (hT.bwd_ok h) (by rw [νt, Drs, hp])
        (by rw [Drt, hT.bwd_src]), ← eemp, hδd]
    have hss : singSink S h.val = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨f, hf, t, ht, -⟩ := mem_singSink.mp hx
      have : hitBy S h.val = true := hitBy_iff.mpr ⟨f, hf, t, ht⟩
      rw [hnohit] at this; cases this
    have hsS : O.sSink T S h = [L.comp w₁ δ, L.comp w₂ δ] := by simp only [NormOps.sSink, hA, hB, hss]
    obtain ⟨w, hw, hwt, hwe⟩ : ∃ w, O.IsUnit w ∧ L.tgt w = L.src δ ∧ L.comp w δ = O.dS T S h := by
      unfold NormOps.dS
      apply norm_of_units hL hO (hT.sing_ok h) (sSink_ok hL hO hT hS h) δdeg δt (by rw [hsS]; simp)
      intro x hx
      rw [hsS] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨w₁, hw₁, hw₁t.trans δs.symm, rfl⟩
      · exact ⟨w₂, hw₂, hw₂t.trans δs.symm, rfl⟩
    have hsrc : L.src (O.dS T S h) = L.src w := by rw [← hwe, hL.src_comp _ _ hwt]
    have i1 : O.IsUnit ((O.P T S).fwd h) := by
      obtain ⟨o, t, e⟩ := pfwd_spec hL hO hT hS h
      exact unit_of_comp_units hL hO o hw hw₁ δdeg hwt (hw₁t.trans δs.symm) (t.trans hsrc)
        (by rw [hwe, e, hA])
    have i2 : O.IsUnit ((O.P T S).bwd h) := by
      obtain ⟨o, t, e⟩ := pbwd_spec hL hO hT hS h
      exact unit_of_comp_units hL hO o hw hw₂ δdeg hwt (hw₂t.trans δs.symm) (t.trans hsrc)
        (by rw [hwe, e, hB])
    simp only [NormOps.keep, i1.2, i2.2, hnohit, Bool.and_self, Bool.not_true, Bool.or_false] at hkeep
    cases hkeep
  · -- (ii) regular components
    intro (i : Fin (T.len + 1))
    rw [ZMap.regCN_val (ZMap.mk ((O.P T S).restrict (O.σ T S) O.inv) T _ _ _ _) i]
    change Factors L (L.comp (chain (O.P T S) (O.σ T S) O.inv i) (O.dR T S i)) (Drc i)
    have cs := chain_spec hL hO (P_ok hL hO hT hS) σ_strictMono (ins_hid hL hO hT hS) i
    exact factors_trans hL (dR_ok hL hO hT hS i) (hd'.ok.regC_ok i) ⟨_, cs.1.1, cs.2.2, rfl⟩ (hreg i)
  · -- (iii) singular components
    intro (k : Fin (O.kept T S).length) j hj
    have hσk : O.σ T S k = D j := Fin.ext hj.symm
    change Factors L (L.comp (L.id (L.src (O.dS T S (O.σ T S k)))) (O.dS T S (O.σ T S k))) (Ds j)
    rw [hL.id_comp _ (dS_ok hL hO hT hS _), hσk]
    apply hO.norm_least _ _ (hT.sing_ok _) (sSink_ok hL hO hT hS _) _ (hd'.singC j) (Dst j)
    have hcs : Dr (D j).castSucc = j.castSucc := by rw [hDr]; exact regDual_castSucc_hit hDs j
    have hsu : Dr (D j).succ = j.succ := by rw [hDr]; exact regDual_succ_hit hDs j
    intro x hx
    simp only [NormOps.sSink, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · obtain ⟨ψ, oψ, tψ, eψ⟩ := hreg (D j).castSucc
      have hl := hd'.ok.left (D j) j hcs rfl
      dsimp only at hl
      refine ⟨L.comp ψ (N'.fwd j), hL.comp_ok _ _ oψ (hN'.fwd_ok j) (by rw [tψ, Drs, hcs, hN'.fwd_src]),
        by rw [hL.tgt_comp _ _ (by rw [tψ, Drs, hcs, hN'.fwd_src]), hN'.fwd_tgt, Dss], ?_⟩
      unfold NormOps.legA
      rw [hL.assoc _ _ _ oψ (hN'.fwd_ok j) (hd'.ok.singC_ok j) (by rw [tψ, Drs, hcs, hN'.fwd_src])
        (by rw [hN'.fwd_tgt, Dss]), hl, ← hL.assoc _ _ _ oψ (hd'.ok.regC_ok _) (hT.fwd_ok _) tψ
        (by rw [Drt, hT.fwd_src]), eψ]
    · obtain ⟨ψ, oψ, tψ, eψ⟩ := hreg (D j).succ
      have hl := hd'.ok.right (D j) j hsu rfl
      dsimp only at hl
      refine ⟨L.comp ψ (N'.bwd j), hL.comp_ok _ _ oψ (hN'.bwd_ok j) (by rw [tψ, Drs, hsu, hN'.bwd_src]),
        by rw [hL.tgt_comp _ _ (by rw [tψ, Drs, hsu, hN'.bwd_src]), hN'.bwd_tgt, Dss], ?_⟩
      unfold NormOps.legB
      rw [hL.assoc _ _ _ oψ (hN'.bwd_ok j) (hd'.ok.singC_ok j) (by rw [tψ, Drs, hsu, hN'.bwd_src])
        (by rw [hN'.bwd_tgt, Dss]), hl, ← hL.assoc _ _ _ oψ (hd'.ok.regC_ok _) (hT.bwd_ok _) tψ
        (by rw [Drt, hT.bwd_src]), eψ]
    · obtain ⟨f, hf, t, ht, rfl⟩ := mem_singSink.mp hx
      obtain ⟨g, go, gc, ge⟩ := hfac f hf
      change ZMap.comp g (ZMap.mk N' T D Dr Ds Drc) = f at ge
      subst ge
      obtain ⟨A, N0, s, r, sc, rc⟩ := g
      change N0 = N' at gc; subst gc
      revert t
      rw [ZMap.comp_mk]
      intro t ht _
      have hst : s t = j := hDs.injective (Fin.ext ht)
      refine ⟨sc t, go.singC_ok t, by rw [go.singC_tgt]; change N0.sing (s t) = _; rw [hst, Dss], ?_⟩
      change L.comp (sc t) (Ds j) = L.comp (sc t) (Ds (s t))
      rw [hst]

end Construction

end Diagram.Theory.Normalize.Relative
