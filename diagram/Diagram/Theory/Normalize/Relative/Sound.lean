module

public import Diagram.Theory.Normalize.Relative.Restrict
public import Mathlib.Data.List.Sort

/-!
# Soundness of the construction at `L.zz`

For a valid zigzag `T` and a valid sink `S` into it, `O.normZ T S` is a degeneracy
of `L.zz` into `T` and every map of `S` factors through it (HRV Construction
`constr:normalisation`, steps 1–5; the factorisations of steps 3 and 4).
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level} {O : NormOps L} (hL : Lawful L) (hO : O.Correct)

set_option linter.unusedSectionVars false

theorem regCN_ok {T : Zigzag L} (f : ZMap L) (hf : f.OK) (hc : f.cod = T) (i : Fin (T.len + 1)) :
    L.MorOK (f.regCN i.val) ∧ L.tgt (f.regCN i.val) = T.reg i := by
  obtain ⟨A, T', F, Fr, Fs, Frc⟩ := f
  simp only at hc; subst hc
  rw [ZMap.regCN_val (ZMap.mk A T' F Fr Fs Frc) i]
  exact ⟨hf.regC_ok i, hf.regC_tgt i⟩

theorem singC_ok_tgt {T : Zigzag L} (f : ZMap L) (hf : f.OK) (hc : f.cod = T) (t : Fin f.dom.len)
    (h : Fin T.len) (hv : (f.sing t).val = h.val) :
    L.MorOK (f.singC t) ∧ L.tgt (f.singC t) = T.sing h := by
  obtain ⟨A, T', F, Fr, Fs, Frc⟩ := f
  simp only at hc; subst hc
  refine ⟨hf.singC_ok t, ?_⟩
  rw [hf.singC_tgt t]
  have hv' : F t = h := Fin.ext hv
  change T'.sing (F t) = T'.sing h
  rw [hv']

theorem mem_singSink {S : List (ZMap L)} {n : ℕ} {x : L.Mor} :
    x ∈ singSink S n ↔ ∃ f ∈ S, ∃ t : Fin f.dom.len, (f.sing t).val = n ∧ f.singC t = x := by
  unfold singSink
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨f, hf, t, ht⟩
    split at ht
    · exact ⟨f, hf, t, by assumption, Option.some.inj ht⟩
    · cases ht
  · rintro ⟨f, hf, t, h1, h2⟩
    exact ⟨f, hf, t, by rw [ite_eq_left_iff.mpr (fun c => absurd h1 c) |>.trans rfl, h2]⟩

theorem hitBy_iff {S : List (ZMap L)} {n : ℕ} :
    hitBy S n = true ↔ ∃ f ∈ S, ∃ t : Fin f.dom.len, (f.sing t).val = n := by
  unfold hitBy
  simp

theorem factors_id_target (hL : Lawful L) {g : L.Mor} {a : L.Obj} (hg : L.MorOK g) (ht : L.tgt g = a) :
    Factors L g (L.id a) := ⟨g, hg, by rw [hL.src_id, ht], by rw [← ht, hL.comp_id _ hg]⟩

theorem comp_sing_exists (g d : ZMap L) (h : g.cod = d.dom) (t : Fin g.dom.len) :
    ∃ t' : Fin (ZMap.comp g d).dom.len,
      ((ZMap.comp g d).sing t').val = (d.sing (Fin.cast (congrArg Zigzag.len h) (g.sing t))).val := by
  obtain ⟨A, Y, s, r, sc, rc⟩ := g
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := d
  simp only at h; subst h
  rw [ZMap.comp_mk]
  exact ⟨t, rfl⟩

/-- A valid sink of zigzag maps into `T`. -/
abbrev ZSinkOK (T : Zigzag L) (S : List (ZMap L)) : Prop := SinkOK L.zz T S

section Construction

variable {T : Zigzag L} (hT : T.OK) {S : List (ZMap L)} (hS : ZSinkOK T S)
include hL hO hT hS

theorem regSink_ok (i : Fin (T.len + 1)) : SinkOK L (T.reg i) (regSink S i.val) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  exact regCN_ok f (hS f hf).1 (hS f hf).2 i

theorem dR_deg (i) : O.Deg (O.dR T S i) := hO.norm_deg _ _ (hT.reg_ok i) (regSink_ok hL hO hT hS i)
theorem dR_tgt (i) : L.tgt (O.dR T S i) = T.reg i := hO.norm_tgt _ _ (hT.reg_ok i) (regSink_ok hL hO hT hS i)
theorem dR_ok (i) : L.MorOK (O.dR T S i) := hO.deg_ok _ (dR_deg hL hO hT hS i)

theorem legA_ok (h : Fin T.len) : L.MorOK (O.legA T S h) ∧ L.tgt (O.legA T S h) = T.sing h := by
  have e : L.tgt (O.dR T S h.castSucc) = L.src (T.fwd h) := by rw [dR_tgt hL hO hT hS, hT.fwd_src]
  exact ⟨hL.comp_ok _ _ (dR_ok hL hO hT hS _) (hT.fwd_ok h) e, by rw [NormOps.legA, hL.tgt_comp _ _ e, hT.fwd_tgt]⟩

theorem legB_ok (h : Fin T.len) : L.MorOK (O.legB T S h) ∧ L.tgt (O.legB T S h) = T.sing h := by
  have e : L.tgt (O.dR T S h.succ) = L.src (T.bwd h) := by rw [dR_tgt hL hO hT hS, hT.bwd_src]
  exact ⟨hL.comp_ok _ _ (dR_ok hL hO hT hS _) (hT.bwd_ok h) e, by rw [NormOps.legB, hL.tgt_comp _ _ e, hT.bwd_tgt]⟩

theorem legA_src (h : Fin T.len) : L.src (O.legA T S h) = L.src (O.dR T S h.castSucc) :=
  hL.src_comp _ _ (by rw [dR_tgt hL hO hT hS, hT.fwd_src])

theorem legB_src (h : Fin T.len) : L.src (O.legB T S h) = L.src (O.dR T S h.succ) :=
  hL.src_comp _ _ (by rw [dR_tgt hL hO hT hS, hT.bwd_src])

theorem sSink_ok (h : Fin T.len) : SinkOK L (T.sing h) (O.sSink T S h) := by
  intro x hx
  simp only [NormOps.sSink, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · exact legA_ok hL hO hT hS h
  · exact legB_ok hL hO hT hS h
  · obtain ⟨f, hf, t, ht, rfl⟩ := mem_singSink.mp hx
    exact singC_ok_tgt f (hS f hf).1 (hS f hf).2 t h ht

theorem dS_deg (h) : O.Deg (O.dS T S h) := hO.norm_deg _ _ (hT.sing_ok h) (sSink_ok hL hO hT hS h)
theorem dS_tgt (h) : L.tgt (O.dS T S h) = T.sing h := hO.norm_tgt _ _ (hT.sing_ok h) (sSink_ok hL hO hT hS h)
theorem dS_ok (h) : L.MorOK (O.dS T S h) := hO.deg_ok _ (dS_deg hL hO hT hS h)

theorem dS_factors (h) : ∀ x ∈ O.sSink T S h, Factors L x (O.dS T S h) :=
  hO.norm_factors _ _ (hT.sing_ok h) (sSink_ok hL hO hT hS h)

theorem pfwd_spec (h : Fin T.len) :
    L.MorOK ((O.P T S).fwd h) ∧ L.tgt ((O.P T S).fwd h) = L.src (O.dS T S h) ∧
      L.comp ((O.P T S).fwd h) (O.dS T S h) = O.legA T S h :=
  fac_spec hL hO (dS_deg hL hO hT hS h) (dS_factors hL hO hT hS h _ (by simp [NormOps.sSink]))

theorem pbwd_spec (h : Fin T.len) :
    L.MorOK ((O.P T S).bwd h) ∧ L.tgt ((O.P T S).bwd h) = L.src (O.dS T S h) ∧
      L.comp ((O.P T S).bwd h) (O.dS T S h) = O.legB T S h :=
  fac_spec hL hO (dS_deg hL hO hT hS h) (dS_factors hL hO hT hS h _ (by simp [NormOps.sSink]))

theorem pfwd_src (h : Fin T.len) : L.src ((O.P T S).fwd h) = L.src (O.dR T S h.castSucc) := by
  rw [← legA_src hL hO hT hS, ← (pfwd_spec hL hO hT hS h).2.2, hL.src_comp _ _ (pfwd_spec hL hO hT hS h).2.1]

theorem pbwd_src (h : Fin T.len) : L.src ((O.P T S).bwd h) = L.src (O.dR T S h.succ) := by
  rw [← legB_src hL hO hT hS, ← (pbwd_spec hL hO hT hS h).2.2, hL.src_comp _ _ (pbwd_spec hL hO hT hS h).2.1]

theorem P_ok : (O.P T S).OK where
  reg_ok i := hL.src_ok _ (dR_ok hL hO hT hS i)
  sing_ok h := hL.src_ok _ (dS_ok hL hO hT hS h)
  fwd_ok h := (pfwd_spec hL hO hT hS h).1
  bwd_ok h := (pbwd_spec hL hO hT hS h).1
  fwd_src h := pfwd_src hL hO hT hS h
  fwd_tgt h := (pfwd_spec hL hO hT hS h).2.1
  bwd_src h := pbwd_src hL hO hT hS h
  bwd_tgt h := (pbwd_spec hL hO hT hS h).2.1

theorem dPar_ok : (O.dPar T S).OK where
  dom_ok := P_ok hL hO hT hS
  cod_ok := hT
  mono := fun _ _ h => h
  reg_eq := (regDual_id T.len).symm
  singC_ok := dS_ok hL hO hT hS
  regC_ok := dR_ok hL hO hT hS
  singC_src _ := rfl
  singC_tgt := dS_tgt hL hO hT hS
  regC_src _ := rfl
  regC_tgt := dR_tgt hL hO hT hS
  left i j _ h₂ := by
    change j = i at h₂; subst h₂
    exact (pfwd_spec hL hO hT hS j).2.2
  right i j _ h₂ := by
    change j = i at h₂; subst h₂
    exact (pbwd_spec hL hO hT hS j).2.2
  inner j j' h₁ h₂ := by
    change j = j' at h₂; subst h₂; omega
  empty i h := by
    change i.castSucc = i.succ at h
    exact absurd (congrArg Fin.val h) (by simp)

theorem dPar_deg : NormOps.DegZ O.Deg (O.dPar T S) where
  ok := dPar_ok hL hO hT hS
  strict := fun _ _ h => h
  singC := dS_deg hL hO hT hS
  regC := dR_deg hL hO hT hS
  unhit h hh := absurd rfl (hh h)

theorem keep_false (h : Fin T.len) (hk : O.keep T S h = false) :
    (O.P T S).fwd h = L.id ((O.P T S).reg h.castSucc) ∧
      (O.P T S).bwd h = L.id ((O.P T S).reg h.succ) ∧ hitBy S h.val = false := by
  simp only [NormOps.keep, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  have hP := P_ok hL hO hT hS
  rw [hO.isId_iff _ (hP.fwd_ok h), pfwd_src hL hO hT hS] at h1
  rw [hO.isId_iff _ (hP.bwd_ok h), pbwd_src hL hO hT hS] at h2
  exact ⟨h1, h2, h3⟩

omit hL hO hT hS in
theorem σ_strictMono : StrictMono (O.σ T S) := by
  exact (List.Pairwise.sortedLT ((List.pairwise_lt_finRange T.len).filter _)).strictMono_get

omit hL hO hT hS in
theorem mem_range_σ (h : Fin T.len) : (∃ k, O.σ T S k = h) ↔ O.keep T S h = true := by
  constructor
  · rintro ⟨k, rfl⟩
    have := List.get_mem (O.kept T S) k
    exact (List.mem_filter.mp this).2
  · intro hk
    have hm : h ∈ O.kept T S := List.mem_filter.mpr ⟨List.mem_finRange h, hk⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
    exact ⟨k, hk⟩

theorem ins_hid : ∀ h : Fin (O.P T S).len, (∀ k, O.σ T S k ≠ h) →
    (O.P T S).fwd h = L.id ((O.P T S).reg h.castSucc) ∧ (O.P T S).bwd h = L.id ((O.P T S).reg h.succ) := by
  intro h hh
  have hk : O.keep T S h = false := by
    by_contra hc
    obtain ⟨k, hk⟩ := (mem_range_σ (O := O) (T := T) (S := S) h).mpr (by simpa using hc)
    exact hh k hk
  obtain ⟨a, b, -⟩ := keep_false hL hO hT hS h hk
  exact ⟨a, b⟩

theorem ins_deg : NormOps.DegZ O.Deg (insMap (O.P T S) (O.σ T S)) :=
  insMap_deg hL hO (P_ok hL hO hT hS) σ_strictMono (ins_hid hL hO hT hS)

theorem normZ_deg : NormOps.DegZ O.Deg (O.normZ T S) :=
  zz_deg_comp hL hO _ _ (ins_deg hL hO hT hS) (dPar_deg hL hO hT hS) rfl

theorem normZ_cod : (O.normZ T S).cod = T := ZMap.comp_cod _ _ rfl

/-- Every sink map factors through the parallel degeneracy. -/
theorem factors_dPar (f : ZMap L) (hf : f ∈ S) : Factors L.zz f (O.dPar T S) := by
  obtain ⟨fo, fc⟩ := hS f hf
  have fc' : f.cod = T := fc
  apply zz_factors_of hL hO _ f (dPar_deg hL hO hT hS) fo fc
  · intro t
    exact ⟨⟨(f.sing t).val, by
      have := (f.sing t).isLt; have e := congrArg Zigzag.len fc'; show _ < T.len; omega⟩, rfl⟩
  · intro i
    exact hO.norm_factors _ _ (hT.reg_ok i) (regSink_ok hL hO hT hS i) _ (List.mem_map_of_mem hf)
  · intro t k hk
    apply hO.norm_factors _ _ (hT.sing_ok k) (sSink_ok hL hO hT hS k)
    simp only [NormOps.sSink, List.mem_cons]
    exact Or.inr (Or.inr (mem_singSink.mpr ⟨f, hf, t, hk.symm, rfl⟩))

/-- Every sink map factors through the relative normalisation. -/
theorem normZ_factors (f : ZMap L) (hf : f ∈ S) : Factors L.zz f (O.normZ T S) := by
  have hP := P_ok hL hO hT hS
  have hins := ins_deg hL hO hT hS
  have key : ∀ g : ZMap L, g.OK → g.cod = O.P T S → ZMap.comp g (O.dPar T S) = f →
      Factors L.zz f (O.normZ T S) := by
    intro g go gc ge
    have h2 : Factors L.zz g (insMap (O.P T S) (O.σ T S)) := by
      apply zz_factors_of hL hO _ g hins go gc
      · intro t
        have hkeep : O.keep T S ⟨(g.sing t).val, by
            have := (g.sing t).isLt; have e := congrArg Zigzag.len gc; show _ < T.len
            change g.cod.len = T.len at e; omega⟩ = true := by
          simp only [NormOps.keep, Bool.or_eq_true]
          right
          obtain ⟨t', ht'⟩ := comp_sing_exists g (O.dPar T S) (gc : g.cod = (O.dPar T S).dom) t
          subst ge
          exact hitBy_iff.mpr ⟨_, hf, t', ht'⟩
        obtain ⟨k, hk⟩ := (mem_range_σ (O := O) (T := T) (S := S) _).mpr hkeep
        exact ⟨k, by change (O.σ T S k).val = _; rw [hk]⟩
      · intro i
        have := regCN_ok g go gc i
        exact factors_id_target hL this.1 this.2
      · intro t k hk
        have := singC_ok_tgt g go gc t (O.σ T S k) hk.symm
        exact factors_id_target hL this.1 this.2
    obtain ⟨gN, gNo, gNc, gNe⟩ := h2
    refine ⟨gN, gNo, by rw [gNc]; exact (ZMap.comp_dom (insMap (O.P T S) (O.σ T S)) (O.dPar T S)).symm, ?_⟩
    change ZMap.comp gN (ZMap.comp (insMap (O.P T S) (O.σ T S)) (O.dPar T S)) = f
    change ZMap.comp gN (insMap (O.P T S) (O.σ T S)) = g at gNe
    rw [← zz_assoc hL _ _ _ gNo hins.ok (dPar_ok hL hO hT hS) gNc rfl, gNe, ge]
  obtain ⟨gP, gPo, gPc, gPe⟩ := factors_dPar hL hO hT hS f hf
  exact key gP gPo gPc gPe

end Construction

end Diagram.Theory.Normalize.Relative
