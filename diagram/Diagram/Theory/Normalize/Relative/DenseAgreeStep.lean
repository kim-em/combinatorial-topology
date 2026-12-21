module

public import Diagram.Theory.Normalize.Relative.DenseAgreeTop

/-!
# The inductive step of the comparison of HRV normalisation with `NF`

For a valid dense bundle `E` labelled in `M.zz`, a bundle `W` over the total poset of `E`
and degeneracies `D' w : W.fib w → (unfold E).fib w` that are HRV's relative normalisations
for their sinks and natural in the arrows of the total poset (`StepHyp`), the slice
degeneracies of HRV's relative normalisation of every fibre of `E`, for the sink of
`stepD` (the re-insertion degeneracies of stage 1 of `fold W` with components `D'`), are
the components of `D'`:

* `step_hR`: regular slices.  The sinks have the same members: the regular components of
  the sink of `stepD` are the regular-cross arrows of the total poset.
* `step_hS`: singular slices.  HRV's sink is contained in the sink of the total poset; the
  extra singular-cross components, from singular heights that stage 1 of `fold W` deletes,
  factor through HRV's slice degeneracy (`factor_deleted`: by the `left` and `inner` laws
  of the cross map, along the run of deleted heights).
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open scoped Diagram.Theory.Normalize.IterDec

open Diagram.Theory.Shape Diagram.Theory.Normalize ZBundle LInt

set_option linter.unusedSectionVars false

/-! ## Helpers -/

theorem vtx_inj (B : OBundle) {b b' : Fin B.n} {p : Pos (B.len b)} {p' : Pos (B.len b')}
    (h : B.vtx b p = B.vtx b' p') : b = b' ∧ p.val = p'.val := by
  have := congrArg B.vdec h
  rw [B.vdec_vtx, B.vdec_vtx] at this
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj this
  exact ⟨rfl, by rw [eq_of_heq hp]⟩

theorem exists_enc (B : OBundle) (e : Fin B.total.na) : ∃ t, e = B.enc t :=
  ⟨B.dec e, (B.enc_dec e).symm⟩

theorem zfwd_congr {L : Level} {Z Z' : Zigzag L} (e : Z = Z') (j : Fin Z.len) (j' : Fin Z'.len)
    (hj : j.val = j'.val) : Z.fwd j = Z'.fwd j' := by
  subst e; rw [Fin.ext hj]

theorem zbwd_congr {L : Level} {Z Z' : Zigzag L} (e : Z = Z') (j : Fin Z.len) (j' : Fin Z'.len)
    (hj : j.val = j'.val) : Z.bwd j = Z'.bwd j' := by
  subst e; rw [Fin.ext hj]

/-- The sink of a family of valid maps into the fibres of a valid bundle is valid. -/
theorem sinkOf_ok {G : Graph} {M : Level} (hM : Lawful M) {U : ZBundle G M} (hU : U.OK)
    {d : Fin G.n → ZMap M} (hd : ∀ w, (d w).OK) (hdc : ∀ w, (d w).cod = U.fib w) (w : Fin G.n) :
    SinkOK M.zz (U.fib w) (sinkOf U d w) := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := mem_sinkOf.mp hf
  refine ⟨zz_comp_ok hM _ _ (hd _) (hU.map_ok e) ((hdc _).trans (hU.dom e).symm), ?_⟩
  show (ZMap.comp _ _).cod = _
  rw [ZMap.comp_cod _ _ ((hdc _).trans (hU.dom e).symm), hU.cod e, he]

/-! ## Deleted singular heights factor -/

/-- **Components of a cross map at deleted heights factor.**  Let `f` be a valid zigzag map,
`h` a target singular height, and `Fac` a property closed under precomposition (factoring
through a fixed map).  Suppose that at every retained source height `j` over `h` the
composite `ds j ≫ f.singC j` has `Fac`; that at deleted heights `ds j = dr j ≫ fwd j`; that
`ds` is natural along the backward legs; that the regular composite at `h` factors through
`drY h`; and that `drY h ≫ fwd h` has `Fac`.  Then every `ds j ≫ f.singC j` over `h` has
`Fac`. -/
theorem factor_deleted {K : Level} (hK : Lawful K) (f : ZMap K) (hf : f.OK) (h : Fin f.cod.len)
    (Fac : K.Mor → Prop)
    (hFac : ∀ g m, K.MorOK g → K.MorOK m → K.tgt g = K.src m → Fac m → Fac (K.comp g m))
    (R : Fin f.dom.len → Bool)
    (dr : Fin (f.dom.len + 1) → K.Mor) (ds : Fin f.dom.len → K.Mor)
    (drY : Fin (f.cod.len + 1) → K.Mor) (wb : Fin f.dom.len → K.Mor)
    (dr_ok : ∀ p, K.MorOK (dr p)) (dr_tgt : ∀ p, K.tgt (dr p) = f.dom.reg p)
    (ds_ok : ∀ j, K.MorOK (ds j)) (ds_tgt : ∀ j, K.tgt (ds j) = f.dom.sing j)
    (drY_ok : ∀ i, K.MorOK (drY i)) (drY_tgt : ∀ i, K.tgt (drY i) = f.cod.reg i)
    (wb_ok : ∀ j, K.MorOK (wb j)) (wb_tgt : ∀ j, K.tgt (wb j) = K.src (ds j))
    (hret : ∀ j, R j = true → f.sing j = h → Fac (K.comp (ds j) (f.singC j)))
    (hdel : ∀ j, R j = false → ds j = K.comp (dr j.castSucc) (f.dom.fwd j))
    (hbwd : ∀ j, K.comp (wb j) (ds j) = K.comp (dr j.succ) (f.dom.bwd j))
    (hrc : Factors K (K.comp (dr (f.reg h.castSucc)) (f.regC h.castSucc)) (drY h.castSucc))
    (hleg : Fac (K.comp (drY h.castSucc) (f.cod.fwd h))) :
    ∀ j, f.sing j = h → Fac (K.comp (ds j) (f.singC j)) := by
  have hX := hf.dom_ok
  have hY := hf.cod_ok
  suffices H : ∀ n (j : Fin f.dom.len), j.val = n → f.sing j = h →
      Fac (K.comp (ds j) (f.singC j)) from fun j => H _ j rfl
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro j hjn hsing
    cases hR : R j
    case true => exact hret j hR hsing
    rw [hdel j hR, hK.assoc _ _ _ (dr_ok _) (hX.fwd_ok j) (hf.singC_ok j)
      (by rw [dr_tgt, hX.fwd_src]) (by rw [hX.fwd_tgt, hf.singC_src])]
  -- the leftmost case: `j` is the first height over `h`
  · have hreg : f.reg h.castSucc = j.castSucc := by
      rw [hf.reg_eq]
      apply regDual_ext hf.mono
      intro k
      simp only [Fin.val_castSucc]
      constructor
      · intro hk; omega
      · intro hk
        by_contra hc
        have := hf.mono (show j ≤ k from Fin.le_def.mpr (by omega))
        rw [hsing] at this
        exact absurd hk (not_lt.mpr (Fin.le_def.mp this))
    rw [hf.left h j hreg hsing,
      ← hK.assoc _ _ _ (dr_ok _) (hf.regC_ok _) (hY.fwd_ok h)
        (by rw [dr_tgt, hf.regC_src, hreg]) (by rw [hf.regC_tgt, hY.fwd_src])]
    obtain ⟨g, hg, hgt, hge⟩ := hrc
    rw [hreg] at hge
    rw [← hge, hK.assoc _ _ _ hg (drY_ok _) (hY.fwd_ok h) hgt (by rw [drY_tgt, hY.fwd_src])]
    exact hFac _ _ hg (hK.comp_ok _ _ (drY_ok _) (hY.fwd_ok h) (by rw [drY_tgt, hY.fwd_src]))
      (by rw [hgt, hK.src_comp _ _ (by rw [drY_tgt, hY.fwd_src])]) hleg
  · by_cases hleft : ∀ j0 : Fin f.dom.len, j0.val + 1 = j.val → f.sing j0 ≠ h
    · have hreg : f.reg h.castSucc = j.castSucc := by
        rw [hf.reg_eq]
        apply regDual_ext hf.mono
        intro k
        simp only [Fin.val_castSucc]
        constructor
        · intro hk
          have hj0 : j.val - 1 < f.dom.len := by omega
          have hne := hleft ⟨j.val - 1, hj0⟩ (by simp only; omega)
          have hle := hf.mono (show (⟨j.val - 1, hj0⟩ : Fin f.dom.len) ≤ j from
            Fin.le_def.mpr (by simp only; omega))
          rw [hsing] at hle
          have hlt : (f.sing ⟨j.val - 1, hj0⟩).val < h.val :=
            lt_of_le_of_ne (Fin.le_def.mp hle) (fun e => hne (Fin.ext e))
          have := hf.mono (show k ≤ ⟨j.val - 1, hj0⟩ from Fin.le_def.mpr (by simp only; omega))
          exact lt_of_le_of_lt (Fin.le_def.mp this) hlt
        · intro hk
          by_contra hc
          have := hf.mono (show j ≤ k from Fin.le_def.mpr (by omega))
          rw [hsing] at this
          exact absurd hk (not_lt.mpr (Fin.le_def.mp this))
      rw [hf.left h j hreg hsing,
        ← hK.assoc _ _ _ (dr_ok _) (hf.regC_ok _) (hY.fwd_ok h)
          (by rw [dr_tgt, hf.regC_src, hreg]) (by rw [hf.regC_tgt, hY.fwd_src])]
      obtain ⟨g, hg, hgt, hge⟩ := hrc
      rw [hreg] at hge
      rw [← hge, hK.assoc _ _ _ hg (drY_ok _) (hY.fwd_ok h) hgt (by rw [drY_tgt, hY.fwd_src])]
      exact hFac _ _ hg (hK.comp_ok _ _ (drY_ok _) (hY.fwd_ok h) (by rw [drY_tgt, hY.fwd_src]))
        (by rw [hgt, hK.src_comp _ _ (by rw [drY_tgt, hY.fwd_src])]) hleg
    · push Not at hleft
      obtain ⟨j0, hj0v, hs0⟩ := hleft
      have hin := hf.inner j0 j hj0v.symm (hs0.trans hsing.symm)
      have hjj : j.castSucc = j0.succ := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      rw [← hin, hjj,
        ← hK.assoc _ _ _ (dr_ok _) (hX.bwd_ok j0) (hf.singC_ok j0)
          (by rw [dr_tgt, hX.bwd_src]) (by rw [hX.bwd_tgt, hf.singC_src]),
        ← hbwd j0,
        hK.assoc _ _ _ (wb_ok j0) (ds_ok j0) (hf.singC_ok j0) (wb_tgt j0)
          (by rw [ds_tgt, hf.singC_src])]
      exact hFac _ _ (wb_ok j0) (hK.comp_ok _ _ (ds_ok j0) (hf.singC_ok j0) (by rw [ds_tgt, hf.singC_src]))
        (by rw [wb_tgt, hK.src_comp _ _ (by rw [ds_tgt, hf.singC_src])])
        (ih j0 (by omega) hs0)

/-! ## The step -/

section Step

variable {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor] {G : Graph}

/-- Hypotheses on the degeneracies `D'` of the unfolding of `E`: HRV's relative
normalisations for their sinks, HRV degeneracies from `W`, natural in the arrows of the
total poset. -/
structure StepHyp (O : NormOps M) (E : ZBundle G M.zz) (hE : E.OK)
    (W : ZBundle (E.toO hE.typed).total M) (D' : Fin (E.toO hE.typed).nV → ZMap M) : Prop where
  eq : ∀ w, D' w = O.normZ ((E.unfold hE.typed).fib w) (sinkOf (E.unfold hE.typed) D' w)
  deg : ∀ w, NormOps.DegZ O.Deg (D' w)
  dom : ∀ w, (D' w).dom = W.fib w
  cod : ∀ w, (D' w).cod = (E.unfold hE.typed).fib w
  nat : ∀ e, ZMap.comp (W.map e) (D' ((E.toO hE.typed).total.tgt e)) =
    ZMap.comp (D' ((E.toO hE.typed).total.src e)) ((E.unfold hE.typed).map e)

/-- The re-insertion degeneracies of stage 1 of `fold W`, with components `D'`. -/
abbrev stepD (E : ZBundle G M.zz) (hE : E.OK) (W : ZBundle (E.toO hE.typed).total M)
    (D' : Fin (E.toO hE.typed).nV → ZMap M) : Fin G.n → ZMap M.zz :=
  insD (K := M.zz) E (fold (E.toO hE.typed) W) (fold_typed _ _) (fun _ => rfl)
    (fun v i => D' ((E.toO hE.typed).vtx v (rPos i)))
    (fun v j => D' ((E.toO hE.typed).vtx v (sPos j)))

variable {O : NormOps M} (hM : Lawful M) (hO : O.Correct) (hU : O.UnitsTrivial)
  {E : ZBundle G M.zz} {hE : E.OK} {W : ZBundle (E.toO hE.typed).total M}
  {D' : Fin (E.toO hE.typed).nV → ZMap M} (H : StepHyp O E hE W D')

/-- The regular components of the sink of `stepD` are the regular-cross arrows. -/
theorem regCN_stepD (a : Fin G.na) (i : Fin ((E.fib (G.tgt a)).len + 1)) :
    (ZMap.comp (stepD E hE W D' (G.src a)) (E.map a)).regCN i.val =
      ZMap.comp (D' ((E.toO hE.typed).total.src ((E.toO hE.typed).enc (.rc a i))))
        ((E.unfold hE.typed).map ((E.toO hE.typed).enc (.rc a i))) := by
  have hc := comp_regCN (stepD E hE W D' (G.src a)) (E.map a) (hE.dom a).symm (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i)
  rw [Fin.val_cast] at hc
  rw [hc, OBundle.total_src, unfold_map_rc]
  show ZMap.comp (D' _) _ = ZMap.comp (D' _) _
  congr 2
  simp only [OBundle.TArr.src]
  congr 2
  apply Fin.ext
  have hle := ((E.map a).reg (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i)).isLt
  have hl := congrArg Zigzag.len (hE.dom a)
  have hl2 : (stepD E hE W D' (G.src a)).cod.len = (E.fib (G.src a)).len := rfl
  show min _ _ = _
  rw [Nat.min_eq_left (by omega), (hE.map_ok a).reg_eq]
  exact regDual_val_congr (E.map a).sing ((E.toO hE.typed).sing a) hl (fun j => rfl) _ _ rfl

include H in
theorem mem_regSink_stepD (v : Fin G.n) (i : Fin ((E.fib v).len + 1)) (f : ZMap M) :
    f ∈ sinkOf (E.unfold hE.typed) D' ((E.toO hE.typed).vtx v (rPos i)) ↔
      f ∈ regSink (sinkOf E (stepD E hE W D') v) i.val := by
  constructor
  · intro hf
    obtain ⟨e, he, rfl⟩ := mem_sinkOf.mp hf
    obtain ⟨t, rfl⟩ := exists_enc _ e
    rw [OBundle.total_tgt] at he
    cases t with
    | fwd b j =>
      have := (vtx_inj _ he).2; simp only [sPos_val, rPos_val] at this; omega
    | bwd b j =>
      have := (vtx_inj _ he).2; simp only [sPos_val, rPos_val] at this; omega
    | sc a j =>
      have := (vtx_inj _ he).2; simp only [sPos_val, rPos_val] at this; omega
    | rc a i' =>
      obtain ⟨e1, e2⟩ := vtx_inj _ he
      subst e1
      obtain rfl : i' = i := Fin.ext (by simp only [rPos_val] at e2; omega)
      exact List.mem_map.mpr ⟨_, mem_sinkOf.mpr ⟨a, rfl, rfl⟩, regCN_stepD a i'⟩
  · intro hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨a, ha, rfl⟩ := mem_sinkOf.mp hg
    subst ha
    rw [regCN_stepD]
    exact mem_sinkOf.mpr ⟨_, by rw [OBundle.total_tgt]; rfl, rfl⟩

include hM hO hU H in
/-- **Regular slices.** -/
theorem step_hR (v : Fin G.n) (i : Fin ((E.fib v).len + 1)) :
    O.zz.dR (E.fib v) (sinkOf E (stepD E hE W D') v) i = D' ((E.toO hE.typed).vtx v (rPos i)) := by
  have hT := unfold_fib_rPos E hE.typed v i
  have h₁ : SinkOK M.zz ((E.fib v).reg i)
      (sinkOf (E.unfold hE.typed) D' ((E.toO hE.typed).vtx v (rPos i))) := by
    have := sinkOf_ok hM (unfold_ok hE) (fun w => (H.deg w).ok) H.cod ((E.toO hE.typed).vtx v (rPos i))
    rwa [hT] at this
  rw [H.eq]
  show O.normZ ((E.fib v).reg i) _ = O.normZ _ _
  rw [hT]
  symm
  exact norm_congr_of_mem (O := O.zz) hM.zz (hO.zz hM) (hU.zz hM) ((hE.fib_ok v).reg_ok i) h₁
    (fun f hf => (mem_regSink_stepD H v i f).mpr hf)
    (fun f hf => (hO.zz hM).norm_factors _ _ ((hE.fib_ok v).reg_ok i)
      (fun g hg => h₁ g ((mem_regSink_stepD H v i g).mpr hg)) f ((mem_regSink_stepD H v i f).mp hf))

include hM hO hU H in
/-- HRV's sink at a singular slice is contained in the sink of the total poset. -/
theorem mem_sSink_stepD (v : Fin G.n) (h : Fin (E.fib v).len) (x : ZMap M)
    (hx : x ∈ O.zz.sSink (E.fib v) (sinkOf E (stepD E hE W D') v) h) :
    x ∈ sinkOf (E.unfold hE.typed) D' ((E.toO hE.typed).vtx v (sPos h)) := by
  unfold NormOps.sSink at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · refine mem_sinkOf.mpr ⟨(E.toO hE.typed).enc (.fwd v h), by rw [OBundle.total_tgt]; rfl, ?_⟩
    rw [OBundle.total_src, unfold_map_fwd]
    show _ = ZMap.comp (O.zz.dR (E.fib v) _ h.castSucc) ((E.fib v).fwd h)
    rw [step_hR hM hO hU H]; rfl
  rcases List.mem_cons.mp hx with rfl | hx
  · refine mem_sinkOf.mpr ⟨(E.toO hE.typed).enc (.bwd v h), by rw [OBundle.total_tgt]; rfl, ?_⟩
    rw [OBundle.total_src, unfold_map_bwd]
    show _ = ZMap.comp (O.zz.dR (E.fib v) _ h.succ) ((E.fib v).bwd h)
    rw [step_hR hM hO hU H]; rfl
  · obtain ⟨f, hf, t, ht, rfl⟩ := mem_singSink.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_sinkOf.mp hf
    subst ha
    refine (comp_singC_forall (stepD E hE W D' (G.src a)) (E.map a) (hE.dom a).symm
      (fun n m => n = h.val → (m : ZMap M) ∈ sinkOf (E.unfold hE.typed) D' ((E.toO hE.typed).vtx (G.tgt a) (sPos h)))).mpr ?_ t ht
    intro t0 t' et hs
    have e0 : t' = Fin.cast (congrArg Zigzag.len (hE.dom a)).symm
        ((fold (E.toO hE.typed) W).stage1 (fold_typed _ _) |>.back (G.src a) t0) := Fin.ext et
    subst e0
    refine mem_sinkOf.mpr ⟨(E.toO hE.typed).enc (.sc a
      (((fold (E.toO hE.typed) W).stage1 (fold_typed _ _)).back (G.src a) t0)), ?_, ?_⟩
    · rw [OBundle.total_tgt]
      show (E.toO hE.typed).vtx _ (sPos _) = _
      congr 2
      exact Fin.ext hs
    · rw [OBundle.total_src]
      erw [unfold_map_sc]
      rfl

include H in
/-- A retained source singular contributes its cross component to HRV's sink. -/
theorem mem_singSink_of_ret (a : Fin G.na) (j : Fin ((E.toO hE.typed).len (G.src a)))
    (hj : ((fold (E.toO hE.typed) W).toO (fold_typed _ _)).closureFam
        ((fold (E.toO hE.typed) W).X (fold_typed _ _)) (G.src a) j = true) :
    ZMap.comp (D' ((E.toO hE.typed).vtx (G.src a) (sPos j)))
        ((E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j)) ∈
      singSink (sinkOf E (stepD E hE W D') (G.tgt a)) ((E.toO hE.typed).sing a j).val := by
  have hr : Normalize.ret (((fold (E.toO hE.typed) W).stage1 (fold_typed _ _)).fib (G.src a)).map j
      = true := by
    exact (congrFun (stage1_ret (fold (E.toO hE.typed) W) (fold_typed _ _) (G.src a)) j).trans hj
  refine mem_singSink.mpr ⟨_, mem_sinkOf.mpr ⟨a, rfl, rfl⟩, ?_⟩
  refine (comp_singC_iff (stepD E hE W D' (G.src a)) (E.map a) (hE.dom a).symm
    (fun n m => n = ((E.toO hE.typed).sing a j).val ∧ (m : ZMap M) = ZMap.comp (D' ((E.toO hE.typed).vtx (G.src a) (sPos j)))
        ((E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j)))).mpr
    ⟨rIdx _ j hr, Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j, ?_, rfl, ?_⟩
  · show j.val = (((fold (E.toO hE.typed) W).stage1 (fold_typed _ _)).back _ (rIdx _ j hr)).val
    erw [bc_back_rIdx]
  · show ZMap.comp (D' ((E.toO hE.typed).vtx (G.src a)
      (sPos (((fold (E.toO hE.typed) W).stage1 (fold_typed _ _)).back _ (rIdx _ j hr))))) _ = _
    erw [bc_back_rIdx]

include hM hO hU H in
/-- **Every member of the sink of the total poset at a singular slice factors through HRV's
slice degeneracy.** -/
theorem factors_sSink_stepD (hW : W.OK) (hF : (fold (E.toO hE.typed) W).OK) (v : Fin G.n)
    (h : Fin (E.fib v).len) (f : ZMap M)
    (hf : f ∈ sinkOf (E.unfold hE.typed) D' ((E.toO hE.typed).vtx v (sPos h))) :
    Factors M.zz f (O.zz.norm ((E.fib v).sing h)
      (O.zz.sSink (E.fib v) (sinkOf E (stepD E hE W D') v) h)) := by
  have hMz := hM.zz
  have hOz := hO.zz hM
  have hTok := (hE.fib_ok v).sing_ok h
  have h₁ : SinkOK M.zz ((E.fib v).sing h)
      (sinkOf (E.unfold hE.typed) D' ((E.toO hE.typed).vtx v (sPos h))) := by
    have := sinkOf_ok hM (unfold_ok hE) (fun w => (H.deg w).ok) H.cod ((E.toO hE.typed).vtx v (sPos h))
    rwa [unfold_fib_sPos] at this
  have hS2 : SinkOK M.zz ((E.fib v).sing h) (O.zz.sSink (E.fib v) (sinkOf E (stepD E hE W D') v) h) :=
    fun x hx => h₁ x (mem_sSink_stepD hM hO hU H v h x hx)
  have hfac : ∀ x ∈ O.zz.sSink (E.fib v) (sinkOf E (stepD E hE W D') v) h,
      Factors M.zz x (O.zz.norm ((E.fib v).sing h) (O.zz.sSink (E.fib v) (sinkOf E (stepD E hE W D') v) h)) :=
    hOz.norm_factors _ _ hTok hS2
  have hN : M.zz.MorOK (O.zz.norm ((E.fib v).sing h)
      (O.zz.sSink (E.fib v) (sinkOf E (stepD E hE W D') v) h)) :=
    hOz.deg_ok _ (hOz.norm_deg _ _ hTok hS2)
  obtain ⟨e, he, rfl⟩ := mem_sinkOf.mp hf
  obtain ⟨t, rfl⟩ := exists_enc _ e
  rw [OBundle.total_tgt] at he
  cases t with
  | rc a i =>
    have := (vtx_inj _ he).2; simp only [sPos_val, rPos_val] at this; omega
  | fwd b j =>
    obtain ⟨e1, e2⟩ := vtx_inj _ he
    subst e1
    obtain rfl : j = h := Fin.ext (by simp only [sPos_val] at e2; omega)
    apply hfac
    rw [OBundle.total_src, unfold_map_fwd]
    unfold NormOps.sSink
    refine List.mem_cons.mpr (Or.inl ?_)
    show _ = ZMap.comp (O.zz.dR (E.fib b) _ j.castSucc) ((E.fib b).fwd j)
    rw [step_hR hM hO hU H]; rfl
  | bwd b j =>
    obtain ⟨e1, e2⟩ := vtx_inj _ he
    subst e1
    obtain rfl : j = h := Fin.ext (by simp only [sPos_val] at e2; omega)
    apply hfac
    rw [OBundle.total_src, unfold_map_bwd]
    unfold NormOps.sSink
    refine List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl ?_))
    show _ = ZMap.comp (O.zz.dR (E.fib b) _ j.succ) ((E.fib b).bwd j)
    rw [step_hR hM hO hU H]; rfl
  | sc a j =>
    obtain ⟨e1, e2⟩ := vtx_inj _ he
    subst e1
    have hjh : ((E.toO hE.typed).sing a j).val = h.val := by
      have e3 : 2 * ((E.toO hE.typed).sing a j).val + 1 = 2 * h.val + 1 := by
        rw [← sPos_val, ← sPos_val]; exact e2
      omega
    have hd := congrArg Zigzag.len (hE.dom a)
    have hc := congrArg Zigzag.len (hE.cod a)
    have key := factor_deleted hMz (E.map a) (hE.map_ok a) (Fin.cast hc.symm h)
      (fun m => Factors M.zz m (O.zz.norm ((E.fib (G.tgt a)).sing h)
        (O.zz.sSink (E.fib (G.tgt a)) (sinkOf E (stepD E hE W D') (G.tgt a)) h)))
      (fun g m hg hm hgm hFm => factors_trans hMz hm hN ⟨g, hg, hgm, rfl⟩ hFm)
      (fun j' => ((fold (E.toO hE.typed) W).toO (fold_typed _ _)).closureFam
        ((fold (E.toO hE.typed) W).X (fold_typed _ _)) (G.src a) (Fin.cast hd j'))
      (fun p => D' ((E.toO hE.typed).vtx (G.src a) (rPos (Fin.cast (congrArg (· + 1) hd) p))))
      (fun j' => D' ((E.toO hE.typed).vtx (G.src a) (sPos (Fin.cast hd j'))))
      (fun i => D' ((E.toO hE.typed).vtx (G.tgt a) (rPos (Fin.cast (congrArg (· + 1) hc) i))))
      (fun j' => W.map ((E.toO hE.typed).enc (.bwd (G.src a) (Fin.cast hd j'))))
      (fun p => (H.deg _).ok)
      (fun p => by
        show (D' _).cod = _
        rw [H.cod, unfold_fib_rPos]; exact zreg_congr (hE.dom a).symm _ _ rfl)
      (fun j' => (H.deg _).ok)
      (fun j' => by
        show (D' _).cod = _
        rw [H.cod, unfold_fib_sPos]; exact zsing_congr (hE.dom a).symm _ _ rfl)
      (fun i => (H.deg _).ok)
      (fun i => by
        show (D' _).cod = _
        rw [H.cod, unfold_fib_rPos]; exact zreg_congr (hE.cod a).symm _ _ rfl)
      (fun j' => hW.map_ok _)
      (fun j' => by
        show (W.map _).cod = (D' _).dom
        rw [hW.cod, OBundle.total_tgt, H.dom]; rfl)
      (fun j' hR hs => by
        apply hfac
        unfold NormOps.sSink
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        have hm := mem_singSink_of_ret H a (Fin.cast hd j') hR
        have hv : ((E.toO hE.typed).sing a (Fin.cast hd j')).val = h.val := by
          have := congrArg Fin.val hs; simpa using this
        rw [hv] at hm
        exact hm)
      (fun j' hR => by
        have hdel0 : Normalize.ret (((fold (E.toO hE.typed) W).stage1 (fold_typed _ _)).fib
            (G.src a)).map (Fin.cast hd j') = false :=
          (congrFun (stage1_ret (fold (E.toO hE.typed) W) (fold_typed _ _) (G.src a)) _).trans hR
        have htriv := Dense.triv_of_del (((fold (E.toO hE.typed) W).stage1 (fold_typed _ _)).fib
          (G.src a)) hdel0
        have hids := (triv_iff_ids hMz ((hF.fib_ok (G.src a))) _).mp htriv
        have nat := H.nat ((E.toO hE.typed).enc (.fwd (G.src a) (Fin.cast hd j')))
        rw [OBundle.total_tgt, OBundle.total_src, unfold_map_fwd] at nat
        simp only [OBundle.TArr.tgt, OBundle.TArr.src] at nat
        have h2 : (W.map ((E.toO hE.typed).enc (.fwd (G.src a) (Fin.cast hd j')))).cod =
            (D' ((E.toO hE.typed).vtx (G.src a) (sPos (Fin.cast hd j')))).dom := by
          rw [hW.cod, OBundle.total_tgt, H.dom]; rfl
        have h1 : W.map ((E.toO hE.typed).enc (.fwd (G.src a) (Fin.cast hd j'))) =
            ZMap.id (W.map ((E.toO hE.typed).enc (.fwd (G.src a) (Fin.cast hd j')))).dom := hids.1
        have h3 : (W.map ((E.toO hE.typed).enc (.fwd (G.src a) (Fin.cast hd j')))).cod =
            (W.map ((E.toO hE.typed).enc (.fwd (G.src a) (Fin.cast hd j')))).dom := by
          conv_lhs => rw [h1]
          rfl
        have e1 : W.map ((E.toO hE.typed).enc (.fwd (G.src a) (Fin.cast hd j'))) =
            ZMap.id (D' ((E.toO hE.typed).vtx (G.src a) (sPos (Fin.cast hd j')))).dom :=
          h1.trans (by rw [← h3, h2])
        rw [e1, zz_id_comp hM _ (H.deg _).ok] at nat
        show D' _ = ZMap.comp (D' _) ((E.map a).dom.fwd j')
        rw [nat]
        congr 1
        exact zfwd_congr (hE.dom a).symm _ _ rfl)
      (fun j' => by
        have nat := H.nat ((E.toO hE.typed).enc (.bwd (G.src a) (Fin.cast hd j')))
        rw [OBundle.total_tgt, OBundle.total_src, unfold_map_bwd] at nat
        simp only [OBundle.TArr.tgt, OBundle.TArr.src] at nat
        show ZMap.comp (W.map _) (D' _) = ZMap.comp (D' _) ((E.map a).dom.bwd j')
        rw [nat]
        congr 1
        exact zbwd_congr (hE.dom a).symm _ _ rfl)
      (by
        have hw := (E.toO hE.typed).vtx (G.tgt a) (rPos h.castSucc)
        have hm : ZMap.comp (D' ((E.toO hE.typed).vtx (G.src a) (rPos (Fin.cast (congrArg (· + 1) hd)
            ((E.map a).reg (Fin.cast hc.symm h).castSucc)))))
            ((E.map a).regC (Fin.cast hc.symm h).castSucc) ∈
            sinkOf (E.unfold hE.typed) D' ((E.toO hE.typed).vtx (G.tgt a) (rPos h.castSucc)) := by
          refine mem_sinkOf.mpr ⟨(E.toO hE.typed).enc (.rc a h.castSucc),
            by rw [OBundle.total_tgt]; rfl, ?_⟩
          rw [OBundle.total_src, unfold_map_rc]
          have e4 : regDual ((E.toO hE.typed).sing a) h.castSucc = Fin.cast (congrArg (· + 1) hd)
              ((E.map a).reg (Fin.cast hc.symm h).castSucc) := Fin.ext (by
            rw [Fin.val_cast, (hE.map_ok a).reg_eq]
            exact regDual_val_congr ((E.toO hE.typed).sing a) (E.map a).sing hd.symm (fun j => rfl)
              _ _ rfl)
          show ZMap.comp (D' ((E.toO hE.typed).vtx (G.src a) (rPos (regDual _ _)))) _ = _
          rw [e4]
          rfl
        show Factors M.zz _ (D' ((E.toO hE.typed).vtx (G.tgt a) (rPos h.castSucc)))
        rw [H.eq ((E.toO hE.typed).vtx (G.tgt a) (rPos h.castSucc))]
        exact hOz.norm_factors _ _ ((unfold_ok hE).fib_ok _)
          (sinkOf_ok hM (unfold_ok hE) (fun w => (H.deg w).ok) H.cod _) _ hm)
      (by
        apply hfac
        unfold NormOps.sSink
        refine List.mem_cons.mpr (Or.inl ?_)
        show _ = ZMap.comp (O.zz.dR (E.fib (G.tgt a)) _ h.castSucc) ((E.fib (G.tgt a)).fwd h)
        rw [step_hR hM hO hU H]
        show ZMap.comp (D' _) _ = _
        congr 1
        exact zfwd_congr (hE.cod a) _ _ rfl)
    rw [OBundle.total_src]
    erw [unfold_map_sc]
    exact key (Fin.cast hd.symm j) (Fin.ext hjh)

include hM hO hU H in
/-- **Singular slices.** -/
theorem step_hS (hW : W.OK) (hF : (fold (E.toO hE.typed) W).OK) (v : Fin G.n)
    (h : Fin (E.fib v).len) :
    O.zz.dS (E.fib v) (sinkOf E (stepD E hE W D') v) h = D' ((E.toO hE.typed).vtx v (sPos h)) := by
  have hT := unfold_fib_sPos E hE.typed v h
  have h₁ : SinkOK M.zz ((E.fib v).sing h)
      (sinkOf (E.unfold hE.typed) D' ((E.toO hE.typed).vtx v (sPos h))) := by
    have := sinkOf_ok hM (unfold_ok hE) (fun w => (H.deg w).ok) H.cod ((E.toO hE.typed).vtx v (sPos h))
    rwa [hT] at this
  rw [H.eq]
  show O.normZ ((E.fib v).sing h) _ = O.normZ _ _
  rw [hT]
  symm
  exact norm_congr_of_mem (O := O.zz) hM.zz (hO.zz hM) (hU.zz hM) ((hE.fib_ok v).sing_ok h) h₁
    (fun f hf => mem_sSink_stepD hM hO hU H v h f hf)
    (fun f hf => factors_sSink_stepD hM hO hU H hW hF v h f hf)

end Step

end Diagram.Theory.Normalize.Relative
