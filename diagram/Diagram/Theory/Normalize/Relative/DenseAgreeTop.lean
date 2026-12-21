module

public import Diagram.Theory.Normalize.Relative.DenseAgree
public import Diagram.Theory.Normalize.ZDiagram

/-!
# The top stage of HRV normalisation over a dense bundle

For a valid dense bundle `E` over a base `G`, a valid bundle `F` of the same shape, and
slice degeneracies `dR v i`, `dS v h` from the slices of `F` to those of `E` commuting with
the legs and the cross components, `insD` assembles at every fibre the degeneracy that
re-inserts what stage 1 of `F` deletes.  The **sink** of `v` is `sinkOf E d v`: the
composites `d (src a) ≫ E.map a` over the arrows `a` into `v`.

* `closureFam_eq`: the closure of a bundle is the fixed point
  "non-trivial, or the image of a retained singular along an arrow".
* `norm_congr_of_mem`: relative normalisation depends on the sink only through
  factorisation.
* **`top_agree`**: if HRV's slice degeneracies for the sinks of `insD` are `dR`, `dS`,
  then `insD` is HRV's relative normalisation of every fibre for its sink, it is an HRV
  degeneracy, and it is natural in the arrows of the base, with the stage-1 normal form
  `F.nf` as source bundle.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open scoped Diagram.Theory.Normalize.IterDec

open Diagram.Theory.Shape Diagram.Theory.Normalize ZBundle LInt

set_option linter.unusedSectionVars false

/-! ## Sinks of a family of maps into the fibres of a bundle -/

section Sink

variable {G : Graph} {M : Level}

/-- The sink of `v`: the composites `d (src a) ≫ E.map a` over the arrows `a` into `v`. -/
def sinkOf (E : ZBundle G M) (d : Fin G.n → ZMap M) (v : Fin G.n) : List (ZMap M) :=
  ((List.finRange G.na).filter (fun a => decide (G.tgt a = v))).map
    (fun a => ZMap.comp (d (G.src a)) (E.map a))

theorem mem_sinkOf {E : ZBundle G M} {d : Fin G.n → ZMap M} {v : Fin G.n} {f : ZMap M} :
    f ∈ sinkOf E d v ↔ ∃ a, G.tgt a = v ∧ ZMap.comp (d (G.src a)) (E.map a) = f := by
  simp [sinkOf]

end Sink

/-! ## Relative normalisation depends on the sink through factorisation -/

section Congr

variable {K : Level} {O : NormOps K} (hK : Lawful K) (hO : O.Correct) (hU : O.UnitsTrivial)
include hK hO hU

/-- If the second sink is contained in the first and the first factors through the
normalisation of the second, the two normalisations agree. -/
theorem norm_congr_of_mem {T : K.Obj} (hT : K.ObjOK T) {S₁ S₂ : List K.Mor} (h₁ : SinkOK K T S₁)
    (h21 : ∀ f ∈ S₂, f ∈ S₁) (h12 : ∀ f ∈ S₁, Factors K f (O.norm T S₂)) :
    O.norm T S₁ = O.norm T S₂ := by
  have h₂ : SinkOK K T S₂ := fun f hf => h₁ f (h21 f hf)
  apply deg_antisymm_eq hK hO hU (hO.norm_deg _ _ hT h₁) (hO.norm_deg _ _ hT h₂)
  · exact hO.norm_least _ _ hT h₁ _ (hO.norm_deg _ _ hT h₂) (hO.norm_tgt _ _ hT h₂) h12
  · exact hO.norm_least _ _ hT h₂ _ (hO.norm_deg _ _ hT h₁) (hO.norm_tgt _ _ hT h₁)
      (fun f hf => hO.norm_factors _ _ hT h₁ f (h21 f hf))

end Congr

/-! ## The closure as a fixed point -/

section Closure

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (B : OBundle) (X : B.Labels L)

/-- **The closure is a fixed point**: a singular is retained iff it is non-trivial or the
image of a retained singular along an arrow. -/
theorem closureFam_eq (b : Fin B.n) (j : Fin (B.len b)) :
    B.closureFam X b j = true ↔ nonTriv (X b) j = true ∨
      ∃ a t, B.closureFam X (B.src a) t = true ∧ B.tgt a = b ∧ (B.sing a t).val = j.val := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hn, ha⟩ := hc
    -- the closure without `(b, j)` is still feasible
    let R : ∀ b', Fin (B.len b') → Bool := fun b' j' =>
      B.closureFam X b' j' && !(decide (b' = b ∧ j'.val = j.val))
    have hR : B.ForwardClosed R := by
      intro a t ht
      simp only [R, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht ⊢
      refine ⟨B.closureFam_closed X a t ht.1, fun ⟨e1, e2⟩ => ?_⟩
      exact absurd e2 (ha a t ht.1 e1)
    have hs : ∀ b' j', nonTriv (X b') j' = true → R b' j' = true := by
      intro b' j' hj
      simp only [R, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨B.nonTriv_le_closureFam X b' j' hj, fun ⟨e1, e2⟩ => ?_⟩
      subst e1
      rw [Fin.ext e2] at hj
      exact absurd hj (by simp [hn])
    have := B.closureFam_least X R hR hs b j h
    simp [R] at this
  · rintro (h | ⟨a, t, ht, e1, e2⟩)
    · exact B.nonTriv_le_closureFam X b j h
    · subst e1
      have := B.closureFam_closed X a t ht
      rwa [show B.sing a t = j from Fin.ext e2] at this

end Closure

/-! ## Composites of typed maps -/

section Comp

variable {M : Level}

theorem ZMap.comp_eq (f g : ZMap M) (h : f.cod = g.dom) :
    ZMap.comp f g =
      { dom := f.dom
        cod := g.cod
        sing := fun j => g.sing (Fin.cast (congrArg Zigzag.len h) (f.sing j))
        reg := fun i => f.reg (Fin.cast (congrArg (· + 1) (congrArg Zigzag.len h)).symm (g.reg i))
        singC := fun j => M.comp (f.singC j) (g.singC (Fin.cast (congrArg Zigzag.len h) (f.sing j)))
        regC := fun i => M.comp (f.regC (Fin.cast (congrArg (· + 1) (congrArg Zigzag.len h)).symm
          (g.reg i))) (g.regC i) } := by
  unfold ZMap.comp
  exact dite_eq_left_of_eq_true (eq_true (congrArg Zigzag.len h))

theorem singN_eq (g : ZMap M) (m : ℕ) (t : Fin g.dom.len) (h : t.val = m) :
    singN g m = (g.sing t).val := by
  subst h; exact singN_val g t

/-- The singular heights and components of a composite. -/
theorem comp_singC_iff (f g : ZMap M) (hc : f.cod = g.dom) (φ : ℕ → M.Mor → Prop) :
    (∃ t : Fin (ZMap.comp f g).dom.len, φ ((ZMap.comp f g).sing t).val ((ZMap.comp f g).singC t)) ↔
      ∃ (t : Fin f.dom.len) (t' : Fin g.dom.len), t'.val = (f.sing t).val ∧
        φ (g.sing t').val (M.comp (f.singC t) (g.singC t')) := by
  obtain ⟨X, Y, s, r, sc, rc⟩ := f
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  simp only at hc; subst hc
  rw [ZMap.comp_mk]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, s t, rfl, ht⟩
  · rintro ⟨t, t', e, ht⟩
    obtain rfl : t' = s t := Fin.ext e
    exact ⟨t, ht⟩

theorem comp_singC_forall (f g : ZMap M) (hc : f.cod = g.dom) (φ : ℕ → M.Mor → Prop) :
    (∀ t : Fin (ZMap.comp f g).dom.len, φ ((ZMap.comp f g).sing t).val ((ZMap.comp f g).singC t)) ↔
      ∀ (t : Fin f.dom.len) (t' : Fin g.dom.len), t'.val = (f.sing t).val →
        φ (g.sing t').val (M.comp (f.singC t) (g.singC t')) := by
  obtain ⟨X, Y, s, r, sc, rc⟩ := f
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  simp only at hc; subst hc
  rw [ZMap.comp_mk]
  constructor
  · intro h t t' e
    obtain rfl : t' = s t := Fin.ext e
    exact h t
  · intro h t
    exact h t (s t) rfl

end Comp

/-! ## Bundle coarsenings -/

section Back

variable {L : Level} {B : OBundle} {X : B.Labels L}

theorem bc_back_rIdx (r : BCoarsening B X) (b : Fin B.n) (j : Fin (B.len b))
    (hj : Normalize.ret (r.fib b).map j = true) : r.back b (rIdx _ j hj) = j :=
  ((r.fib b).isCoarsening.sing_inj (j := j) (j' := r.back b (rIdx _ j hj)) hj (by
    rw [← sPos_rIdx _ j hj, ← sPos_rIdx _ (r.back b (rIdx _ j hj)) (r.ret_back _ _),
      r.rIdx_back])).symm

theorem bc_back_coarseSing (r : BCoarsening B X) (a : Fin B.na)
    (j' : Fin (r.fib (B.src a)).m) :
    r.back (B.tgt a) (r.coarseSing a j') = B.sing a (r.back (B.src a) j') :=
  bc_back_rIdx r _ _ _

end Back

section Stage1Back

variable {G : Graph} {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor] (F : ZBundle G M)
  (hF : F.Typed)

theorem stage1_ret (v : Fin G.n) : (F.stage1 hF).ret v = (F.toO hF).closureFam (F.X hF) v :=
  ret_ofBits _

theorem stage1_back_val (v : Fin G.n) (k : Fin ((F.stage1 hF).fib v).m) :
    ((F.stage1 hF).back v k).val =
      (enumR ((F.toO hF).closureFam (F.X hF) v) (Fin.cast (numRet_enum _) k)).val := by
  show (sec (ofBits ((F.toO hF).closureFam (F.X hF) v)) (sPos k)).val / 2 = _
  exact (congrArg (· / 2) (sec_ofBits_sPos _ k)).trans (sPos_div2 _)

theorem stage1_map_rPos (v : Fin G.n) (i : Fin ((F.fib v).len + 1)) :
    (((F.stage1 hF).fib v).map (rPos i)).val =
      (rPos (regDual (enumR ((F.toO hF).closureFam (F.X hF) v)) i)).val := by
  show (ofBits _ (rPos i)).val = _
  rw [ofBits_val, cR_rPos]

end Stage1Back

/-! ## The retained set of a valid parallel stage -/

theorem keep_eq_of_ok {K : Level} [DecidableEq K.Obj] [DecidableEq K.Mor] {O : NormOps K}
    (hK : Lawful K) (hO : O.Correct) (hU : O.UnitsTrivial) {T : Zigzag K} {S : List (ZMap K)}
    (hP : (O.P T S).OK) (h : Fin T.len) :
    O.keep T S h = (nonTriv (LInt.ofZigzag (O.P T S)) h || hitBy S h.val) := by
  have iff : ∀ f, K.MorOK f → (O.isUnit f = true ↔ f = K.id (K.src f)) := fun f hf =>
    ⟨fun hu => hU f ⟨hf, hu⟩, fun e => by
      have := unit_id hK hO (hK.src_ok _ hf); rw [← e] at this; exact this.2⟩
  have key : (O.isUnit ((O.P T S).fwd h) && O.isUnit ((O.P T S).bwd h)) =
      decide ((LInt.ofZigzag (O.P T S)).Triv h) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, triv_iff_ids hK hP h,
      iff _ (hP.fwd_ok h), iff _ (hP.bwd_ok h)]
  unfold NormOps.keep nonTriv
  rw [← key]

/-! ## The top stage -/

section Top

variable {K : Level} [DecidableEq K.Obj] [DecidableEq K.Mor] {G : Graph}

/-- The degeneracy at `v` re-inserting what stage 1 of `F` deletes, with slice components
`dS v`, `dR v`. -/
def insD (E F : ZBundle G K) (hF : F.Typed) (hlen : ∀ v, (F.fib v).len = (E.fib v).len)
    (dR : ∀ v, Fin ((E.fib v).len + 1) → K.Mor) (dS : ∀ v, Fin (E.fib v).len → K.Mor)
    (v : Fin G.n) : ZMap K where
  dom := czOf (F.stage1 hF) v
  cod := E.fib v
  sing k := Fin.cast (hlen v) ((F.stage1 hF).back v k)
  reg := regDual fun k => Fin.cast (hlen v) ((F.stage1 hF).back v k)
  singC k := dS v (Fin.cast (hlen v) ((F.stage1 hF).back v k))
  regC i := dR v i

/-- Hypotheses of the top stage: `F` has the shape of `E`, the slice components are typed
degeneracies commuting with the legs and cross components, and they are HRV's slice
degeneracies for the sinks of `insD`. -/
structure TopHyp (O : NormOps K) (E F : ZBundle G K) (hE : E.OK) (hF : F.OK)
    (hlen : ∀ v, (F.fib v).len = (E.fib v).len)
    (dR : ∀ v, Fin ((E.fib v).len + 1) → K.Mor) (dS : ∀ v, Fin (E.fib v).len → K.Mor) : Prop where
  sing : ∀ a (j : Fin (F.fib (G.src a)).len),
    ((F.toO hF.typed).sing a j).val = ((E.toO hE.typed).sing a (Fin.cast (hlen _) j)).val
  dR_deg : ∀ v i, O.Deg (dR v i)
  dR_src : ∀ v i, K.src (dR v i) = (F.fib v).reg (Fin.cast (congrArg (· + 1) (hlen v)).symm i)
  dR_tgt : ∀ v i, K.tgt (dR v i) = (E.fib v).reg i
  dS_deg : ∀ v h, O.Deg (dS v h)
  dS_src : ∀ v h, K.src (dS v h) = (F.fib v).sing (Fin.cast (hlen v).symm h)
  dS_tgt : ∀ v h, K.tgt (dS v h) = (E.fib v).sing h
  fwd : ∀ v (h : Fin (E.fib v).len),
    K.comp ((F.fib v).fwd (Fin.cast (hlen v).symm h)) (dS v h) =
      K.comp (dR v h.castSucc) ((E.fib v).fwd h)
  bwd : ∀ v (h : Fin (E.fib v).len),
    K.comp ((F.fib v).bwd (Fin.cast (hlen v).symm h)) (dS v h) =
      K.comp (dR v h.succ) ((E.fib v).bwd h)
  sc : ∀ a (j : Fin (E.fib (G.src a)).len) (x : Fin (F.map a).dom.len)
    (y : Fin (E.fib (G.tgt a)).len) (w : Fin (E.map a).dom.len), x.val = j.val → w.val = j.val →
    y.val = ((E.toO hE.typed).sing a j).val →
    K.comp ((F.map a).singC x) (dS (G.tgt a) y) = K.comp (dS (G.src a) j) ((E.map a).singC w)
  rc : ∀ a (i : Fin ((E.fib (G.tgt a)).len + 1)) (x : Fin ((F.map a).cod.len + 1))
    (w : Fin ((E.map a).cod.len + 1)), x.val = i.val → w.val = i.val →
    K.comp ((F.map a).regC x) (dR (G.tgt a) i) =
      K.comp (dR (G.src a) (regDual ((E.toO hE.typed).sing a) i)) ((E.map a).regC w)
  hR : ∀ v i, O.dR (E.fib v) (sinkOf E (insD E F hF.typed hlen dR dS) v) i = dR v i
  hS : ∀ v h, O.dS (E.fib v) (sinkOf E (insD E F hF.typed hlen dR dS) v) h = dS v h

variable {O : NormOps K} (hK : Lawful K) (hO : O.Correct) (hU : O.UnitsTrivial)
  {E F : ZBundle G K} {hE : E.OK} {hF : F.OK} {hlen : ∀ v, (F.fib v).len = (E.fib v).len}
  {dR : ∀ v, Fin ((E.fib v).len + 1) → K.Mor} {dS : ∀ v, Fin (E.fib v).len → K.Mor}
  (H : TopHyp O E F hE hF hlen dR dS)

local notation "DD" => insD E F hF.typed hlen dR dS

include H in
theorem top_P_reg (v : Fin G.n) (i : Fin ((E.fib v).len + 1)) :
    (O.P (E.fib v) (sinkOf E DD v)).reg i =
      (F.fib v).reg (Fin.cast (congrArg (· + 1) (hlen v)).symm i) := by
  show K.src (O.dR _ _ i) = _
  rw [H.hR, H.dR_src]

include H in
theorem top_P_sing (v : Fin G.n) (h : Fin (E.fib v).len) :
    (O.P (E.fib v) (sinkOf E DD v)).sing h = (F.fib v).sing (Fin.cast (hlen v).symm h) := by
  show K.src (O.dS _ _ h) = _
  rw [H.hS, H.dS_src]

include hO H in
theorem top_P_fwd (v : Fin G.n) (h : Fin (E.fib v).len) :
    (O.P (E.fib v) (sinkOf E DD v)).fwd h = (F.fib v).fwd (Fin.cast (hlen v).symm h) := by
  show O.fac (O.dS _ _ h) (K.comp (O.dR _ _ h.castSucc) ((E.fib v).fwd h)) = _
  rw [H.hS, H.hR, ← H.fwd]
  exact hO.fac_comp _ _ ((hF.fib_ok v).fwd_ok _) (H.dS_deg v h)
    (by rw [(hF.fib_ok v).fwd_tgt, H.dS_src])

include hO H in
theorem top_P_bwd (v : Fin G.n) (h : Fin (E.fib v).len) :
    (O.P (E.fib v) (sinkOf E DD v)).bwd h = (F.fib v).bwd (Fin.cast (hlen v).symm h) := by
  show O.fac (O.dS _ _ h) (K.comp (O.dR _ _ h.succ) ((E.fib v).bwd h)) = _
  rw [H.hS, H.hR, ← H.bwd]
  exact hO.fac_comp _ _ ((hF.fib_ok v).bwd_ok _) (H.dS_deg v h)
    (by rw [(hF.fib_ok v).bwd_tgt, H.dS_src])

include hO H in
/-- **HRV's parallel stage is the fibre of `F`.** -/
theorem top_P (v : Fin G.n) : O.P (E.fib v) (sinkOf E DD v) = F.fib v :=
  Zigzag.ext' (hlen v).symm (top_P_reg H v) (top_P_sing H v) (top_P_fwd hO H v)
    (top_P_bwd hO H v)

include hO H in
theorem top_P_ok (v : Fin G.n) : (O.P (E.fib v) (sinkOf E DD v)).OK := by
  rw [top_P hO H v]; exact hF.fib_ok v

include hK hO hU H in
/-- **HRV retains the closure**: non-trivial, or hit by the sink, is the stage-1 family. -/
theorem top_keep (v : Fin G.n) (h : Fin (E.fib v).len) (h' : Fin (F.fib v).len)
    (e : h.val = h'.val) :
    O.keep (E.fib v) (sinkOf E DD v) h = (F.toO hF.typed).closureFam (F.X hF.typed) v h' := by
  rw [keep_eq_of_ok hK hO hU (top_P_ok hO H v)]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, closureFam_eq, hitBy_iff,
    nonTriv_congr (top_P hO H v) h h' e]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨f, hf, t, ht⟩
    obtain ⟨a, ha, rfl⟩ := mem_sinkOf.mp hf
    obtain ⟨t, ht⟩ := (comp_hit (DD (G.src a)) (E.map a) (hE.dom a).symm (· = h.val)).mp ⟨t, ht⟩
    refine ⟨a, (F.stage1 hF.typed).back (G.src a) t, ?_, ha, ?_⟩
    · have := (F.stage1 hF.typed).ret_back _ t
      rw [← stage1_ret]; exact this
    · rw [H.sing]
      exact (singN_eq _ _ _ rfl).symm.trans (ht.trans e)
  · rintro ⟨a, t, ht, ha, hs⟩
    refine ⟨_, mem_sinkOf.mpr ⟨a, ha, rfl⟩, ?_⟩
    have hr : Normalize.ret ((F.stage1 hF.typed).fib (G.src a)).map t = true := by
      show (F.stage1 hF.typed).ret _ t = true
      rw [stage1_ret]; exact ht
    refine (comp_hit _ _ (hE.dom a).symm (· = h.val)).mpr ⟨rIdx _ t hr, ?_⟩
    show singN (E.map a) (Fin.cast (hlen _) ((F.stage1 hF.typed).back _ (rIdx _ t hr))).val = _
    rw [bc_back_rIdx]
    erw [singN_eq _ _ (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm (Fin.cast (hlen _) t)) rfl]
    exact (H.sing a t).symm.trans (hs.trans e.symm)

include hK hO hU H in
theorem top_adm (v : Fin G.n) (h : Fin (E.fib v).len)
    (hk : O.keep (E.fib v) (sinkOf E DD v) h = false) :
    (LInt.ofZigzag (O.P (E.fib v) (sinkOf E DD v))).Triv h := by
  rw [keep_eq_of_ok hK hO hU (top_P_ok hO H v), Bool.or_eq_false_iff] at hk
  simpa [nonTriv] using hk.1

include hK hO hU H in
/-- **`insD` is HRV's relative normalisation** of every fibre for its sink. -/
theorem top_eq (v : Fin G.n) : DD v = O.normZ (E.fib v) (sinkOf E DD v) := by
  have hP := top_P_ok hO H v
  have hAdm := top_adm hK hO hU H v
  have hd : (O.P (E.fib v) (sinkOf E DD v)).restrict (O.σ (E.fib v) (sinkOf E DD v)) O.inv =
      czOf (F.stage1 hF.typed) v := by
    calc _ = (coarseningR hK hO hU hP _ hAdm).tgt.toZigzag := (LInt.toZigzag_ofZigzag _).symm
      _ = ((F.stage1 hF.typed).fib v).tgt.toZigzag :=
        tgt_toZigzag_congr (top_P hO H v) _ _ (fun j j' ej => by
          rw [ret_coarseningR]
          exact (top_keep hK hO hU H v j j' ej).trans (congrFun (stage1_ret F hF.typed v) j').symm)
  obtain ⟨hn, hσ⟩ := enumR_congr (hlen v).symm (R := O.keep (E.fib v) (sinkOf E DD v))
    (R' := (F.toO hF.typed).closureFam (F.X hF.typed) v) (fun j j' ej => top_keep hK hO hU H v j j' ej)
  have hs : ∀ k : Fin ((O.P (E.fib v) (sinkOf E DD v)).restrict
      (O.σ (E.fib v) (sinkOf E DD v)) O.inv).len,
      (O.σ (E.fib v) (sinkOf E DD v) k).val =
        (Fin.cast (hlen v) ((F.stage1 hF.typed).back v (Fin.cast (congrArg Zigzag.len hd) k))).val := by
    intro k
    rw [Fin.val_cast, stage1_back_val]
    exact hσ _ _ rfl
  rw [normZ_eq]
  symm
  refine ZMap.ext' hd rfl hs (fun i => ?_) (fun k => ?_) (fun i => ?_)
  · exact regDual_val_congr (O.σ _ _) (fun k => Fin.cast (hlen v) ((F.stage1 hF.typed).back v k))
      (congrArg Zigzag.len hd) hs i _ (by rfl)
  · show K.comp (K.id (K.src (O.dS (E.fib v) (sinkOf E DD v) (O.σ (E.fib v) (sinkOf E DD v) k))))
      (O.dS (E.fib v) (sinkOf E DD v) (O.σ (E.fib v) (sinkOf E DD v) k)) = _
    rw [hK.id_comp _ (hO.deg_ok _ (by rw [H.hS]; exact H.dS_deg _ _)), H.hS]
    exact congrArg (dS v) (Fin.ext (hs k))
  · have cr := (chain_rigid hK hO hU hP _ hAdm i).1
    show K.comp (chain (O.P (E.fib v) (sinkOf E DD v)) (enumR (O.keep (E.fib v) (sinkOf E DD v)))
      O.inv i) (O.dR (E.fib v) (sinkOf E DD v) i) = _
    rw [cr]
    show K.comp (K.id (K.src (O.dR (E.fib v) (sinkOf E DD v) i))) _ = _
    rw [hK.id_comp _ (hO.deg_ok _ (by rw [H.hR]; exact H.dR_deg _ _)), H.hR]
    rfl

include hK hO hU H in
/-- **`insD` is an HRV degeneracy.** -/
theorem top_deg (v : Fin G.n) : NormOps.DegZ O.Deg (DD v) := by
  have hP := top_P_ok hO H v
  have hAdm := top_adm hK hO hU H v
  have hRd : ∀ i, O.Deg (O.dR (E.fib v) (sinkOf E DD v) i) := fun i => by
    rw [H.hR]; exact H.dR_deg _ _
  have hSd : ∀ h, O.Deg (O.dS (E.fib v) (sinkOf E DD v) h) := fun h => by
    rw [H.hS]; exact H.dS_deg _ _
  have hdPar : NormOps.DegZ O.Deg (O.dPar (E.fib v) (sinkOf E DD v)) :=
    { ok :=
        { dom_ok := hP
          cod_ok := hE.fib_ok v
          mono := fun _ _ h => h
          reg_eq := (regDual_id _).symm
          singC_ok := fun h => hO.deg_ok _ (hSd h)
          regC_ok := fun i => hO.deg_ok _ (hRd i)
          singC_src := fun _ => rfl
          singC_tgt := fun h => by
            show K.tgt (O.dS (E.fib v) (sinkOf E DD v) h) = _
            rw [H.hS, H.dS_tgt]
          regC_src := fun _ => rfl
          regC_tgt := fun i => by
            show K.tgt (O.dR (E.fib v) (sinkOf E DD v) i) = _
            rw [H.hR, H.dR_tgt]
          left := fun i j _ h₂ => by
            change j = i at h₂; subst h₂
            show K.comp ((O.P (E.fib v) (sinkOf E DD v)).fwd j) (O.dS (E.fib v) (sinkOf E DD v) j) =
              K.comp (O.dR (E.fib v) (sinkOf E DD v) j.castSucc) ((E.fib v).fwd j)
            rw [top_P_fwd hO H, H.hS, H.hR]
            exact H.fwd v j
          right := fun i j _ h₂ => by
            change j = i at h₂; subst h₂
            show K.comp ((O.P (E.fib v) (sinkOf E DD v)).bwd j) (O.dS (E.fib v) (sinkOf E DD v) j) =
              K.comp (O.dR (E.fib v) (sinkOf E DD v) j.succ) ((E.fib v).bwd j)
            rw [top_P_bwd hO H, H.hS, H.hR]
            exact H.bwd v j
          inner := fun j j' h₁ h₂ => by
            change j = j' at h₂; subst h₂; omega
          empty := fun i h => by
            change i.castSucc = i.succ at h
            exact absurd (congrArg Fin.val h) (by simp) }
      strict := fun _ _ h => h
      singC := hSd
      regC := hRd
      unhit := fun h hh => absurd rfl (hh h) }
  rw [top_eq hK hO hU H v]
  unfold NormOps.normZ
  exact zz_deg_comp hK hO _ _ (insMap_deg hK hO hP σ_strictMono (core_hU hK hO hP _ hAdm)) hdPar rfl

include hK hO hU H in
/-- **Naturality**: the stage-1 normal form of `F` maps to `E` along `insD`. -/
theorem top_nat (a : Fin G.na) :
    ZMap.comp ((F.nf hF.typed).map a) (DD (G.tgt a)) = ZMap.comp (DD (G.src a)) (E.map a) := by
  have hok1 := zz_comp_ok hK _ _ (coarseMapOf_ok hK hF (F.stage1 hF.typed) a)
    (top_deg hK hO hU H (G.tgt a)).ok rfl
  have hok2 := zz_comp_ok hK _ _ (top_deg hK hO hU H (G.src a)).ok (hE.map_ok a) (hE.dom a).symm
  change ZMap.comp (coarseMapOf (F.stage1 hF.typed) a) (DD (G.tgt a)) = _
  rw [ZMap.comp_eq _ _ rfl] at hok1 ⊢
  rw [ZMap.comp_eq _ _ (hE.dom a).symm] at hok2 ⊢
  have hs : ∀ j : Fin (czOf (F.stage1 hF.typed) (G.src a)).len,
      (Fin.cast (hlen _) ((F.stage1 hF.typed).back (G.tgt a)
        ((F.stage1 hF.typed).coarseSing a j))).val =
      ((E.toO hE.typed).sing a (Fin.cast (hlen _) ((F.stage1 hF.typed).back (G.src a) j))).val := by
    intro j
    exact (congrArg Fin.val (bc_back_coarseSing (F.stage1 hF.typed) a j)).trans (H.sing a _)
  refine ZMap.ext' rfl (hE.cod a).symm (fun j => hs j) (fun i => ?_) (fun j => ?_) (fun i => ?_)
  · have e1 := congrFun hok1.reg_eq i
    have e2 := congrFun hok2.reg_eq
      (Fin.cast (congrArg (· + 1) (congrArg Zigzag.len (hE.cod a))).symm i)
    exact (congrArg Fin.val e1).trans ((regDual_val_congr _ _ rfl (fun j => hs j) i _ (by rfl)).trans
      (congrArg Fin.val e2).symm)
  · exact H.sc a _ _ _ _ rfl rfl (hs j)
  · have key : ∀ x : Fin ((czOf (F.stage1 hF.typed) (G.tgt a)).len + 1),
        x.val = (regDual (fun k => Fin.cast (hlen _) ((F.stage1 hF.typed).back (G.tgt a) k)) i).val →
        (coarseMapOf (F.stage1 hF.typed) a).regC x =
          (F.map a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (hF.cod a)).symm
            (Fin.cast (congrArg (· + 1) (hlen _)).symm i)) := by
      intro x hx
      obtain ⟨i₀, h₀, e₀⟩ := coarseMapOf_regC (F.stage1 hF.typed) a x
      rw [e₀]
      apply Dense.regC_eq_of_collapse_cast (hF.cod a) ((F.stage1 hF.typed).fib (G.tgt a)).isCoarsening
        (fun u hu => regC_const hK hF (F.stage1 hF.typed) a u hu)
      rw [h₀]
      apply Fin.ext
      rw [stage1_map_rPos, rPos_val, rPos_val, hx]
      congr 1
      exact regDual_val_congr _ _ (numRet_enum _) (fun k => by
        rw [Fin.val_cast]; exact stage1_back_val _ _ _ k) i _ rfl
    show K.comp ((coarseMapOf (F.stage1 hF.typed) a).regC _) (dR (G.tgt a) i) = _
    refine (congrArg (fun m => K.comp m (dR (G.tgt a) i)) (key _ rfl)).trans ?_
    rw [H.rc a i _ (Fin.cast (congrArg (· + 1) (congrArg Zigzag.len (hE.cod a))).symm i)
      rfl rfl]
    show _ = K.comp (dR (G.src a) (Fin.cast _ ((E.map a).reg (Fin.cast _ i)))) _
    congr 2
    apply Fin.ext
    refine Eq.trans ?_ (congrArg Fin.val (congrFun (hE.map_ok a).reg_eq _)).symm
    exact regDual_val_congr ((E.toO hE.typed).sing a) (E.map a).sing
      (congrArg Zigzag.len (hE.dom a)).symm (fun j => rfl) _ _ rfl

end Top

end Diagram.Theory.Normalize.Relative
