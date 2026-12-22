module

public import FCT.Truss.DenseTowerComparison

/-!
# Targets of coarsenings at height one (B4, PR 2 of `wt/briefs/N-fct-tower.md`)

A **dense presentation** of an FCT labelled bundle `(p, L)`, with `L : E ⥤ C`, by a dense
bundle `Z : ZBundle T (catLevel C)` along a bijection `pt` of the vertices of `T` onto `B`
(`Bundle.DensePres p L pt Z hZ`) is a shape of `p` over `Z.toO` (`Bundle.Shape`) such that the
labels of `Z` are those of `L` at every element and on every arrow of the total graph.  Fibre
positions carry `L.obj`, and the fibre legs `fwd`/`bwd`, the singular components `singC` and the
regular components `regC` carry `L.map` of the corresponding inequalities of `E`.  This is
everything a dense bundle records, so `Z` is determined by `(p, L)` and `pt`.

## Main declarations

* `Coord.dHom`: a diagram coarsening of open intervals (`Diagram.Theory.Normalize.IsCoarsening`)
  as an FCT 1-truss coarsening of coordinate open 1-trusses (`isCoarsening_dHom`).
* `Bundle.DensePres.toZPres`: a dense presentation gives the presentation used at height one
  (`Bundle.ZPresentation`), because nontriviality agrees (`DensePres.nonTriv_iff`).
* **`LSTower.Out.targetPres`**: for an FCT labelled coarsening `c : (p, L) → (p', L')`, the
  coarse dense bundle `nfOf (Out.coarse hZ D c hc)` of the diagram coarsening with the same
  retained family densely presents `(p', L')`.  The coordinates of the coarse fibres come from
  FCT's classification of coarsenings by retained sets (`OneTrussStr.Hom.isoOfRetEq`).  The
  regular components at representative regulars are FCT's by uniqueness of regular preimages
  in the arrow-fibre bordisms of `p'`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle
  Coord

universe u

/-! ### Diagram coarsenings of open intervals are FCT coarsenings -/

namespace Coord

variable {k m : ℕ} {c : Pos k → Pos m}

/-- A diagram coarsening of open intervals, as a 1-truss map of coordinate open 1-trusses. -/
def dHom (hc : Diagram.Theory.Normalize.IsCoarsening c) :
    OneTrussStr.Hom (str (2 * k + 1) 1) (str (2 * m + 1) 1) where
  toFun u := ⟨c u.idx⟩
  face_mono u v h := by
    rw [Open.le_iff] at h ⊢
    rcases h with h | ⟨hu, h⟩
    · left
      obtain rfl : u = v := Open.ext_iff'.2 h
      rfl
    · rcases hc.face u.idx v.idx hu h with e | ⟨h1, h2⟩
      · left
        exact congrArg Fin.val e
      · exact Or.inr ⟨h1, h2⟩
  frame_mono u v h := by
    rw [str_fLE] at h ⊢
    exact Fin.le_def.1 (hc.mono (Fin.le_def.2 h))

@[simp] lemma dHom_idx (hc : Diagram.Theory.Normalize.IsCoarsening c) (u : Open k) :
    ((dHom hc).toFun u).idx = c u.idx := rfl

lemma dim_eq_one_iff_even {n : ℕ} (u : Open n) : u.dim = 1 ↔ u.idx.val % 2 = 0 := by
  rw [dim_eq_one_iff]
  unfold IsReg
  simp only [Fin.val_one]
  omega

lemma dim_eq_zero_iff_odd {n : ℕ} (u : Open n) : u.dim = 0 ↔ u.idx.val % 2 = 1 := by
  rw [dim_eq_zero_iff]
  simp only [Fin.val_one]
  omega

lemma isCoarsening_dHom (hc : Diagram.Theory.Normalize.IsCoarsening c) :
    (dHom hc).IsCoarsening := by
  refine ⟨fun a ha => ?_, fun v => ?_⟩
  · rw [str_dim, dim_eq_one_iff_even] at ha ⊢
    exact hc.reg a.idx ha
  · obtain ⟨q, hq⟩ := hc.surj v.idx
    exact ⟨⟨q⟩, Coord.ext hq⟩

lemma sing_mem_ret_dHom_iff (hc : Diagram.Theory.Normalize.IsCoarsening c) (j : Fin k) :
    Open.sing j ∈ (dHom hc).ret ↔ Diagram.Theory.Normalize.ret c j = true := by
  rw [OneTrussStr.Hom.mem_ret_iff, ret_iff, str_dim, str_dim, dim_eq_zero_iff_odd,
    dim_eq_zero_iff_odd, dHom_idx]
  simp only [Open.sing_val]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- The image of a retained singular. -/
lemma dHom_sing (hc : Diagram.Theory.Normalize.IsCoarsening c) (j : Fin k)
    (hj : Diagram.Theory.Normalize.ret c j = true) :
    (dHom hc).toFun (Open.sing j) = Open.sing (rIdx c j hj) :=
  Coord.ext (sPos_rIdx c j hj).symm

lemma dHom_reg_castSucc (hc : Diagram.Theory.Normalize.IsCoarsening c) (j : Fin k)
    (hj : Diagram.Theory.Normalize.ret c j = true) :
    (dHom hc).toFun (Open.reg j.castSucc) = Open.reg (rIdx c j hj).castSucc :=
  Coord.ext (LInt.retained_vals hc (ret_iff.mp hj)).1

lemma dHom_reg_succ (hc : Diagram.Theory.Normalize.IsCoarsening c) (j : Fin k)
    (hj : Diagram.Theory.Normalize.ret c j = true) :
    (dHom hc).toFun (Open.reg j.succ) = Open.reg (rIdx c j hj).succ :=
  Coord.ext (LInt.retained_vals hc (ret_iff.mp hj)).2

end Coord

/-! ### Dense presentations at height one -/

section Lmor

variable {C : Type} [Category.{0} C] {E : Type u} [PartialOrder E]

/-- The `catLevel` morphism of an inequality of `E` under a labelling. -/
def lmor (L : E ⥤ C) {x y : E} (h : x ≤ y) : (catLevel C).Mor :=
  ⟨L.obj x, L.obj y, L.map (homOfLE h)⟩

lemma lmor_congr (L : E ⥤ C) {x y x' y' : E} (h : x ≤ y) (h' : x' ≤ y') (hx : x = x')
    (hy : y = y') : lmor L h = lmor L h' := by
  subst hx hy
  rfl

lemma lmor_eq_id_iff (L : E ⥤ C) {x y : E} (h : x ≤ y) :
    lmor L h = (catLevel C).id (L.obj y) ↔ IsIdLabelled L h :=
  Bundle.catLevel_eq_id_iff _

lemma lmor_comp {E' : Type u} [PartialOrder E'] {F : E →o E'} {L : E ⥤ C} {L' : E' ⥤ C}
    (hL : F.monotone.functor ⋙ L' = L) {x y : E} (h : x ≤ y) :
    lmor L' (F.monotone h) = lmor L h := by
  subst hL
  rfl

end Lmor

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {C : Type} [Category.{0} C]

namespace Shape

variable {p : Bundle B E} {O : OBundle} {pt : Fin O.n ≃ B} (S : p.Shape O pt)

lemma fwd_le (b : Fin O.n) (j : Fin (O.len b)) :
    (S.elt b (Open.reg j.castSucc)).1 ≤ (S.elt b (Open.sing j)).1 :=
  (S.elt_le_elt_iff b _ _).2 (Open.reg_lt_sing j).1.le

lemma bwd_le (b : Fin O.n) (j : Fin (O.len b)) :
    (S.elt b (Open.reg j.succ)).1 ≤ (S.elt b (Open.sing j)).1 :=
  (S.elt_le_elt_iff b _ _).2 (Open.reg_lt_sing j).2.le

lemma rc_le (a : Fin O.na) (i : Fin (O.len (O.tgt a) + 1)) :
    (S.elt (O.src a) (Open.reg (regDual (O.sing a) i))).1 ≤ (S.elt (O.tgt a) (Open.reg i)).1 :=
  (S.le_iff_openRel a _ _).2 (openRel_regDual (S.singHom a) i)

/-- The elements strictly below a singular element of a fibre are its two regular neighbours. -/
lemma eq_of_lt_sing (b : Fin O.n) (j : Fin (O.len b)) {r : {e : E // p.proj e = pt b}}
    (hr : r < S.elt b (Open.sing j)) :
    r = S.elt b (Open.reg j.castSucc) ∨ r = S.elt b (Open.reg j.succ) := by
  have e : r = S.elt b ((S.ps b).toOrderIso r) := (OrderIso.symm_apply_apply _ _).symm
  have hr := (S.ps b).toOrderIso.lt_iff_lt.2 hr
  rw [elt, OrderIso.apply_symm_apply] at hr
  rcases Open.le_sing_iff.1 hr.le with h | h | h
  · exact absurd h hr.ne
  · exact Or.inl (e.trans (congrArg _ h))
  · exact Or.inr (e.trans (congrArg _ h))

lemma elt_ne (b : Fin O.n) {c c' : Open (O.len b)} (h : c ≠ c') :
    (S.elt b c).1 ≠ (S.elt b c').1 :=
  fun e => h ((S.ps b).toOrderIso.symm.injective (Subtype.ext e))

end Shape

/-- A **dense presentation** of `(p, L)` by a dense bundle `Z` in `catLevel C` along `pt`: a shape
of `p` over `Z.toO`, with the labels of `Z` those of `L` at every fibre position and on every
fibre leg, singular component and regular component. -/
structure DensePres (p : Bundle B E) (L : E ⥤ C) {T : Graph} (pt : Fin T.n ≃ B)
    (Z : ZBundle T (catLevel C)) (hZ : Z.Typed) where
  /-- The shape. -/
  S : p.Shape (Z.toO hZ) pt
  obj : ∀ b k, (Z.X hZ b).obj k = L.obj (S.elt b ⟨k⟩).1
  fwd : ∀ b j, (Z.fib b).fwd j = lmor L (S.fwd_le b j)
  bwd : ∀ b j, (Z.fib b).bwd j = lmor L (S.bwd_le b j)
  singC : ∀ a j, (Z.map a).singC (Fin.cast (congrArg Zigzag.len (hZ.dom a)).symm j) =
    lmor L (S.sing_le a j)
  regC : ∀ a i, (Z.map a).regC (Fin.cast (congrArg (fun Y => Y.len + 1) (hZ.cod a)).symm i) =
    lmor L (S.rc_le a i)

namespace DensePres

variable {p : Bundle B E} {L : E ⥤ C} {T : Graph} {pt : Fin T.n ≃ B}
  {Z : ZBundle T (catLevel C)} {hZ : Z.Typed} (D : DensePres p L pt Z hZ)

lemma _root_.FCT.Truss.Coord.Open.reg_ne_sing {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    Open.reg i ≠ Open.sing j := fun e => by
  have := congrArg (fun u : Open n => u.idx.val % 2) e
  simp only [Open.reg_val, Open.sing_val] at this
  omega

lemma triv_iff (b : Fin T.n) (j : Fin ((Z.toO hZ).len b)) :
    (Z.X hZ b).Triv j ↔
      ∀ r (h : r < D.S.elt b (Open.sing j)), IsIdLabelled (p.fibreLabel L (pt b)) h.le := by
  constructor
  · rintro ⟨-, -, hf, hb⟩ r hr
    have hf' : lmor L (D.S.fwd_le b j) = (catLevel C).id (L.obj (D.S.elt b (Open.sing j)).1) :=
      (D.fwd b j).symm.trans (hf.trans (congrArg _ (D.obj b (sPos j))))
    have hb' : lmor L (D.S.bwd_le b j) = (catLevel C).id (L.obj (D.S.elt b (Open.sing j)).1) :=
      (D.bwd b j).symm.trans (hb.trans (congrArg _ (D.obj b (sPos j))))
    rcases D.S.eq_of_lt_sing b j hr with rfl | rfl
    · exact (lmor_eq_id_iff L _).1 hf'
    · exact (lmor_eq_id_iff L _).1 hb'
  · intro h
    have h₁ := (lmor_eq_id_iff L (D.S.fwd_le b j)).2
      (h _ (lt_of_le_of_ne (Subtype.coe_le_coe.1 (D.S.fwd_le b j))
        (fun e => D.S.elt_ne b (Open.reg_ne_sing _ _) (congrArg Subtype.val e))))
    have h₂ := (lmor_eq_id_iff L (D.S.bwd_le b j)).2
      (h _ (lt_of_le_of_ne (Subtype.coe_le_coe.1 (D.S.bwd_le b j))
        (fun e => D.S.elt_ne b (Open.reg_ne_sing _ _) (congrArg Subtype.val e))))
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (D.obj b _).trans ((congrArg Sigma.fst h₁).trans (D.obj b _).symm)
    · exact (D.obj b _).trans ((congrArg Sigma.fst h₂).trans (D.obj b _).symm)
    · exact (D.fwd b j).trans (h₁.trans (congrArg _ (D.obj b _).symm))
    · exact (D.bwd b j).trans (h₂.trans (congrArg _ (D.obj b _).symm))

variable [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]

lemma nonTriv_iff (b : Fin T.n) (j : Fin ((Z.toO hZ).len b)) :
    Diagram.Theory.Normalize.nonTriv (Z.X hZ b) j = true ↔
      (D.S.sg b j).1 ∈ p.nonTriv L (pt b) := by
  rw [Diagram.Theory.Normalize.nonTriv_eq_true, D.triv_iff]
  exact ⟨fun h => ⟨(D.S.sg b j).2, h⟩, fun h => h.2⟩

/-- The presentation of height one of a dense presentation. -/
noncomputable def toZPres (hZ' : Z.OK) (D : DensePres p L pt Z hZ'.typed) :
    p.ZPresentation L Z hZ' where
  pt := pt
  sg := D.S.sg
  arr_le := D.S.arr_le
  sing_eq := D.S.sg_sing
  gen := D.S.gen
  nonTriv_iff := D.nonTriv_iff

end DensePres

end Bundle

/-! ### Targets -/

lemma OneTrussStr.Hom.mem_ret_iso_comp {T S U : Type*} [PartialOrder T]
    [PartialOrder S] [PartialOrder U] {X : OneTrussStr T} {Y : OneTrussStr S} {W : OneTrussStr U}
    (e : X.Iso Y) (F : OneTrussStr.Hom Y W) (a : T) :
    a ∈ (e.toHom.comp F).ret ↔ e.toOrderIso a ∈ F.ret := by
  rw [OneTrussStr.Hom.mem_ret_iff, OneTrussStr.Hom.mem_ret_iff, e.dim_eq]
  rfl

lemma OneTrussStr.Iso.isCoarsening_toHom {T S : Type*} [PartialOrder T]
    [PartialOrder S] {X : OneTrussStr T} {Y : OneTrussStr S} (e : X.Iso Y) :
    e.toHom.IsCoarsening :=
  ⟨OneTrussStr.Iso.toHom_isRegular e, e.toOrderIso.surjective⟩

namespace LSTower

variable {B : PartOrd.{u}} {C : Type} [Category.{0} C] [DecidableEq (catLevel C).Obj]
  [DecidableEq (catLevel C).Mor] {E E' : Type u} [PartialOrder E] [PartialOrder E']
  {p : Bundle B E} {L : E ⥤ C} {p' : Bundle B E'} {L' : E' ⥤ C} {T : Graph} {pt : Fin T.n ≃ B}
  {Z : ZBundle T (catLevel C)} (hZ : Z.OK) (D : p.DensePres L pt Z hZ.typed)
  (c : Bundle.Hom p p') (hc : c.IsLabelledCoarsening L L')

/-- The diagram coarsening with the retained family of `c`. -/
noncomputable abbrev Out.coarse : Z.Coarsening hZ.typed :=
  Out.toB (D.toZPres hZ).toPres (Out.ofHom c hc)

lemma Out.ret_coarse (b : Fin T.n) (j : Fin ((Z.toO hZ.typed).len b)) :
    Diagram.Theory.Normalize.ret ((Out.coarse hZ D c hc).fib b).map j = true ↔
      (D.S.sg b j).1 ∈ c.retFam (pt b) := by
  have := congrFun (congrFun (Out.ret_toB (D.toZPres hZ).toPres (Out.ofHom c hc)) b) j
  exact (Iff.of_eq (congrArg (· = true) this)).trans
    (Out.fam_ofHom (D.toZPres hZ).toPres c hc b j)

/-- The fine coordinates followed by the diagram coarsening, an FCT coarsening. -/
noncomputable abbrev Out.coarseHom (b : Fin T.n) :
    OneTrussStr.Hom (p.fibre (pt b)) (str (2 * ((Out.coarse hZ D c hc).fib b).m + 1) 1) :=
  (D.S.ps b).toHom.comp (dHom ((Out.coarse hZ D c hc).fib b).isCoarsening)

lemma Out.ret_coarseHom (b : Fin T.n) :
    (c.fib (pt b)).ret = (Out.coarseHom hZ D c hc b).ret := by
  ext a
  rw [OneTrussStr.Hom.mem_ret_iso_comp]
  by_cases ha : (p.fibre (pt b)).dim a = 0
  · obtain ⟨j, hj⟩ := (D.S.sg b).surjective ⟨a, ha⟩
    have e : a = (D.S.sg b j).1 := by rw [hj]
    have e' : (D.S.ps b).toOrderIso a = Open.sing j := by
      rw [e, Bundle.Shape.sg_apply, Bundle.Shape.elt, OrderIso.apply_symm_apply]
    rw [e', sing_mem_ret_dHom_iff, Out.ret_coarse, ← e]
    rfl
  · exact iff_of_false (fun h => ha h.1) (fun h => ha (by
      rw [← (D.S.ps b).dim_eq]; exact h.1))

lemma Out.isCoarsening_coarseHom (b : Fin T.n) : (Out.coarseHom hZ D c hc b).IsCoarsening :=
  (OneTrussStr.Iso.isCoarsening_toHom _).comp
    (isCoarsening_dHom ((Out.coarse hZ D c hc).fib b).isCoarsening)

/-- **The coordinates of the target fibres**, by FCT's classification of coarsenings by
retained sets. -/
noncomputable def Out.tps (b : Fin T.n) :
    (p'.fibre (pt b)).Iso (str (2 * ((Out.coarse hZ D c hc).fib b).m + 1) 1) :=
  OneTrussStr.Hom.isoOfRetEq (hc.1 (pt b)) (Out.isCoarsening_coarseHom hZ D c hc b)
    (Out.ret_coarseHom hZ D c hc b)

lemma Out.tps_symm (b : Fin T.n) (u : Open (Z.fib b).len)
    (u' : Open ((Out.coarse hZ D c hc).fib b).m)
    (h : (dHom ((Out.coarse hZ D c hc).fib b).isCoarsening).toFun u = u') :
    (Out.tps hZ D c hc b).toOrderIso.symm u' = (c.fib (pt b)).toFun (D.S.elt b u) := by
  rw [OrderIso.symm_apply_eq]
  refine Eq.trans ?_ (OneTrussStr.Hom.isoOfRetEq_apply (hc.1 (pt b))
    (Out.isCoarsening_coarseHom hZ D c hc b) (Out.ret_coarseHom hZ D c hc b) (D.S.elt b u)).symm
  subst h
  show _ = (dHom ((Out.coarse hZ D c hc).fib b).isCoarsening).toFun
    ((D.S.ps b).toOrderIso ((D.S.ps b).toOrderIso.symm u))
  rw [OrderIso.apply_symm_apply]

/-- **The shape of the target.** -/
noncomputable def Out.tShape :
    p'.Shape ((nfOf (Out.coarse hZ D c hc)).toO (typed_nfOf _)) pt where
  ps := Out.tps hZ D c hc
  arr_le := D.S.arr_le
  sing_le a j' := by
    obtain ⟨j, hj, rfl⟩ : ∃ j hj, rIdx _ j hj = j' :=
      ⟨_, (Out.coarse hZ D c hc).ret_back _ j', (Out.coarse hZ D c hc).rIdx_back _ j'⟩
    have h1 := Out.tps_symm hZ D c hc (T.src a) (Open.sing j) _ (dHom_sing _ j hj)
    have h2 := Out.tps_symm hZ D c hc (T.tgt a) (Open.sing ((Z.toO hZ.typed).sing a j)) _
      ((dHom_sing _ _ ((Out.coarse hZ D c hc).closed a j hj)).trans
        (congrArg Open.sing ((Out.coarse hZ D c hc).coarseSing_rIdx a j hj).symm))
    exact (congrArg Subtype.val h1).trans_le (le_of_le_of_eq (c.toFun.monotone (D.S.sing_le a j))
      (congrArg Subtype.val h2).symm)
  gen := D.S.gen

lemma Out.tShape_elt (b : Fin T.n) (u : Open (Z.fib b).len)
    (u' : Open ((Out.coarse hZ D c hc).fib b).m)
    (h : (dHom ((Out.coarse hZ D c hc).fib b).isCoarsening).toFun u = u') :
    ((Out.tShape hZ D c hc).elt b u').1 = c.toFun (D.S.elt b u).1 :=
  congrArg Subtype.val (Out.tps_symm hZ D c hc b u u' h)

/-- **The target of an FCT labelled coarsening is densely presented** by the coarse dense bundle
of the diagram coarsening with the same retained family. -/
noncomputable def Out.targetPres :
    p'.DensePres L' pt (nfOf (Out.coarse hZ D c hc)) (typed_nfOf _) where
  S := Out.tShape hZ D c hc
  obj b k' := by
    obtain ⟨k, rfl⟩ := ((Out.coarse hZ D c hc).fib b).isCoarsening.surj k'
    have e1 : ((nfOf (Out.coarse hZ D c hc)).X (typed_nfOf _) b) =
        ((Out.coarse hZ D c hc).fib b).tgt :=
      LInt.ofZigzag_toZigzag _
    have e2 := congrArg (fun Y => LInt.obj Y k) ((Out.coarse hZ D c hc).fib b).pull_eq
    rw [e1]
    refine e2.trans ((D.obj b k).trans ?_)
    exact (congrArg (fun F => F.obj (D.S.elt b ⟨k⟩).1) hc.2).symm.trans
      (congrArg L'.obj (Out.tShape_elt hZ D c hc b ⟨k⟩ _ rfl).symm)
  fwd b j' := by
    obtain ⟨j, hj, rfl⟩ : ∃ j hj, rIdx _ j hj = j' :=
      ⟨_, (Out.coarse hZ D c hc).ret_back _ j', (Out.coarse hZ D c hc).rIdx_back _ j'⟩
    have e2 := congrArg (fun Y => LInt.fwd Y j) ((Out.coarse hZ D c hc).fib b).pull_eq
    show ((Out.coarse hZ D c hc).fib b).tgt.fwd _ = _
    refine (pull_fwd_ret _ hj).symm.trans (e2.trans ?_)
    refine (D.fwd b j).trans ((lmor_comp hc.2 _).symm.trans (lmor_congr _ _ _ ?_ ?_))
    · exact (Out.tShape_elt hZ D c hc b _ _ (dHom_reg_castSucc _ j hj)).symm
    · exact (Out.tShape_elt hZ D c hc b _ _ (dHom_sing _ j hj)).symm
  bwd b j' := by
    obtain ⟨j, hj, rfl⟩ : ∃ j hj, rIdx _ j hj = j' :=
      ⟨_, (Out.coarse hZ D c hc).ret_back _ j', (Out.coarse hZ D c hc).rIdx_back _ j'⟩
    have e2 := congrArg (fun Y => LInt.bwd Y j) ((Out.coarse hZ D c hc).fib b).pull_eq
    show ((Out.coarse hZ D c hc).fib b).tgt.bwd _ = _
    refine (pull_bwd_ret _ hj).symm.trans (e2.trans ?_)
    refine (D.bwd b j).trans ((lmor_comp hc.2 _).symm.trans (lmor_congr _ _ _ ?_ ?_))
    · exact (Out.tShape_elt hZ D c hc b _ _ (dHom_reg_succ _ j hj)).symm
    · exact (Out.tShape_elt hZ D c hc b _ _ (dHom_sing _ j hj)).symm
  singC a j' := by
    obtain ⟨j, hj, rfl⟩ : ∃ j hj, rIdx _ j hj = j' :=
      ⟨_, (Out.coarse hZ D c hc).ret_back _ j', (Out.coarse hZ D c hc).rIdx_back _ j'⟩
    show (coarseMapOf (Out.coarse hZ D c hc) a).singC (rIdx _ j hj) = _
    refine (coarseMapOf_singC_rIdx _ a j hj).trans ?_
    refine (D.singC a j).trans ((lmor_comp hc.2 _).symm.trans (lmor_congr _ _ _ ?_ ?_))
    · exact (Out.tShape_elt hZ D c hc _ _ _ (dHom_sing _ j hj)).symm
    · exact (Out.tShape_elt hZ D c hc _ _ _
        ((dHom_sing _ _ ((Out.coarse hZ D c hc).closed a j hj)).trans
          (congrArg Open.sing ((Out.coarse hZ D c hc).coarseSing_rIdx a j hj).symm))).symm
  regC a i' := by
    obtain ⟨i, hi, e⟩ := coarseMapOf_regC (Out.coarse hZ D c hc) a i'
    have hi' : (dHom ((Out.coarse hZ D c hc).fib (T.tgt a)).isCoarsening).toFun (Open.reg i) =
        Open.reg i' := Coord.ext hi
    show (coarseMapOf (Out.coarse hZ D c hc) a).regC i' = _
    refine e.trans ?_
    refine (D.regC a i).trans ((lmor_comp hc.2 _).symm.trans (lmor_congr _ _ _ ?_ ?_))
    · -- uniqueness of regular preimages in the arrow-fibre bordism of `p'`
      have hb : (p'.fibre (pt (T.tgt a))).dim ((Out.tShape hZ D c hc).elt _ (Open.reg i')) = 1 := by
        exact ((Out.tShape hZ D c hc).dim_elt _ _).trans (Open.reg_dim i')
      have h₁ : ((c.fib (pt (T.src a))).toFun (D.S.elt _ (Open.reg (regDual _ i)))).1 ≤
          ((Out.tShape hZ D c hc).elt _ (Open.reg i')).1 :=
        (c.toFun.monotone (D.S.rc_le a i)).trans_eq (Out.tShape_elt hZ D c hc _ _ _ hi').symm
      have := (p'.arrow (D.S.arr_le a)).reg_unique _ _ _
        ((hc.1 _).1 _ ((D.S.dim_elt _ _).trans (Open.reg_dim _)))
        (((Out.tShape hZ D c hc).dim_elt _ _).trans (Open.reg_dim _)) h₁
        ((Out.tShape hZ D c hc).rc_le a i') hb
      exact congrArg Subtype.val this
    · exact (Out.tShape_elt hZ D c hc _ _ _ hi').symm

end LSTower

end FCT.Truss
