module

public import Diagram.Theory.Normalize.DenseReflection
public import Diagram.Theory.Normalize.DenseIdem
public import Diagram.Theory.Normalize.TowerReflection
public import Diagram.Theory.Normalize.Relative.Lawful
public import Diagram.Theory.Normalize.Relative.RegDual

/-!
# Diagram.Theory.Normalize.DenseLawful — lawful dense normalisation needs no pins

Over a lawful level (`Relative.Lawful`), the cross-fibre data of a valid dense
2-diagram at a deletable singular is determined by the laws, so strict normalisation
needs no pins.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

variable {L : Level}

/-! ## Regular components across a deletable target singular -/

section Laws
variable (hL : Lawful L) {f : ZMap L}
include hL

/-- **Regular components are constant across a deletable target singular.**  If the
target is trivially labelled at `i` and every source singular over `i` is trivially
labelled, the regular components on both sides of `i` agree. -/
theorem regC_eq_of_triv (hf : f.OK) (i : Fin f.cod.len) (hi : (ofZigzag f.cod).Triv i)
    (hX : ∀ j, f.sing j = i → (ofZigzag f.dom).Triv j) :
    f.regC i.castSucc = f.regC i.succ := by
  obtain ⟨hc1, hc2, hcf, hcb⟩ := (ofZigzag_triv_iff f.cod i).mp hi
  have eR : ∀ i', L.comp (f.regC i') (L.id (L.tgt (f.regC i'))) = f.regC i' :=
    fun i' => hL.comp_id _ (hf.regC_ok i')
  have e1 : L.comp (f.regC i.castSucc) (L.id (f.cod.sing i)) = f.regC i.castSucc := by
    rw [← hc1, ← hf.regC_tgt]; exact eR _
  have e2 : L.comp (f.regC i.succ) (L.id (f.cod.sing i)) = f.regC i.succ := by
    rw [← hc2, ← hf.regC_tgt]; exact eR _
  by_cases hhit : ∃ j, f.sing j = i
  · obtain ⟨j0, hj0⟩ := hhit
    set p := f.reg i.castSucc with hp
    set q := f.reg i.succ with hq
    have hreg := hf.reg_eq
    have lp : ∀ k : Fin f.dom.len, k.val < p.val ↔ (f.sing k).val < i.val := by
      intro k; rw [hp, hreg]; exact lt_regDual_iff hf.mono k _
    have lq : ∀ k : Fin f.dom.len, k.val < q.val ↔ (f.sing k).val < i.val + 1 := by
      intro k; rw [hq, hreg]; exact lt_regDual_iff hf.mono k _
    have h0p := (lp j0).not.mpr (by rw [hj0]; omega)
    have h0q := (lq j0).mpr (by rw [hj0]; omega)
    have hpd : p.val < f.dom.len := by omega
    have hq1 : 1 ≤ q.val := by omega
    have hqd : q.val - 1 < f.dom.len := by have := q.isLt; omega
    let k : Fin f.dom.len := ⟨p.val, hpd⟩
    let k' : Fin f.dom.len := ⟨q.val - 1, hqd⟩
    have hk : f.sing k = i := by
      apply Fin.ext
      have a := (lp k).not.mp (by simp [k])
      have b := (lq k).mp (by simp only [k]; omega)
      omega
    have hk' : f.sing k' = i := by
      apply Fin.ext
      have a := (lp k').not.mp (by simp only [k']; omega)
      have b := (lq k').mp (by simp only [k']; omega)
      omega
    have hkk : k ≤ k' := Fin.le_def.mpr (by simp only [k, k']; omega)
    obtain ⟨-, -, hdf, -⟩ := (ofZigzag_triv_iff f.dom k).mp (hX k hk)
    obtain ⟨-, -, -, hdb'⟩ := (ofZigzag_triv_iff f.dom k').mp (hX k' hk')
    -- `left` at `k`, `right` at `k'`
    have hl := hf.left i k (Fin.ext rfl) hk
    have hr := hf.right i k' (Fin.ext (by simp only [k', Fin.val_succ]; omega)) hk'
    have eS : ∀ j, L.comp (L.id (L.src (f.singC j))) (f.singC j) = f.singC j :=
      fun j => hL.id_comp _ (hf.singC_ok j)
    rw [hdf, ← hf.singC_src k, eS, hcf, e1] at hl
    rw [hdb', ← hf.singC_src k', eS, hcb, e2] at hr
    rw [← hl, ← hr]
    -- the singular components are constant from `k` to `k'`
    rcases Nat.lt_or_ge k.val k'.val with hlt | hge
    · have := chain_inner hf (k'.val - k.val - 1) k k' (by omega) (hk.trans hk'.symm)
        (fun u h1 h2 => by
          have hu : f.sing u = i :=
            le_antisymm ((hf.mono h2.le).trans hk'.le) (hk.symm.le.trans (hf.mono h1.le))
          obtain ⟨-, -, hf1, hb1⟩ := (ofZigzag_triv_iff f.dom u).mp (hX u hu)
          rw [hf1, hb1])
      obtain ⟨-, -, -, hdb⟩ := (ofZigzag_triv_iff f.dom k).mp (hX k hk)
      obtain ⟨-, -, hdf', -⟩ := (ofZigzag_triv_iff f.dom k').mp (hX k' hk')
      rw [hdb, ← hf.singC_src k, eS, hdf', ← hf.singC_src k', eS] at this
      exact this
    · rw [show k = k' from le_antisymm hkk (Fin.le_def.mpr hge)]
  · have hnh : ∀ j, f.sing j ≠ i := fun j h => hhit ⟨j, h⟩
    have e := hf.empty i (by rw [hf.reg_eq]; exact regDual_unhit hf.mono i hnh)
    rw [hcf, hcb, e1, e2] at e
    exact e

/-- `regC_eq_of_triv` with the ends of `f` identified with given zigzags. -/
theorem regC_eq_of_triv_cast (hf : f.OK) {Zd Zc : Zigzag L} (ed : f.dom = Zd) (ec : f.cod = Zc)
    (i : Fin Zc.len) (hi : (ofZigzag Zc).Triv i)
    (hX : ∀ j : Fin Zd.len, Fin.cast (congrArg Zigzag.len ec)
      (f.sing (Fin.cast (congrArg Zigzag.len ed).symm j)) = i → (ofZigzag Zd).Triv j) :
    f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i.castSucc) =
      f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i.succ) := by
  subst ed ec
  simpa using regC_eq_of_triv hL hf i hi (by simpa using hX)

end Laws

/-! ## Every top coarsening of a lawful valid dense 2-diagram is valid -/

namespace Dense

section
variable (hL : Lawful L) {D : D2 L} (hD : D.OK)
include hL hD

omit hL in
theorem ofZigzag_czOf (c : BCoarsening (toTower2 D (Typed.of_ok hD)).bundle
    (toTower2 D (Typed.of_ok hD)).X) (p : Pos D.len) :
    pull (c.fib p).map (ofZigzag (czOf c p)) = ofZigzag (fib D p) :=
  (congrArg (pull (c.fib p).map) (ofZigzag_toZigzag _)).trans (c.fib p).pull_eq

omit hL in
theorem czOf_ok (c : BCoarsening (toTower2 D (Typed.of_ok hD)).bundle
    (toTower2 D (Typed.of_ok hD)).X) (p : Pos D.len) : (czOf c p).OK := by
  have := ok_of_pull_eq (c.fib p).isCoarsening (ofZigzag_czOf hD c p) (fib_ok hD p)
  exact (toZigzag_ofZigzag (czOf c p)) ▸ this

/-- **The coarse legs of any top coarsening are valid**, over a lawful level: no pins
are needed. -/
theorem coarseMapOf_ok (c : BCoarsening (toTower2 D (Typed.of_ok hD)).bundle
    (toTower2 D (Typed.of_ok hD)).X) (a : Fin (2 * D.len)) : (coarseMapOf c a).OK := by
  have hT := Typed.of_ok hD
  refine desc_ok_cast (arrMap_ok hD a) (arrMap_dom hT a) (arrMap_cod hT a)
    (c.fib (arrSrc a)).isCoarsening (c.fib (arrTgt a)).isCoarsening
    (ofZigzag_czOf hD c _) (ofZigzag_czOf hD c _) ?_ rfl ?_ ?_ ?_
  · intro j hj
    exact (congrArg sPos (c.coarseSing_rIdx a j hj)).trans (sPos_rIdx _ _ _)
  · intro j hj
    show (arrMap D a).singC (Fin.cast _ (c.back _ (rIdx _ j hj))) = _
    erw [c.back_rIdx _ j hj]
    rfl
  · intro i'
    exact ⟨_, rep_spec (c.fib (arrTgt a)).isCoarsening i', rfl⟩
  · intro i hi
    refine regC_eq_of_triv_cast hL (arrMap_ok hD a) (arrMap_dom hT a) (arrMap_cod hT a) i
      (triv_of_del (c.fib (arrTgt a)) hi) fun j hj => triv_of_del (c.fib (arrSrc a)) ?_
    cases h : ret (c.fib (arrSrc a)).map j
    · rfl
    · have e : (toTower2 D hT).bundle.sing a j = i := hj
      have h2 : ret (c.fib (arrTgt a)).map ((toTower2 D hT).bundle.sing a j) = true :=
        c.closed a j h
      rw [e] at h2
      exact absurd (h2.symm.trans hi) (by decide)

/-- **Every top coarsening of a lawful valid dense 2-diagram gives a valid diagram.** -/
theorem nfOf_ok (c : BCoarsening (toTower2 D (Typed.of_ok hD)).bundle
    (toTower2 D (Typed.of_ok hD)).X) : (nfOf c).OK where
  reg_ok _ := czOf_ok hD c _
  sing_ok _ := czOf_ok hD c _
  fwd_ok _ := coarseMapOf_ok hL hD c _
  bwd_ok _ := coarseMapOf_ok hL hD c _
  fwd_src i := congrArg (czOf c) (arrSrc_fwd' i)
  fwd_tgt i := congrArg (czOf c) (arrTgt_fwd' i)
  bwd_src i := congrArg (czOf c) (arrSrc_bwd' i)
  bwd_tgt i := congrArg (czOf c) (arrTgt_bwd' i)

end

/-! ## Identity zigzag maps -/

/-- A zigzag map is the identity of its source iff its target is its source and all its
data are identities. -/
theorem _root_.Diagram.Theory.Shape.ZMap.eq_id_iff (f : ZMap L) :
    f = ZMap.id f.dom ↔ f.cod = f.dom ∧ (∀ j, (f.sing j).val = j.val) ∧
      (∀ i, (f.reg i).val = i.val) ∧ (∀ j, f.singC j = L.id (f.dom.sing j)) ∧
      ∀ i, f.regC i = L.id (f.cod.reg i) := by
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  constructor
  · intro h
    simp only [ZMap.id, ZMap.mk.injEq] at h
    obtain ⟨-, rfl, hs, hr, hsc, hrc⟩ := h
    refine ⟨rfl, fun j => ?_, fun i => ?_, fun j => ?_, fun i => ?_⟩
    · rw [eq_of_heq hs]
    · rw [eq_of_heq hr]
    · rw [eq_of_heq hsc]
    · rw [eq_of_heq hrc]
  · rintro ⟨hc, hs, hr, hsc, hrc⟩
    simp only at hc
    subst hc
    simp only [ZMap.id, ZMap.mk.injEq, heq_eq_eq, true_and]
    refine ⟨funext fun j => Fin.ext (hs j), funext fun i => Fin.ext (hr i), funext hsc,
      funext hrc⟩

/-! ## Coarse legs that are identities -/

section
variable {D : D2 L} {hT : Typed D}

theorem czOf_sing_rIdx (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X) (p : Pos D.len)
    (j : Fin (fib D p).len) (hj : ret (c.fib p).map j = true) :
    (czOf c p).sing (rIdx _ j hj) = (fib D p).sing j := by
  show (c.fib p).tgt.obj (sPos (rIdx _ j hj)) = _
  calc (c.fib p).tgt.obj (sPos (rIdx _ j hj)) = (c.fib p).tgt.obj ((c.fib p).map (sPos j)) :=
        congrArg _ (sPos_rIdx _ j hj)
    _ = (ofZigzag (fib D p)).obj (sPos j) :=
        congrArg (fun Y => LInt.obj Y (sPos j)) (c.fib p).pull_eq
    _ = (fib D p).sing j := ofZigzag_obj_sPos _ j

theorem czOf_reg_of_map (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X) (p : Pos D.len)
    (i : Fin ((fib D p).len + 1)) (i' : Fin ((czOf c p).len + 1))
    (h : (c.fib p).map (rPos i) = rPos i') : (czOf c p).reg i' = (fib D p).reg i := by
  show (c.fib p).tgt.obj (rPos i') = _
  calc (c.fib p).tgt.obj (rPos i') = (c.fib p).tgt.obj ((c.fib p).map (rPos i)) :=
        congrArg _ h.symm
    _ = (ofZigzag (fib D p)).obj (rPos i) :=
        congrArg (fun Y => LInt.obj Y (rPos i)) (c.fib p).pull_eq
    _ = (fib D p).reg i := ofZigzag_obj_rPos _ i

/-- The coarse image of a regular position is regular. -/
theorem exists_map_rPos {k m : ℕ} {d : Pos k → Pos m} (hd : IsCoarsening d) (i : Fin (k + 1)) :
    ∃ i' : Fin (m + 1), d (rPos i) = rPos i' :=
  ⟨⟨(d (rPos i)).val / 2, by have := (d (rPos i)).isLt; omega⟩,
    Fin.ext (by have := hd.reg (rPos i) (by simp); simp only [rPos_val]; omega)⟩

/-- Fine form of "the coarse leg is an identity": identity components at the retained
source singulars, identity regular components everywhere. -/
def FineId (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X) (a : Fin (2 * D.len)) :
    Prop :=
  (∀ j, ret (c.fib (arrSrc a)).map j = true →
    (arrMap D a).singC (Fin.cast (congrArg Zigzag.len (arrMap_dom hT a)).symm j) =
      L.id ((fib D (arrSrc a)).sing j)) ∧
  ∀ i : Fin ((fib D (arrTgt a)).len + 1),
    (arrMap D a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (arrMap_cod hT a)).symm i) =
      L.id ((fib D (arrTgt a)).reg i)

theorem coarseMapOf_singC_rIdx (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X)
    (a : Fin (2 * D.len)) (j : Fin (fib D (arrSrc a)).len)
    (hj : ret (c.fib (arrSrc a)).map j = true) :
    (coarseMapOf c a).singC (rIdx _ j hj) =
      (arrMap D a).singC (Fin.cast (congrArg Zigzag.len (arrMap_dom hT a)).symm j) := by
  show (arrMap D a).singC (Fin.cast _ (c.back _ (rIdx _ j hj))) = _
  erw [c.back_rIdx _ j hj]
  rfl

theorem coarseMapOf_regC (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X)
    (a : Fin (2 * D.len)) (i' : Fin ((czOf c (arrTgt a)).len + 1)) :
    ∃ i : Fin ((fib D (arrTgt a)).len + 1), (c.fib (arrTgt a)).map (rPos i) = rPos i' ∧
      (coarseMapOf c a).regC i' =
        (arrMap D a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (arrMap_cod hT a)).symm i) :=
  ⟨_, rep_spec (c.fib (arrTgt a)).isCoarsening i', rfl⟩

end

/-- Conversely, a coarse leg between equal coarse fibres with the identity singular map
and identity fine data is an identity. -/
theorem eq_id_of_fineId {D : D2 L} {hT : Typed D}
    (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X) (a : Fin (2 * D.len))
    (hc : czOf c (arrTgt a) = czOf c (arrSrc a))
    (hs : ∀ j, (c.coarseSing a j).val = j.val) (hF : FineId c a) :
    coarseMapOf c a = ZMap.id (coarseMapOf c a).dom := by
  refine (ZMap.eq_id_iff _).mpr ⟨hc, hs, fun i => ?_, fun j' => ?_, fun i' => ?_⟩
  · have hn : (c.fib (arrSrc a)).m = (c.fib (arrTgt a)).m := congrArg Zigzag.len hc.symm
    have := regDual_val_congr (c.coarseSing a) (fun j : Fin (c.fib (arrTgt a)).m => j) hn
      (fun j => by rw [hs]; rfl) i i rfl
    rw [regDual_id] at this
    exact this
  · have hb := c.ret_back (arrSrc a) j'
    show (arrMap D a).singC (Fin.cast _ (c.back _ j')) = L.id ((czOf c (arrSrc a)).sing j')
    have e2 : rIdx (c.fib (arrSrc a)).map (c.back (arrSrc a) j') hb = j' := c.rIdx_back _ j'
    have := czOf_sing_rIdx c (arrSrc a) _ hb
    exact (hF.1 _ hb).trans (congrArg L.id (this.symm.trans (congrArg (czOf c (arrSrc a)).sing e2)))
  · obtain ⟨i, hi, e⟩ := coarseMapOf_regC c a i'
    rw [e, hF.2 i]
    exact congrArg L.id (czOf_reg_of_map c _ i i' hi).symm

section
variable (hL : Lawful L) {D : D2 L} (hD : D.OK)
include hL hD

/-- If a coarse leg is an identity, its fine data are identities. -/
theorem fineId_of_eq_id (c : BCoarsening (toTower2 D (Typed.of_ok hD)).bundle
    (toTower2 D (Typed.of_ok hD)).X) (a : Fin (2 * D.len))
    (h : coarseMapOf c a = ZMap.id (coarseMapOf c a).dom) : FineId c a := by
  have hT := Typed.of_ok hD
  obtain ⟨-, -, -, hsc, hrc⟩ := (ZMap.eq_id_iff _).mp h
  refine ⟨fun j hj => ?_, fun i => ?_⟩
  · rw [← coarseMapOf_singC_rIdx c a j hj, hsc]
    exact congrArg L.id (czOf_sing_rIdx c (arrSrc a) j hj)
  · obtain ⟨i', hi'⟩ := exists_map_rPos (c.fib (arrTgt a)).isCoarsening i
    obtain ⟨i₀, h₀, e₀⟩ := coarseMapOf_regC c a i'
    have htgt : ∀ u : Fin (fib D (arrTgt a)).len, ret (c.fib (arrTgt a)).map u = false →
        (arrMap D a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (arrMap_cod hT a)).symm
          u.castSucc) =
        (arrMap D a).regC
          (Fin.cast (congrArg (fun Z => Z.len + 1) (arrMap_cod hT a)).symm u.succ) := by
      intro u hu
      refine regC_eq_of_triv_cast hL (arrMap_ok hD a) (arrMap_dom hT a) (arrMap_cod hT a) u
        (triv_of_del (c.fib (arrTgt a)) hu) fun j hj => triv_of_del (c.fib (arrSrc a)) ?_
      cases hr : ret (c.fib (arrSrc a)).map j
      · rfl
      · have e : (toTower2 D hT).bundle.sing a j = u := hj
        have h2 : ret (c.fib (arrTgt a)).map ((toTower2 D hT).bundle.sing a j) = true :=
          c.closed a j hr
        rw [e] at h2
        exact absurd (h2.symm.trans hu) (by decide)
    rw [regC_eq_of_collapse_cast (arrMap_cod hT a) (c.fib (arrTgt a)).isCoarsening htgt
      (hi'.trans h₀.symm), ← e₀]
    exact (hrc i').trans (congrArg L.id (czOf_reg_of_map c _ i i' hi'))

end

/-! ## Compatibility (Lemma 2.42) for lawful valid dense 2-diagrams -/

section Compat
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem fibObj_eq_czOf {D : D2 L} {hT : Typed D}
    (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X) (p : Pos D.len) :
    fibObj c p = (⟨(czOf c p).len, ofZigzag (czOf c p)⟩ : BObj L) := by
  show (⟨_, (c.fib p).tgt⟩ : BObj L) = ⟨_, ofZigzag ((c.fib p).tgt.toZigzag)⟩
  rw [ofZigzag_toZigzag]
  rfl

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem fibObj_eq_of_czOf_eq {D : D2 L} {hT : Typed D}
    (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X) {p q : Pos D.len}
    (e : czOf c p = czOf c q) : fibObj c p = fibObj c q := by
  rw [fibObj_eq_czOf, fibObj_eq_czOf, e]

variable (hL : Lawful L) {D : D2 L} (hD : D.OK)
include hL hD

/-- Transfer of an identity coarse leg from a top coarsening `r` to stage 1. -/
theorem legId_stage1 (r : BCoarsening (toTower2 D (Typed.of_ok hD)).bundle
    (toTower2 D (Typed.of_ok hD)).X) (a : Fin (2 * D.len))
    (hr : coarseMapOf r a = ZMap.id (czOf r (arrTgt a)))
    (hrs : czOf r (arrSrc a) = czOf r (arrTgt a))
    (hss : czOf (toTower2 D (Typed.of_ok hD)).stage1 (arrSrc a) =
      czOf (toTower2 D (Typed.of_ok hD)).stage1 (arrTgt a))
    (hl : ∀ j, ((toTower2 D (Typed.of_ok hD)).stage1.coarseSing a j).val = j.val) :
    coarseMapOf (toTower2 D (Typed.of_ok hD)).stage1 a =
      ZMap.id (czOf (toTower2 D (Typed.of_ok hD)).stage1 (arrTgt a)) := by
  have h3 : coarseMapOf r a = ZMap.id (coarseMapOf r a).dom := by
    show _ = ZMap.id (czOf r (arrSrc a)); rw [hrs]; exact hr
  have F := fineId_of_eq_id hL hD r a h3
  show _ = ZMap.id (czOf (toTower2 D (Typed.of_ok hD)).stage1 (arrTgt a))
  rw [← hss]
  exact eq_id_of_fineId _ a hss.symm hl ⟨fun j hj => F.1 j
    (stage1_le_top (T := toTower2 D (Typed.of_ok hD)) ⟨r, normalize _⟩ (arrSrc a) j hj), F.2⟩

/-- **Lemma 2.42, dense, lawful**: a base singular that some top coarsening labels
trivially is labelled trivially by the stage-1 normal form.  No pins. -/
theorem triv_stage1_of_triv_lawful (r : BCoarsening (toTower2 D (Typed.of_ok hD)).bundle
    (toTower2 D (Typed.of_ok hD)).X) (J : Fin D.len) (h : (reclassD r).Triv J) :
    (reclassD (toTower2 D (Typed.of_ok hD)).stage1).Triv J := by
  let s := (toTower2 D (Typed.of_ok hD)).stage1
  obtain ⟨h1, h2, h3, h4⟩ := (ofZigzag_triv_iff (nfOf r) J).mp h
  apply (ofZigzag_triv_iff (nfOf s) J).mpr
  change czOf r (rPos J.castSucc) = czOf r (sPos J) at h1
  change czOf r (rPos J.succ) = czOf r (sPos J) at h2
  change coarseMapOf r ⟨2 * J.val, by omega⟩ = ZMap.id (czOf r (sPos J)) at h3
  change coarseMapOf r ⟨2 * J.val + 1, by omega⟩ = ZMap.id (czOf r (sPos J)) at h4
  have hs3 := ((ZMap.eq_id_iff _).mp (show coarseMapOf r ⟨2 * J.val, by omega⟩ =
    ZMap.id (coarseMapOf r ⟨2 * J.val, by omega⟩).dom by
      show _ = ZMap.id (czOf r (arrSrc ⟨2 * J.val, by omega⟩)); rw [arrSrc_fwd', h1]; exact h3)).2.1
  have hs4 := ((ZMap.eq_id_iff _).mp (show coarseMapOf r ⟨2 * J.val + 1, by omega⟩ =
    ZMap.id (coarseMapOf r ⟨2 * J.val + 1, by omega⟩).dom by
      show _ = ZMap.id (czOf r (arrSrc ⟨2 * J.val + 1, by omega⟩)); rw [arrSrc_bwd', h2]
      exact h4)).2.1
  -- the singular-function data of `r` is trivial at `J`
  have hlist : ∀ (a : Fin (2 * D.len)) (p : Pos D.len), arrSrc a = p →
      czOf r p = czOf r (sPos J) → (∀ j, (r.coarseSing a j).val = j.val) →
      singList (T := toTower2 D (Typed.of_ok hD)) r a = List.range (fibObj r (sPos J)).1 := by
    intro a p hp e hs
    have hm : (r.fib ((toTower2 D (Typed.of_ok hD)).bundle.src a)).m = (fibObj r (sPos J)).1 := by
      have := congrArg Zigzag.len e
      rw [← hp] at this
      exact this
    unfold singList
    rw [show (fun j => (r.coarseSing a j).val) = fun j => j.val from funext hs,
      List.map_coe_finRange_eq_range, hm]
  have htr : (reclass r).Triv J := by
    refine (reclass_triv_iff r J).mpr ⟨fibObj_eq_of_czOf_eq r h1, fibObj_eq_of_czOf_eq r h2,
      hlist _ _ (arrSrc_fwd' J) h1 hs3, hlist _ _ (arrSrc_bwd' J) h2 hs4⟩
  obtain ⟨g1, g2, l3, l4⟩ :=
    (reclass_triv_iff (toTower2 D (Typed.of_ok hD)).stage1 J).mp
      (triv_stage1_of_triv (T := toTower2 D (Typed.of_ok hD)) r J htr)
  have c1 : czOf s (rPos J.castSucc) = czOf s (sPos J) :=
    congrArg (fun z : BObj L => z.2.toZigzag) g1
  have c2 : czOf s (rPos J.succ) = czOf s (sPos J) :=
    congrArg (fun z : BObj L => z.2.toZigzag) g2
  refine ⟨c1, c2, ?_, ?_⟩
  · have := legId_stage1 hL hD r ⟨2 * J.val, by omega⟩ (by rw [arrTgt_fwd']; exact h3)
      (by rw [arrSrc_fwd', arrTgt_fwd']; exact h1) (by rw [arrSrc_fwd', arrTgt_fwd']; exact c1)
      (coarseSing_val_of_singList _ _ l3)
    rw [arrTgt_fwd'] at this
    exact this
  · have := legId_stage1 hL hD r ⟨2 * J.val + 1, by omega⟩ (by rw [arrTgt_bwd']; exact h4)
      (by rw [arrSrc_bwd', arrTgt_bwd']; exact h2) (by rw [arrSrc_bwd', arrTgt_bwd']; exact c2)
      (coarseSing_val_of_singList _ _ l4)
    rw [arrTgt_bwd'] at this
    exact this

end Compat

/-! ## The lawful dense normal form and its terminality (Prop. 2.44, Thm. 2.45) -/

section Terminal
variable [DecidableEq L.Obj] [DecidableEq L.Mor]
variable (D : D2 L) (hT : Typed D)

/-- **Lawful stage 1**: the fixed-base normal form of the top bundle, with no pins. -/
def normalizeDL : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X := (toTower2 D hT).stage1

/-- The base interval labelled by the lawful stage-1 classifier. -/
def baseL : LInt (Level.zz L) D.len := reclassD (normalizeDL D hT)

/-- **Lawful stage 2**: the strict normal form of the base. -/
def stage2L : LCoarsening (baseL D hT) := normalize (baseL D hT)

/-- **The lawful dense normal form.** -/
def nfFullL : D2 L := (stage2L D hT).tgt.toZigzag

/-- A **lawful dense tower coarsening**: any coarsening of the top bundle over the fixed
base (no pins), then a labelled coarsening of the base reclassified by it. -/
structure DenseLC where
  top : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X
  base : LCoarsening (reclassD top)

instance : Preorder (DenseLC D hT) where
  le R R' := (∀ p j, R'.top.ret p j = true → R.top.ret p j = true) ∧
    (∀ i, ret R'.base.map i = true → ret R.base.map i = true)
  le_refl _ := ⟨fun _ _ h => h, fun _ h => h⟩
  le_trans _ _ _ h h' := ⟨fun p j x => h.1 p j (h'.1 p j x), fun i x => h.2 i (h'.2 i x)⟩

/-- The lawful normal form as a dense tower coarsening. -/
def nfFullLC : DenseLC D hT := ⟨normalizeDL D hT, stage2L D hT⟩

/-- Lower coarsenings: of the base labelled by the lawful stage-1 classifier. -/
structure DLowerL where
  c : LCoarsening (baseL D hT)

instance : PartialOrder (DLowerL D hT) where
  le J J' := ∀ i, ret J'.c.map i = true → ret J.c.map i = true
  le_refl _ _ h := h
  le_trans _ _ _ h h' i x := h i (h' i x)
  le_antisymm J J' h h' := by
    obtain ⟨c⟩ := J
    obtain ⟨c'⟩ := J'
    congr 1
    apply LCoarsening.eq_of_ret
    funext i
    exact Bool.eq_iff_iff.mpr ⟨h' i, h i⟩

variable {D}
variable (hL : Lawful L) (hD : D.OK)

/-- `Φ`: the base part, transported to the lawful stage-1 classifier. -/
def densePhiL (R : DenseLC D (Typed.of_ok hD)) : DLowerL D (Typed.of_ok hD) :=
  ⟨LCoarsening.ofFamily (baseL D (Typed.of_ok hD)) (ret R.base.map) fun i h => by
    by_contra hr
    simp only [Bool.not_eq_true] at hr
    exact (nonTriv_eq_true.mp h)
      (triv_stage1_of_triv_lawful hL hD R.top i (triv_of_del R.base hr))⟩

/-- `Λ`: lawful stage 1 on top. -/
def denseLamL (J : DLowerL D (Typed.of_ok hD)) : DenseLC D (Typed.of_ok hD) :=
  ⟨normalizeDL D (Typed.of_ok hD), J.c⟩

theorem ret_densePhiL (R : DenseLC D (Typed.of_ok hD)) :
    ret (densePhiL hL hD R).c.map = ret R.base.map := ret_ofBits _

/-- **Prop. 2.44, dense, lawful**: `Φ ⊣ Λ` with `Φ ∘ Λ = id`, unconditionally. -/
def denseGIL : GaloisInsertion (densePhiL hL hD) (denseLamL hD) :=
  GaloisConnection.toGaloisInsertion
    (fun R J => ⟨fun h => ⟨fun p j x =>
        stage1_le_top (T := toTower2 D (Typed.of_ok hD)) ⟨R.top, normalize _⟩ p j x,
        fun i x => by have := h i x; rwa [ret_densePhiL] at this⟩,
      fun h i x => by rw [ret_densePhiL]; exact h.2 i x⟩)
    (fun J i x => by rw [ret_densePhiL] at x; exact x)

/-- **Thm. 2.45, dense, lawful**: a lawful dense tower coarsening is terminal iff its
base part is terminal and its top is lawful stage 1. -/
theorem denseLC_isTop_iff (R : DenseLC D (Typed.of_ok hD)) :
    IsTop R ↔ IsTop (densePhiL hL hD R) ∧ denseLamL hD (densePhiL hL hD R) ≤ R :=
  Reflection.isTop_iff (denseGIL hL hD)

omit hL hD in
theorem stage2L_isTop_lower (hT : Typed D) : IsTop (⟨stage2L D hT⟩ : DLowerL D hT) := by
  intro J i h
  have : nonTriv (baseL D hT) i = true := (congrFun (ret_normalize (baseL D hT)) i).symm.trans h
  exact J.c.nonTriv_le i this

include hL in
/-- **The lawful dense normal form is terminal among all dense tower coarsenings** of a
valid dense 2-diagram over a lawful level. -/
theorem nfFullLC_isTop : IsTop (nfFullLC D (Typed.of_ok hD)) :=
  (Reflection.isTop_u_iff (denseGIL hL hD) (J := ⟨stage2L D (Typed.of_ok hD)⟩)).2
    (stage2L_isTop_lower _)

/-- Terminal lawful dense tower coarsenings have lawful stage 1 on top. -/
theorem top_eq_of_isTop {R : DenseLC D (Typed.of_ok hD)} (h : IsTop R) :
    R.top = normalizeDL D (Typed.of_ok hD) := by
  apply BCoarsening.eq_of_ret
  funext p j
  exact Bool.eq_iff_iff.mpr ⟨(h (nfFullLC D (Typed.of_ok hD))).1 p j,
    stage1_le_top (T := toTower2 D (Typed.of_ok hD)) ⟨R.top, normalize _⟩ p j⟩

include hL in
/-- **The lawful dense normal form of a valid dense 2-diagram is valid.** -/
theorem nfFullL_ok : (nfFullL D (Typed.of_ok hD)).OK :=
  ok_of_pull_eq (Z := nfOf (normalizeDL D (Typed.of_ok hD)))
    (stage2L D (Typed.of_ok hD)).isCoarsening (stage2L D (Typed.of_ok hD)).pull_eq
    (nfOf_ok hL hD _)

end Terminal

end Dense

end Diagram.Theory.Normalize
