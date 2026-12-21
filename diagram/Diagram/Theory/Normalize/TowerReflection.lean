module

public import Diagram.Theory.Normalize.Tower
public import Diagram.Theory.Normalize.Canonical
public import Diagram.Theory.Reflection

/-!
# Diagram.Theory.Normalize.TowerReflection — the two-stage normaliser is terminal

This file instantiates `Diagram.Theory.Reflection` (Transfer Prop. 2.44 and Thm. 2.45,
relative form) in N2's encoding of height-2 towers (`Tower2`).

* **Tower coarsenings** (`TowerC T`): a coarsening of the top bundle over the fixed
  base (`top`), followed by a labelled coarsening of the base interval
  reclassified by the coarse top bundle (`base`, labels in `B(L)`).  This is the
  fixed-base/base factorisation of a coarsening of the tower.
  - Preorder: `R ≤ R'` iff `R'` retains less at both levels.  At the top level
    that is factorisation through `R` (`BCoarsening.existsUnique_factor`).
* **Lower coarsenings** (`LowerC T`): coarsenings of the base labelled by the
  classifier of the fixed-base normal form, `reclass T.stage1`.
  - Partial order by retained singulars, made antisymmetric by
    `LCoarsening.eq_of_ret`.
* `towerPhi`, `towerLam`, and `towerGI : GaloisInsertion towerPhi towerLam`
  (Prop. 2.44).
  - The content is `triv_stage1_of_triv`, the compatibility Lemma 2.42: a base
    singular that some tower coarsening deletes is trivially labelled by the
    normal form's classifier.
  - Proof: at the three base elements involved, the fixed-base closure is the
    fibrewise one, because their legs are identities (`closureFam_even`,
    `closureFam_sing`).
* **`normalize2_isTop`**: the output of `normalize2` is terminal among all tower
  coarsenings.  `towerC_isTop_iff` is Thm. 2.45: `R` is terminal iff its base is
  terminal and its top is the fixed-base normal form.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt FB

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor]

/-! ## Helper lemmas -/

theorem compC_normalizeB {n na : ℕ} {x : FB L n na} (r : BCoarsening x.toO x.X) :
    compC r (normalizeB (target r).toO (target r).X) = normalizeB x.toO x.X :=
  BCoarsening.eq_of_ret _ _ ((ret_compC_normalizeB r).trans (ret_normalizeB x.toO x.X).symm)

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem FB.sing_val_of_eq {n na : ℕ} {x y : FB L n na} (e : x = y) (a : Fin na)
    (j : Fin (x.len (x.src a))) (j' : Fin (y.len (y.src a))) (h : j.val = j'.val) :
    (x.sing a j).val = (y.sing a j').val := by
  subst e; rw [Fin.ext h]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem ext_val {k : ℕ} (F : Fin k → Bool) (j : Fin k) : ext F j.val = F j := by
  simp [ext]

/-- The tower's top bundle as an `FB`. -/
def Tower2.fb (T : Tower2 L) : FB L (2 * T.K + 1) (2 * T.K) := ⟨T.len, arrSrc, arrTgt, T.sing, T.X⟩

/-! ## The closure next to an identity cospan -/

section
variable {K : ℕ} (y : FB L (2 * K + 1) (2 * K))

/-- Regular base elements receive no incidences: the closure there is fibrewise. -/
theorem closureFam_even (ht : ∀ a, (y.tgt a).val % 2 = 1) (b : Fin (2 * K + 1))
    (hb : b.val % 2 = 0) : y.toO.closureFam y.X b = nonTriv (y.X b) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, y.toO.nonTriv_le_closureFam y.X b j⟩
  have := y.toO.closureFam_least y.X
    (fun (b : Fin (2 * K + 1)) j => y.toO.closureFam y.X b j &&
      (decide (b.val % 2 = 1) || nonTriv (y.X b) j)) ?_ ?_ b j h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this.2 with h1 | h1
    · omega
    · exact h1
  · intro a j hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj ⊢
    exact ⟨y.toO.closureFam_closed y.X a j hj.1, Or.inl (ht a)⟩
  · intro b j h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨y.toO.nonTriv_le_closureFam y.X b j h, Or.inr h⟩

/-- At a singular base element whose only incoming legs are identities from fibres
with the same labels, the closure is fibrewise. -/
theorem closureFam_sing (hs : ∀ a, (y.src a).val % 2 = 0) (ht : ∀ a, (y.tgt a).val % 2 = 1)
    (s : Fin (2 * K + 1))
    (hI : ∀ a, y.tgt a = s → ∀ j, (y.sing a j).val = j.val)
    (hE : ∀ a, y.tgt a = s → ext (nonTriv (y.X (y.src a))) = ext (nonTriv (y.X s))) :
    y.toO.closureFam y.X s = nonTriv (y.X s) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, y.toO.nonTriv_le_closureFam y.X s j⟩
  have := y.toO.closureFam_least y.X
    (fun (b : Fin (2 * K + 1)) j => y.toO.closureFam y.X b j &&
      (!decide (b = s) || ext (nonTriv (y.X s)) j.val)) ?_ ?_ s j h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_true, Bool.not_true,
      Bool.false_eq_true, false_or] at this
    exact (ext_val (nonTriv (y.X s)) j).symm.trans this.2
  · intro a j hj
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hj ⊢
    refine ⟨y.toO.closureFam_closed y.X a j hj.1, ?_⟩
    by_cases htg : y.tgt a = s
    · right
      have hA := closureFam_even y ht (y.src a) (hs a)
      have hj' : nonTriv (y.X (y.src a)) j = true := by rw [← hA]; exact hj.1
      have e1 : ext (nonTriv (y.X s)) (y.toO.sing a j).val = ext (nonTriv (y.X (y.src a))) j.val := by
        rw [← hE a htg]; exact congrArg _ (hI a htg j)
      exact e1.trans ((ext_val _ j).trans hj')
    · left
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact htg
  · intro b i hi
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨y.toO.nonTriv_le_closureFam y.X b i hi, ?_⟩
    by_cases e : b = s
    · subst e; right; exact (ext_val (nonTriv (y.X b)) i).trans hi
    · left; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact e

/-- Over a leg that is the identity between fibres with the same closure, the
normaliser's coarse singular function is the identity. -/
theorem coarseSing_normalizeB_id (a : Fin (2 * K))
    (hI : ∀ j, (y.sing a j).val = j.val)
    (hE : ext (y.toO.closureFam y.X (y.src a)) = ext (y.toO.closureFam y.X (y.tgt a)))
    (j' : Fin ((normalizeB y.toO y.X).fib (y.toO.src a)).m) :
    ((normalizeB y.toO y.X).coarseSing a j').val = j'.val := by
  obtain ⟨i, hi, rfl⟩ := exists_rIdx ((normalizeB y.toO y.X).fib (y.toO.src a)).isCoarsening j'
  have c := congrArg Fin.val ((normalizeB y.toO y.X).coarseSing_rIdx a i hi)
  rw [c]
  show cnt (ext (y.toO.closureFam y.X (y.tgt a))) (2 * (y.sing a i).val + 1) / 2 =
    cnt (ext (y.toO.closureFam y.X (y.src a))) (2 * i.val + 1) / 2
  rw [hI i, hE]

end

/-! ## Compatibility (Lemma 2.42) -/

section
variable {T : Tower2 L}

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem fb_tgt_odd (a : Fin (2 * T.K)) : (arrTgt a).val % 2 = 1 := by
  simp only [arrTgt]; omega

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem fb_src_even (a : Fin (2 * T.K)) : (arrSrc a).val % 2 = 0 := by
  simp only [arrSrc]; omega

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem arrTgt_eq_sPos {a : Fin (2 * T.K)} {J : Fin T.K} (h : arrTgt a = sPos J) :
    a = ⟨2 * J.val, by omega⟩ ∨ a = ⟨2 * J.val + 1, by omega⟩ := by
  have := congrArg Fin.val h
  simp only [arrTgt, sPos_val] at this
  by_cases ha : a.val % 2 = 0
  · left; ext; simp only; omega
  · right; ext; simp only; omega

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem coarseSing_val_of_singList (c : BCoarsening T.bundle T.X) (a : Fin (2 * T.K)) {n : ℕ}
    (h : singList c a = List.range n) (j : Fin (c.fib (T.bundle.src a)).m) :
    (c.coarseSing a j).val = j.val := by
  have hl : (singList c a).length = (c.fib (T.bundle.src a)).m := by simp [singList]
  have := List.getElem_of_eq h (i := j.val) (by rw [hl]; exact j.isLt)
  simpa [singList] using this

/-- The normal form's fibre and coarse singular function, as a `B(L)` object. -/
def nfObj (z : BObj L) : BObj L :=
  ⟨numRet (nonTriv z.2), descend (ofBits (nonTriv z.2)) z.2⟩

/-- **Compatibility**: a base singular that some tower coarsening deletes is
trivially labelled by the classifier of the fixed-base normal form. -/
theorem triv_stage1_of_triv (r : BCoarsening T.bundle T.X) (J : Fin T.K)
    (h : (reclass r).Triv J) : (reclass T.stage1).Triv J := by
  rw [reclass_triv_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  let y : FB L (2 * T.K + 1) (2 * T.K) := target (x := T.fb) r
  have hq : T.stage1 = compC (x := T.fb) r (normalizeB y.toO y.X) := (compC_normalizeB (x := T.fb) r).symm
  have hs : ∀ a, (y.src a).val % 2 = 0 := fun a => fb_src_even (T := T) a
  have ht : ∀ a, (y.tgt a).val % 2 = 1 := fun a => fb_tgt_odd (T := T) a
  -- the coarse fibres of `r`
  have fo : ∀ p, fibObj r p = ⟨y.len p, y.X p⟩ := fun p => rfl
  -- the singular functions of `r` into `s_J` are identities
  have hI : ∀ a, y.tgt a = sPos J → ∀ j, (y.sing a j).val = j.val := by
    intro a ha j
    rcases arrTgt_eq_sPos ha with rfl | rfl
    · exact coarseSing_val_of_singList r _ h3 j
    · exact coarseSing_val_of_singList r _ h4 j
  have hE : ∀ a, y.tgt a = sPos J → ext (nonTriv (y.X (y.src a))) = ext (nonTriv (y.X (sPos J))) := by
    intro a ha
    have G : ∀ p : Pos T.K, ext (nonTriv (y.X p)) = (fun z : BObj L => ext (nonTriv z.2)) (fibObj r p) :=
      fun p => rfl
    rcases arrTgt_eq_sPos ha with rfl | rfl
    · rw [G, G, show y.src ⟨2 * J.val, by omega⟩ = rPos J.castSucc from arrSrc_fwd J, h1]
    · rw [G, G, show y.src ⟨2 * J.val + 1, by omega⟩ = rPos J.succ from arrSrc_bwd J, h2]
  have cS : y.toO.closureFam y.X (sPos J) = nonTriv (y.X (sPos J)) :=
    closureFam_sing y hs ht (sPos J) hI hE
  have cR : ∀ p : Pos T.K, p.val % 2 = 0 → y.toO.closureFam y.X p = nonTriv (y.X p) :=
    fun p hp => closureFam_even y ht p hp
  have key : ∀ p : Pos T.K, y.toO.closureFam y.X p = nonTriv (y.X p) →
      fibObj T.stage1 p = nfObj (fibObj r p) := by
    intro p hp
    rw [hq]
    show (⟨numRet (y.toO.closureFam y.X p), descend (ofBits (y.toO.closureFam y.X p)) (y.X p)⟩ :
      BObj L) = _
    rw [hp]; rfl
  have k1 := key _ (cR (rPos J.castSucc) (by simp))
  have k2 := key _ (cR (rPos J.succ) (by simp))
  have kS := key _ cS
  have g1 : fibObj T.stage1 (rPos J.castSucc) = fibObj T.stage1 (sPos J) := by rw [k1, kS, h1]
  have g2 : fibObj T.stage1 (rPos J.succ) = fibObj T.stage1 (sPos J) := by rw [k2, kS, h2]
  have hE' : ∀ a, y.tgt a = sPos J →
      ext (y.toO.closureFam y.X (y.src a)) = ext (y.toO.closureFam y.X (y.tgt a)) := by
    intro a hta
    rw [cR (y.src a) (hs a), hta, cS]
    exact hE a hta
  have idS : ∀ a, arrTgt a = sPos J → ∀ j, (T.stage1.coarseSing a j).val = j.val := by
    intro a hta
    rw [hq]
    intro j
    exact (FB.sing_val_of_eq (target_compC (x := T.fb) r (normalizeB y.toO y.X)) a j j rfl).trans
      (coarseSing_normalizeB_id y a (hI a hta) (hE' a hta) j)
  have listId : ∀ (a : Fin (2 * T.K)) (p : Pos T.K), arrTgt a = sPos J → arrSrc a = p →
      fibObj T.stage1 p = fibObj T.stage1 (sPos J) →
      singList T.stage1 a = List.range (fibObj T.stage1 (sPos J)).1 := by
    intro a p hta hsa hp
    have hm : (T.stage1.fib (T.bundle.src a)).m = (fibObj T.stage1 (sPos J)).1 := by
      rw [← hp, ← hsa]; rfl
    unfold singList
    rw [show (fun j => (T.stage1.coarseSing a j).val) = fun j => j.val from funext (idS a hta)]
    rw [List.map_coe_finRange_eq_range, hm]
  exact ⟨g1, g2, listId _ _ (arrTgt_fwd J) (arrSrc_fwd J) g1,
    listId _ _ (arrTgt_bwd J) (arrSrc_bwd J) g2⟩

end

/-! ## The Galois insertion (Prop. 2.44) -/

section
variable (T : Tower2 L)

/-- A **tower coarsening**: a coarsening of the top bundle over the fixed base, then a
labelled coarsening of the base reclassified by it. -/
structure TowerC where
  top : BCoarsening T.bundle T.X
  base : LCoarsening (reclass top)

/-- `R ≤ R'` iff `R'` retains less at both levels. -/
instance : Preorder (TowerC T) where
  le R R' := (∀ p j, R'.top.ret p j = true → R.top.ret p j = true) ∧
    (∀ i, ret R'.base.map i = true → ret R.base.map i = true)
  le_refl _ := ⟨fun _ _ h => h, fun _ h => h⟩
  le_trans _ _ _ h h' := ⟨fun p j x => h.1 p j (h'.1 p j x), fun i x => h.2 i (h'.2 i x)⟩

/-- **Lower coarsenings**: of the base labelled by the classifier of the
fixed-base normal form. -/
structure LowerC where
  c : LCoarsening (reclass T.stage1)

instance : PartialOrder (LowerC T) where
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

variable {T}

/-- `Φ`: the base part, transported to the normal form's classifier (well defined by
`triv_stage1_of_triv`). -/
def towerPhi (R : TowerC T) : LowerC T :=
  ⟨LCoarsening.ofFamily (reclass T.stage1) (ret R.base.map) fun i h => by
    by_contra hr
    simp only [Bool.not_eq_true] at hr
    have h1 := triv_pull R.base.isCoarsening R.base.tgt hr
    rw [R.base.pull_eq] at h1
    exact (nonTriv_eq_true.mp h) (triv_stage1_of_triv R.top i h1)⟩

/-- `Λ`: the fixed-base normal form on top. -/
def towerLam (J : LowerC T) : TowerC T := ⟨T.stage1, J.c⟩

theorem ret_towerPhi (R : TowerC T) : ret (towerPhi R).c.map = ret R.base.map := ret_ofBits _

/-- Every tower coarsening retains the fixed-base normal form's family. -/
theorem stage1_le_top (R : TowerC T) (p : Pos T.K) (j : Fin (T.len p))
    (h : T.stage1.ret p j = true) : R.top.ret p j = true := by
  have h' := (congrFun (congrFun (ret_normalizeB T.bundle T.X) p) j).symm.trans h
  obtain ⟨hc, hs⟩ := retFamily_feasible R.top
  exact T.bundle.closureFam_least T.X R.top.ret hc hs p j h'

/-- **Prop. 2.44 in N2's encoding**: `Φ ⊣ Λ` with `Φ ∘ Λ = id`. -/
def towerGI : GaloisInsertion (towerPhi (T := T)) towerLam :=
  GaloisConnection.toGaloisInsertion
    (fun R J => ⟨fun h => ⟨fun p j x => stage1_le_top R p j x, fun i x => by
        have := h i x; rwa [ret_towerPhi] at this⟩,
      fun h i x => by rw [ret_towerPhi]; exact h.2 i x⟩)
    (fun J i x => by rw [ret_towerPhi] at x; exact x)

/-- **Thm. 2.45**: a tower coarsening is terminal iff its base part is terminal and
its top part is the fixed-base normal form. -/
theorem towerC_isTop_iff (R : TowerC T) :
    IsTop R ↔ IsTop (towerPhi R) ∧ towerLam (towerPhi R) ≤ R :=
  Reflection.isTop_iff towerGI

theorem normalize2_isTop_lower : IsTop (⟨normalize2 T⟩ : LowerC T) := by
  intro J i h
  have : nonTriv (reclass T.stage1) i = true := by
    have e := ret_normalize (reclass T.stage1)
    exact (congrFun e i).symm.trans h
  exact J.c.nonTriv_le i this

/-- **The two-stage normaliser is terminal among all tower coarsenings.** -/
theorem normalize2_isTop : IsTop (⟨T.stage1, normalize2 T⟩ : TowerC T) :=
  (Reflection.isTop_u_iff towerGI (J := ⟨normalize2 T⟩)).2 normalize2_isTop_lower

/-- Terminal tower coarsenings have the normal form's top part and retain the
normal form's base singulars. -/
theorem eq_stage1_of_isTop {R : TowerC T} (h : IsTop R) : R.top = T.stage1 := by
  apply BCoarsening.eq_of_ret
  funext p j
  apply Bool.eq_iff_iff.mpr
  exact ⟨(h ⟨T.stage1, normalize2 T⟩).1 p j, stage1_le_top R p j⟩

end

end Diagram.Theory.Normalize
