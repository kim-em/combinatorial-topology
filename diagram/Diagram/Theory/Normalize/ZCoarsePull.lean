module

public import Diagram.Theory.Normalize.ZPull

/-!
# Diagram.Theory.Normalize.ZCoarsePull — coarsening the bottom level is a pullback

Let `F` be a dense bundle over the total poset of an open bundle `B`, with valid fold
`fold B F` (a dense bundle in `Level.zz M` over the base of `B`), and let `c` be a top
coarsening of `fold B F`.  Write `C` for the coarse shape and `U := unfold (nfOf c)`.

* `ok_of_fold_ok`: validity of a fold gives validity of the bundle.
* `coarseQ c : GMap B.total C.total` sends `(b, p)` to `(b, c_b p)`; a retained leg or
  singular-cross arrow goes to its coarse arrow, a deleted leg to the empty path, a
  regular-cross arrow to the coarse regular-cross arrow at the image regular, and a
  deleted singular-cross arrow to a coarse path whose composite in `U` is the fine
  component (`exists_scPath`, by the HRV conditions `left`/`inner` and triviality of
  deleted singulars).
* `coarseQ_open`: `coarseQ c` is open.
* **`eq_pull_coarseQ`**: `F = pull (coarseQ c) U`: the fine upper bundle is the pullback
  of the coarse one.
* `refoldC c V hV`: for a valid `V` over `C.total`, a coarsening of
  `fold B (pull (coarseQ c) V)` with the fibre maps of `c`, and
  `nfOf_refoldC : nfOf (refoldC c V hV) = fold C V`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

/-! ## Labelled coarsenings: legs -/

theorem LCoarsening.fwd_ret {N : Level} {k : ℕ} {Y : LInt N k} (e : LCoarsening Y) (j : Fin k)
    (h : ret e.map j = true) : Y.fwd j = e.tgt.fwd (rIdx _ j h) := by
  have := congrArg (fun Z => LInt.fwd Z j) e.pull_eq
  simp only [LInt.pull, ret_iff.mp h, ↓reduceDIte] at this
  exact this.symm

theorem LCoarsening.bwd_ret {N : Level} {k : ℕ} {Y : LInt N k} (e : LCoarsening Y) (j : Fin k)
    (h : ret e.map j = true) : Y.bwd j = e.tgt.bwd (rIdx _ j h) := by
  have := congrArg (fun Z => LInt.bwd Z j) e.pull_eq
  simp only [LInt.pull, ret_iff.mp h, ↓reduceDIte] at this
  exact this.symm

theorem LCoarsening.obj_map {N : Level} {k : ℕ} {Y : LInt N k} (e : LCoarsening Y) (p : Pos k) :
    e.tgt.obj (e.map p) = Y.obj p :=
  congrArg (fun Z => LInt.obj Z p) e.pull_eq


namespace LInt

variable {N : Level} {k m : ℕ} (c : Pos k → Pos m) (Y : LInt N m) {j : Fin k}

theorem pull_fwd_of_ret (h : ret c j = true) : (pull c Y).fwd j = Y.fwd (rIdx c j h) := by
  simp only [pull, ret_iff.mp h, ↓reduceDIte]; rfl

theorem pull_bwd_of_ret (h : ret c j = true) : (pull c Y).bwd j = Y.bwd (rIdx c j h) := by
  simp only [pull, ret_iff.mp h, ↓reduceDIte]; rfl

theorem pull_fwd_of_del (h : ret c j = false) : (pull c Y).fwd j = N.id (Y.obj (c (sPos j))) := by
  have h' : ¬ (c (sPos j)).val % 2 = 1 := by simpa [ret] using h
  simp only [pull, h', ↓reduceDIte]

theorem pull_bwd_of_del (h : ret c j = false) : (pull c Y).bwd j = N.id (Y.obj (c (sPos j))) := by
  have h' : ¬ (c (sPos j)).val % 2 = 1 := by simpa [ret] using h
  simp only [pull, h', ↓reduceDIte]

end LInt

theorem rIdx_inj {k m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) {j j' : Fin k}
    (h : ret c j = true) (h' : ret c j' = true) (e : rIdx c j h = rIdx c j' h') : j = j' :=
  hc.sing_inj h (by rw [← sPos_rIdx c j h, ← sPos_rIdx c j' h', e])

/-- A position sent to a singular position is a retained singular. -/
theorem exists_of_map_eq_sPos {k m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) {p : Pos k}
    {j' : Fin m} (h : c p = sPos j') : ∃ j hj, p = sPos j ∧ rIdx c j hj = j' := by
  have hodd : p.val % 2 = 1 := hc.odd_preimage (by rw [h]; simp only [sPos_val]; omega)
  have hp := sPos_sIdx p hodd
  have hj : ret c (sIdx p hodd) = true := ret_iff.mpr (by rw [hp, h]; simp only [sPos_val]; omega)
  refine ⟨_, hj, hp.symm, Fin.ext ?_⟩
  simp only [rIdx, sIdx_val, hp, h, sPos_val]; omega

theorem OBundle.vtx_inj_heq (O : OBundle) {b b' : Fin O.n} {x : Pos (O.len b)} {x' : Pos (O.len b')}
    (h : O.vtx b x = O.vtx b' x') : b = b' ∧ HEq x x' := by
  have := (O.vdec_vtx b x).symm.trans ((congrArg O.vdec h).trans (O.vdec_vtx b' x'))
  exact Sigma.mk.inj_iff.mp this

theorem ZBundle.ext_of {T : Graph} {N : Level} {E E' : ZBundle T N} (h1 : E.fib = E'.fib)
    (h2 : E.map = E'.map) : E = E' := by
  cases E; cases E'; cases h1; cases h2; rfl

namespace ZBundle

variable {M : Level} {B : OBundle}

theorem zpos_foldFib (F : ZBundle B.total M) (b : Fin B.n) (p : Pos (B.len b)) :
    zpos (foldFib B F b) p = F.fib (B.vtx b p) := by
  unfold zpos
  split
  · exact congrArg (fun p => F.fib (B.vtx b p)) (Fin.ext (by show 2 * (p.val / 2) = p.val; omega))
  · exact congrArg (fun p => F.fib (B.vtx b p)) (Fin.ext (by show 2 * (p.val / 2) + 1 = p.val; omega))

theorem zpos_toZigzag {N : Level} {k : ℕ} (Y : LInt N k) (p : Pos k) : zpos Y.toZigzag p = Y.obj p := by
  unfold zpos
  split
  · exact congrArg Y.obj (Fin.ext (by show 2 * (p.val / 2) = p.val; omega))
  · exact congrArg Y.obj (Fin.ext (by show 2 * (p.val / 2) + 1 = p.val; omega))

theorem ofZigzag_obj_eq_zpos {N : Level} (Z : Zigzag N) (p : Pos Z.len) :
    (ofZigzag Z).obj p = zpos Z p := rfl

/-- **Validity of a fold** gives validity of the folded bundle. -/
theorem ok_of_fold_ok {W : ZBundle B.total M} (h : (fold B W).OK) : W.OK := by
  refine ⟨fun v => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨⟨b, p⟩, rfl⟩ : ∃ t : Σ b, Pos (B.len b), B.vtx t.1 t.2 = v := ⟨_, B.vtx_vdec v⟩
    rw [← zpos_foldFib]
    unfold zpos
    split
    · exact (h.fib_ok b).reg_ok _
    · exact (h.fib_ok b).sing_ok _
  all_goals obtain ⟨t, rfl⟩ : ∃ t, B.enc t = e := ⟨_, B.enc_dec e⟩
  · cases t with
    | fwd b j => exact (h.fib_ok b).fwd_ok j
    | bwd b j => exact (h.fib_ok b).bwd_ok j
    | sc a j => exact (h.map_ok a).singC_ok j
    | rc a i => exact (h.map_ok a).regC_ok i
  · rw [B.total_src]
    cases t with
    | fwd b j => exact (h.fib_ok b).fwd_src j
    | bwd b j => exact (h.fib_ok b).bwd_src j
    | sc a j => exact (h.map_ok a).singC_src j
    | rc a i => exact (h.map_ok a).regC_src i
  · rw [B.total_tgt]
    cases t with
    | fwd b j => exact (h.fib_ok b).fwd_tgt j
    | bwd b j => exact (h.fib_ok b).bwd_tgt j
    | sc a j => exact (h.map_ok a).singC_tgt j
    | rc a i => exact (h.map_ok a).regC_tgt i

/-! ## The coarse shape and the vertex map -/

section Coarse
variable {F : ZBundle B.total M} (c : (fold B F).Coarsening (fold_typed B F))

/-- The coarse shape. -/
abbrev coarseO : OBundle := (nfOf c).toO (typed_nfOf c)

/-- The coarse upper bundle. -/
abbrev coarseU : ZBundle (coarseO c).total M := (nfOf c).unfold (typed_nfOf c)

/-- The vertex map `(b, p) ↦ (b, c_b p)`. -/
def qv (x : Fin B.nV) : Fin (coarseO c).nV :=
  (coarseO c).vtx (B.vdec x).1 ((c.fib (B.vdec x).1).map (B.vdec x).2)

theorem qv_vtx (b : Fin B.n) (p : Pos (B.len b)) :
    qv c (B.vtx b p) = (coarseO c).vtx b ((c.fib b).map p) := by
  have h := B.vdec_vtx b p
  unfold qv
  generalize B.vdec (B.vtx b p) = s at h ⊢
  subst h; rfl

theorem coarseO_sing (a : Fin B.na) : (coarseO c).sing a = c.coarseSing a := rfl

/-- The fibres of the coarse upper bundle over the image of `(b, p)`. -/
theorem coarseU_fib (b : Fin B.n) (p : Pos (B.len b)) :
    (coarseU c).fib (qv c (B.vtx b p)) = F.fib (B.vtx b p) := by
  rw [qv_vtx]
  refine (unfold_fib (nfOf c) (typed_nfOf c) b ((c.fib b).map p)).trans ?_
  exact (zpos_toZigzag _ _).trans (((c.fib b).obj_map p).trans (zpos_foldFib F b p))

/-- The image regular of a target regular. -/
def rcIdx (a : Fin B.na) (i : Fin (B.len (B.tgt a) + 1)) : Fin ((c.fib (B.tgt a)).m + 1) :=
  ⟨((c.fib (B.tgt a)).map (rPos i)).val / 2, by
    have := ((c.fib (B.tgt a)).map (rPos i)).isLt; omega⟩

theorem map_rcIdx (a : Fin B.na) (i : Fin (B.len (B.tgt a) + 1)) :
    (c.fib (B.tgt a)).map (rPos i) = rPos (rcIdx c a i) := by
  have := (c.fib (B.tgt a)).isCoarsening.reg (rPos i) (by show 2 * i.val % 2 = 0; omega)
  apply Fin.ext; show _ = 2 * (_ / 2); omega

theorem rcIdx_eq (a : Fin B.na) (i : Fin (B.len (B.tgt a) + 1)) (i' : Fin ((c.fib (B.tgt a)).m + 1))
    (h : (c.fib (B.tgt a)).map (rPos i) = rPos i') : rcIdx c a i = i' := by
  apply Fin.ext
  show ((c.fib (B.tgt a)).map (rPos i)).val / 2 = i'.val
  rw [h]; simp only [rPos_val]; omega

/-- The coarse path of a forward leg. -/
def fwdP (b : Fin B.n) (j : Fin (B.len b)) : List (Fin (coarseO c).total.na) :=
  if h : ret (c.fib b).map j = true then [(coarseO c).enc (.fwd b (rIdx _ j h))] else []

/-- The coarse path of a backward leg. -/
def bwdP (b : Fin B.n) (j : Fin (B.len b)) : List (Fin (coarseO c).total.na) :=
  if h : ret (c.fib b).map j = true then [(coarseO c).enc (.bwd b (rIdx _ j h))] else []

/-- The coarse path of a regular-cross arrow. -/
def rcP (a : Fin B.na) (i : Fin (B.len (B.tgt a) + 1)) : List (Fin (coarseO c).total.na) :=
  [(coarseO c).enc (.rc a (rcIdx c a i))]

theorem isPath_fwdP (b : Fin B.n) (j : Fin (B.len b)) :
    IsPath (coarseO c).total (qv c (B.vtx b (rPos j.castSucc))) (fwdP c b j)
      (qv c (B.vtx b (sPos j))) := by
  rw [qv_vtx, qv_vtx]
  unfold fwdP
  split
  · rename_i h
    obtain ⟨h1, -⟩ := retained_vals (c.fib b).isCoarsening (ret_iff.mp h)
    refine ⟨?_, ?_⟩
    · rw [OBundle.total_src]; exact congrArg _ h1.symm
    · show (coarseO c).total.tgt _ = _
      rw [OBundle.total_tgt]; exact congrArg _ (sPos_rIdx _ j h)
  · rename_i h
    exact congrArg _ (deleted_vals (c.fib b).isCoarsening (by simpa using h)).1

theorem isPath_bwdP (b : Fin B.n) (j : Fin (B.len b)) :
    IsPath (coarseO c).total (qv c (B.vtx b (rPos j.succ))) (bwdP c b j)
      (qv c (B.vtx b (sPos j))) := by
  rw [qv_vtx, qv_vtx]
  unfold bwdP
  split
  · rename_i h
    obtain ⟨-, h1⟩ := retained_vals (c.fib b).isCoarsening (ret_iff.mp h)
    refine ⟨?_, ?_⟩
    · rw [OBundle.total_src]; exact congrArg _ h1.symm
    · show (coarseO c).total.tgt _ = _
      rw [OBundle.total_tgt]; exact congrArg _ (sPos_rIdx _ j h)
  · rename_i h
    exact congrArg _ (deleted_vals (c.fib b).isCoarsening (by simpa using h)).2

theorem isPath_rcP (hL : Lawful M) (hF : (fold B F).OK) (a : Fin B.na) (i : Fin (B.len (B.tgt a) + 1)) :
    IsPath (coarseO c).total (qv c (B.vtx (B.src a) (rPos (regDual (B.sing a) i)))) (rcP c a i)
      (qv c (B.vtx (B.tgt a) (rPos i))) := by
  rw [qv_vtx, qv_vtx]
  refine ⟨?_, ?_⟩
  · rw [OBundle.total_src]
    exact congrArg _ (map_rPos_regDual (c.fib (B.src a)).isCoarsening (c.fib (B.tgt a)).isCoarsening
      (hF.map_ok a).mono ((nfOf_ok hL.zz hF c).map_ok a).mono (c.closed a) (c.coarseSing_rIdx a)
      (map_rcIdx c a i)).symm
  · show (coarseO c).total.tgt _ = _
    rw [OBundle.total_tgt]; exact congrArg _ (map_rcIdx c a i).symm

theorem isPath_scR (a : Fin B.na) (j : Fin (B.len (B.src a)))
    (h : ret (c.fib (B.src a)).map j = true) :
    IsPath (coarseO c).total (qv c (B.vtx (B.src a) (sPos j)))
      [(coarseO c).enc (.sc a (rIdx _ j h))] (qv c (B.vtx (B.tgt a) (sPos (B.sing a j)))) := by
  rw [qv_vtx, qv_vtx]
  refine ⟨?_, ?_⟩
  · rw [OBundle.total_src]; exact congrArg _ (sPos_rIdx _ j h)
  · show (coarseO c).total.tgt _ = _
    rw [OBundle.total_tgt]
    exact (congrArg (fun j' => (coarseO c).vtx (B.tgt a) (sPos j')) (c.coarseSing_rIdx a j h)).trans
      (congrArg _ (sPos_rIdx _ _ _))

/-! ## Composites of the explicit coarse paths -/

theorem pathMap_one (hL : Lawful M) {T : Graph} {E : ZBundle T M} (hE : E.OK) (x : Fin T.n)
    (e : Fin T.na) : E.pathMap x [e] = E.map e := pathMap_singleton hL hE e

section Comp
variable (hL : Lawful M) (hF : (fold B F).OK)
include hL hF

theorem coarseU_ok : (coarseU c).OK := unfold_ok (nfOf_ok hL.zz hF c)

theorem pathMap_fwdP (b : Fin B.n) (j : Fin (B.len b)) :
    (coarseU c).pathMap (qv c (B.vtx b (rPos j.castSucc))) (fwdP c b j) = F.map (B.enc (.fwd b j)) := by
  unfold fwdP
  split
  · rename_i h
    refine (pathMap_one hL (coarseU_ok c hL hF) _ _).trans ?_
    refine (unfold_map_fwd (nfOf c) (typed_nfOf c) b _).trans ?_
    exact ((c.fib b).fwd_ret j h).symm
  · rename_i h
    obtain ⟨t1, -, t3, -⟩ := Dense.triv_of_del (c.fib b) (by simpa using h)
    show ZMap.id ((coarseU c).fib _) = _
    rw [coarseU_fib]
    have e1 : F.fib (B.vtx b (rPos j.castSucc)) = F.fib (B.vtx b (sPos j)) :=
      (zpos_foldFib F b _).symm.trans (t1.trans (zpos_foldFib F b _))
    rw [e1, ← zpos_foldFib F b]
    exact t3.symm

theorem pathMap_bwdP (b : Fin B.n) (j : Fin (B.len b)) :
    (coarseU c).pathMap (qv c (B.vtx b (rPos j.succ))) (bwdP c b j) = F.map (B.enc (.bwd b j)) := by
  unfold bwdP
  split
  · rename_i h
    refine (pathMap_one hL (coarseU_ok c hL hF) _ _).trans ?_
    refine (unfold_map_bwd (nfOf c) (typed_nfOf c) b _).trans ?_
    exact ((c.fib b).bwd_ret j h).symm
  · rename_i h
    obtain ⟨-, t2, -, t4⟩ := Dense.triv_of_del (c.fib b) (by simpa using h)
    show ZMap.id ((coarseU c).fib _) = _
    rw [coarseU_fib]
    have e1 : F.fib (B.vtx b (rPos j.succ)) = F.fib (B.vtx b (sPos j)) :=
      (zpos_foldFib F b _).symm.trans (t2.trans (zpos_foldFib F b _))
    rw [e1, ← zpos_foldFib F b]
    exact t4.symm

theorem pathMap_scR (x : Fin (coarseO c).nV) (a : Fin B.na) (j : Fin (B.len (B.src a)))
    (h : ret (c.fib (B.src a)).map j = true) :
    (coarseU c).pathMap x [(coarseO c).enc (.sc a (rIdx _ j h))] = F.map (B.enc (.sc a j)) :=
  (pathMap_one hL (coarseU_ok c hL hF) _ _).trans
    ((unfold_map_sc (nfOf c) (typed_nfOf c) a _).trans (coarseMapOf_singC_rIdx c a j h))

theorem pathMap_rcP (x : Fin (coarseO c).nV) (a : Fin B.na) (i : Fin (B.len (B.tgt a) + 1)) :
    (coarseU c).pathMap x (rcP c a i) = F.map (B.enc (.rc a i)) := by
  refine (pathMap_one hL (coarseU_ok c hL hF) _ _).trans
    ((unfold_map_rc (nfOf c) (typed_nfOf c) a _).trans ?_)
  obtain ⟨i0, hi0, e⟩ := coarseMapOf_regC c a (rcIdx c a i)
  refine e.trans ?_
  exact Dense.regC_eq_of_collapse_cast ((fold_typed B F).cod a) (c.fib (B.tgt a)).isCoarsening
    (fun u hu => regC_const hL.zz hF c a u hu) (hi0.trans (map_rcIdx c a i).symm)

/-- **Deleted singular-cross arrows have coarse paths** with the right composite: by strong
induction on the source singular, using the HRV conditions `left` and `inner` of the folded map
and the triviality of deleted singulars. -/
theorem exists_scPath (a : Fin B.na) : ∀ (n : ℕ) (j : Fin (B.len (B.src a))), j.val = n →
    ∃ P, IsPath (coarseO c).total (qv c (B.vtx (B.src a) (sPos j))) P
        (qv c (B.vtx (B.tgt a) (sPos (B.sing a j)))) ∧
      (coarseU c).pathMap (qv c (B.vtx (B.src a) (sPos j))) P = F.map (B.enc (.sc a j)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hjn
  by_cases h : ret (c.fib (B.src a)).map j = true
  · exact ⟨_, isPath_scR c a j h, pathMap_scR c hL hF _ a j h⟩
  have hd : ret (c.fib (B.src a)).map j = false := by simpa using h
  have hW := ok_of_fold_ok hF
  have hU := coarseU_ok c hL hF
  have hf := hF.map_ok a
  obtain ⟨-, -, t3, -⟩ := Dense.triv_of_del (c.fib (B.src a)) hd
  have hfwd : F.map (B.enc (.fwd (B.src a) j)) = ZMap.id (F.map (B.enc (.sc a j))).dom := by
    rw [hW.dom, B.total_src]; exact t3.trans (congrArg ZMap.id (zpos_foldFib F _ _))
  have hsc : ZMap.comp (F.map (B.enc (.fwd (B.src a) j))) (F.map (B.enc (.sc a j))) =
      F.map (B.enc (.sc a j)) := by
    rw [hfwd]; exact zz_id_comp hL _ (hW.map_ok _)
  have hdel := deleted_vals (c.fib (B.src a)).isCoarsening hd
  by_cases hA : regDual (B.sing a) (B.sing a j).castSucc = j.castSucc
  · have hleft := hf.left (B.sing a j) j hA rfl
    have hx : qv c (B.vtx (B.src a) (sPos j)) =
        qv c (B.vtx (B.src a) (rPos (regDual (B.sing a) (B.sing a j).castSucc))) := by
      rw [hA, qv_vtx, qv_vtx]; exact congrArg _ hdel.1.symm
    refine ⟨rcP c a (B.sing a j).castSucc ++ fwdP c (B.tgt a) (B.sing a j), ?_, ?_⟩
    · rw [hx]; exact isPath_append (isPath_rcP c hL hF a _) (isPath_fwdP c _ _)
    · rw [hx, pathMap_append hL hU (isPath_rcP c hL hF a _) (isPath_fwdP c _ _),
        pathMap_rcP c hL hF, pathMap_fwdP c hL hF]
      exact hleft.symm.trans hsc
  · have hmono : Monotone (B.sing a) := hf.mono
    have hle : (regDual (B.sing a) (B.sing a j).castSucc).val ≤ j.val := by
      by_contra hc
      have := (lt_regDual_iff hmono j (B.sing a j).castSucc).mp (by omega)
      simp only [Fin.val_castSucc] at this
      omega
    have hne : (regDual (B.sing a) (B.sing a j).castSucc).val ≠ j.val := fun e =>
      hA (Fin.ext (by simpa using e))
    let j0 : Fin (B.len (B.src a)) := ⟨j.val - 1, by omega⟩
    have hs0 : B.sing a j0 = B.sing a j := by
      apply le_antisymm (hmono (Fin.mk_le_mk.mpr (by omega)))
      have hlt := lt_of_le_of_ne hle hne
      have h1 : ¬ (j0.val < (regDual (B.sing a) (B.sing a j).castSucc).val) := by
        have : j0.val = j.val - 1 := rfl
        omega
      have h2 := mt (lt_regDual_iff hmono j0 (B.sing a j).castSucc).mpr h1
      rw [Fin.val_castSucc] at h2
      exact Fin.le_def.mpr (Nat.le_of_not_lt h2)
    have hinner := hf.inner j0 j (by simp only [j0]; omega) hs0
    obtain ⟨P0, hP0, hm0⟩ := ih (j.val - 1) (by omega) j0 rfl
    have hx : qv c (B.vtx (B.src a) (sPos j)) = qv c (B.vtx (B.src a) (rPos j0.succ)) := by
      rw [qv_vtx, qv_vtx]
      have e : (rPos j0.succ : Pos (B.len (B.src a))) = rPos j.castSucc :=
        Fin.ext (by simp only [rPos_val, Fin.val_succ, Fin.val_castSucc, j0]; omega)
      rw [e]; exact congrArg _ hdel.1.symm
    refine ⟨bwdP c (B.src a) j0 ++ P0, ?_, ?_⟩
    · rw [hx]
      have := isPath_append (isPath_bwdP c _ j0) hP0
      rwa [hs0] at this
    · rw [hx, pathMap_append hL hU (isPath_bwdP c _ j0) hP0, pathMap_bwdP c hL hF, hm0]
      exact hinner.trans hsc

end Comp

/-- The coarse path of a singular-cross arrow: the coarse arrow if the singular is retained,
a chosen coarse path with the right composite if it is deleted. -/
noncomputable def scP (hL : Lawful M) (hF : (fold B F).OK) (a : Fin B.na)
    (j : Fin (B.len (B.src a))) : List (Fin (coarseO c).total.na) :=
  if h : ret (c.fib (B.src a)).map j = true then [(coarseO c).enc (.sc a (rIdx _ j h))]
  else Classical.choose (exists_scPath c hL hF a j.val j rfl)

section Path
variable (hL : Lawful M) (hF : (fold B F).OK)

theorem isPath_scP (a : Fin B.na) (j : Fin (B.len (B.src a))) :
    IsPath (coarseO c).total (qv c (B.vtx (B.src a) (sPos j))) (scP c hL hF a j)
      (qv c (B.vtx (B.tgt a) (sPos (B.sing a j)))) := by
  unfold scP
  split
  · exact isPath_scR c a j ‹_›
  · exact (Classical.choose_spec (exists_scPath c hL hF a j.val j rfl)).1

theorem pathMap_scP (a : Fin B.na) (j : Fin (B.len (B.src a))) :
    (coarseU c).pathMap (qv c (B.vtx (B.src a) (sPos j))) (scP c hL hF a j) =
      F.map (B.enc (.sc a j)) := by
  unfold scP
  split
  · exact pathMap_scR c hL hF _ a j ‹_›
  · exact (Classical.choose_spec (exists_scPath c hL hF a j.val j rfl)).2

/-- The coarse path of an arrow of the total poset. -/
noncomputable def qPathT : B.TArr → List (Fin (coarseO c).total.na)
  | .fwd b j => fwdP c b j
  | .bwd b j => bwdP c b j
  | .sc a j => scP c hL hF a j
  | .rc a i => rcP c a i

/-- **The coarsening map of total posets.** -/
noncomputable def coarseQ : GMap B.total (coarseO c).total where
  v := qv c
  path e := qPathT c hL hF (B.dec e)
  isPath e := by
    show IsPath (coarseO c).total (qv c (OBundle.TArr.src B (B.dec e))) _ (qv c (OBundle.TArr.tgt B (B.dec e)))
    generalize B.dec e = t
    cases t with
    | fwd b j => exact isPath_fwdP c b j
    | bwd b j => exact isPath_bwdP c b j
    | sc a j => exact isPath_scP c hL hF a j
    | rc a i => exact isPath_rcP c hL hF a i

theorem coarseQ_v_vtx (b : Fin B.n) (p : Pos (B.len b)) :
    (coarseQ c hL hF).v (B.vtx b p) = (coarseO c).vtx b ((c.fib b).map p) := qv_vtx c b p

theorem coarseQ_path_enc (t : B.TArr) : (coarseQ c hL hF).path (B.enc t) = qPathT c hL hF t := by
  show qPathT c hL hF (B.dec (B.enc t)) = _
  rw [B.dec_enc]

theorem coarseQ_path_fwd (b : Fin B.n) (j : Fin (B.len b)) (h : ret (c.fib b).map j = true) :
    (coarseQ c hL hF).path (B.enc (.fwd b j)) = [(coarseO c).enc (.fwd b (rIdx _ j h))] := by
  rw [coarseQ_path_enc]; simp [qPathT, fwdP, h]

theorem coarseQ_path_fwd_del (b : Fin B.n) (j : Fin (B.len b)) (h : ret (c.fib b).map j = false) :
    (coarseQ c hL hF).path (B.enc (.fwd b j)) = [] := by
  rw [coarseQ_path_enc]; simp [qPathT, fwdP, h]

theorem coarseQ_path_bwd (b : Fin B.n) (j : Fin (B.len b)) (h : ret (c.fib b).map j = true) :
    (coarseQ c hL hF).path (B.enc (.bwd b j)) = [(coarseO c).enc (.bwd b (rIdx _ j h))] := by
  rw [coarseQ_path_enc]; simp [qPathT, bwdP, h]

theorem coarseQ_path_bwd_del (b : Fin B.n) (j : Fin (B.len b)) (h : ret (c.fib b).map j = false) :
    (coarseQ c hL hF).path (B.enc (.bwd b j)) = [] := by
  rw [coarseQ_path_enc]; simp [qPathT, bwdP, h]

theorem coarseQ_path_sc (a : Fin B.na) (j : Fin (B.len (B.src a)))
    (h : ret (c.fib (B.src a)).map j = true) :
    (coarseQ c hL hF).path (B.enc (.sc a j)) = [(coarseO c).enc (.sc a (rIdx _ j h))] := by
  rw [coarseQ_path_enc]; simp [qPathT, scP, h]

theorem coarseQ_path_rc (a : Fin B.na) (i : Fin (B.len (B.tgt a) + 1))
    (i' : Fin ((c.fib (B.tgt a)).m + 1)) (h : (c.fib (B.tgt a)).map (rPos i) = rPos i') :
    (coarseQ c hL hF).path (B.enc (.rc a i)) = [(coarseO c).enc (.rc a i')] := by
  rw [coarseQ_path_enc]
  show [(coarseO c).enc (.rc a (rcIdx c a i))] = _
  rw [rcIdx_eq c a i i' h]

/-- At a deleted source singular, the coarse path of a singular-cross arrow has the fine
component as its composite. -/
theorem coarseQ_path_sc_del (a : Fin B.na) (j : Fin (B.len (B.src a))) :
    IsPath (coarseO c).total ((coarseQ c hL hF).v (B.vtx (B.src a) (sPos j)))
        ((coarseQ c hL hF).path (B.enc (.sc a j)))
        ((coarseQ c hL hF).v (B.vtx (B.tgt a) (sPos (B.sing a j)))) ∧
      (coarseU c).pathMap ((coarseQ c hL hF).v (B.vtx (B.src a) (sPos j)))
        ((coarseQ c hL hF).path (B.enc (.sc a j))) = F.map (B.enc (.sc a j)) := by
  rw [coarseQ_path_enc]
  exact ⟨isPath_scP c hL hF a j, pathMap_scP c hL hF a j⟩

/-! ## Openness -/

theorem coarseQ_open : (coarseQ c hL hF).Open := by
  intro y a' ha'
  obtain ⟨⟨b, p⟩, rfl⟩ : ∃ t : Σ b, Pos (B.len b), B.vtx t.1 t.2 = y := ⟨_, B.vtx_vdec y⟩
  obtain ⟨t', rfl⟩ : ∃ t, (coarseO c).enc t = a' := ⟨_, (coarseO c).enc_dec a'⟩
  rw [OBundle.total_tgt, coarseQ_v_vtx] at ha'
  have hcb := (c.fib b).isCoarsening
  cases t' with
  | fwd b' j' =>
    obtain ⟨rfl, hp⟩ := (coarseO c).vtx_inj_heq ha'
    obtain ⟨j, hj, rfl, rfl⟩ := exists_of_map_eq_sPos hcb (eq_of_heq hp).symm
    refine ⟨_, [B.enc (.fwd b' j)], ⟨B.total_src _, B.total_tgt _⟩, ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact coarseQ_path_fwd c hL hF b' j hj
  | bwd b' j' =>
    obtain ⟨rfl, hp⟩ := (coarseO c).vtx_inj_heq ha'
    obtain ⟨j, hj, rfl, rfl⟩ := exists_of_map_eq_sPos hcb (eq_of_heq hp).symm
    refine ⟨_, [B.enc (.bwd b' j)], ⟨B.total_src _, B.total_tgt _⟩, ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact coarseQ_path_bwd c hL hF b' j hj
  | sc a j' =>
    obtain ⟨e, hp⟩ := (coarseO c).vtx_inj_heq ha'
    change B.tgt a = b at e
    subst e
    obtain ⟨j0, hj0, rfl, e0⟩ := exists_of_map_eq_sPos hcb (eq_of_heq hp).symm
    have hb := c.ret_back (B.src a) j'
    have e1 : c.coarseSing a (rIdx _ (c.back _ j') hb) = c.coarseSing a j' :=
      congrArg (c.coarseSing a) (c.rIdx_back _ j')
    rw [c.coarseSing_rIdx a _ hb] at e1
    have e2 : j0 = B.sing a (c.back _ j') := rIdx_inj hcb hj0 (c.closed a _ hb) (e0.trans e1.symm)
    subst e2
    refine ⟨_, [B.enc (.sc a (c.back _ j'))], ⟨B.total_src _, B.total_tgt _⟩, ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [coarseQ_path_sc c hL hF a _ hb]
    exact congrArg (fun j' => [(coarseO c).enc (.sc a j')]) (c.rIdx_back _ j')
  | rc a i' =>
    obtain ⟨e, hp⟩ := (coarseO c).vtx_inj_heq ha'
    change B.tgt a = b at e
    subst e
    have hp := (eq_of_heq hp).symm
    by_cases hpe : p.val % 2 = 0
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (B.len (B.tgt a) + 1), (rPos i : Pos (B.len (B.tgt a))) = p :=
        ⟨⟨p.val / 2, by omega⟩, Fin.ext (by simp only [rPos_val]; omega)⟩
      refine ⟨_, [B.enc (.rc a i)], ⟨B.total_src _, B.total_tgt _⟩, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact coarseQ_path_rc c hL hF a i i' hp
    · have hodd : p.val % 2 = 1 := by omega
      obtain ⟨k, rfl⟩ : ∃ k : Fin (B.len (B.tgt a)), (sPos k : Pos (B.len (B.tgt a))) = p :=
        ⟨sIdx p hodd, sPos_sIdx p hodd⟩
      have hp' : (c.fib (B.tgt a)).map (sPos k) = rPos i' := hp
      have hkd : ret (c.fib (B.tgt a)).map k = false := by
        simp only [ret, hp', rPos_val, decide_eq_false_iff_not]; omega
      have hdv := deleted_vals hcb hkd
      refine ⟨_, [B.enc (.rc a k.castSucc), B.enc (.fwd (B.tgt a) k)],
        ⟨B.total_src _, ((B.total_src _).trans (B.total_tgt (.rc a k.castSucc)).symm), B.total_tgt _⟩, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [coarseQ_path_rc c hL hF a k.castSucc i' (hdv.1.trans hp'),
        coarseQ_path_fwd_del c hL hF _ k hkd]
      rfl

/-! ## The fine bundle is the pullback of the coarse one -/

/-- **The fine upper bundle is the pullback of the coarse one along `coarseQ c`.** -/
theorem eq_pull_coarseQ : F = pull (coarseQ c hL hF) (coarseU c) := by
  refine ZBundle.ext_of (funext fun x => ?_) (funext fun e => ?_)
  · obtain ⟨⟨b, p⟩, rfl⟩ : ∃ t : Σ b, Pos (B.len b), B.vtx t.1 t.2 = x := ⟨_, B.vtx_vdec x⟩
    exact (coarseU_fib c b p).symm
  · obtain ⟨t, rfl⟩ : ∃ t, B.enc t = e := ⟨_, B.enc_dec e⟩
    show F.map (B.enc t) =
      (coarseU c).pathMap (qv c (B.total.src (B.enc t))) ((coarseQ c hL hF).path (B.enc t))
    rw [coarseQ_path_enc, B.total_src]
    cases t with
    | fwd b j => exact (pathMap_fwdP c hL hF b j).symm
    | bwd b j => exact (pathMap_bwdP c hL hF b j).symm
    | sc a j => exact (pathMap_scP c hL hF a j).symm
    | rc a i => exact (pathMap_rcP c hL hF _ a i).symm

/-! ## Refolding a pullback along the coarsening -/

section Refold
variable (V : ZBundle (coarseO c).total M) (hV : V.OK)
include hV

theorem refold_pull_eq (b : Fin B.n) :
    LInt.pull (c.fib b).map (ofZigzag (foldFib (coarseO c) V b)) =
      ofZigzag (foldFib B (pull (coarseQ c hL hF) V) b) := by
  refine LInt.ext (funext fun p => ?_) (funext fun j => ?_) (funext fun j => ?_)
  · show zpos (foldFib (coarseO c) V b) ((c.fib b).map p) = zpos (foldFib B (pull (coarseQ c hL hF) V) b) p
    refine (zpos_foldFib V b _).trans (Eq.trans ?_ (zpos_foldFib _ b p).symm)
    exact congrArg V.fib (qv_vtx c b p).symm
  · by_cases h : ret (c.fib b).map j = true
    · refine (LInt.pull_fwd_of_ret _ _ h).trans ?_
      show _ = V.pathMap _ ((coarseQ c hL hF).path (B.enc (.fwd b j)))
      rw [coarseQ_path_fwd c hL hF b j h, pathMap_one hL hV]
      rfl
    · have hd : ret (c.fib b).map j = false := by simpa using h
      refine (LInt.pull_fwd_of_del _ _ hd).trans ?_
      show _ = V.pathMap (qv c (B.total.src (B.enc (.fwd b j)))) ((coarseQ c hL hF).path (B.enc (.fwd b j)))
      rw [coarseQ_path_fwd_del c hL hF b j hd, B.total_src]
      show ZMap.id (zpos (foldFib (coarseO c) V b) _) = ZMap.id (V.fib (qv c (B.vtx b (rPos j.castSucc))))
      rw [qv_vtx]
      exact congrArg ZMap.id ((zpos_foldFib V b _).trans (congrArg (fun p => V.fib ((coarseO c).vtx b p))
        (deleted_vals (c.fib b).isCoarsening hd).1.symm))
  · by_cases h : ret (c.fib b).map j = true
    · refine (LInt.pull_bwd_of_ret _ _ h).trans ?_
      show _ = V.pathMap _ ((coarseQ c hL hF).path (B.enc (.bwd b j)))
      rw [coarseQ_path_bwd c hL hF b j h, pathMap_one hL hV]
      rfl
    · have hd : ret (c.fib b).map j = false := by simpa using h
      refine (LInt.pull_bwd_of_del _ _ hd).trans ?_
      show _ = V.pathMap (qv c (B.total.src (B.enc (.bwd b j)))) ((coarseQ c hL hF).path (B.enc (.bwd b j)))
      rw [coarseQ_path_bwd_del c hL hF b j hd, B.total_src]
      show ZMap.id (zpos (foldFib (coarseO c) V b) _) = ZMap.id (V.fib (qv c (B.vtx b (rPos j.succ))))
      rw [qv_vtx]
      exact congrArg ZMap.id ((zpos_foldFib V b _).trans (congrArg (fun p => V.fib ((coarseO c).vtx b p))
        (deleted_vals (c.fib b).isCoarsening hd).2.symm))

/-- **Refolding**: the fibre maps of `c` coarsen `fold B (pull (coarseQ c) V)` onto
`fold C V`. -/
def refoldC : (fold B (pull (coarseQ c hL hF) V)).Coarsening (fold_typed B _) where
  fib b :=
    { m := (c.fib b).m
      map := (c.fib b).map
      tgt := ofZigzag (foldFib (coarseO c) V b)
      isCoarsening := (c.fib b).isCoarsening
      pull_eq := refold_pull_eq c hL hF V hV b }
  closed := c.closed

theorem refoldC_map (b : Fin B.n) : ((refoldC c hL hF V hV).fib b).map = (c.fib b).map := rfl

theorem nfOf_refoldC : nfOf (refoldC c hL hF V hV) = fold (coarseO c) V := by
  refine ZBundle.ext_of (funext fun b => toZigzag_ofZigzag (foldFib (coarseO c) V b))
    (funext fun a => ?_)
  refine ZMap.ext' (toZigzag_ofZigzag (foldFib (coarseO c) V (B.src a)))
    (toZigzag_ofZigzag (foldFib (coarseO c) V (B.tgt a))) (fun j => rfl) (fun i => rfl)
    (fun j => ?_) (fun i => ?_)
  · have hb := c.ret_back (B.src a) j
    show V.pathMap _ ((coarseQ c hL hF).path (B.enc (.sc a (c.back _ j)))) = V.map ((coarseO c).enc (.sc a j))
    rw [coarseQ_path_sc c hL hF a _ hb, pathMap_one hL hV]
    exact congrArg (fun j' => V.map ((coarseO c).enc (.sc a j'))) (c.rIdx_back _ j)
  · have hrep := rep_spec (c.fib (B.tgt a)).isCoarsening i
    exact (congrArg (V.pathMap _) (coarseQ_path_rc c hL hF a _ i hrep)).trans (pathMap_one hL hV _ _)

end Refold

end Path

end Coarse

end ZBundle

end Diagram.Theory.Normalize
