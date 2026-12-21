module

public import Diagram.Theory.Normalize.ZDesc

/-!
# Diagram.Theory.Normalize.ZTotal — the total poset of a dense bundle, unfolding and folding

The next base of a dense tower is the **total poset** of the bundle below
(`OBundle.total B`).  Its elements are the pairs `(b, p)` with `p` a position of the fibre
over `b`.  Its arrows come in four kinds (`TArr`):
- `fwd b j : (b, r_j) → (b, s_j)` and `bwd b j : (b, r_{j+1}) → (b, s_j)`, the fibre legs;
- `sc a j : (src a, s_j) → (tgt a, s_{sing a j})`, one **singular-cross arrow** for every
  source singular of a base arrow;
- `rc a i : (src a, r_{regDual (sing a) i}) → (tgt a, r_i)`, one **regular-cross arrow**
  for every *target* regular.  Regular maps run contravariantly (Wraith dual), as in a
  dense zigzag map.

Elements and arrows are numbered by kernel-reducible offsets (`sig`, `sigEnc`, `sigDec`).

* `ZBundle.unfold E`: a dense bundle labelled in `Level.zz M` is a dense bundle labelled in
  `M` over the total poset of its shape.  Fibre zigzags give the fibres and legs; the
  components of the zigzag maps give the cross maps.  `unfold_ok`: validity unfolds.
* `ZBundle.fold B F`: conversely, a dense bundle over the total poset of `B` is a dense bundle
  over the base of `B`, labelled in `Level.zz M`.
* **Reclassification** `reclass c := fold B (nfOf c)` of a top coarsening `c` of `unfold E`.
  **`reclass_ok`**: over a lawful level, the reclassification of every top coarsening of a
  valid dense bundle is valid in `Level.zz M`.  The HRV conditions of the coarse maps follow
  from those of the fine maps because descending commutes with composition
  (`descMap_comp`).
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

/-! ## The total poset -/

theorem sigEnc_sigDec : ∀ (n : ℕ) (m : Fin n → ℕ) (x : Fin (sig n m)),
    sigEnc n m (sigDec n m x).1 (sigDec n m x).2 = x
  | 0, _, x => x.elim0
  | n + 1, m, x => by
    by_cases h : x.val < m ⟨0, Nat.succ_pos n⟩
    · have e : sigDec (n + 1) m x = ⟨⟨0, Nat.succ_pos n⟩, ⟨x.val, h⟩⟩ := by
        rw [sigDec, dite_eq_left_of_eq_true (eq_true h)]
      rw [e]; rfl
    · have hx : x.val - m ⟨0, Nat.succ_pos n⟩ < sig n fun b => m b.succ := by
        have := x.isLt; simp only [sig] at this; omega
      have ih := sigEnc_sigDec n (fun b => m b.succ) ⟨_, hx⟩
      have e : sigDec (n + 1) m x = ⟨(sigDec n (fun b => m b.succ) ⟨_, hx⟩).1.succ,
          (sigDec n (fun b => m b.succ) ⟨_, hx⟩).2⟩ := by
        rw [sigDec, dite_eq_right_of_eq_false (eq_false h)]
      rw [e]
      generalize sigDec n (fun b => m b.succ) ⟨_, hx⟩ = r at ih
      obtain ⟨⟨b', hb'⟩, i'⟩ := r
      apply Fin.ext
      show m ⟨0, Nat.succ_pos n⟩ + (sigEnc n (fun b => m b.succ) ⟨b', hb'⟩ i').val = x.val
      have := congrArg Fin.val ih
      simp only at this
      omega

namespace OBundle

variable (B : OBundle)

/-- The base of an open bundle, as a presented graph. -/
abbrev graph : Graph := ⟨B.n, B.na, B.src, B.tgt⟩

/-- Arrows of the total poset. -/
inductive TArr where
  | fwd (b : Fin B.n) (j : Fin (B.len b))
  | bwd (b : Fin B.n) (j : Fin (B.len b))
  | sc (a : Fin B.na) (j : Fin (B.len (B.src a)))
  | rc (a : Fin B.na) (i : Fin (B.len (B.tgt a) + 1))

/-- Number of elements of the total poset. -/
def nV : ℕ := sig B.n fun b => 2 * B.len b + 1
/-- Number of forward (and of backward) legs. -/
def nL : ℕ := sig B.n B.len
/-- Number of singular-cross arrows. -/
def nS : ℕ := sig B.na fun a => B.len (B.src a)
/-- Number of regular-cross arrows. -/
def nR : ℕ := sig B.na fun a => B.len (B.tgt a) + 1

/-- The element `(b, p)`. -/
def vtx (b : Fin B.n) (p : Pos (B.len b)) : Fin B.nV := sigEnc B.n (fun b => 2 * B.len b + 1) b p

/-- Decoding of elements. -/
def vdec (v : Fin B.nV) : Σ b : Fin B.n, Pos (B.len b) := sigDec B.n (fun b => 2 * B.len b + 1) v

theorem vdec_vtx (b : Fin B.n) (p : Pos (B.len b)) : B.vdec (B.vtx b p) = ⟨b, p⟩ :=
  sigDec_sigEnc B.n (fun b => 2 * B.len b + 1) b p

theorem vtx_vdec (v : Fin B.nV) : B.vtx (B.vdec v).1 (B.vdec v).2 = v := sigEnc_sigDec _ _ v

/-- Encoding of arrows. -/
def enc : B.TArr → Fin (B.nL + B.nL + B.nS + B.nR)
  | .fwd b j => ⟨(sigEnc B.n B.len b j).val, by
      have := (sigEnc B.n B.len b j).isLt; unfold nL at *; omega⟩
  | .bwd b j => ⟨B.nL + (sigEnc B.n B.len b j).val, by
      have := (sigEnc B.n B.len b j).isLt; unfold nL at *; omega⟩
  | .sc a j => ⟨B.nL + B.nL + (sigEnc B.na (fun a => B.len (B.src a)) a j).val, by
      have := (sigEnc B.na (fun a => B.len (B.src a)) a j).isLt; unfold nS at *; omega⟩
  | .rc a i => ⟨B.nL + B.nL + B.nS + (sigEnc B.na (fun a => B.len (B.tgt a) + 1) a i).val, by
      have := (sigEnc B.na (fun a => B.len (B.tgt a) + 1) a i).isLt; unfold nR at *; omega⟩

/-- Decoding of arrows. -/
def dec (e : Fin (B.nL + B.nL + B.nS + B.nR)) : B.TArr :=
  if h₁ : e.val < B.nL then
    let r := sigDec B.n B.len ⟨e.val, h₁⟩
    .fwd r.1 r.2
  else if h₂ : e.val < B.nL + B.nL then
    let r := sigDec B.n B.len ⟨e.val - B.nL, by unfold nL at *; omega⟩
    .bwd r.1 r.2
  else if h₃ : e.val < B.nL + B.nL + B.nS then
    let r := sigDec B.na (fun a => B.len (B.src a)) ⟨e.val - (B.nL + B.nL), by unfold nS at *; omega⟩
    .sc r.1 r.2
  else
    let r := sigDec B.na (fun a => B.len (B.tgt a) + 1) ⟨e.val - (B.nL + B.nL + B.nS), by
      have := e.isLt; unfold nR at *; omega⟩
    .rc r.1 r.2

theorem dec_enc (t : B.TArr) : B.dec (B.enc t) = t := by
  cases t with
  | fwd b j =>
    have h : (B.enc (.fwd b j)).val < B.nL := (sigEnc B.n B.len b j).isLt
    unfold dec
    rw [dite_cond_eq_true (eq_true h)]
    dsimp only
    rw [sigDec_eq_of_val (x := ⟨(B.enc (.fwd b j)).val, h⟩) (b := b) (i := j) rfl]
  | bwd b j =>
    have h0 := (sigEnc B.n B.len b j).isLt
    have h : ¬ (B.enc (.bwd b j)).val < B.nL := by simp only [enc]; omega
    have h' : (B.enc (.bwd b j)).val < B.nL + B.nL := by simp only [enc]; unfold nL at *; omega
    unfold dec
    rw [dite_cond_eq_false (eq_false h), dite_cond_eq_true (eq_true h')]
    dsimp only
    rw [sigDec_eq_of_val (b := b) (i := j) (by simp [enc])]
  | sc a j =>
    have h0 := (sigEnc B.na (fun a => B.len (B.src a)) a j).isLt
    have h : ¬ (B.enc (.sc a j)).val < B.nL := by simp only [enc]; omega
    have h' : ¬ (B.enc (.sc a j)).val < B.nL + B.nL := by simp only [enc]; omega
    have h'' : (B.enc (.sc a j)).val < B.nL + B.nL + B.nS := by simp only [enc]; unfold nS; omega
    unfold dec
    rw [dite_cond_eq_false (eq_false h), dite_cond_eq_false (eq_false h'),
      dite_cond_eq_true (eq_true h'')]
    dsimp only
    rw [sigDec_eq_of_val (b := a) (i := j) (by simp [enc])]
  | rc a i =>
    have h : ¬ (B.enc (.rc a i)).val < B.nL := by simp only [enc]; omega
    have h' : ¬ (B.enc (.rc a i)).val < B.nL + B.nL := by simp only [enc]; omega
    have h'' : ¬ (B.enc (.rc a i)).val < B.nL + B.nL + B.nS := by simp only [enc]; omega
    unfold dec
    rw [dite_cond_eq_false (eq_false h), dite_cond_eq_false (eq_false h'),
      dite_cond_eq_false (eq_false h'')]
    dsimp only
    rw [sigDec_eq_of_val (b := a) (i := i) (by simp [enc])]

theorem enc_dec (e : Fin (B.nL + B.nL + B.nS + B.nR)) : B.enc (B.dec e) = e := by
  unfold dec
  split_ifs with h₁ h₂ h₃ <;> dsimp only
  · exact Fin.ext (by
      have := congrArg Fin.val (sigEnc_sigDec B.n B.len ⟨e.val, h₁⟩)
      simp only [enc] at this ⊢; omega)
  · apply Fin.ext
    have := congrArg Fin.val (sigEnc_sigDec B.n B.len ⟨e.val - B.nL, by unfold nL at *; omega⟩)
    simp only [enc] at this ⊢; omega
  · apply Fin.ext
    have := congrArg Fin.val (sigEnc_sigDec B.na (fun a => B.len (B.src a))
      ⟨e.val - (B.nL + B.nL), by unfold nS at *; omega⟩)
    simp only [enc] at this ⊢; omega
  · apply Fin.ext
    have := congrArg Fin.val (sigEnc_sigDec B.na (fun a => B.len (B.tgt a) + 1)
      ⟨e.val - (B.nL + B.nL + B.nS), by have := e.isLt; unfold nR at *; omega⟩)
    simp only [enc] at this ⊢; omega

/-- Source of an arrow of the total poset. -/
def TArr.src : B.TArr → Fin B.nV
  | .fwd b j => B.vtx b (rPos j.castSucc)
  | .bwd b j => B.vtx b (rPos j.succ)
  | .sc a j => B.vtx (B.src a) (sPos j)
  | .rc a i => B.vtx (B.src a) (rPos (regDual (B.sing a) i))

/-- Target of an arrow of the total poset. -/
def TArr.tgt : B.TArr → Fin B.nV
  | .fwd b j => B.vtx b (sPos j)
  | .bwd b j => B.vtx b (sPos j)
  | .sc a j => B.vtx (B.tgt a) (sPos (B.sing a j))
  | .rc a i => B.vtx (B.tgt a) (rPos i)

/-- **The total poset** of an open bundle. -/
abbrev total : Graph where
  n := B.nV
  na := B.nL + B.nL + B.nS + B.nR
  src e := TArr.src B (B.dec e)
  tgt e := TArr.tgt B (B.dec e)

theorem total_src (t : B.TArr) : B.total.src (B.enc t) = TArr.src B t := by
  show TArr.src B (B.dec (B.enc t)) = _; rw [dec_enc]

theorem total_tgt (t : B.TArr) : B.total.tgt (B.enc t) = TArr.tgt B t := by
  show TArr.tgt B (B.dec (B.enc t)) = _; rw [dec_enc]

end OBundle

/-! ## Unfolding and folding -/

/-- The object at a position of a zigzag. -/
def zpos {N : Level} (Z : Zigzag N) (p : Pos Z.len) : N.Obj :=
  if h : p.val % 2 = 0 then Z.reg ⟨p.val / 2, by omega⟩ else Z.sing ⟨p.val / 2, by omega⟩

theorem zpos_rPos {N : Level} (Z : Zigzag N) (i : Fin (Z.len + 1)) : zpos Z (rPos i) = Z.reg i := by
  have h : (rPos i).val % 2 = 0 := by simp only [rPos_val]; omega
  simp only [zpos, h, ↓reduceDIte]
  exact congrArg Z.reg (Fin.ext (by simp only [rPos_val]; omega))

theorem zpos_sPos {N : Level} (Z : Zigzag N) (j : Fin Z.len) : zpos Z (sPos j) = Z.sing j := by
  have h : ¬ (sPos j).val % 2 = 0 := by simp only [sPos_val]; omega
  simp only [zpos, h, ↓reduceDIte]
  exact congrArg Z.sing (Fin.ext (by simp only [sPos_val]; omega))

section Cast
variable {N : Level} (f : ZMap N) {X Y : Zigzag N} (hd : f.dom = X) (hc : f.cod = Y)
include hd hc

theorem cast_dom_sing (j : Fin X.len) : f.dom.sing (Fin.cast (congrArg Zigzag.len hd).symm j) = X.sing j := by
  subst hd; rfl

theorem cast_cod_sing (j : Fin X.len) :
    f.cod.sing (f.sing (Fin.cast (congrArg Zigzag.len hd).symm j)) =
      Y.sing (Fin.cast (congrArg Zigzag.len hc) (f.sing (Fin.cast (congrArg Zigzag.len hd).symm j))) := by
  subst hc; rfl

theorem cast_cod_reg (i : Fin (Y.len + 1)) :
    f.cod.reg (Fin.cast (congrArg (fun Z => Z.len + 1) hc).symm i) = Y.reg i := by
  subst hc; rfl

theorem cast_dom_regDual (i : Fin (Y.len + 1)) :
    f.dom.reg (regDual f.sing (Fin.cast (congrArg (fun Z => Z.len + 1) hc).symm i)) =
      X.reg (regDual (fun j => Fin.cast (congrArg Zigzag.len hc)
        (f.sing (Fin.cast (congrArg Zigzag.len hd).symm j))) i) := by
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  simp only at hd hc
  subst hd hc
  rfl

end Cast

namespace ZBundle

variable {G : Graph} {M : Level}

/-- **Unfolding**: a dense bundle labelled in `Level.zz M` as a dense bundle labelled in `M`
over the total poset of its shape. -/
def unfold (E : ZBundle G (Level.zz M)) (hE : E.Typed) : ZBundle (E.toO hE).total M where
  fib v := zpos (E.fib ((E.toO hE).vdec v).1) ((E.toO hE).vdec v).2
  map e := match (E.toO hE).dec e with
    | .fwd b j => (E.fib b).fwd j
    | .bwd b j => (E.fib b).bwd j
    | .sc a j => (E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j)
    | .rc a i => (E.map a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i)

section Unfold
variable (E : ZBundle G (Level.zz M)) (hE : E.Typed)

theorem unfold_fib (b : Fin G.n) (p : Pos ((E.toO hE).len b)) :
    (E.unfold hE).fib ((E.toO hE).vtx b p) = zpos (E.fib b) p := by
  show zpos (E.fib ((E.toO hE).vdec _).1) ((E.toO hE).vdec _).2 = _
  rw [OBundle.vdec_vtx]

theorem unfold_fib_rPos (b : Fin G.n) (i : Fin ((E.toO hE).len b + 1)) :
    (E.unfold hE).fib ((E.toO hE).vtx b (rPos i)) = (E.fib b).reg i :=
  (unfold_fib E hE b _).trans (zpos_rPos _ _)

theorem unfold_fib_sPos (b : Fin G.n) (j : Fin ((E.toO hE).len b)) :
    (E.unfold hE).fib ((E.toO hE).vtx b (sPos j)) = (E.fib b).sing j :=
  (unfold_fib E hE b _).trans (zpos_sPos _ _)

theorem unfold_map_fwd (b : Fin G.n) (j : Fin ((E.toO hE).len b)) :
    (E.unfold hE).map ((E.toO hE).enc (.fwd b j)) = (E.fib b).fwd j := by
  simp only [ZBundle.unfold, OBundle.dec_enc]; rfl

theorem unfold_map_bwd (b : Fin G.n) (j : Fin ((E.toO hE).len b)) :
    (E.unfold hE).map ((E.toO hE).enc (.bwd b j)) = (E.fib b).bwd j := by
  simp only [ZBundle.unfold, OBundle.dec_enc]; rfl

theorem unfold_map_sc (a : Fin G.na) (j : Fin ((E.toO hE).len (G.src a))) :
    (E.unfold hE).map ((E.toO hE).enc (.sc a j)) =
      (E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j) := by
  simp only [ZBundle.unfold, OBundle.dec_enc]; rfl

theorem unfold_map_rc (a : Fin G.na) (i : Fin ((E.toO hE).len (G.tgt a) + 1)) :
    (E.unfold hE).map ((E.toO hE).enc (.rc a i)) =
      (E.map a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i) := by
  simp only [ZBundle.unfold, OBundle.dec_enc]; rfl

end Unfold

/-- **Validity unfolds.** -/
theorem unfold_ok {E : ZBundle G (Level.zz M)} (hE : E.OK) : (E.unfold hE.typed).OK := by
  have hT := hE.typed
  have fibOK : ∀ v, ((E.unfold hT).fib v).OK := by
    intro v
    rw [← (E.toO hT).vtx_vdec v, unfold_fib]
    unfold zpos
    split
    · exact (hE.fib_ok _).reg_ok _
    · exact (hE.fib_ok _).sing_ok _
  refine ⟨fibOK, fun e => ?_, fun e => ?_, fun e => ?_⟩
  all_goals
    rw [← (E.toO hT).enc_dec e]
    generalize (E.toO hT).dec e = t
  · cases t with
    | fwd b j => rw [unfold_map_fwd]; exact (hE.fib_ok b).fwd_ok j
    | bwd b j => rw [unfold_map_bwd]; exact (hE.fib_ok b).bwd_ok j
    | sc a j => rw [unfold_map_sc]; exact (hE.map_ok a).singC_ok _
    | rc a i => rw [unfold_map_rc]; exact (hE.map_ok a).regC_ok _
  · rw [OBundle.total_src]
    cases t with
    | fwd b j => rw [unfold_map_fwd]; exact ((hE.fib_ok b).fwd_src j).trans (unfold_fib_rPos E hT b _).symm
    | bwd b j => rw [unfold_map_bwd]; exact ((hE.fib_ok b).bwd_src j).trans (unfold_fib_rPos E hT b _).symm
    | sc a j =>
      rw [unfold_map_sc, OBundle.TArr.src, unfold_fib_sPos]
      exact ((hE.map_ok a).singC_src _).trans (cast_dom_sing _ (hE.dom a) (hE.cod a) j)
    | rc a i =>
      rw [unfold_map_rc, OBundle.TArr.src, unfold_fib_rPos]
      refine ((hE.map_ok a).regC_src _).trans ?_
      rw [(hE.map_ok a).reg_eq]
      exact cast_dom_regDual _ (hE.dom a) (hE.cod a) i
  · rw [OBundle.total_tgt]
    cases t with
    | fwd b j => rw [unfold_map_fwd]; exact ((hE.fib_ok b).fwd_tgt j).trans (unfold_fib_sPos E hT b _).symm
    | bwd b j => rw [unfold_map_bwd]; exact ((hE.fib_ok b).bwd_tgt j).trans (unfold_fib_sPos E hT b _).symm
    | sc a j =>
      rw [unfold_map_sc, OBundle.TArr.tgt, unfold_fib_sPos]
      exact ((hE.map_ok a).singC_tgt _).trans (cast_cod_sing _ (hE.dom a) (hE.cod a) j)
    | rc a i =>
      rw [unfold_map_rc, OBundle.TArr.tgt, unfold_fib_rPos]
      exact ((hE.map_ok a).regC_tgt _).trans (cast_cod_reg _ (hE.dom a) (hE.cod a) i)

end ZBundle

end Diagram.Theory.Normalize
