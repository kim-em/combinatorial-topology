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
    rw [dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    rw [sigDec_eq_of_val (x := ⟨(B.enc (.fwd b j)).val, h⟩) (b := b) (i := j) rfl]
  | bwd b j =>
    have h0 := (sigEnc B.n B.len b j).isLt
    have h : ¬ (B.enc (.bwd b j)).val < B.nL := by simp only [enc]; omega
    have h' : (B.enc (.bwd b j)).val < B.nL + B.nL := by simp only [enc]; unfold nL at *; omega
    unfold dec
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_left_of_eq_true (eq_true h')]
    dsimp only
    rw [sigDec_eq_of_val (b := b) (i := j) (by simp [enc])]
  | sc a j =>
    have h0 := (sigEnc B.na (fun a => B.len (B.src a)) a j).isLt
    have h : ¬ (B.enc (.sc a j)).val < B.nL := by simp only [enc]; omega
    have h' : ¬ (B.enc (.sc a j)).val < B.nL + B.nL := by simp only [enc]; omega
    have h'' : (B.enc (.sc a j)).val < B.nL + B.nL + B.nS := by simp only [enc]; unfold nS; omega
    unfold dec
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'),
      dite_eq_left_of_eq_true (eq_true h'')]
    dsimp only
    rw [sigDec_eq_of_val (b := a) (i := j) (by simp [enc])]
  | rc a i =>
    have h : ¬ (B.enc (.rc a i)).val < B.nL := by simp only [enc]; omega
    have h' : ¬ (B.enc (.rc a i)).val < B.nL + B.nL := by simp only [enc]; omega
    have h'' : ¬ (B.enc (.rc a i)).val < B.nL + B.nL + B.nS := by simp only [enc]; omega
    unfold dec
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'),
      dite_eq_right_of_eq_false (eq_false h'')]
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

omit hc in
theorem cast_dom_sing (j : Fin X.len) : f.dom.sing (Fin.cast (congrArg Zigzag.len hd).symm j) = X.sing j := by
  subst hd; rfl

theorem cast_cod_sing (j : Fin X.len) :
    f.cod.sing (f.sing (Fin.cast (congrArg Zigzag.len hd).symm j)) =
      Y.sing (Fin.cast (congrArg Zigzag.len hc) (f.sing (Fin.cast (congrArg Zigzag.len hd).symm j))) := by
  subst hc; rfl

omit hd in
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

/-- The singular map of `f`, read between `X` and `Y`. -/
abbrev castSing : Fin X.len → Fin Y.len := fun j =>
  Fin.cast (congrArg Zigzag.len hc) (f.sing (Fin.cast (congrArg Zigzag.len hd).symm j))

variable {f hd hc}

theorem left_cast (hf : f.OK) (i : Fin Y.len) (j : Fin X.len)
    (h₁ : regDual (castSing f hd hc) i.castSucc = j.castSucc) (h₂ : castSing f hd hc j = i) :
    N.comp (X.fwd j) (f.singC (Fin.cast (congrArg Zigzag.len hd).symm j)) =
      N.comp (f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) hc).symm i.castSucc)) (Y.fwd i) := by
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  simp only at hd hc
  subst hd hc
  exact hf.left i j (by rw [hf.reg_eq]; exact h₁) h₂

theorem right_cast (hf : f.OK) (i : Fin Y.len) (j : Fin X.len)
    (h₁ : regDual (castSing f hd hc) i.succ = j.succ) (h₂ : castSing f hd hc j = i) :
    N.comp (X.bwd j) (f.singC (Fin.cast (congrArg Zigzag.len hd).symm j)) =
      N.comp (f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) hc).symm i.succ)) (Y.bwd i) := by
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  simp only at hd hc
  subst hd hc
  exact hf.right i j (by rw [hf.reg_eq]; exact h₁) h₂

theorem inner_cast (hf : f.OK) (j j' : Fin X.len) (h₁ : j'.val = j.val + 1)
    (h₂ : castSing f hd hc j = castSing f hd hc j') :
    N.comp (X.bwd j) (f.singC (Fin.cast (congrArg Zigzag.len hd).symm j)) =
      N.comp (X.fwd j') (f.singC (Fin.cast (congrArg Zigzag.len hd).symm j')) := by
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  simp only at hd hc
  subst hd hc
  exact hf.inner j j' h₁ h₂

theorem empty_cast (hf : f.OK) (i : Fin Y.len)
    (h₁ : regDual (castSing f hd hc) i.castSucc = regDual (castSing f hd hc) i.succ) :
    N.comp (f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) hc).symm i.castSucc)) (Y.fwd i) =
      N.comp (f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) hc).symm i.succ)) (Y.bwd i) := by
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  simp only at hd hc
  subst hd hc
  exact hf.empty i (by rw [hf.reg_eq]; exact h₁)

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
      exact ((hE.map_ok a).singC_src _).trans (cast_dom_sing _ (hE.dom a) j)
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
      exact ((hE.map_ok a).regC_tgt _).trans (cast_cod_reg _ (hE.cod a) i)

/-! ## Folding and reclassification -/

section Fold
variable (B : OBundle) (F : ZBundle B.total M)

/-- The fibre of the folded bundle over `b`. -/
def foldFib (b : Fin B.n) : Zigzag (Level.zz M) where
  len := B.len b
  reg i := F.fib (B.vtx b (rPos i))
  sing j := F.fib (B.vtx b (sPos j))
  fwd j := F.map (B.enc (.fwd b j))
  bwd j := F.map (B.enc (.bwd b j))

/-- **Folding**: a dense bundle over the total poset of `B` as a dense bundle over the base of
`B`, labelled in `Level.zz M`. -/
def fold : ZBundle B.graph (Level.zz M) where
  fib := foldFib B F
  map a := ⟨foldFib B F (B.src a), foldFib B F (B.tgt a), B.sing a, regDual (B.sing a),
    fun j => F.map (B.enc (.sc a j)), fun i => F.map (B.enc (.rc a i))⟩

theorem fold_typed : (fold B F).Typed := ⟨fun _ => rfl, fun _ => rfl⟩

end Fold

/-- A coarse map, read between any two vertices equal to its ends. -/
theorem coarseMapOf_eq_descMap' {G : Graph} {N : Level} {E : ZBundle G N} {hE : E.Typed}
    (c : E.Coarsening hE) (a : Fin G.na) {v w : Fin G.n} (hv : G.src a = v) (hw : G.tgt a = w) :
    ∃ h, coarseMapOf c a = descMap (E.map a) ((hE.dom a).trans (congrArg E.fib hv))
      ((hE.cod a).trans (congrArg E.fib hw)) (c.fib v) (c.fib w) h := by
  subst hv hw; exact ⟨c.closed a, rfl⟩

/-- **Coarse squares commute when fine squares do**, over a lawful level. -/
theorem coarse_square {T : Graph} {N : Level} (hL : Lawful N) {F : ZBundle T N} (hF : F.OK)
    (c : F.Coarsening hF.typed) {e₁ e₂ e₃ e₄ : Fin T.na} {v₁ v₂ v₂' v₃ : Fin T.n}
    (h1s : T.src e₁ = v₁) (h1t : T.tgt e₁ = v₂) (h2s : T.src e₂ = v₂) (h2t : T.tgt e₂ = v₃)
    (h3s : T.src e₃ = v₁) (h3t : T.tgt e₃ = v₂') (h4s : T.src e₄ = v₂') (h4t : T.tgt e₄ = v₃)
    (hfine : ZMap.comp (F.map e₁) (F.map e₂) = ZMap.comp (F.map e₃) (F.map e₄)) :
    ZMap.comp (coarseMapOf c e₁) (coarseMapOf c e₂) = ZMap.comp (coarseMapOf c e₃) (coarseMapOf c e₄) := by
  obtain ⟨p1, q1⟩ := coarseMapOf_eq_descMap' c e₁ h1s h1t
  obtain ⟨p2, q2⟩ := coarseMapOf_eq_descMap' c e₂ h2s h2t
  obtain ⟨p3, q3⟩ := coarseMapOf_eq_descMap' c e₃ h3s h3t
  obtain ⟨p4, q4⟩ := coarseMapOf_eq_descMap' c e₄ h4s h4t
  rw [q1, q2, q3, q4, descMap_comp hL (hF.map_ok e₁) (hF.map_ok e₂) _ _ _ _ _ _ _ p1 p2
    (descClosed_comp p1 p2), descMap_comp hL (hF.map_ok e₃) (hF.map_ok e₄) _ _ _ _ _ _ _ p3 p4
    (descClosed_comp p3 p4)]
  exact descMap_congr hfine _ _ _ _ _ _ _ _

/-- The reclassification of a top coarsening of `unfold E`, labelled in `Level.zz M`. -/
def reclass {E : ZBundle G (Level.zz M)} {hE : E.Typed} {hU : (E.unfold hE).Typed}
    (c : (E.unfold hE).Coarsening hU) : ZBundle G (Level.zz M) :=
  fold (E.toO hE) (nfOf c)

section Reclass
variable (hL : Lawful M) {E : ZBundle G (Level.zz M)} (hE : E.OK)
include hL hE

/-- **Reclassification is valid**: over a lawful level, the reclassification of every top
coarsening of the unfolding of a valid dense bundle is valid in `Level.zz M`. -/
theorem reclass_ok (c : (E.unfold hE.typed).Coarsening (unfold_ok hE).typed) : (reclass c).OK := by
  have hU := unfold_ok hE
  set B := E.toO hE.typed
  have cOK : ∀ e, (coarseMapOf c e).OK := fun e => coarseMapOf_ok hL hU c e
  have zOK : ∀ v, (czOf c v).OK := fun v => czOf_ok c v (hU.fib_ok v)
  have fibOK : ∀ b, (foldFib B (nfOf c) b).OK := fun b =>
    { reg_ok := fun _ => zOK _
      sing_ok := fun _ => zOK _
      fwd_ok := fun _ => cOK _
      bwd_ok := fun _ => cOK _
      fwd_src := fun j => congrArg (czOf c) (B.total_src (.fwd b j))
      fwd_tgt := fun j => congrArg (czOf c) (B.total_tgt (.fwd b j))
      bwd_src := fun j => congrArg (czOf c) (B.total_src (.bwd b j))
      bwd_tgt := fun j => congrArg (czOf c) (B.total_tgt (.bwd b j)) }
  have sq := fun {e₁ e₂ e₃ e₄ v₁ v₂ v₂' v₃} => coarse_square hL hU c (e₁ := e₁) (e₂ := e₂)
    (e₃ := e₃) (e₄ := e₄) (v₁ := v₁) (v₂ := v₂) (v₂' := v₂') (v₃ := v₃)
  refine ⟨fibOK, fun a => ?_, fun _ => rfl, fun _ => rfl⟩
  have hf := hE.map_ok a
  exact
    { dom_ok := fibOK _
      cod_ok := fibOK _
      mono := fun x y h => hf.mono h
      reg_eq := rfl
      singC_ok := fun _ => cOK _
      regC_ok := fun _ => cOK _
      singC_src := fun j => congrArg (czOf c) (B.total_src (.sc a j))
      singC_tgt := fun j => congrArg (czOf c) (B.total_tgt (.sc a j))
      regC_src := fun i => congrArg (czOf c) (B.total_src (.rc a i))
      regC_tgt := fun i => congrArg (czOf c) (B.total_tgt (.rc a i))
      left := fun i j h₁ h₂ => sq (B.total_src _) (B.total_tgt _) (B.total_src _)
        ((B.total_tgt (.sc a j)).trans (congrArg (fun x => B.vtx _ (sPos x)) h₂))
        ((B.total_src (.rc a i.castSucc)).trans (congrArg (fun x => B.vtx _ (rPos x)) h₁))
        (B.total_tgt _) (B.total_src (.fwd _ i)) (B.total_tgt _) (by
          exact (congrArg₂ ZMap.comp (unfold_map_fwd _ _ _ _) (unfold_map_sc _ _ _ _)).trans
            ((left_cast (hd := hE.dom a) (hc := hE.cod a) hf i j h₁ h₂).trans (congrArg₂ ZMap.comp (unfold_map_rc _ _ _ _) (unfold_map_fwd _ _ _ _)).symm))
      right := fun i j h₁ h₂ => sq (B.total_src _) (B.total_tgt _) (B.total_src _)
        ((B.total_tgt (.sc a j)).trans (congrArg (fun x => B.vtx _ (sPos x)) h₂))
        ((B.total_src (.rc a i.succ)).trans (congrArg (fun x => B.vtx _ (rPos x)) h₁))
        (B.total_tgt _) (B.total_src (.bwd _ i)) (B.total_tgt _) (by
          exact (congrArg₂ ZMap.comp (unfold_map_bwd _ _ _ _) (unfold_map_sc _ _ _ _)).trans
            ((right_cast (hd := hE.dom a) (hc := hE.cod a) hf i j h₁ h₂).trans (congrArg₂ ZMap.comp (unfold_map_rc _ _ _ _) (unfold_map_bwd _ _ _ _)).symm))
      inner := fun j j' h₁ h₂ => sq (B.total_src _) (B.total_tgt _) (B.total_src _)
        ((B.total_tgt (.sc a j)).trans (congrArg (fun x => B.vtx _ (sPos x)) h₂))
        ((B.total_src (.fwd _ j')).trans (congrArg (B.vtx _)
          (Fin.ext (by
            show 2 * j'.castSucc.val = 2 * j.succ.val
            rw [Fin.val_castSucc, Fin.val_succ]; omega))))
        (B.total_tgt _) (B.total_src _) (B.total_tgt _) (by
          exact (congrArg₂ ZMap.comp (unfold_map_bwd _ _ _ _) (unfold_map_sc _ _ _ _)).trans
            ((inner_cast (hd := hE.dom a) (hc := hE.cod a) hf j j' h₁ h₂).trans (congrArg₂ ZMap.comp (unfold_map_fwd _ _ _ _) (unfold_map_sc _ _ _ _)).symm))
      empty := fun i h₁ => sq (B.total_src _) (B.total_tgt _) (B.total_src (.fwd _ i))
        (B.total_tgt _)
        ((B.total_src (.rc a i.succ)).trans (congrArg (fun x => B.vtx _ (rPos x)) h₁.symm))
        (B.total_tgt _) (B.total_src (.bwd _ i)) (B.total_tgt _) (by
          exact (congrArg₂ ZMap.comp (unfold_map_rc _ _ _ _) (unfold_map_fwd _ _ _ _)).trans
            ((empty_cast (hd := hE.dom a) (hc := hE.cod a) hf i h₁).trans (congrArg₂ ZMap.comp (unfold_map_rc _ _ _ _) (unfold_map_bwd _ _ _ _)).symm)) }

end Reclass

end ZBundle

end Diagram.Theory.Normalize
