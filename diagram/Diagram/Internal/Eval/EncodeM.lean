module

public import Diagram.Internal.Eval.Encode

/-!
# Diagram.Internal.Eval.EncodeM — encoding dense globular maps as sparse 1-rewrites (PLAN §7.1 K1)

A dense zigzag map `F` of the label level has, for every target singular height `i`, a fibre of
source singular heights: the block between the cut points `cut F i` and `cut F (i + 1)` (the
Wraith dual of the singular map). Its dense form (`bodies F`) has one cone body per target
singular height: the source is the encoded block, the target is the encoded target cospan, the
singular witnesses are the encoded singular components of the block and the regular witnesses
are the composites `fwd ≫ singC` inside the block, framed by the target legs. `encM1 F` is the
sparse form `denseToSparse` of these bodies (identity bodies dropped).

On a valid globular map, decoding inverts the encoding (`decZM_encM1`, `decR_encM1`): the
dense bodies cover the source (`bodies_source`), splicing them gives the encoded target
(`spliceFwd_dense`, `bodies_target`), dense → sparse → dense is lossless
(`sparseToDense_denseToSparse`), and the block widths are the fibre sizes of the singular map
(`bodies_widths`), so the decoded singular map is the given one (`bodiesMap_eq_ofFn`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Shape

/-! ## Splicing dense bodies -/

section Splice

variable {D R : Type} (o : LevelOps D R)

theorem spliceFwd_cons_gap : ∀ (cones : List (Cone R)) (pos : ℕ) (x : Cospan R)
    (cs out : List (Cospan R)), (∀ c ∈ cones, pos < c.index) →
    spliceFwd o (pos + 1) cones cs = .ok out → spliceFwd o pos cones (x :: cs) = .ok (x :: out)
  | [], pos, x, cs, out, _, h => by
    simp only [spliceFwd, Except.ok.injEq] at h ⊢; rw [h]
  | c :: cones, pos, x, cs, out, hc, h => by
    have hi := hc c (by simp)
    simp only [spliceFwd] at h ⊢
    rw [ite_of_neg (by omega)] at h
    rw [ite_of_neg (by omega)]
    have eg : c.index - pos = c.index - (pos + 1) + 1 := by omega
    split at h
    · simp [raise] at h
    rename_i h2
    rw [ite_of_neg (by simp only [List.length_cons]; omega)]
    rw [eg, List.drop_succ_cons]
    split at h
    · simp [raise] at h
    rename_i h3
    split
    · rename_i h3'; exact absurd h3' h3
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [htl, bind, Except.bind, pure, Except.pure, List.take_succ_cons, List.cons_append]

variable [DecidableEq R]

/-- **Splicing a dense rewrite.** The sparse form of dense bodies, spliced into the concatenation
of their sources, gives the list of their targets. -/
theorem spliceFwd_dense : ∀ (bs : List (ConeBody R)) (pos : ℕ),
    spliceFwd o pos (conesOf pos (compressBodies o.idR bs)) (bs.flatMap ConeBody.source) =
      .ok (bs.map ConeBody.target)
  | [], pos => rfl
  | b :: bs, pos => by
    have ih := spliceFwd_dense bs
    simp only [compressBodies, List.map_cons, List.flatMap_cons] at ih ⊢
    by_cases hb : isIdBody o.idR b = true
    · rw [ite_of_pos hb]
      simp only [isIdBody, Bool.and_eq_true, decide_eq_true_eq] at hb
      rw [conesOf, hb.1, List.singleton_append]
      exact spliceFwd_cons_gap o _ pos _ _ _
        (fun c hc => by have := le_index_of_mem_conesOf hc; omega) (ih (pos + 1))
    · rw [ite_of_neg hb, conesOf]
      simp only [spliceFwd, lt_irrefl, ↓reduceIte, Nat.sub_self, List.drop_zero, List.length_append,
        Nat.zero_add, List.take_left, List.drop_left, List.take_zero, List.nil_append]
      rw [ite_of_neg (by omega), ite_of_neg (by simp)]
      simp only [ih (pos + b.source.length), bind, Except.bind, pure, Except.pure]

end Splice

/-! ## Cut points and blocks -/

section Blocks

variable {sig : Signature}

/-- The `i`-th cut point of a dense map: the number of source singular heights sent below
target height `i` (the Wraith dual of the singular map). -/
def cut (F : ZMap (labLevel sig)) (i : ℕ) : ℕ :=
  (List.ofFn fun j => (F.sing j).val).countP (fun x => decide (x < i))

/-- The block of a list between the cut points `i` and `i + 1`. -/
def blk {α : Type} (F : ZMap (labLevel sig)) (l : List α) (i : ℕ) : List α :=
  (l.drop (cut F i)).take (cut F (i + 1) - cut F i)

theorem cut_zero (F : ZMap (labLevel sig)) : cut F 0 = 0 := by
  simp [cut]

theorem cut_mono (F : ZMap (labLevel sig)) {i i' : ℕ} (h : i ≤ i') : cut F i ≤ cut F i' := by
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

theorem cut_le (F : ZMap (labLevel sig)) (i : ℕ) : cut F i ≤ F.dom.len := by
  have := List.countP_le_length (p := fun x => decide (x < i))
    (l := List.ofFn fun j => (F.sing j).val)
  simpa [cut] using this

theorem cut_len (F : ZMap (labLevel sig)) : cut F F.cod.len = F.dom.len := by
  unfold cut
  rw [List.countP_eq_length.mpr (by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp)]
  simp

theorem regDual_cut (F : ZMap (labLevel sig)) (i : Fin (F.cod.len + 1)) :
    (regDual F.sing i).val = cut F i.val := by
  simp only [regDual, cut]
  have h2 : (List.ofFn fun j => (F.sing j).val) = (List.ofFn F.sing).map Fin.val := by
    rw [List.map_ofFn]; rfl
  rw [h2, List.countP_map]; rfl

theorem flatMap_blk {α : Type} (F : ZMap (labLevel sig)) (l : List α) :
    ∀ m, (List.range m).flatMap (blk F l) = l.take (cut F m)
  | 0 => by simp [cut_zero]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_blk F l m]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blk]
    rw [← List.take_add, Nat.add_sub_cancel' (cut_mono F (by omega))]

theorem flatMap_blk_all {α : Type} (F : ZMap (labLevel sig)) (l : List α)
    (hl : l.length = F.dom.len) : (List.range F.cod.len).flatMap (blk F l) = l := by
  rw [flatMap_blk, cut_len, ← hl, List.take_length]

theorem blk_length {α : Type} (F : ZMap (labLevel sig)) (l : List α)
    (hl : l.length = F.dom.len) (i : ℕ) : (blk F l i).length = cut F (i + 1) - cut F i := by
  have := cut_le F (i + 1)
  simp only [blk, List.length_take, List.length_drop, hl]
  omega

theorem countP_succ (L : List ℕ) (i : ℕ) :
    L.countP (fun x => decide (x < i + 1)) = L.countP (fun x => decide (x < i)) + L.count i := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.countP_cons, List.count_cons, ih, beq_iff_eq, decide_eq_true_eq]
    by_cases h1 : x < i
    · simp [h1, show x < i + 1 by omega, show x ≠ i by omega]; omega
    · by_cases h2 : x = i
      · subst h2; simp; omega
      · simp [h1, h2, show ¬ x < i + 1 by omega]

theorem cut_succ (F : ZMap (labLevel sig)) (i : ℕ) :
    cut F (i + 1) - cut F i = (List.ofFn fun j => (F.sing j).val).count i := by
  simp only [cut, countP_succ]; omega

end Blocks

/-! ## The dense bodies of a map -/

section Bodies

variable {sig : Signature}

/-- The singular components of a map, encoded. -/
def singCs (F : ZMap (labLevel sig)) : List Rew0 := List.ofFn fun j => enc0 (F.singC j)

/-- The forward legs of a zigzag, indexed by `ℕ`. -/
def fwdN (X : Zigzag (labLevel sig)) (j : ℕ) : LMor :=
  if h : j < X.len then X.fwd ⟨j, h⟩ else default

/-- The singular components of a map, indexed by `ℕ`. -/
def singCN (F : ZMap (labLevel sig)) (j : ℕ) : LMor :=
  if h : j < F.dom.len then F.singC ⟨j, h⟩ else default

/-- The regular witnesses of the body at target height `i` with `m` source cospans: the target
legs at the ends, `fwd ≫ singC` inside. -/
def bodyReg (F : ZMap (labLevel sig)) (i : ℕ) (t : Cospan Rew0) : ℕ → List Rew0
  | 0 => [t.fwd]
  | m + 1 => t.fwd :: (List.range m).map (fun r =>
      enc0 (lcomp sig (fwdN F.dom (cut F i + r + 1)) (singCN F (cut F i + r + 1)))) ++ [t.bwd]

/-- The cone body of a map at target singular height `i`. -/
def body (F : ZMap (labLevel sig)) (i : ℕ) : ConeBody Rew0 :=
  { source := blk F (encCs F.dom) i
    target := (encCs F.cod).getD i default
    reg := bodyReg F i ((encCs F.cod).getD i default) (blk F (encCs F.dom) i).length
    sing := blk F (singCs F) i }

/-- The dense form of a map: one body per target singular height. -/
def bodies (F : ZMap (labLevel sig)) : List (ConeBody Rew0) := (List.range F.cod.len).map (body F)

/-- `bodies` with the encoded cospans and singular components computed once: `body F i` reads
them by index, and the partial application `body F` would recompute them for every `i` in
compiled code.  The compiler uses this form (`bodies_eq_fast`). -/
def bodiesFast (F : ZMap (labLevel sig)) : List (ConeBody Rew0) :=
  let cd := encCs F.dom
  let cc := encCs F.cod
  let sc := singCs F
  (List.range F.cod.len).map fun i =>
    { source := blk F cd i
      target := cc.getD i default
      reg := bodyReg F i (cc.getD i default) (blk F cd i).length
      sing := blk F sc i }

@[csimp] theorem bodies_eq_fast : @bodies = @bodiesFast := rfl

/-- **The encoding of a dense map** as a sparse 1-rewrite. -/
def encM1 (F : ZMap (labLevel sig)) : List (Cone Rew0) := denseToSparse Rew0.id (bodies F)

theorem bodies_length (F : ZMap (labLevel sig)) : (bodies F).length = F.cod.len := by
  simp [bodies]

theorem bodies_source (F : ZMap (labLevel sig)) :
    (bodies F).flatMap ConeBody.source = encCs F.dom := by
  rw [bodies, List.flatMap_map]
  exact flatMap_blk_all F _ (encCs_length _)

theorem bodies_sing (F : ZMap (labLevel sig)) : (bodies F).flatMap ConeBody.sing = singCs F := by
  rw [bodies, List.flatMap_map]
  exact flatMap_blk_all F _ (by simp [singCs])

theorem bodies_target (F : ZMap (labLevel sig)) :
    (bodies F).map ConeBody.target = encCs F.cod := by
  apply List.ext_getElem
  · simp [bodies, encCs_length]
  · intro n h₁ h₂
    simp [bodies, body, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

theorem bodies_rep (F : ZMap (labLevel sig)) : Representable Rew0.id (bodies F) := by
  intro b hb hid
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
  simp only [isIdBody, Bool.and_eq_true, decide_eq_true_eq] at hid
  have hl := congrArg List.length hid.1
  simp only [List.length_singleton] at hl
  simp only [body] at hl ⊢
  rw [hl]
  rfl

theorem bodies_widths (F : ZMap (labLevel sig)) :
    (bodies F).map (fun b => b.source.length) =
      (List.range F.cod.len).map fun i => (List.ofFn fun j => (F.sing j).val).count i := by
  simp only [bodies, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, body]
  rw [blk_length F _ (encCs_length _), cut_succ]

end Bodies

/-! ## The round trip -/

section RoundTrip

variable {sig : Signature}

theorem singCs_getD (F : ZMap (labLevel sig)) (j : Fin F.dom.len) :
    (singCs F).getD j.val Rew0.id = enc0 (F.singC j) := by
  simp [singCs, List.getD_eq_getElem?_getD]

/-- **Round trip for dense globular maps.** A valid globular map of the label level is the
decoding of its encoding, out of the encoding of its source. -/
theorem decZM_encM1 {F : ZMap (labLevel sig)} (hF : F.OK) (hG : F.Globular) :
    decZM (ops0 sig) (labLevel sig) (fun c => some c) dec0M
      (⟨F.dom.reg 0, encCs F.dom⟩ : DiagN Cell0 Rew0) (encM1 F) = some F := by
  have hX := decZ_enc1 hF.dom_ok
  have hspl : spliceFwd (ops0 sig) 0 (encM1 F) (encCs F.dom) = .ok (encCs F.cod) := by
    have := spliceFwd_dense (ops0 sig) (bodies F) 0
    rwa [bodies_source, bodies_target] at this
  have hsl := slices_enc1 hF.dom_ok
  have hbs : sparseToDense (ops0 sig).idR (encCs F.dom) (encM1 F) = some (bodies F) :=
    sparseToDense_denseToSparse Rew0.id (bodies_source F) (bodies_rep F)
  have h0 : F.dom.reg 0 = F.cod.reg 0 := by
    have := (hG 0).1
    rw [hF.reg_eq, regDual_zero] at this
    exact this.symm
  have hY : decZ (ops0 sig) (labLevel sig) (fun c => some c) dec0M
      (⟨F.dom.reg 0, encCs F.cod⟩ : DiagN Cell0 Rew0) = some F.cod := by
    rw [h0]; exact decZ_enc1 hF.cod_ok
  have hlen : ((bodies F).flatMap ConeBody.source).length = F.dom.len ∧
      (bodies F).length = F.cod.len := ⟨by rw [bodies_source, encCs_length], bodies_length F⟩
  have hmap : bodiesMap 0 (bodies F) = List.ofFn fun j => (F.sing j).val :=
    bodiesMap_eq_ofFn F.sing hF.mono (bodies F) (bodies_widths F)
  have hsm : (fun j : Fin F.dom.len =>
      Fin.cast hlen.2 (denseMap (bodies F) (Fin.cast hlen.1.symm j))) = F.sing := by
    funext j
    ext
    simp only [Fin.val_cast, denseMap]
    simp [hmap]
  have hsc : ∀ j : Fin F.dom.len, dec0M ((ilv (regN F.dom) (singN F.dom) F.dom.len).getD
      (2 * j.val + 1) default) (((bodies F).flatMap ConeBody.sing).getD j.val Rew0.id) =
      some (F.singC j) := by
    intro j
    rw [ilv_getD_odd _ _ _ _ _ j.isLt, singN_fin, bodies_sing, singCs_getD, ← hF.singC_src]
    exact dec0M_enc0 (hF.singC_ok j)
  unfold decZM
  rw [hX]
  simp only
  rw [hspl, hsl, hbs]
  simp only
  rw [hY]
  simp only
  rw [dite_eq_left_of_eq_true (eq_true hlen)]
  simp only [bind, Option.bind]
  rw [optFn_eq_some.mpr (by
    intro j
    exact hsc j)]
  simp only [pure, Option.some.injEq]
  rw [hsm, ← hF.reg_eq]
  have hC : (fun i => (labLevel sig).id (F.dom.reg (F.reg i))) = F.regC :=
    funext fun i => ((hG i).2).symm
  rw [hC]

/-- The round trip, through the decoder of codes. -/
theorem decR_encM1 {F : ZMap (labLevel sig)} (hF : F.OK) (hG : F.Globular) :
    decR sig 1 (enc1 F.dom) (encM1 F) = some F :=
  decZM_encM1 hF hG

end RoundTrip

end Diagram.Internal.Eval
