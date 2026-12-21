module

public import Diagram.Internal.Eval.EncodeM

/-!
# Diagram.Internal.Eval.Encode2 — encoding dense 2-diagrams as codes (PLAN §7.1 K1)

`enc2 X` encodes a dense zigzag of `Z(labLevel)` as the 2-code with source the encoded first
regular slice and one cospan `⟨encM1 fwdⱼ, encM1 bwdⱼ⟩` per singular height. On valid zigzags
whose legs are globular, decoding inverts the encoding (`decD_enc2`).

The encoded legs apply: splicing the dense bodies of a map forward gives the encoded target
(`fwd_encM1`), and splicing them backward gives the encoded source (`spliceBwd_dense`,
`bwd_encM1`). So the slices of `enc2 X` are the encoded slices of `X`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Shape

/-! ## Splicing dense bodies backward -/

section Splice

variable {D R : Type} (o : LevelOps D R)

theorem spliceBwd_cons_gap : ∀ (cones : List (Cone R)) (pos : ℕ) (x : Cospan R)
    (cs out : List (Cospan R)), (∀ c ∈ cones, pos < c.index) →
    spliceBwd o (pos + 1) cones cs = .ok out → spliceBwd o pos cones (x :: cs) = .ok (x :: out)
  | [], pos, x, cs, out, _, h => by
    simp only [spliceBwd, Except.ok.injEq] at h ⊢; rw [h]
  | c :: cones, pos, x, cs, out, hc, h => by
    have hi := hc c (by simp)
    simp only [spliceBwd] at h ⊢
    rw [ite_of_neg (by omega)] at h
    rw [ite_of_neg (by omega)]
    have eg : c.index - pos = c.index - (pos + 1) + 1 := by omega
    rw [eg, List.drop_succ_cons]
    split at h
    · rename_i t rest hd
      split at h
      · simp [raise] at h
      rename_i h2
      split
      · rename_i h2'
        rcases h2' with h2' | h2'
        · simp only [List.length_cons] at h2'; exact absurd (Or.inl (by omega)) h2
        · exact absurd (Or.inr h2') h2
      obtain ⟨tl, htl, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [htl, bind, Except.bind, pure, Except.pure, List.take_succ_cons, List.cons_append]
    · simp [raise] at h

variable [DecidableEq R]

/-- **Splicing a dense rewrite backward.** The sparse form of dense bodies, spliced backward into
the list of their targets, gives the concatenation of their sources. -/
theorem spliceBwd_dense : ∀ (bs : List (ConeBody R)) (pos : ℕ),
    spliceBwd o pos (conesOf pos (compressBodies o.idR bs)) (bs.map ConeBody.target) =
      .ok (bs.flatMap ConeBody.source)
  | [], pos => rfl
  | b :: bs, pos => by
    have ih := spliceBwd_dense bs
    simp only [compressBodies, List.map_cons, List.flatMap_cons] at ih ⊢
    by_cases hb : isIdBody o.idR b = true
    · rw [ite_of_pos hb]
      simp only [isIdBody, Bool.and_eq_true, decide_eq_true_eq] at hb
      rw [conesOf, hb.1, List.singleton_append]
      exact spliceBwd_cons_gap o _ pos _ _ _
        (fun c hc => by have := le_index_of_mem_conesOf hc; omega) (ih (pos + 1))
    · rw [ite_of_neg hb, conesOf]
      simp only [spliceBwd, lt_irrefl, ↓reduceIte, Nat.sub_self, List.drop_zero, List.length_cons,
        List.take_zero, List.nil_append]
      rw [ite_of_neg (by simp)]
      simp only [ih (pos + b.source.length), bind, Except.bind, pure, Except.pure]

end Splice

/-! ## Encoded legs apply -/

variable {sig : Signature}

theorem reg0_of_globular {F : ZMap (labLevel sig)} (hF : F.OK) (hG : F.Globular) :
    F.dom.reg 0 = F.cod.reg 0 := by
  have := (hG 0).1
  rw [hF.reg_eq, regDual_zero] at this
  exact this.symm

theorem spliceFwd_encM1 (F : ZMap (labLevel sig)) :
    spliceFwd (ops0 sig) 0 (encM1 F) (encCs F.dom) = .ok (encCs F.cod) := by
  have := spliceFwd_dense (ops0 sig) (bodies F) 0
  rwa [bodies_source, bodies_target] at this

theorem spliceBwd_encM1 (F : ZMap (labLevel sig)) :
    spliceBwd (ops0 sig) 0 (encM1 F) (encCs F.cod) = .ok (encCs F.dom) := by
  have := spliceBwd_dense (ops0 sig) (bodies F) 0
  rwa [bodies_source, bodies_target] at this

/-- The encoding of a valid globular map applies forward to the encoded source. -/
theorem fwd_encM1 {F : ZMap (labLevel sig)} (hF : F.OK) (hG : F.Globular) :
    (ops sig 1).fwd (encM1 F) (enc1 F.dom) = .ok (enc1 F.cod) := by
  show (do let cs ← spliceFwd (ops0 sig) 0 (encM1 F) (encCs F.dom)
           pure ({ source := F.dom.reg 0, cospans := cs } : DiagN Cell0 Rew0)) = _
  rw [spliceFwd_encM1, reg0_of_globular hF hG]
  rfl

/-- The encoding of a valid globular map applies backward to the encoded target. -/
theorem bwd_encM1 {F : ZMap (labLevel sig)} (hF : F.OK) (hG : F.Globular) :
    (ops sig 1).bwd (encM1 F) (enc1 F.cod) = .ok (enc1 F.dom) := by
  show (do let cs ← spliceBwd (ops0 sig) 0 (encM1 F) (encCs F.cod)
           pure ({ source := F.cod.reg 0, cospans := cs } : DiagN Cell0 Rew0)) = _
  rw [spliceBwd_encM1, ← reg0_of_globular hF hG]
  rfl

/-! ## Dimension two -/

/-- The cospans of a dense 2-diagram of the label level, encoded leg by leg. -/
def encCs2 (X : Zigzag (LL sig 1)) : List (Cospan (Rew 1)) :=
  List.ofFn fun j => ⟨encM1 (X.fwd j), encM1 (X.bwd j)⟩

/-- Encode a dense zigzag of `Z(labLevel)` as a 2-code. -/
def enc2 (X : Zigzag (LL sig 1)) : Diag 2 :=
  (⟨enc1 (X.reg 0), encCs2 X⟩ : DiagN (Diag 1) (Rew 1))

/-- The encoded regular slices, indexed by `ℕ`. -/
def reg2N (X : Zigzag (LL sig 1)) (i : ℕ) : Diag 1 :=
  if h : i < X.len + 1 then enc1 (X.reg ⟨i, h⟩) else enc1 (X.reg 0)

/-- The encoded singular slices, indexed by `ℕ`. -/
def sing2N (X : Zigzag (LL sig 1)) (j : ℕ) : Diag 1 :=
  if h : j < X.len then enc1 (X.sing ⟨j, h⟩) else enc1 (X.reg 0)

theorem reg2N_fin (X : Zigzag (LL sig 1)) (i : Fin (X.len + 1)) :
    reg2N X i.val = enc1 (X.reg i) := by
  simp [reg2N, i.isLt]

theorem sing2N_fin (X : Zigzag (LL sig 1)) (j : Fin X.len) : sing2N X j.val = enc1 (X.sing j) := by
  simp [sing2N, j.isLt]

theorem encCs2_length (X : Zigzag (LL sig 1)) : (encCs2 X).length = X.len := by
  simp [encCs2]

theorem encCs2_getElem (X : Zigzag (LL sig 1)) (j : ℕ) (h : j < (encCs2 X).length) :
    (encCs2 X)[j] = ⟨encM1 (X.fwd ⟨j, by simpa [encCs2] using h⟩),
      encM1 (X.bwd ⟨j, by simpa [encCs2] using h⟩)⟩ := by
  simp [encCs2]

/-- Legs of a dense 2-diagram are globular. -/
def LegsGlobular (X : Zigzag (LL sig 1)) : Prop :=
  ∀ j, ZMap.Globular (X.fwd j) ∧ ZMap.Globular (X.bwd j)

theorem slices_enc2 {X : Zigzag (LL sig 1)} (hX : X.OK) (hG : LegsGlobular X) :
    slicesAux (ops sig 1) (enc1 (X.reg 0)) (encCs2 X) = .ok (ilv (reg2N X) (sing2N X) X.len) := by
  have e0 : reg2N X 0 = enc1 (X.reg 0) := by simp [reg2N]
  rw [← e0, ← encCs2_length X]
  refine slicesAux_ilv (ops sig 1) (reg2N X) (sing2N X) (encCs2 X) (fun j hj => ?_)
  have hj' : j < X.len := by simpa [encCs2_length] using hj
  let J : Fin X.len := ⟨j, hj'⟩
  rw [encCs2_getElem]
  have hf : (X.fwd J).OK := hX.fwd_ok J
  have hb : (X.bwd J).OK := hX.bwd_ok J
  have h1 : reg2N X j = enc1 (X.fwd J).dom := by
    rw [show (X.fwd J).dom = X.reg J.castSucc from hX.fwd_src J,
      show j = (J.castSucc : Fin (X.len + 1)).val from rfl, reg2N_fin]
  have h2 : sing2N X j = enc1 (X.fwd J).cod := by
    rw [show (X.fwd J).cod = X.sing J from hX.fwd_tgt J, show j = J.val from rfl, sing2N_fin]
  have h3 : sing2N X j = enc1 (X.bwd J).cod := by
    rw [show (X.bwd J).cod = X.sing J from hX.bwd_tgt J, show j = J.val from rfl, sing2N_fin]
  have h4 : reg2N X (j + 1) = enc1 (X.bwd J).dom := by
    rw [show (X.bwd J).dom = X.reg J.succ from hX.bwd_src J,
      show j + 1 = (J.succ : Fin (X.len + 1)).val from rfl, reg2N_fin]
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; exact fwd_encM1 hf (hG J).1
  · rw [h3, h4]; exact bwd_encM1 hb (hG J).2

/-- **Round trip in dimension two.** A valid dense 2-diagram of the label level with globular
legs is the decoding of its encoding. -/
theorem decD_enc2 {X : Zigzag (LL sig 1)} (hX : X.OK) (hG : LegsGlobular X) :
    decD sig 2 (enc2 X) = some X := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  refine decZ_eq (ops sig 1) (L := LL sig 1) (dO := (dec sig 1).1) (dM := (dec sig 1).2)
    (d := (⟨enc1 (X.reg 0), encCs2 X⟩ : DiagN (Diag 1) (Rew 1))) (slices_enc2 hX hG) X
    (encCs2_length X).symm (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [ilv_getD_even _ _ _ X.len i.val (by omega), reg2N_fin]
    exact decD_enc1 (hX.reg_ok i)
  · rw [ilv_getD_odd _ _ _ X.len j.val j.isLt, sing2N_fin]
    exact decD_enc1 (hX.sing_ok j)
  · rw [ilv_getD_even _ _ _ X.len j.val (by omega), encCs2_getElem]
    show decR sig 1 (reg2N X j.val) (encM1 (X.fwd j)) = _
    rw [show reg2N X j.val = enc1 (X.fwd j).dom from
      (reg2N_fin X j.castSucc).trans (congrArg enc1 (hX.fwd_src j).symm)]
    exact decR_encM1 (hX.fwd_ok j) (hG j).1
  · rw [ilv_getD_even _ _ _ X.len (j.val + 1) (by omega), encCs2_getElem]
    show decR sig 1 (reg2N X (j.val + 1)) (encM1 (X.bwd j)) = _
    rw [show reg2N X (j.val + 1) = enc1 (X.bwd j).dom from
      (reg2N_fin X j.succ).trans (congrArg enc1 (hX.bwd_src j).symm)]
    exact decR_encM1 (hX.bwd_ok j) (hG j).2

end Diagram.Internal.Eval
