module

public import Diagram.Internal.Normalize
public import Diagram.Internal.Eval.NfGlob

/-!
# Diagram.Internal.NormalizeEncode — the encoder `encAll` inverts decoding, every dimension

`encAll` (`Diagram.Internal.Normalize`) encodes dense diagrams and maps of the label level as
codes.  On valid globular data it is a right inverse of decoding, in every dimension:

* `decD_encO`: a valid dense `n`-diagram that is globular in HRV's sense
  (`labGlob sig n`, `Theory/Normalize/Relative/Glob.lean`) is the decoding of its encoding;
* `decR_encM`: likewise a valid globular map, out of the encoding of its source;
* `fwd_encM` / `bwd_encM`: an encoded valid globular map applies to the encoded source and
  target.

The proof is one induction (`encAll_spec`).  A level of the encoder (`encZG`, `encZMG`) is
generic over the level below; its round trip (`decZ_encZG`, `decZM_encZMG`, `fwd_encZMG`,
`bwd_encZMG`) needs only the round trip one level down.  Decoded codes are globular in every
dimension (`glob_of_decD`), and normalisation preserves globularity (`nf_glob`), so:

* `decD_encO_nf`: the encoded normal form of a decoded valid code decodes to the normal form;
* `nfCode?_spec`: for every code that decodes to a valid dense diagram, `nfCode?` returns a
  code that is `Equiv internal` to it and `Normal internal`, and the Boolean certificate
  `normalB ∧ equivB` that `normalize internal` checks evaluates to `true`.

So the certificate check of `normalize internal` cannot fail on a code that decodes to a valid
dense diagram, in any dimension.  The encoded normal form passing `Diag.check` is a separate
statement, proved in dimension two only (`check_enc2_nf`, `Eval.EncodeCheck`).
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core Diagram.Typing Diagram.Theory.Shape Diagram.Theory.Normalize.Relative
  Diagram.Theory.Decide Diagram.Internal.Eval

/-! ## Cut points and blocks of a map of any level -/

section Blocks

variable {L : Level}

theorem cutN_zero (F : ZMap L) : cutN F 0 = 0 := by
  simp [cutN]

theorem cutN_mono (F : ZMap L) {i i' : ℕ} (h : i ≤ i') : cutN F i ≤ cutN F i' := by
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

theorem cutN_le (F : ZMap L) (i : ℕ) : cutN F i ≤ F.dom.len := by
  have := List.countP_le_length (p := fun x => decide (x < i))
    (l := List.ofFn fun j => (F.sing j).val)
  simpa [cutN] using this

theorem cutN_len (F : ZMap L) : cutN F F.cod.len = F.dom.len := by
  unfold cutN
  rw [List.countP_eq_length.mpr (by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp)]
  simp

theorem flatMap_blkN {α : Type} (F : ZMap L) (l : List α) :
    ∀ m, (List.range m).flatMap (blkN F l) = l.take (cutN F m)
  | 0 => by simp [cutN_zero]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_blkN F l m]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blkN]
    rw [← List.take_add, Nat.add_sub_cancel' (cutN_mono F (by omega))]

theorem flatMap_blkN_all {α : Type} (F : ZMap L) (l : List α)
    (hl : l.length = F.dom.len) : (List.range F.cod.len).flatMap (blkN F l) = l := by
  rw [flatMap_blkN, cutN_len, ← hl, List.take_length]

theorem blkN_length {α : Type} (F : ZMap L) (l : List α)
    (hl : l.length = F.dom.len) (i : ℕ) : (blkN F l i).length = cutN F (i + 1) - cutN F i := by
  have := cutN_le F (i + 1)
  simp only [blkN, List.length_take, List.length_drop, hl]
  omega

theorem cutN_succ (F : ZMap L) (i : ℕ) :
    cutN F (i + 1) - cutN F i = (List.ofFn fun j => (F.sing j).val).count i := by
  simp only [cutN, countP_succ]; omega

end Blocks

/-! ## One level of the encoder, generic over the level below -/

section Lift

variable {L : Level} {D R : Type}

/-- The cospans of a dense zigzag, encoded leg by leg. -/
def encCsG (em : L.Mor → R) (X : Zigzag L) : List (Cospan R) :=
  List.ofFn fun j => ⟨em (X.fwd j), em (X.bwd j)⟩

/-- Encode a dense zigzag: its first regular slice and its encoded legs. -/
def encZG (eo : L.Obj → D) (em : L.Mor → R) (X : Zigzag L) : DiagN D R :=
  ⟨eo (X.reg 0), encCsG em X⟩

/-- The dense cone body of a map at target singular height `i`, as in `encAll`. -/
def bodyG (em : L.Mor → R) (idR : R) (F : ZMap L) (i : ℕ) : ConeBody R :=
  let t := (encCsG em F.cod).getD i ⟨idR, idR⟩
  let src := blkN F (encCsG em F.dom) i
  let inner : ℕ → R := fun j =>
    if h : j < F.dom.len then em (L.comp (F.dom.fwd ⟨j, h⟩) (F.singC ⟨j, h⟩)) else idR
  let reg := match src.length with
    | 0 => [t.fwd]
    | m + 1 => t.fwd :: (List.range m).map (fun r => inner (cutN F i + r + 1)) ++ [t.bwd]
  { source := src, target := t, reg := reg,
    sing := blkN F (List.ofFn fun j => em (F.singC j)) i }

/-- The dense bodies of a map: one per target singular height. -/
def bodiesG (em : L.Mor → R) (idR : R) (F : ZMap L) : List (ConeBody R) :=
  (List.range F.cod.len).map (bodyG em idR F)

/-- Encode a dense map as a sparse rewrite. -/
def encZMG [DecidableEq R] (em : L.Mor → R) (idR : R) (F : ZMap L) : List (Cone R) :=
  denseToSparse idR (bodiesG em idR F)

variable (em : L.Mor → R) (idR : R)

theorem encCsG_length (X : Zigzag L) : (encCsG em X).length = X.len := by
  simp [encCsG]

theorem encCsG_getElem (X : Zigzag L) (j : ℕ) (h : j < (encCsG em X).length) :
    (encCsG em X)[j] = ⟨em (X.fwd ⟨j, by simpa [encCsG] using h⟩),
      em (X.bwd ⟨j, by simpa [encCsG] using h⟩)⟩ := by
  simp [encCsG]

theorem bodiesG_length (F : ZMap L) : (bodiesG em idR F).length = F.cod.len := by
  simp [bodiesG]

theorem bodiesG_source (F : ZMap L) :
    (bodiesG em idR F).flatMap ConeBody.source = encCsG em F.dom := by
  rw [bodiesG, List.flatMap_map]
  exact flatMap_blkN_all F _ (encCsG_length _ _)

theorem bodiesG_sing (F : ZMap L) :
    (bodiesG em idR F).flatMap ConeBody.sing = List.ofFn fun j => em (F.singC j) := by
  rw [bodiesG, List.flatMap_map]
  exact flatMap_blkN_all F _ (by simp)

theorem bodiesG_target (F : ZMap L) :
    (bodiesG em idR F).map ConeBody.target = encCsG em F.cod := by
  apply List.ext_getElem
  · simp [bodiesG, encCsG_length]
  · intro n h₁ h₂
    simp [bodiesG, bodyG, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

theorem bodiesG_rep [DecidableEq R] (F : ZMap L) : Representable idR (bodiesG em idR F) := by
  intro b hb hid
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
  simp only [isIdBody, Bool.and_eq_true, decide_eq_true_eq] at hid
  have hl := congrArg List.length hid.1
  simp only [List.length_singleton] at hl
  simp only [bodyG] at hl ⊢
  rw [hl]
  rfl

theorem bodiesG_widths (F : ZMap L) :
    (bodiesG em idR F).map (fun b => b.source.length) =
      (List.range F.cod.len).map fun i => (List.ofFn fun j => (F.sing j).val).count i := by
  simp only [bodiesG, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, bodyG]
  rw [blkN_length F _ (encCsG_length _ _), cutN_succ]

theorem reg0_of_globularG {F : ZMap L} (hF : F.OK) (hG : F.Globular) :
    F.dom.reg 0 = F.cod.reg 0 := by
  have := (hG 0).1
  rw [hF.reg_eq, regDual_zero] at this
  exact this.symm

variable (o : LevelOps D R) (eo : L.Obj → D)

/-- The regular slices of a zigzag, encoded and indexed by `ℕ`. -/
def regG (X : Zigzag L) (i : ℕ) : D :=
  if h : i < X.len + 1 then eo (X.reg ⟨i, h⟩) else eo (X.reg 0)

/-- The singular slices of a zigzag, encoded and indexed by `ℕ`. -/
def singG (X : Zigzag L) (j : ℕ) : D :=
  if h : j < X.len then eo (X.sing ⟨j, h⟩) else eo (X.reg 0)

theorem regG_fin (X : Zigzag L) (i : Fin (X.len + 1)) : regG eo X i.val = eo (X.reg i) := by
  simp [regG, i.isLt]

theorem singG_fin (X : Zigzag L) (j : Fin X.len) : singG eo X j.val = eo (X.sing j) := by
  simp [singG, j.isLt]

/-- **Slices of an encoded zigzag.** When the encoded legs apply, the slices of the encoding are
the encoded slices. -/
theorem slices_encZG {X : Zigzag L}
    (hf : ∀ j, o.fwd (em (X.fwd j)) (eo (X.reg j.castSucc)) = .ok (eo (X.sing j)))
    (hb : ∀ j, o.bwd (em (X.bwd j)) (eo (X.sing j)) = .ok (eo (X.reg j.succ))) :
    slicesAux o (eo (X.reg 0)) (encCsG em X) = .ok (ilv (regG eo X) (singG eo X) X.len) := by
  have e0 : regG eo X 0 = eo (X.reg 0) := by simp [regG]
  rw [← e0, ← encCsG_length em X]
  refine slicesAux_ilv o (regG eo X) (singG eo X) (encCsG em X) (fun j hj => ?_)
  have hj' : j < X.len := by simpa [encCsG_length] using hj
  let J : Fin X.len := ⟨j, hj'⟩
  rw [encCsG_getElem]
  refine ⟨?_, ?_⟩
  · have e1 : regG eo X j = eo (X.reg J.castSucc) := regG_fin eo X J.castSucc
    have e2 : singG eo X j = eo (X.sing J) := singG_fin eo X J
    rw [e1, e2]
    exact hf J
  · have e1 : regG eo X (j + 1) = eo (X.reg J.succ) := regG_fin eo X J.succ
    have e2 : singG eo X j = eo (X.sing J) := singG_fin eo X J
    rw [e1, e2]
    exact hb J

section Apply

variable [DecidableEq R]

theorem spliceFwd_encZMG (hid : o.idR = idR) (F : ZMap L) :
    spliceFwd o 0 (encZMG em idR F) (encCsG em F.dom) = .ok (encCsG em F.cod) := by
  have := spliceFwd_dense o (bodiesG em idR F) 0
  rw [bodiesG_source, bodiesG_target, hid] at this
  exact this

theorem spliceBwd_encZMG (hid : o.idR = idR) (F : ZMap L) :
    spliceBwd o 0 (encZMG em idR F) (encCsG em F.cod) = .ok (encCsG em F.dom) := by
  have := spliceBwd_dense o (bodiesG em idR F) 0
  rw [bodiesG_source, bodiesG_target, hid] at this
  exact this

/-- An encoded valid globular map applies forward to the encoded source. -/
theorem fwd_encZMG (hid : o.idR = idR) {F : ZMap L} (hF : F.OK) (hG : F.Globular) :
    (succOps o).fwd (encZMG em idR F) (encZG eo em F.dom) = .ok (encZG eo em F.cod) := by
  show (do let cs ← spliceFwd o 0 (encZMG em idR F) (encCsG em F.dom)
           pure ({ source := eo (F.dom.reg 0), cospans := cs } : DiagN D R)) = _
  rw [spliceFwd_encZMG em idR o hid, reg0_of_globularG hF hG]
  rfl

/-- An encoded valid globular map applies backward to the encoded target. -/
theorem bwd_encZMG (hid : o.idR = idR) {F : ZMap L} (hF : F.OK) (hG : F.Globular) :
    (succOps o).bwd (encZMG em idR F) (encZG eo em F.cod) = .ok (encZG eo em F.dom) := by
  show (do let cs ← spliceBwd o 0 (encZMG em idR F) (encCsG em F.cod)
           pure ({ source := eo (F.cod.reg 0), cospans := cs } : DiagN D R)) = _
  rw [spliceBwd_encZMG em idR o hid, ← reg0_of_globularG hF hG]
  rfl

end Apply

variable [Inhabited D] (dO : D → Option L.Obj) (dM : D → R → Option L.Mor)

/-- **Round trip for zigzags, one level up.** -/
theorem decZ_encZG {X : Zigzag L}
    (hf : ∀ j, o.fwd (em (X.fwd j)) (eo (X.reg j.castSucc)) = .ok (eo (X.sing j)))
    (hb : ∀ j, o.bwd (em (X.bwd j)) (eo (X.sing j)) = .ok (eo (X.reg j.succ)))
    (hr : ∀ i, dO (eo (X.reg i)) = some (X.reg i)) (hs : ∀ j, dO (eo (X.sing j)) = some (X.sing j))
    (hmf : ∀ j, dM (eo (X.reg j.castSucc)) (em (X.fwd j)) = some (X.fwd j))
    (hmb : ∀ j, dM (eo (X.reg j.succ)) (em (X.bwd j)) = some (X.bwd j)) :
    decZ o L dO dM (encZG eo em X) = some X := by
  refine decZ_eq o (L := L) (dO := dO) (dM := dM) (d := encZG eo em X) (slices_encZG em o eo hf hb)
    X (encCsG_length em X).symm (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [ilv_getD_even _ _ _ X.len i.val (by omega), regG_fin]
    exact hr i
  · rw [ilv_getD_odd _ _ _ X.len j.val j.isLt, singG_fin]
    exact hs j
  · rw [ilv_getD_even _ _ _ X.len j.val (by omega)]
    show dM (regG eo X j.val)
      ((encCsG em X)[j.val]'(by simp [encCsG_length])).fwd = some (X.fwd j)
    rw [encCsG_getElem, show regG eo X j.val = eo (X.reg j.castSucc) from regG_fin eo X j.castSucc]
    exact hmf j
  · rw [ilv_getD_even _ _ _ X.len (j.val + 1) (by omega)]
    show dM (regG eo X (j.val + 1))
      ((encCsG em X)[j.val]'(by simp [encCsG_length])).bwd = some (X.bwd j)
    rw [encCsG_getElem, show regG eo X (j.val + 1) = eo (X.reg j.succ) from regG_fin eo X j.succ]
    exact hmb j

/-- **Round trip for maps, one level up.** -/
theorem decZM_encZMG [DecidableEq R] (hid : o.idR = idR) {F : ZMap L} (hF : F.OK)
    (hG : F.Globular) {sl : List D}
    (hsl : slicesAux o (eo (F.dom.reg 0)) (encCsG em F.dom) = .ok sl)
    (hdom : decZ o L dO dM (encZG eo em F.dom) = some F.dom)
    (hcod : decZ o L dO dM (encZG eo em F.cod) = some F.cod)
    (hsc : ∀ j : Fin F.dom.len,
      dM (sl.getD (2 * j.val + 1) default) (em (F.singC j)) = some (F.singC j)) :
    decZM o L dO dM (encZG eo em F.dom) (encZMG em idR F) = some F := by
  have hbs : sparseToDense o.idR (encCsG em F.dom) (encZMG em idR F) = some (bodiesG em idR F) := by
    rw [hid]
    exact sparseToDense_denseToSparse idR (bodiesG_source em idR F) (bodiesG_rep em idR F)
  have hY : decZ o L dO dM (⟨eo (F.dom.reg 0), encCsG em F.cod⟩ : DiagN D R) = some F.cod := by
    rw [reg0_of_globularG hF hG]; exact hcod
  have hlen : ((bodiesG em idR F).flatMap ConeBody.source).length = F.dom.len ∧
      (bodiesG em idR F).length = F.cod.len :=
    ⟨by rw [bodiesG_source, encCsG_length], bodiesG_length em idR F⟩
  have hmap : bodiesMap 0 (bodiesG em idR F) = List.ofFn fun j => (F.sing j).val :=
    bodiesMap_eq_ofFn F.sing hF.mono (bodiesG em idR F) (bodiesG_widths em idR F)
  have hsm : (fun j : Fin F.dom.len =>
      Fin.cast hlen.2 (denseMap (bodiesG em idR F) (Fin.cast hlen.1.symm j))) = F.sing := by
    funext j
    ext
    simp only [Fin.val_cast, denseMap]
    simp [hmap]
  have hsc' : ∀ j : Fin F.dom.len, dM (sl.getD (2 * j.val + 1) default)
      (((bodiesG em idR F).flatMap ConeBody.sing).getD j.val o.idR) = some (F.singC j) := by
    intro j
    have hget : (List.ofFn fun j => em (F.singC j)).getD j.val o.idR = em (F.singC j) := by
      simp [List.getD_eq_getElem?_getD]
    rw [bodiesG_sing, hget]
    exact hsc j
  unfold decZM
  rw [hdom]
  simp only [encZG]
  rw [spliceFwd_encZMG em idR o hid, hsl, show sparseToDense o.idR (encCsG em F.dom)
    (encZMG em idR F) = _ from hbs]
  simp only
  rw [hY]
  simp only
  rw [dite_eq_left_of_eq_true (eq_true hlen)]
  simp only [bind, Option.bind]
  rw [optFn_eq_some.mpr hsc']
  simp only [pure, Option.some.injEq]
  rw [hsm, ← hF.reg_eq]
  have hC : (fun i => L.id (F.dom.reg (F.reg i))) = F.regC :=
    funext fun i => ((hG i).2).symm
  rw [hC]

end Lift

/-! ## The induction -/

section Spec

variable (sig : Signature)

/-- Encode a dense map of the label level. -/
def encM (n : Nat) : (LL sig n).Mor → Rew n := (encAll sig n).2

theorem encO_succ (n : Nat) (X : Zigzag (LL sig n)) :
    encO sig (n + 1) X = (encZG (encO sig n) (encM sig n) X : DiagN (Diag n) (Rew n)) := rfl

theorem encM_succ (n : Nat) (F : ZMap (LL sig n)) :
    encM sig (n + 1) F = (encZMG (encM sig n) (Rew.id n) F : List (Cone (Rew n))) := rfl

theorem ops_idR : ∀ n, (ops sig n).idR = Rew.id n
  | 0 => rfl
  | _ + 1 => rfl

/-- The round trip in dimension `n`: objects, maps out of the encoded source, and the encoded
maps applying forward and backward. -/
def EncSpec (n : Nat) : Prop :=
  (∀ X : (LL sig n).Obj, (LL sig n).ObjOK X → (labGlob sig n).GObj X →
      decD sig n (encO sig n X) = some X) ∧
  (∀ f : (LL sig n).Mor, (LL sig n).MorOK f → (labGlob sig n).GMor f →
      (labGlob sig n).GObj ((LL sig n).src f) → (labGlob sig n).GObj ((LL sig n).tgt f) →
      decR sig n (encO sig n ((LL sig n).src f)) (encM sig n f) = some f) ∧
  (∀ f : (LL sig n).Mor, (LL sig n).MorOK f → (labGlob sig n).GMor f →
      (ops sig n).fwd (encM sig n f) (encO sig n ((LL sig n).src f)) =
        .ok (encO sig n ((LL sig n).tgt f))) ∧
  (∀ f : (LL sig n).Mor, (LL sig n).MorOK f → (labGlob sig n).GMor f →
      (ops sig n).bwd (encM sig n f) (encO sig n ((LL sig n).tgt f)) =
        .ok (encO sig n ((LL sig n).src f)))

variable {sig}

/-- The slices of an encoded globular zigzag, from the round trip one level down. -/
theorem slices_encO {n : Nat} (ih : EncSpec sig n) {X : Zigzag (LL sig n)} (hX : X.OK)
    (hG : (labGlob sig (n + 1)).GObj X) :
    slicesAux (ops sig n) (encO sig n (X.reg 0)) (encCsG (encM sig n) X) =
      .ok (ilv (regG (encO sig n) X) (singG (encO sig n) X) X.len) := by
  obtain ⟨-, -, iF, iB⟩ := ih
  refine slices_encZG (encM sig n) (ops sig n) (encO sig n) (fun j => ?_) (fun j => ?_)
  · have := iF (X.fwd j) (hX.fwd_ok j) (hG.2 j).2.1
    rwa [hX.fwd_src, hX.fwd_tgt] at this
  · have := iB (X.bwd j) (hX.bwd_ok j) (hG.2 j).2.2
    rwa [hX.bwd_src, hX.bwd_tgt] at this

/-- **The encoder inverts decoding on valid globular data**, in every dimension. -/
theorem encAll_spec (hL : LabelLawful sig) : ∀ n, EncSpec sig n
  | 0 => ⟨fun _ _ _ => rfl, fun f hf _ _ _ => dec0M_enc0 (sig := sig) hf,
      fun f _ _ => fwd_enc0 (sig := sig) f, fun f _ _ => bwd_enc0 (sig := sig) f⟩
  | n + 1 => by
    have ih := encAll_spec hL n
    have iO := ih.1
    have iM := ih.2.1
    have hLL : Lawful (LL sig n) := (lawful_labLevel hL).iter n
    let _ := instInhabitedDiag n
    have hobj : ∀ X : Zigzag (LL sig n), X.OK → (labGlob sig (n + 1)).GObj X →
        decD sig (n + 1) (encO sig (n + 1) X) = some X := by
      intro X hX hG
      obtain ⟨hGr, hGs⟩ := hG
      refine decZ_encZG (encM sig n) (ops sig n) (encO sig n) (dec sig n).1 (dec sig n).2
        (fun j => ?_) (fun j => ?_) (fun i => iO _ (hX.reg_ok i) (hGr i))
        (fun j => iO _ (hX.sing_ok j) (hGs j).1) (fun j => ?_) (fun j => ?_)
      · have := ih.2.2.1 (X.fwd j) (hX.fwd_ok j) (hGs j).2.1
        rwa [hX.fwd_src, hX.fwd_tgt] at this
      · have := ih.2.2.2 (X.bwd j) (hX.bwd_ok j) (hGs j).2.2
        rwa [hX.bwd_src, hX.bwd_tgt] at this
      · have := iM (X.fwd j) (hX.fwd_ok j) (hGs j).2.1 (by rw [hX.fwd_src]; exact hGr _)
          (by rw [hX.fwd_tgt]; exact (hGs j).1)
        rwa [hX.fwd_src] at this
      · have := iM (X.bwd j) (hX.bwd_ok j) (hGs j).2.2 (by rw [hX.bwd_src]; exact hGr _)
          (by rw [hX.bwd_tgt]; exact (hGs j).1)
        rwa [hX.bwd_src] at this
    refine ⟨hobj, fun F hF hG hGd hGc => ?_, fun F hF hG => ?_, fun F hF hG => ?_⟩
    · have hGl : F.Globular := (regC_id_iff_globular hLL hF).mp hG.1
      refine decZM_encZMG (encM sig n) (Rew.id n) (ops sig n) (encO sig n) (dec sig n).1
        (dec sig n).2 (ops_idR sig n) hF hGl (slices_encO ih hF.dom_ok hGd)
        (hobj _ hF.dom_ok hGd) (hobj _ hF.cod_ok hGc) (fun j => ?_)
      rw [ilv_getD_odd _ _ _ _ _ j.isLt, singG_fin, ← hF.singC_src j]
      exact iM (F.singC j) (hF.singC_ok j) (hG.2 j) (by rw [hF.singC_src]; exact (hGd.2 j).1)
        (by rw [hF.singC_tgt]; exact (hGc.2 _).1)
    · exact fwd_encZMG (encM sig n) (Rew.id n) (ops sig n) (encO sig n) (ops_idR sig n) hF
        ((regC_id_iff_globular hLL hF).mp hG.1)
    · exact bwd_encZMG (encM sig n) (Rew.id n) (ops sig n) (encO sig n) (ops_idR sig n) hF
        ((regC_id_iff_globular hLL hF).mp hG.1)

/-- **Decoded codes are globular**, in every dimension: decoded maps have identity regular
components. -/
theorem glob_of_dec (hL : LabelLawful sig) : ∀ n,
    (∀ d X, decD sig n d = some X → (labGlob sig n).GObj X) ∧
    (∀ d r F, decR sig n d r = some F → (labGlob sig n).GMor F)
  | 0 => ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  | n + 1 => by
    obtain ⟨iO, iM⟩ := glob_of_dec hL n
    let _ := instInhabitedDiag n
    refine ⟨fun d X h => ?_, fun d r F h => ?_⟩
    · obtain ⟨sl, -, hk, hr, hs, hf, hb⟩ := decZ_some (o := ops sig n) (L := LL sig n)
        (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) h
      exact ⟨fun i => iO _ _ (hr i), fun j => ⟨iO _ _ (hs j), iM _ _ _ (hf j), iM _ _ _ (hb j)⟩⟩
    · obtain ⟨_, _, _, -, -, -, -, -, -, -, hsc, hC⟩ := decZM_some (o := ops sig n)
        (L := LL sig n) (dO := (dec sig n).1) (dM := (dec sig n).2)
        (d := (show DiagN (Diag n) (Rew n) from d)) (cones := (show List (Cone (Rew n)) from r)) h
      refine ⟨fun i => ?_, fun j => iM _ _ _ (hsc j)⟩
      rw [hC i, ((lawful_labLevel hL).iter n).src_id]

end Spec

/-! ## Consequences -/

section Use

variable {sig : Signature}

/-- **Round trip for diagrams.** -/
theorem decD_encO (hL : LabelLawful sig) {n : Nat} {X : (LL sig n).Obj} (hX : (LL sig n).ObjOK X)
    (hG : (labGlob sig n).GObj X) : decD sig n (encO sig n X) = some X :=
  (encAll_spec hL n).1 X hX hG

/-- **Round trip for maps**, out of the encoded source. -/
theorem decR_encM (hL : LabelLawful sig) {n : Nat} {f : (LL sig n).Mor} (hf : (LL sig n).MorOK f)
    (hG : (labGlob sig n).GMor f) (hs : (labGlob sig n).GObj ((LL sig n).src f))
    (ht : (labGlob sig n).GObj ((LL sig n).tgt f)) :
    decR sig n (encO sig n ((LL sig n).src f)) (encM sig n f) = some f :=
  (encAll_spec hL n).2.1 f hf hG hs ht

theorem fwd_encM (hL : LabelLawful sig) {n : Nat} {f : (LL sig n).Mor} (hf : (LL sig n).MorOK f)
    (hG : (labGlob sig n).GMor f) :
    (ops sig n).fwd (encM sig n f) (encO sig n ((LL sig n).src f)) =
      .ok (encO sig n ((LL sig n).tgt f)) :=
  (encAll_spec hL n).2.2.1 f hf hG

theorem bwd_encM (hL : LabelLawful sig) {n : Nat} {f : (LL sig n).Mor} (hf : (LL sig n).MorOK f)
    (hG : (labGlob sig n).GMor f) :
    (ops sig n).bwd (encM sig n f) (encO sig n ((LL sig n).tgt f)) =
      .ok (encO sig n ((LL sig n).src f)) :=
  (encAll_spec hL n).2.2.2 f hf hG

theorem glob_of_decD (hL : LabelLawful sig) {n : Nat} {d : Diag n} {X : (LL sig n).Obj}
    (h : decD sig n d = some X) : (labGlob sig n).GObj X :=
  (glob_of_dec hL n).1 d X h

/-- **The encoded normal form of a decoded valid code decodes to the normal form.** -/
theorem decD_encO_nf (hL : LabelLawful sig) {n : Nat} {d : Diag n} {X : (LL sig n).Obj}
    (h : decD sig n d = some X) (hX : (LL sig n).ObjOK X) :
    decD sig n (encO sig n (nf sig n X)) = some (nf sig n X) :=
  decD_encO hL (nf_objOK hL hX) (nf_glob hL hX (glob_of_decD hL h))

theorem decD_of_decV? {n : Nat} {d : Diag (n + 1)} {X : VDiag (labLevel sig) n}
    (h : decV? sig n d = some X) : decD sig (n + 1) d = some X.1 := by
  unfold decV? at h
  split at h
  · rename_i Y hY
    split at h
    · cases h; exact hY
    · cases h
  · cases h

/-- N4's normal form is idempotent, every dimension. -/
theorem nfF_nfF (hL : LabelLawful sig) {n : Nat} (X : VDiag (labLevel sig) n) :
    nfF sig (n + 1) (nfF sig (n + 1) X.1) = nfF sig (n + 1) X.1 := by
  have hLL := lawful_labLevel hL
  have e := Step.nfZ_eq hLL (step_nf hLL X)
  rw [nfZ_eq_nfF hL, nfZ_eq_nfF hL] at e
  calc nfF sig (n + 1) (nfF sig (n + 1) X.1) = nfF sig (n + 1) (nfV hLL X).1 := by
        rw [← nfZ_eq_nfF hL X]; rfl
    _ = nfF sig (n + 1) X.1 := e

/-- **`normalize internal` is complete.** For every code that decodes to a valid dense diagram,
`nfCode?` returns a code whose certificate `normalB ∧ equivB` evaluates to `true`: it is
`Normal internal` and `Equiv internal` to the given code. -/
theorem nfCode?_spec {P : CheckedPres} (hL : LabelLawful P.sig) {n : Nat} {d : Diag (n + 1)}
    {X : VDiag (labLevel P.sig) n} (h : decV? P.sig n d = some X) :
    ∃ e, nfCode? P.sig (n + 1) d = some e ∧ normalB P.sig n e = true ∧
      equivB P.sig n d e = true ∧ CodeEquiv P (n + 1) d e ∧ CodeNormal P (n + 1) e := by
  have hd := decD_of_decV? h
  let N := nfF P.sig (n + 1) X.1
  have hNnf : N = nf P.sig (n + 1) X.1 := congrFun (nfF_eq P.sig (n + 1)) _
  have hN : decD P.sig (n + 1) (encO P.sig (n + 1) N) = some N := by
    rw [hNnf]; exact decD_encO_nf hL hd X.2
  have hNok : (LL P.sig (n + 1)).ObjOK N := by rw [hNnf]; exact nf_objOK hL X.2
  have hidem : nfF P.sig (n + 1) N = N := nfF_nfF hL X
  have vX : validB P.sig n X.1 = true := by
    simp only [validB, decide_eq_true_eq]; exact X.2
  have vN : validB P.sig n N = true := by
    simp only [validB, decide_eq_true_eq]; exact hNok
  have hnorm : normalB P.sig n (encO P.sig (n + 1) N) = true := by
    unfold normalB
    rw [decDF_eq, hN]
    simp only [vN, Bool.true_and]
    exact (eqO_iff _ _).2 hidem
  have heqv : equivB P.sig n d (encO P.sig (n + 1) N) = true := by
    unfold equivB
    rw [decDF_eq, hN, hd]
    simp only [vX, vN, Bool.true_and]
    exact (eqO_iff _ _).2 hidem.symm
  refine ⟨encO P.sig (n + 1) N, ?_, hnorm, heqv, equivB_sound hL heqv, normalB_sound hL hnorm⟩
  unfold nfCode?
  rw [decDF_eq, hd]
  rfl

/-! ## A certificate by one normalisation -/

/-- The code decodes to a valid dense diagram. -/
def validCodeB (sig : Signature) (n : Nat) (d : Diag (n + 1)) : Bool :=
  match decDF sig (n + 1) d with
  | some X => validB sig n X
  | none => false

/-- **The certificate of `normalize internal`, by one normalisation.** If `d` decodes to a
valid dense diagram and its encoded normal form is `e`, then `e` is `Equiv internal` to `d` and
`Normal internal`.  The kernel evaluates the decoder and the normaliser once, on `d`. -/
theorem of_nfCode? {P : CheckedPres} (hL : labelLawful? P.sig = true) {n : Nat}
    {d e : Diag (n + 1)} (hv : validCodeB P.sig n d = true)
    (hc : nfCode? P.sig (n + 1) d = some e) :
    CodeEquiv P (n + 1) d e ∧ CodeNormal P (n + 1) e := by
  unfold validCodeB at hv
  split at hv
  · rename_i X hX
    obtain ⟨hXok, hdv⟩ := decV?_of hX hv
    obtain ⟨e', he', -, -, hE, hN⟩ := nfCode?_spec (labelLawful?_sound hL) hdv
    rw [he'] at hc
    obtain rfl := Option.some.inj hc
    exact ⟨hE, hN⟩
  · cases hv

end Use

end Diagram.Internal
