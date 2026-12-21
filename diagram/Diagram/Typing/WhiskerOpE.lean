module

public import Diagram.Typing.IdEmb
public import Diagram.Typing.WhiskerOpL

/-!
# Diagram.Typing.WhiskerOpE — the parts of whiskering over any level

The parts of right and left whiskering (`partR_X`, `partR_W`, `partL_X`, `partL_W`) over the
base level use the full windows `full lo hi`. Over any level with identity embeddings `ι`
(`IdEmbOK`), the same parts work with the full windows `fullE ι` (`partRE_X`, `partRE_W`,
`partLE_X`, `partLE_W`), and they cover every point (`coverRE`, `coverLE`). This is what
whiskering along the `m`-boundary needs, over the level `LL m`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

variable {B : Level} {O : NbOps B} {P : PtOps B} {ι : B.Obj → Emb}
  (hN : NbBnd O P) (hI : IdEmbOK O P ι) (hP : PtBnd P) (hB : PbBnd O P) (hL : Lawful B)

include hN hI hP hB hL in
/-- **The part `X`** of `zappend X W`: the heights of `X`. -/
theorem partRE_X (W : Zigzag B) :
    PartOK O.zz P.zz (opR W) (opId _) (fun X => fullE ι (zappend X W) 0 X.len)
      (VOR W) (VMR W) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X hX := goodZ_fullE hN hI hL hX.2.1 (Nat.zero_le _) (Nat.le_add_right _ _)
  res X hX := restrict_fullE_eq hN hI hL hX.2.1 (Nat.zero_le _) (Nat.le_add_right _ _) rfl
    (fun i h hx => by simp only [Nat.zero_add]; exact zappend_regL X W i h)
    (fun j h hx => by simp only [Nat.zero_add]; exact zappend_singL X W j h)
  pb f hf := by
    obtain ⟨hfo, hfw, ⟨hdo, -, -⟩, ⟨hco, -, -⟩, hrc⟩ := hf
    refine pb_fullE_eq hN hI hP hB hL hfw (Nat.zero_le _) (Nat.le_add_right _ _) (fun h => ?_) (fun h => ?_)
      ?_ ?_ hfo.reg_eq (fun j hj hp => ?_) (fun k hk hk' => ?_)
    · simp [zmapR, regDual]
    · exact zmapR_reg_cod f hfo W
    · exact restrict_fullE_eq hN hI hL hfw.dom_ok (Nat.zero_le _) (Nat.le_add_right _ _) rfl
        (fun i h hx => by simp only [Nat.zero_add]; exact zappend_regL _ W i h)
        (fun j h hx => by simp only [Nat.zero_add]; exact zappend_singL _ W j h)
    · exact restrict_fullE_eq hN hI hL hfw.cod_ok (Nat.zero_le _) (Nat.le_add_right _ _) rfl
        (fun i h hx => by simp only [Nat.zero_add]; exact zappend_regL _ W i h)
        (fun j h hx => by simp only [Nat.zero_add]; exact zappend_singL _ W j h)
    · simp only [Nat.zero_add]
      change j < f.dom.len at hj
      refine ⟨extSing_lo f W.len j hj, ?_⟩
      show (zmapR f W).singC ⟨j, by omega⟩ = f.singC ⟨j, hj⟩
      simp only [zmapR, hj, ↓reduceDIte]
    · simp only [Nat.zero_add]
      change k < f.cod.len + 1 at hk
      have hk'' : k < f.cod.len + W.len + 1 := by omega
      show (zmapR f W).regC ⟨k, hk''⟩ = f.regC ⟨k, hk⟩
      rw [show f.regC ⟨k, hk⟩ = B.id (f.dom.reg (f.reg ⟨k, hk⟩)) from hrc _]
      have e1 := zmapR_reg_lo f hfo W k (by omega)
      have hle : (f.reg ⟨k, hk⟩).val < f.dom.len + 1 := (f.reg _).isLt
      have e2 : (zmapR f W).reg ⟨k, hk''⟩ = ⟨(f.reg ⟨k, hk⟩).val, by
        simp [zmapR, zappend]; omega⟩ := Fin.ext e1
      show B.id ((zappend f.dom W).reg ((zmapR f W).reg ⟨k, hk''⟩)) = _
      rw [e2]
      exact congrArg B.id (zappend_regL f.dom W _ hle)
  down X hX c p hp hle := down_fullE hN hI hL hX.2.1 (Nat.zero_le _) (Nat.le_add_right _ _) c p hp hle

include hN hI hL in
theorem restrictE_W {X : Zigzag B} (W : Zigzag B) (hX : VOR W X) :
    restrictZ O (zappend X W) (fullE ι (zappend X W) X.len (X.len + W.len)) = some W :=
  restrict_fullE_eq hN hI hL hX.2.1 (Nat.le_add_right _ _) (Nat.le_refl _) (by omega)
    (fun i h _ => zappend_regR X W hX.2.2 i h)
    (fun j h _ => zappend_singR X W j h)

include hN hI hP hB hL in
/-- **The part `W`** of `zappend X W`: the heights of `W`, restricting to `W` with identity
maps. -/
theorem partRE_W (W : Zigzag B) :
    PartOK O.zz P.zz (opR W) (opConst W)
      (fun X => fullE ι (zappend X W) X.len (X.len + W.len)) (VOR W) (VMR W) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X hX := goodZ_fullE hN hI hL hX.2.1 (Nat.le_add_right _ _) (Nat.le_refl _)
  res X hX := restrictE_W hN hI hL W hX
  pb f hf := by
    obtain ⟨hfo, hfw, hdV, hcV, hrc⟩ := hf
    refine pb_fullE_eq hN hI hP hB hL hfw (Nat.le_add_right _ _) (Nat.le_refl _) (fun h => ?_) (fun h => ?_)
      (restrictE_W hN hI hL W hdV) (restrictE_W hN hI hL W hcV) (by simp [opConst, ZMap.id, regDual_id])
      (fun j hj hp => ?_) (fun k hk hk' => ?_)
    · exact zmapR_reg_cod f hfo W
    · exact zmapR_reg_hi f W W.len (Nat.le_refl _)
    · change j < W.len at hj
      refine ⟨extSing_hi f W.len j hj, ?_⟩
      show (zmapR f W).singC ⟨f.dom.len + j, hp⟩ = B.id (W.sing ⟨j, hj⟩)
      simp only [zmapR, show ¬ (f.dom.len + j < f.dom.len) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]
    · change k < W.len + 1 at hk
      have e1 := zmapR_reg_hi f W k (by omega)
      have e2 : (zmapR f W).reg ⟨f.cod.len + k, hk'⟩ = ⟨f.dom.len + k, by
        simp [zmapR, zappend]; omega⟩ := Fin.ext e1
      show B.id ((zappend f.dom W).reg ((zmapR f W).reg ⟨f.cod.len + k, hk'⟩)) =
        B.id (W.reg ⟨k, hk⟩)
      rw [e2]
      exact congrArg B.id (zappend_regR f.dom W hdV.2.2 k hk)
  down X hX c p hp hle := down_fullE hN hI hL hX.2.1 (Nat.le_add_right _ _) (Nat.le_refl _) c p hp hle

include hN hI hL in
theorem restrictE_XL {X : Zigzag B} (W : Zigzag B) (hX : VOL W X) :
    restrictZ O (zappend W X) (fullE ι (zappend W X) W.len (W.len + X.len)) = some X :=
  restrict_fullE_eq hN hI hL hX.2.1 (Nat.le_add_right _ _) (Nat.le_refl _) (by omega)
    (fun i h _ => zappend_regR W X hX.2.2 i h)
    (fun j h _ => zappend_singR W X j h)

include hN hI hL in
include hN hI hL in
theorem restrictE_WL {X : Zigzag B} (W : Zigzag B) (hX : VOL W X) :
    restrictZ O (zappend W X) (fullE ι (zappend W X) 0 W.len) = some W :=
  restrict_fullE_eq hN hI hL hX.2.1 (Nat.zero_le _) (Nat.le_add_right _ _) rfl
    (fun i h hx => by simp only [Nat.zero_add]; exact zappend_regL W X i h)
    (fun j h hx => by simp only [Nat.zero_add]; exact zappend_singL W X j h)

include hN hI hP hB hL in
/-- **The part `X`** of `zappend W X`: the heights of `X`. -/
theorem partLE_X (W : Zigzag B) :
    PartOK O.zz P.zz (opL W) (opId _)
      (fun X => fullE ι (zappend W X) W.len (W.len + X.len)) (VOL W) (VML W) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X hX := goodZ_fullE hN hI hL hX.2.1 (Nat.le_add_right _ _) (Nat.le_refl _)
  res X hX := restrictE_XL hN hI hL W hX
  pb f hf := by
    obtain ⟨hfo, hfw, hdV, hcV, hrc⟩ := hf
    refine pb_fullE_eq hN hI hP hB hL hfw (Nat.le_add_right _ _) (Nat.le_refl _) (fun h => ?_) (fun h => ?_)
      (restrictE_XL hN hI hL W hdV) (restrictE_XL hN hI hL W hcV) hfo.reg_eq (fun j hj hp => ?_) (fun k hk hk' => ?_)
    · exact zmapL_reg_lo f W W.len le_rfl
    · exact zmapL_reg_cod f hfo W
    · change j < f.dom.len at hj
      refine ⟨extSingL_hi f W.len j hj, ?_⟩
      show (zmapL f W).singC ⟨W.len + j, hp⟩ = f.singC ⟨j, hj⟩
      simp only [zmapL, show ¬ (W.len + j < W.len) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]
    · change k < f.cod.len + 1 at hk
      show (zmapL f W).regC ⟨W.len + k, hk'⟩ = f.regC ⟨k, hk⟩
      rw [show f.regC ⟨k, hk⟩ = B.id (f.dom.reg (f.reg ⟨k, hk⟩)) from hrc _]
      have e1 := zmapL_reg_hi f hfo W k (by omega)
      have hle : (f.reg ⟨k, hk⟩).val < f.dom.len + 1 := (f.reg _).isLt
      have e2 : (zmapL f W).reg ⟨W.len + k, hk'⟩ = ⟨W.len + (f.reg ⟨k, hk⟩).val, by
        simp [zmapL, zappend]; omega⟩ := Fin.ext e1
      show B.id ((zappend W f.dom).reg ((zmapL f W).reg ⟨W.len + k, hk'⟩)) = _
      rw [e2]
      exact congrArg B.id (zappend_regR W f.dom hdV.2.2 _ hle)
  down X hX c p hp hle := down_fullE hN hI hL hX.2.1 (Nat.le_add_right _ _) (Nat.le_refl _) c p hp hle

include hN hI hP hB hL in
/-- **The part `W`** of `zappend W X`: the heights of `W`, restricting to `W` with identity
maps. -/
theorem partLE_W (W : Zigzag B) :
    PartOK O.zz P.zz (opL W) (opConst W)
      (fun X => fullE ι (zappend W X) 0 W.len) (VOL W) (VML W) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X hX := goodZ_fullE hN hI hL hX.2.1 (Nat.zero_le _) (Nat.le_add_right _ _)
  res X hX := restrictE_WL hN hI hL W hX
  pb f hf := by
    obtain ⟨hfo, hfw, hdV, hcV, hrc⟩ := hf
    refine pb_fullE_eq hN hI hP hB hL hfw (Nat.zero_le _) (Nat.le_add_right _ _) (fun h => ?_) (fun h => ?_)
      (restrictE_WL hN hI hL W hdV) (restrictE_WL hN hI hL W hcV) (by simp [opConst, ZMap.id, regDual_id])
      (fun j hj hp => ?_) (fun k hk hk' => ?_)
    · exact zmapL_reg_lo f W 0 (Nat.zero_le _)
    · exact zmapL_reg_lo f W W.len le_rfl
    · simp only [Nat.zero_add]
      change j < W.len at hj
      refine ⟨extSingL_lo f W.len j hj, ?_⟩
      show (zmapL f W).singC ⟨j, by omega⟩ = B.id (W.sing ⟨j, hj⟩)
      simp only [zmapL, hj, ↓reduceDIte]
    · simp only [Nat.zero_add]
      change k < W.len + 1 at hk
      have e1 := zmapL_reg_lo f W k (by omega)
      have e2 : (zmapL f W).reg ⟨k, by omega⟩ = ⟨k, by simp [zmapL, zappend]; omega⟩ :=
        Fin.ext e1
      show B.id ((zappend W f.dom).reg ((zmapL f W).reg ⟨k, _⟩)) = B.id (W.reg ⟨k, hk⟩)
      rw [e2]
      exact congrArg B.id (zappend_regL W f.dom k hk)
  down X hX c p hp hle := down_fullE hN hI hL hX.2.1 (Nat.zero_le _) (Nat.le_add_right _ _) c p hp hle


section Cover

variable (hI : IdEmbOK O P ι)
include hI

/-- A cover of a whiskered zigzag by two full windows, split at height `k`. -/
theorem cover_split {Z : Zigzag B} (hZ : Z.OK) {k : Nat} (hk : k ≤ Z.len) (p : List Height)
    (hp : P.zz.le Z p p) :
    ∃ b : Bool, inImg p (if b then fullE ι Z 0 k else fullE ι Z k Z.len) := by
  match p, hp with
  | .regular i :: q, hp =>
    obtain ⟨-, hi, hq⟩ := hp
    have hin := hI.all _ (hZ.reg_ok _) q hq
    by_cases hx : i ≤ k
    · exact ⟨true, (inImg_fullE_reg (Nat.zero_le _) hk _ _).2 ⟨Nat.zero_le _, hx, hi, hin⟩⟩
    · exact ⟨false, (inImg_fullE_reg hk le_rfl _ _).2 ⟨by omega, by omega, hi, hin⟩⟩
  | .singular j :: q, hp =>
    obtain ⟨-, hj, hq⟩ := hp
    have hin := hI.all _ (hZ.sing_ok _) q hq
    by_cases hx : j < k
    · exact ⟨true, (inImg_fullE_sing (Nat.zero_le _) hk _ _).2 ⟨Nat.zero_le _, hx, hj, hin⟩⟩
    · exact ⟨false, (inImg_fullE_sing hk le_rfl _ _).2 ⟨by omega, hj, hj, hin⟩⟩
  | [], hp => exact hp.elim

/-- The two parts of right whiskering cover every point. -/
theorem coverRE (W : Zigzag B) {X : Zigzag B} (hX : VOR W X) (p : List Height)
    (hp : P.zz.le (zappend X W) p p) :
    ∃ b : Bool, inImg p (if b then fullE ι (zappend X W) 0 X.len
      else fullE ι (zappend X W) X.len (X.len + W.len)) :=
  cover_split hI hX.2.1 (k := X.len) (Nat.le_add_right _ _) p hp

/-- The two parts of left whiskering cover every point. -/
theorem coverLE (W : Zigzag B) {X : Zigzag B} (hX : VOL W X) (p : List Height)
    (hp : P.zz.le (zappend W X) p p) :
    ∃ b : Bool, inImg p (if b then fullE ι (zappend W X) W.len (W.len + X.len)
      else fullE ι (zappend W X) 0 W.len) := by
  obtain ⟨b, hb⟩ := cover_split hI hX.2.1 (k := W.len) (Nat.le_add_right _ _) p hp
  exact ⟨!b, by cases b <;> exact hb⟩

end Cover

end Diagram.Typing
