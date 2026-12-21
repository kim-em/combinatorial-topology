module

public import Diagram.Typing.Window
public import Diagram.Typing.Formation

/-!
# Diagram.Typing.WhiskerOp — whiskering at the first level, and its two parts

Right whiskering by a 1-diagram `W` appends `W` to a 1-diagram (`zappend X W`), and extends a
map by the identity on `W` (`zmapR`). It has two parts, both full windows (`Window`): the
heights of `X`, restricting to `X`, and the heights of `W`, restricting to `W` with identity
maps (`partR_X`, `partR_W`). Together they cover every point (`coverR`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

variable {B : Level}

/-- The singular map of `f`, extended by the identity on `w` further heights. -/
def extSing (f : ZMap B) (w : Nat) (j : Fin (f.dom.len + w)) : Fin (f.cod.len + w) :=
  if h : j.val < f.dom.len then ⟨(f.sing ⟨j, h⟩).val, by have := (f.sing ⟨j, h⟩).isLt; omega⟩
  else ⟨j.val - f.dom.len + f.cod.len, by omega⟩

theorem extSing_lo (f : ZMap B) (w : Nat) (j : Nat) (h : j < f.dom.len) :
    (extSing f w ⟨j, by omega⟩).val = (f.sing ⟨j, h⟩).val := by
  simp [extSing, h]

theorem extSing_hi (f : ZMap B) (w : Nat) (j : Nat) (h : j < w) :
    (extSing f w ⟨f.dom.len + j, by omega⟩).val = f.cod.len + j := by
  simp only [extSing, show ¬ (f.dom.len + j < f.dom.len) by omega, ↓reduceDIte]; omega

theorem countP_ofFn_map {n m : Nat} (g : Fin n → Fin m) (p : Fin m → Bool) :
    (List.ofFn g).countP p = (List.ofFn (fun j : Fin n => j)).countP (fun j => p (g j)) := by
  rw [show List.ofFn g = (List.ofFn (fun j : Fin n => j)).map g by simp [List.map_ofFn]; rfl,
    List.countP_map]; rfl

theorem regDual_extSing_lo (f : ZMap B) (w : Nat) (k : Nat) (hk : k ≤ f.cod.len) :
    (regDual (extSing f w) ⟨k, by omega⟩).val = (regDual f.sing ⟨k, by omega⟩).val := by
  simp only [regDual]
  rw [List.ofFn_add, List.countP_append]
  have h2 : (List.ofFn fun j : Fin w => extSing f w (Fin.natAdd f.dom.len j)).countP
      (fun j => decide (j.val < k)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    simp only [Fin.natAdd, decide_eq_true_eq]
    rw [extSing_hi f w j j.isLt]; omega
  rw [h2, Nat.add_zero, countP_ofFn_map, countP_ofFn_map (f.sing)]
  congr 1
  funext j
  simp only [Fin.castLE, decide_eq_decide]
  rw [extSing_lo f w j j.isLt]

theorem regDual_extSing_hi (f : ZMap B) (w : Nat) (k : Nat) (hk : k ≤ w) :
    (regDual (extSing f w) ⟨f.cod.len + k, by omega⟩).val = f.dom.len + k := by
  simp only [regDual]
  rw [List.ofFn_add, List.countP_append]
  have h1 : (List.ofFn fun j : Fin f.dom.len => extSing f w (j.castLE (Nat.le_add_right _ _))).countP
      (fun j => decide (j.val < f.cod.len + k)) = f.dom.len := by
    rw [List.countP_eq_length.mpr, List.length_ofFn]
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    simp only [Fin.castLE, decide_eq_true_eq]
    rw [extSing_lo f w j j.isLt]
    have := (f.sing j).isLt; omega
  rw [h1, countP_ofFn_map]
  have : (List.ofFn fun j : Fin w => j).countP
      (fun j => decide ((extSing f w (Fin.natAdd f.dom.len j)).val < f.cod.len + k)) =
      (List.ofFn fun j : Fin w => j).countP (fun j => decide (j.val < k)) := by
    congr 1; funext j
    simp only [Fin.natAdd, decide_eq_decide]
    rw [extSing_hi f w j j.isLt]
    omega
  rw [this, countP_lt_ofFn_id]
  omega

/-- A map extended by the identity on `W`. -/
def zmapR (f : ZMap B) (W : Zigzag B) : ZMap B where
  dom := zappend f.dom W
  cod := zappend f.cod W
  sing := extSing f W.len
  reg := regDual (extSing f W.len)
  singC j := if h : j.val < f.dom.len then f.singC ⟨j, h⟩
    else B.id (W.sing ⟨j - f.dom.len, by have := j.isLt; simp [zappend] at this; omega⟩)
  regC i := B.id ((zappend f.dom W).reg (regDual (extSing f W.len) i))

/-- Right whiskering by `W` at the first level. -/
def opR (W : Zigzag B) : LOp B.zz := ⟨fun X => zappend X W, fun f => zmapR f W⟩

/-- The identity operation. -/
def opId (L : Level) : LOp L := ⟨fun X => X, fun f => f⟩

/-- The constant operation at `W`. -/
def opConst (W : Zigzag B) : LOp B.zz := ⟨fun _ => W, fun _ => ZMap.id W⟩

/-- Side conditions on objects: valid, valid when whiskered, and glued to `W`. -/
def VOR (W : Zigzag B) (X : Zigzag B) : Prop :=
  X.OK ∧ (zappend X W).OK ∧ X.reg (Fin.last _) = W.reg 0

/-- Side conditions on maps: valid, valid when whiskered, with identity regular components. -/
def VMR (W : Zigzag B) (f : ZMap B) : Prop :=
  f.OK ∧ (zmapR f W).OK ∧ VOR W f.dom ∧ VOR W f.cod ∧ ∀ i, f.regC i = B.id (f.dom.reg (f.reg i))

theorem zmapR_reg_lo (f : ZMap B) (hf : f.OK) (W : Zigzag B) (k : Nat) (hk : k ≤ f.cod.len) :
    ((zmapR f W).reg ⟨k, by simp [zmapR, zappend]; omega⟩).val = (f.reg ⟨k, by omega⟩).val := by
  show (regDual (extSing f W.len) ⟨k, _⟩).val = _
  rw [regDual_extSing_lo f W.len k hk, hf.reg_eq]

theorem zmapR_reg_hi (f : ZMap B) (W : Zigzag B) (k : Nat) (hk : k ≤ W.len) :
    ((zmapR f W).reg ⟨f.cod.len + k, by simp [zmapR, zappend]; omega⟩).val = f.dom.len + k :=
  regDual_extSing_hi f W.len k hk

theorem zmapR_reg_cod (f : ZMap B) (hf : f.OK) (W : Zigzag B) :
    ((zmapR f W).reg ⟨f.cod.len, by simp [zmapR, zappend]; omega⟩).val = f.dom.len := by
  rw [zmapR_reg_lo f hf W _ le_rfl]
  have := regDual_last f.sing
  rw [← hf.reg_eq] at this
  exact congrArg Fin.val this

/-- **The part `X`** of `zappend X W`: the heights of `X`. -/
theorem partR_X (W : Zigzag B) :
    PartOK (NbOps.base B).zz (PtOps.base B).zz (opR W) (opId _) (fun X => full 0 X.len)
      (VOR W) (VMR W) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X _ := goodZ_full (X := zappend X W) (Nat.zero_le _) (Nat.le_add_right _ _)
  res X hX := restrict_full_eq hX.2.1 (Nat.zero_le _) (Nat.le_add_right _ _) rfl
    (fun i h hx => by simp only [Nat.zero_add]; exact zappend_regL X W i h)
    (fun j h hx => by simp only [Nat.zero_add]; exact zappend_singL X W j h)
  pb f hf := by
    obtain ⟨hfo, hfw, ⟨hdo, -, -⟩, ⟨hco, -, -⟩, hrc⟩ := hf
    refine pb_full_eq hfw (Nat.zero_le _) (Nat.le_add_right _ _) (fun h => ?_) (fun h => ?_)
      ?_ ?_ hfo.reg_eq (fun j hj hp => ?_) (fun k hk hk' => ?_)
    · simp [zmapR, regDual]
    · exact zmapR_reg_cod f hfo W
    · exact restrict_full_eq hfw.dom_ok (Nat.zero_le _) (Nat.le_add_right _ _) rfl
        (fun i h hx => by simp only [Nat.zero_add]; exact zappend_regL _ W i h)
        (fun j h hx => by simp only [Nat.zero_add]; exact zappend_singL _ W j h)
    · exact restrict_full_eq hfw.cod_ok (Nat.zero_le _) (Nat.le_add_right _ _) rfl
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
  down X _ c p hp hle := down_full (Nat.zero_le _) c p hp hle

theorem restrict_W {X : Zigzag B} (W : Zigzag B) (hX : VOR W X) :
    restrictZ (NbOps.base B) (zappend X W) (full X.len (X.len + W.len)) = some W :=
  restrict_full_eq hX.2.1 (Nat.le_add_right _ _) (Nat.le_refl _) (by omega)
    (fun i h _ => zappend_regR X W hX.2.2 i h)
    (fun j h _ => zappend_singR X W j h)

/-- **The part `W`** of `zappend X W`: the heights of `W`, restricting to `W` with identity
maps. -/
theorem partR_W (W : Zigzag B) :
    PartOK (NbOps.base B).zz (PtOps.base B).zz (opR W) (opConst W)
      (fun X => full X.len (X.len + W.len)) (VOR W) (VMR W) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X _ := goodZ_full (X := zappend X W) (Nat.le_add_right _ _) (Nat.le_refl _)
  res X hX := restrict_W W hX
  pb f hf := by
    obtain ⟨hfo, hfw, hdV, hcV, hrc⟩ := hf
    refine pb_full_eq hfw (Nat.le_add_right _ _) (Nat.le_refl _) (fun h => ?_) (fun h => ?_)
      (restrict_W W hdV) (restrict_W W hcV) (by simp [opConst, ZMap.id, regDual_id])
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
  down X _ c p hp hle := down_full (Nat.le_add_right _ _) c p hp hle

/-- The two parts cover every point. -/
theorem coverR (W : Zigzag B) (X : Zigzag B) (p : List Height)
    (hp : (PtOps.base B).zz.le (zappend X W) p p) :
    ∃ b : Bool, inImg p (if b then full 0 X.len else full X.len (X.len + W.len)) := by
  have key : ∀ h : Height, p = [h] → h.toNat ≤ 2 * (X.len + W.len) →
      ∃ b : Bool, inImg p (if b then full 0 X.len else full X.len (X.len + W.len)) := by
    rintro h rfl hh
    by_cases hx : h.toNat ≤ 2 * X.len
    · exact ⟨true, (inImg_full (Nat.zero_le _)).2 ⟨h, rfl, by omega, hx⟩⟩
    · exact ⟨false, (inImg_full (Nat.le_add_right _ _)).2 ⟨h, rfl, by omega, hh⟩⟩
  match p, hp with
  | .regular i :: q, hp =>
    obtain ⟨-, hi, hq, -⟩ := hp
    subst hq
    exact key _ rfl (by simp only [Height.toNat]; simp [zappend] at hi; omega)
  | .singular j :: q, hp =>
    obtain ⟨-, hj, hq, -⟩ := hp
    subst hq
    exact key _ rfl (by simp only [Height.toNat]; simp [zappend] at hj; omega)
  | [], hp => exact hp.elim

end Diagram.Typing
