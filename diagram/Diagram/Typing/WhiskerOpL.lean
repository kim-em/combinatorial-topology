module

public import Diagram.Typing.WhiskerOp

/-!
# Diagram.Typing.WhiskerOpL — left whiskering at the first level, and its two parts

Left whiskering by a 1-diagram `W` prepends `W` to a 1-diagram (`zappend W X`), and extends a
map by the identity on `W` (`zmapL`), shifting the rest by `W.len`. It has two parts, both full
windows: the heights of `W`, restricting to `W` with identity maps (`partL_W`), and the heights
of `X`, restricting to `X` (`partL_X`). Together they cover every point (`coverL`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

variable {B : Level}

/-- The singular map of `f`, extended by the identity on `w` lower heights. -/
def extSingL (f : ZMap B) (w : Nat) (j : Fin (w + f.dom.len)) : Fin (w + f.cod.len) :=
  if h : j.val < w then ⟨j.val, by omega⟩
  else ⟨w + (f.sing ⟨j.val - w, by omega⟩).val, by
    have := (f.sing ⟨j.val - w, by omega⟩).isLt; omega⟩

theorem extSingL_lo (f : ZMap B) (w : Nat) (j : Nat) (h : j < w) :
    (extSingL f w ⟨j, by omega⟩).val = j := by
  simp [extSingL, h]

theorem extSingL_hi (f : ZMap B) (w : Nat) (j : Nat) (h : j < f.dom.len) :
    (extSingL f w ⟨w + j, by omega⟩).val = w + (f.sing ⟨j, h⟩).val := by
  simp only [extSingL, show ¬ (w + j < w) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem regDual_extSingL_lo (f : ZMap B) (w : Nat) (k : Nat) (hk : k ≤ w) :
    (regDual (extSingL f w) ⟨k, by omega⟩).val = k := by
  simp only [regDual]
  rw [List.ofFn_add, List.countP_append]
  have h2 : (List.ofFn fun j : Fin f.dom.len => extSingL f w (Fin.natAdd w j)).countP
      (fun j => decide (j.val < k)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    simp only [Fin.natAdd, decide_eq_true_eq]
    rw [extSingL_hi f w j j.isLt]; omega
  rw [h2, Nat.add_zero, countP_ofFn_map]
  have : (List.ofFn fun j : Fin w => j).countP
      (fun j => decide ((extSingL f w (j.castLE (Nat.le_add_right _ _))).val < k)) =
      (List.ofFn fun j : Fin w => j).countP (fun j => decide (j.val < k)) := by
    congr 1; funext j
    simp only [Fin.castLE, decide_eq_decide]
    rw [extSingL_lo f w j j.isLt]
  rw [this, countP_lt_ofFn_id]
  omega

theorem regDual_extSingL_hi (f : ZMap B) (w : Nat) (k : Nat) (hk : k ≤ f.cod.len) :
    (regDual (extSingL f w) ⟨w + k, by omega⟩).val = w + (regDual f.sing ⟨k, by omega⟩).val := by
  simp only [regDual]
  rw [List.ofFn_add, List.countP_append]
  have h1 : (List.ofFn fun j : Fin w => extSingL f w (j.castLE (Nat.le_add_right _ _))).countP
      (fun j => decide (j.val < w + k)) = w := by
    rw [List.countP_eq_length.mpr, List.length_ofFn]
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    simp only [Fin.castLE, decide_eq_true_eq]
    rw [extSingL_lo f w j j.isLt]
    have := j.isLt; omega
  rw [h1, countP_ofFn_map, countP_ofFn_map (f.sing)]
  congr 1
  congr 1
  funext j
  simp only [Fin.natAdd, decide_eq_decide]
  rw [extSingL_hi f w j j.isLt, Fin.eta]
  omega

/-- A map extended by the identity on `W`, placed below. -/
def zmapL (f : ZMap B) (W : Zigzag B) : ZMap B where
  dom := zappend W f.dom
  cod := zappend W f.cod
  sing := extSingL f W.len
  reg := regDual (extSingL f W.len)
  singC j := if h : j.val < W.len then B.id (W.sing ⟨j, h⟩)
    else f.singC ⟨j - W.len, by have := j.isLt; simp [zappend] at this; omega⟩
  regC i := B.id ((zappend W f.dom).reg (regDual (extSingL f W.len) i))

/-- Left whiskering by `W` at the first level. -/
def opL (W : Zigzag B) : LOp B.zz := ⟨fun X => zappend W X, fun f => zmapL f W⟩

/-- Side conditions on objects: valid, valid when whiskered, and glued to `W`. -/
def VOL (W : Zigzag B) (X : Zigzag B) : Prop :=
  X.OK ∧ (zappend W X).OK ∧ W.reg (Fin.last _) = X.reg 0

/-- Side conditions on maps: valid, valid when whiskered, with identity regular components. -/
def VML (W : Zigzag B) (f : ZMap B) : Prop :=
  f.OK ∧ (zmapL f W).OK ∧ VOL W f.dom ∧ VOL W f.cod ∧ ∀ i, f.regC i = B.id (f.dom.reg (f.reg i))

theorem zmapL_reg_lo (f : ZMap B) (W : Zigzag B) (k : Nat) (hk : k ≤ W.len) :
    ((zmapL f W).reg ⟨k, by simp [zmapL, zappend]; omega⟩).val = k :=
  regDual_extSingL_lo f W.len k hk

theorem zmapL_reg_hi (f : ZMap B) (hf : f.OK) (W : Zigzag B) (k : Nat) (hk : k ≤ f.cod.len) :
    ((zmapL f W).reg ⟨W.len + k, by simp [zmapL, zappend]; omega⟩).val =
      W.len + (f.reg ⟨k, by omega⟩).val := by
  show (regDual (extSingL f W.len) ⟨W.len + k, _⟩).val = _
  rw [regDual_extSingL_hi f W.len k hk, hf.reg_eq]

theorem zmapL_reg_cod (f : ZMap B) (hf : f.OK) (W : Zigzag B) :
    ((zmapL f W).reg ⟨W.len + f.cod.len, by simp [zmapL, zappend]⟩).val = W.len + f.dom.len := by
  rw [zmapL_reg_hi f hf W _ le_rfl]
  have := regDual_last f.sing
  rw [← hf.reg_eq] at this
  show W.len + (f.reg (Fin.last _)).val = _
  rw [this]; rfl

theorem restrict_XL {X : Zigzag B} (W : Zigzag B) (hX : VOL W X) :
    restrictZ (NbOps.base B) (zappend W X) (full W.len (W.len + X.len)) = some X :=
  restrict_full_eq hX.2.1 (Nat.le_add_right _ _) (Nat.le_refl _) (by omega)
    (fun i h _ => zappend_regR W X hX.2.2 i h)
    (fun j h _ => zappend_singR W X j h)

theorem restrict_WL {X : Zigzag B} (W : Zigzag B) (hX : VOL W X) :
    restrictZ (NbOps.base B) (zappend W X) (full 0 W.len) = some W :=
  restrict_full_eq hX.2.1 (Nat.zero_le _) (Nat.le_add_right _ _) rfl
    (fun i h hx => by simp only [Nat.zero_add]; exact zappend_regL W X i h)
    (fun j h hx => by simp only [Nat.zero_add]; exact zappend_singL W X j h)

/-- **The part `X`** of `zappend W X`: the heights of `X`. -/
theorem partL_X (W : Zigzag B) :
    PartOK (NbOps.base B).zz (PtOps.base B).zz (opL W) (opId _)
      (fun X => full W.len (W.len + X.len)) (VOL W) (VML W) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X _ := goodZ_full (X := zappend W X) (Nat.le_add_right _ _) (Nat.le_refl _)
  res X hX := restrict_XL W hX
  pb f hf := by
    obtain ⟨hfo, hfw, hdV, hcV, hrc⟩ := hf
    refine pb_full_eq hfw (Nat.le_add_right _ _) (Nat.le_refl _) (fun h => ?_) (fun h => ?_)
      (restrict_XL W hdV) (restrict_XL W hcV) hfo.reg_eq (fun j hj hp => ?_) (fun k hk hk' => ?_)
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
  down X _ c p hp hle := down_full (Nat.le_add_right _ _) c p hp hle

/-- **The part `W`** of `zappend W X`: the heights of `W`, restricting to `W` with identity
maps. -/
theorem partL_W (W : Zigzag B) :
    PartOK (NbOps.base B).zz (PtOps.base B).zz (opL W) (opConst W)
      (fun _ => full 0 W.len) (VOL W) (VML W) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X _ := goodZ_full (X := zappend W X) (Nat.zero_le _) (Nat.le_add_right _ _)
  res X hX := restrict_WL W hX
  pb f hf := by
    obtain ⟨hfo, hfw, hdV, hcV, hrc⟩ := hf
    refine pb_full_eq hfw (Nat.zero_le _) (Nat.le_add_right _ _) (fun h => ?_) (fun h => ?_)
      (restrict_WL W hdV) (restrict_WL W hcV) (by simp [opConst, ZMap.id, regDual_id])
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
  down X _ c p hp hle := down_full (Nat.zero_le _) c p hp hle

/-- The two parts cover every point. -/
theorem coverL (W : Zigzag B) (X : Zigzag B) (p : List Height)
    (hp : (PtOps.base B).zz.le (zappend W X) p p) :
    ∃ b : Bool, inImg p (if b then full W.len (W.len + X.len) else full 0 W.len) := by
  have key : ∀ h : Height, p = [h] → h.toNat ≤ 2 * (W.len + X.len) →
      ∃ b : Bool, inImg p (if b then full W.len (W.len + X.len) else full 0 W.len) := by
    rintro h rfl hh
    by_cases hx : h.toNat ≤ 2 * W.len
    · exact ⟨false, (inImg_full (Nat.zero_le _)).2 ⟨h, rfl, by omega, hx⟩⟩
    · exact ⟨true, (inImg_full (Nat.le_add_right _ _)).2 ⟨h, rfl, by omega, hh⟩⟩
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
