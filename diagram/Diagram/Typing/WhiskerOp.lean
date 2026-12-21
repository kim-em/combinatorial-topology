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

end Diagram.Typing
