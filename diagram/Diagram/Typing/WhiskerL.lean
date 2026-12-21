module

public import Diagram.Typing.WhiskerOpL
public import Diagram.Typing.Whisker

/-!
# Diagram.Typing.WhiskerL — local typing of left-whiskered diagrams

The left-whiskering tower (`opLUp`, side conditions `VLUp`) mirrors the right one: its parts
are the factor (shifted by `W.len` at the first level) and `W` lifted constantly. The constant
part is degenerate (`degUp_deg`), so left whiskering by a valid typed `W` preserves and
reflects local typing (`localTypedD_whiskerL`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

section Tower

variable {B : Level}

/-- Left whiskering by `W`, at level `k + 1`. -/
def opLUp (W : Zigzag B) : (k : Nat) → LOp (B.iter (k + 1))
  | 0 => opL W
  | k + 1 => (opLUp W k).zz

/-- The side conditions of left whiskering, at level `k + 1`. -/
def VLUp (W : Zigzag B) : (k : Nat) → ((B.iter (k + 1)).Obj → Prop) × ((B.iter (k + 1)).Mor → Prop)
  | 0 => (VOL W, VML W)
  | k + 1 => (VOz (opLUp W k) (VLUp W k).1 (VLUp W k).2, VMz (opLUp W k) (VLUp W k).1 (VLUp W k).2)

/-- The part embeddings of the factor and of `W`, at level `k + 1`. -/
def peXLUp (W : Zigzag B) : (k : Nat) → (B.iter (k + 1)).Obj → Emb
  | 0 => fun X => full W.len (W.len + X.len)
  | k + 1 => peZ (peXLUp W k)

def peWLUp (W : Zigzag B) : (k : Nat) → (B.iter (k + 1)).Obj → Emb
  | 0 => fun _ => full 0 W.len
  | k + 1 => peZ (peWLUp W k)

/-- The left-whiskering tower, above level 1. -/
def towerL (W : Zigzag B) : Tower B 1 where
  F := fun | 0 => opId _ | k + 1 => opLUp W k
  VO := fun | 0 => fun _ => True | k + 1 => (VLUp W k).1
  VM := fun | 0 => fun _ => True | k + 1 => (VLUp W k).2
  hF := fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl
  hVO := fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl
  hVM := fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl

/-- The factor part. -/
def partXTL (W : Zigzag B) : TPart (towerL W) where
  R := fun | 0 => opId _ | k + 1 => idOpUp k
  pe := fun | 0 => fun _ => .pt | k + 1 => peXLUp W k
  hR := fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl
  hpe := fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl

/-- The `W` part. -/
def partWTL (W : Zigzag B) : TPart (towerL W) where
  R := fun | 0 => opId _ | k + 1 => constUp W k
  pe := fun | 0 => fun _ => .pt | k + 1 => peWLUp W k
  hR := fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl
  hpe := fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl

/-- The side conditions give the side conditions of the degeneracy. -/
theorem cv_of_vl (hL : Lawful B) (W : Zigzag B) :
    ∀ k X, (VLUp W k).1 X → CV W k X
  | 0, _, _ => trivial
  | k + 1, X, hX => by
    have hp := (partWTL W).ok hL (partL_W W) (k + 2) (by omega)
    obtain ⟨hXo, hFo, hR, hS, hF, hB⟩ := hX
    refine ⟨hXo, ?_, fun i => cv_of_vl hL W k _ (hR i), fun j => cv_of_vl hL W k _ (hS j)⟩
    exact (PbBnd.iter hL (k + 2)).RV _ _ _ hFo (hp.good X ⟨hXo, hFo, hR, hS, hF, hB⟩)
      (hp.res X ⟨hXo, hFo, hR, hS, hF, hB⟩)

end Tower

variable {Q : CheckedPres}

/-- The two parts of the left-whiskering tower. -/
def partsL (W : Zigzag (labLevel Q.sig)) : Bool → TPart (towerL W)
  | true => partXTL W
  | false => partWTL W

/-- **Left whiskering, dense.** Whiskering on the left by a valid typed 1-diagram `W`, at any
depth, preserves and reflects local typing. -/
theorem localTypedD_whiskerL (hL : LabelLawful Q.sig) {W : Zigzag (labLevel Q.sig)}
    (hW : W.OK) (hWt : LocalTypedD Q 1 W) (k : Nat) {X : (LL Q.sig (k + 1)).Obj}
    (hX : (VLUp W k).1 X) :
    LocalTypedD Q (k + 1) ((opLUp W k).o X) ↔ LocalTypedD Q (k + 1) X := by
  have hl := lawful_labLevel hL
  have h := localTypedD_parts hL (towerL W) (partsL W)
    (fun b => match b with | true => partL_X W | false => partL_W W)
    (fun X _ p hp => by
      obtain ⟨b, hb⟩ := coverL W X p hp
      cases b
      · exact ⟨false, hb⟩
      · exact ⟨true, hb⟩)
    (k + 1) (by omega) (X := X) hX
  rw [Bool.forall_bool] at h
  change _ ↔ LocalTypedD Q (k + 1) ((constUp W k).o X) ∧ LocalTypedD Q (k + 1) ((idOpUp k).o X)
    at h
  refine h.trans ?_
  rw [idOpUp_o]
  have hd := localTypedD_deg Q hL (k + 1)
    (degUp_deg hl hW (labOps Q.sig) (fun x hx => ⟨hl.id_ok x hx, by rw [hl.src_id]⟩) k X
      (cv_of_vl hl W k X hX))
  rw [degUp_tgt, degUp_src] at hd
  exact and_iff_right (hd.2 (localTypedD_idUp hWt k))

end Diagram.Typing
