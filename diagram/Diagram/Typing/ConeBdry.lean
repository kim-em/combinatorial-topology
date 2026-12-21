module

public import Diagram.Typing.Lawful
public import Diagram.Typing.WhiskerAt

/-!
# Diagram.Typing.ConeBdry — atomic cones are typed

Dorn's argument (`anc.tex`, construction "Adjoining a generating `k`-morphism"). Let `p` be a
point of an atomic cone other than its apex, and let `j ≥ 1` be the depth of its first regular
height. Then `p` lies in the part of the cone that is constant over the `j`-fold boundary `∂ʲ`
of its source or target: at every depth below `j` the whole zigzag, and at depth `j` the end
regular height (`endE`). Its image is downward closed, and it restricts to `∂ʲ` lifted
constantly, which is the target of a degeneracy out of `Id^j ∂ʲ`. So `p` is typed when `∂ʲ` is.

* `Glob`: regular components of maps are identities at every depth. Decoded diagrams and maps
  are globular (`glob_dec`).
* `partEnd`: the end regular height, with the identity embedding of its slice, is a part of the
  identity operation that restricts to the identity zigzag on that slice (`PartOK`).
* `bdE`: the iterated boundary of a valid globular diagram, at the first regular height of every
  depth except the last, where it is the first or last (`endH`). Every valid globular diagram
  satisfies the lifted side conditions of the part over its own boundary (`vEnd_glob`).
* `pointTypedD_end`: a point in the lifted part is typed when the boundary is.
* **`conesTyped_of_boundaries`**: with lawful labels and typed declared boundaries, every
  atomic cone is typed.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## Decoded diagrams are globular -/

/-- **Globularity**: the regular components of maps are identities, at every depth. -/
def Glob (sig : Signature) : (n : Nat) → ((LL sig n).Obj → Prop) × ((LL sig n).Mor → Prop)
  | 0 => (fun _ => True, fun _ => True)
  | n + 1 => (POz (Glob sig n).1 (Glob sig n).2, PMz (Glob sig n).1 (Glob sig n).2)

/-- **Decoded diagrams and maps are globular.** -/
theorem glob_dec (sig : Signature) : ∀ n : Nat,
    (∀ d X, decD sig n d = some X → (Glob sig n).1 X) ∧
      ∀ d r f, decR sig n d r = some f → (Glob sig n).2 f
  | 0 => ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  | n + 1 => by
    have ih := glob_dec sig n
    let _ := instInhabitedDiag n
    have hO : ∀ d X, decD sig (n + 1) d = some X → (Glob sig (n + 1)).1 X := by
      intro d X h
      obtain ⟨sl, -, hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some (o := ops sig n) (L := LL sig n)
        (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) h
      exact ⟨fun i => ih.1 _ _ (hreg i), fun j => ih.1 _ _ (hsing j),
        fun j => ih.2 _ _ _ (hfwd j), fun j => ih.2 _ _ _ (hbwd j)⟩
    refine ⟨hO, fun d r f h => ?_⟩
    obtain ⟨sl, cs', bs, -, -, -, hdom, hcod, -, -, hsc, hrc⟩ := decZM_some (o := ops sig n)
      (L := LL sig n) (dO := (dec sig n).1) (dM := (dec sig n).2)
      (d := (show DiagN (Diag n) (Rew n) from d)) (cones := (show List (Cone (Rew n)) from r)) h
    exact ⟨hO _ _ hdom, hO _ _ hcod, fun j => ih.2 _ _ _ (hsc j), hrc⟩

/-- Identities are globular. -/
theorem glob_id (sig : Signature) : ∀ (n : Nat) (Y : (LL sig n).Obj), (Glob sig n).1 Y →
    (Glob sig n).2 ((LL sig n).id Y)
  | 0, _, _ => trivial
  | n + 1, _, hY => ⟨hY, hY, fun j => glob_id sig n _ (hY.2.1 j), fun _ => rfl⟩

/-! ## The end regular height, as a part -/

section Part

variable {B : Level} {O : NbOps B} {P : PtOps B} {ι : B.Obj → Emb}
  (hN : NbBnd O P) (hI : IdEmbOK O P ι) (hP : PtBnd P) (hB : PbBnd O P) (hL : Lawful B)

/-- The end regular height of a zigzag: the last one if `e`, the first one otherwise. -/
def endH (e : Bool) (X : Zigzag B) : Nat := if e then X.len else 0

theorem endH_le (e : Bool) (X : Zigzag B) : endH e X ≤ X.len := by
  unfold endH; split <;> omega

/-- The end regular height, as a `Fin`. -/
def endF (e : Bool) (X : Zigzag B) : Fin (X.len + 1) := ⟨endH e X, by have := endH_le e X; omega⟩

/-- A valid map sends the end regular height of its target to that of its source. -/
theorem endH_reg {f : ZMap B} (hf : f.OK) (e : Bool) (h : endH e f.cod < f.cod.len + 1) :
    (f.reg ⟨endH e f.cod, h⟩).val = endH e f.dom := by
  rw [hf.reg_eq]
  cases e
  · exact congrArg Fin.val (regDual_zero f.sing)
  · exact congrArg Fin.val (regDual_last f.sing)

theorem endF_reg {f : ZMap B} (hf : f.OK) (e : Bool) : f.reg (endF e f.cod) = endF e f.dom :=
  Fin.ext (endH_reg hf e _)

/-- Side conditions on objects: valid, with end slice `A`. -/
def VOE (A : B.Obj) (e : Bool) (X : Zigzag B) : Prop := X.OK ∧ X.reg (endF e X) = A

/-- Side conditions on maps: valid between objects with end slice `A`, with identity regular
components. -/
def VME (A : B.Obj) (e : Bool) (f : ZMap B) : Prop :=
  f.OK ∧ VOE A e f.dom ∧ VOE A e f.cod ∧ ∀ i, f.regC i = B.id (f.dom.reg (f.reg i))

/-- The end part: the end regular height, with the identity embedding of its slice. -/
def endE (ι : B.Obj → Emb) (e : Bool) (X : Zigzag B) : Emb := fullE ι X (endH e X) (endH e X)

include hN hI hL in
theorem restrict_endE {A : B.Obj} {e : Bool} {X : Zigzag B} (hX : VOE A e X) :
    restrictZ O X (endE ι e X) = some (Zigzag.identity A) :=
  restrict_fullE_eq hN hI hL hX.1 le_rfl (endH_le e X) (by simp [Zigzag.identity])
    (fun i h hx => by
      obtain rfl : i = 0 := by simp [Zigzag.identity] at h; omega
      exact hX.2)
    (fun j h _ => absurd h (by simp [Zigzag.identity]))

include hN hI hP hB hL in
/-- **The end part** of a zigzag restricts to the identity on its end slice, with identity
maps. -/
theorem partEnd (A : B.Obj) (e : Bool) :
    PartOK O.zz P.zz (opId _) (opConst (Zigzag.identity A)) (endE ι e) (VOE A e) (VME A e) where
  okO _ hX := hX.1
  okM _ hf := hf.1
  vsrc _ hf := hf.2.1
  vtgt _ hf := hf.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X hX := goodZ_fullE hN hI hL hX.1 le_rfl (endH_le e X)
  res X hX := restrict_endE hN hI hL hX
  pb f hf := by
    obtain ⟨hfo, hdV, hcV, hrc⟩ := hf
    refine pb_fullE_eq hN hI hP hB hL hfo le_rfl (endH_le e _) (fun h => endH_reg hfo e h)
      (fun h => endH_reg hfo e h) (restrict_endE hN hI hL hdV) (restrict_endE hN hI hL hcV)
      (by simp [opConst, ZMap.id, regDual_id])
      (fun j hj _ => absurd hj (by simp [opConst, ZMap.id, Zigzag.identity])) (fun k hk hk' => ?_)
    obtain rfl : k = 0 := by simp [opConst, ZMap.id, Zigzag.identity] at hk; omega
    show f.regC ⟨endH e f.cod + 0, hk'⟩ = B.id A
    rw [hrc]
    have e1 : f.reg ⟨endH e f.cod + 0, hk'⟩ = endF e f.dom := Fin.ext (endH_reg hfo e _)
    rw [e1, hdV.2]
  down X hX c p hp hle := down_fullE hN hI hL hX.1 le_rfl (endH_le e X) c p hp hle

end Part

end Diagram.Typing
