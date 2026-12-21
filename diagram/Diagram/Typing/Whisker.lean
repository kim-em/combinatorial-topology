module

public import Diagram.Typing.Lift
public import Diagram.Typing.SubTyped
public import Diagram.Typing.ConstDeg

/-!
# Diagram.Typing.Whisker — local typing of whiskered diagrams

A whiskered diagram is covered by its parts (`Lift`): the factor, and the whiskering diagram
lifted constantly. Each part has downward closed image, so local typing is read off the parts
(`localTypedD_cover`), at every level above the one where the whiskering happens
(`localTypedD_parts`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

variable {Q : CheckedPres}

/-- **Typing read off covering parts, at every level above.** -/
theorem localTypedD_parts (hL : LabelLawful Q.sig) {m : Nat} (T : Tower (labLevel Q.sig) m)
    {ι : Type} [Nonempty ι] (Pt : ι → TPart T)
    (hp : ∀ i, PartOK (NbOps.iter (labLevel Q.sig) m) (PtOps.iter (labLevel Q.sig) m) (T.F m)
      ((Pt i).R m) ((Pt i).pe m) (T.VO m) (T.VM m))
    (hc : ∀ X, T.VO m X → ∀ p, (PtOps.iter (labLevel Q.sig) m).le ((T.F m).o X) p p →
      ∃ i, inImg p ((Pt i).pe m X))
    (n : Nat) (hn : m ≤ n) {X : (LL Q.sig n).Obj} (hX : T.VO n X) :
    LocalTypedD Q n ((T.F n).o X) ↔ ∀ i, LocalTypedD Q n (((Pt i).R n).o X) := by
  have hT := fun i => (Pt i).ok (lawful_labLevel hL) (hp i) n hn
  exact localTypedD_cover hL n ((hT (Classical.arbitrary _)).okO X hX) _ _
    (fun i => (hT i).good X hX) (fun i => (hT i).res X hX) (T.cover Pt hc n hn X hX)
    (fun i c p hpi hle => (hT i).down X hX c p hpi hle)

theorem localTypedD_idUp {W : Zigzag (labLevel Q.sig)} (hWt : LocalTypedD Q 1 W) :
    ∀ k, LocalTypedD Q (k + 1) (idUp W k)
  | 0 => hWt
  | k + 1 => localTypedD_identity (localTypedD_idUp hWt k)

/-- The two parts of the right-whiskering tower. -/
def partsR (W : Zigzag (labLevel Q.sig)) : Bool → TPart (towerR W)
  | true => partXT W
  | false => partWT W

/-- **Right whiskering, dense.** Whiskering by a valid typed 1-diagram `W`, at any depth,
preserves and reflects local typing. -/
theorem localTypedD_whiskerR (hL : LabelLawful Q.sig) {W : Zigzag (labLevel Q.sig)}
    (hW : W.OK) (hWt : LocalTypedD Q 1 W) (k : Nat) {X : (LL Q.sig (k + 1)).Obj}
    (hX : (VRUp W k).1 X) :
    LocalTypedD Q (k + 1) ((opRUp W k).o X) ↔ LocalTypedD Q (k + 1) X := by
  have hl := lawful_labLevel hL
  have h := localTypedD_parts hL (towerR W) (partsR W)
    (fun b => match b with | true => partR_X W | false => partR_W W)
    (fun X _ p hp => by
      obtain ⟨b, hb⟩ := coverR W X p hp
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
      (cv_of_vr hl W k X hX))
  rw [degUp_tgt, degUp_src] at hd
  exact and_iff_right (hd.2 (localTypedD_idUp hWt k))

