module

public import Diagram.Typing.Lift
public import Diagram.Typing.SubTyped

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
