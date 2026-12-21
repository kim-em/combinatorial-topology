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
theorem localTypedD_parts (hL : LabelLawful Q.sig) {m : Nat} {ι : Type} [Nonempty ι]
    {F : LOp (LL Q.sig m)} {R : ι → LOp (LL Q.sig m)} {pe : ι → (LL Q.sig m).Obj → Emb}
    {VO : (LL Q.sig m).Obj → Prop} {VM : (LL Q.sig m).Mor → Prop}
    (hp : ∀ i, PartOK (NbOps.iter (labLevel Q.sig) m) (PtOps.iter (labLevel Q.sig) m) F (R i)
      (pe i) VO VM)
    (hc : ∀ X, VO X → ∀ p, (PtOps.iter (labLevel Q.sig) m).le (F.o X) p p →
      ∃ i, inImg p (pe i X))
    (k : Nat) {X : (LL Q.sig (m + k)).Obj} (hX : (VUp F VO VM k).1 X) :
    LocalTypedD Q (m + k) ((F.up k).o X) ↔ ∀ i, LocalTypedD Q (m + k) (((R i).up k).o X) := by
  have hT := fun i => (hp i).up (lawful_labLevel hL) k
  exact localTypedD_cover hL (m + k) ((hT (Classical.arbitrary _)).okO X hX) _ _
    (fun i => (hT i).good X hX) (fun i => (hT i).res X hX) (cover_up hc k X hX)
    (fun i c p hpi hle => (hT i).down X hX c p hpi hle)
