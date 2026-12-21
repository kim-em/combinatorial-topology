import Diagram.Typing.Orient
import Diagram.Tactic.Internal

/-! # K2 negative and zero orientations: examples and axiom audit

For the walking 2-cell `α : f ⇒ g`, made invertible: the inverse cone, the composite `α ; α⁻¹`
and the bubble of `α` are typed, and each is rejected when `α` is directed. The kernel decides
`checkLocalI` (no `native_decide`). The general lemmas are audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2OrientTest

diagram_signature Walk where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

/-- The generator `α`. -/
def α : Gen := ⟨4, 2⟩

/-- `α` is invertible. -/
def invα : Gen → Bool := fun g => g == α

/-- The atomic cone of `α`. -/
def coneα : Diag 2 := match coneOf Walk α with
  | some ⟨2, c⟩ => c
  | _ => Diag.identity (Diag.identity (Diag.point ⟨⟨0, 0⟩, .pos⟩))

/-- Its inverse `α⁻¹ : g ⇒ f`. -/
def coneInv : Diag 2 := match invD Walk.sig coneα with
  | .ok d => d
  | .error _ => coneα

/-- `α ; α⁻¹`. -/
def loop : Diag 2 := Diag.mk (show DiagN (Diag 1) (Rew 1) from coneα).source
  ((show DiagN (Diag 1) (Rew 1) from coneα).cospans ++
    (show DiagN (Diag 1) (Rew 1) from coneInv).cospans)

/-- The bubble of `α`, from the identity on `f` to `α ; α⁻¹`. -/
def bub : Diag 3 := match bubble Walk.sig coneα with
  | .ok d => d
  | .error _ => Diag.identity coneα

/-! ### A negative point -/

example : LocalTypedI Walk invα 2 coneInv := (checkLocalI_iff _ _ _ _).mp (by decide +kernel)
example : ¬ LocalTyped Walk 2 coneInv := fun h =>
  absurd ((checkLocalI_iff _ _ _ _).mpr (localTypedI_false.mpr h)) (by decide +kernel)

example : LocalTypedI Walk invα 2 loop := (checkLocalI_iff _ _ _ _).mp (by decide +kernel)
example : ¬ LocalTyped Walk 2 loop := fun h =>
  absurd ((checkLocalI_iff _ _ _ _).mpr (localTypedI_false.mpr h)) (by decide +kernel)

/-! ### A zero point -/

example : LocalTypedI Walk invα 3 bub := (checkLocalI_iff _ _ _ _).mp (by decide +kernel)
example : ¬ LocalTyped Walk 3 bub := fun h =>
  absurd ((checkLocalI_iff _ _ _ _).mpr (localTypedI_false.mpr h)) (by decide +kernel)

/-! ### Positive diagrams are unaffected -/

example : LocalTypedI Walk invα 2 coneα := (checkLocalI_iff _ _ _ _).mp (by decide +kernel)

/-- info: 'Diagram.Typing.checkLocalI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkLocalI_iff

/-- info: 'Diagram.Typing.localTypedI_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedI_false

/-- info: 'Diagram.Typing.localTypedI_of_localTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedI_of_localTyped

end K2OrientTest
