import Diagram.Typing.OrientBubbleCheck
import Diagram.Tactic.Internal

/-! # K2 the bubble of an invertible generator is typed once checked: examples and axiom audit

`bubbleTyped` gives `LocalTypedI` for the bubble of the atomic cone of a generator marked
invertible, from lawful labels, typed boundaries and the hypothesis `hck` that the bubble is
checked. Here the kernel decides every hypothesis, `hck` included (no `native_decide`), for the
walking invertible 2-cell `α : f ⇒ g`. The general lemmas are audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2OrientBubbleTest

diagram_signature Walk where
  object A B
  arrow f g : A -> B
  invertible cell alpha : f => g

/-- The atomic cone of `α : f ⇒ g`. -/
def coneα : Diag 2 := match coneOf Walk ⟨4, 2⟩ with
  | some ⟨2, c⟩ => c
  | _ => Diag.identity (Diag.identity (Diag.point ⟨⟨0, 0⟩, .pos⟩))

/-- The bubble of `α`, or a placeholder. -/
def bubα : Diag 3 := match bubble Walk.sig coneα with
  | .ok b => b
  | .error _ => Diag.identity coneα

set_option maxRecDepth 100000

/-- The bubble of `α` is checked: the kernel discharges `hck`. -/
theorem bubα_check : bubα.check Walk.sig = .ok () := by decide +kernel

example : LocalTypedI Walk (fun _ => true) 3 bubα :=
  bubbleTyped (labelLawful?_sound (by decide +kernel))
    (boundariesTyped?_sound (by decide +kernel))
    (g := ⟨4, 2⟩) rfl rfl rfl rfl bubα_check

/-- The declared invertible generators: `LocalTypedP`. -/
example : LocalTypedP Walk 3 bubα :=
  bubbleTyped (labelLawful?_sound (by decide +kernel))
    (boundariesTyped?_sound (by decide +kernel))
    (g := ⟨4, 2⟩) rfl rfl rfl rfl bubα_check

/-- The unconditional form: no `hck`. -/
example : LocalTypedP Walk 3 bubα :=
  bubbleTyped' (labelLawful?_sound (by decide +kernel))
    (boundariesTyped?_sound (by decide +kernel))
    (g := ⟨4, 2⟩) rfl rfl rfl rfl

/-- info: 'Diagram.Typing.bubbleTyped'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bubbleTyped'

/-- info: 'Diagram.Typing.bubble_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bubble_check

/-- info: 'Diagram.Typing.bubbleTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bubbleTyped

/-- info: 'Diagram.Typing.bubble_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bubble_spec

/-- info: 'Diagram.Typing.ctxF_rl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ctxF_rl

end K2OrientBubbleTest
