import Diagram.Typing.OrientCone
import Diagram.Tactic.Internal

/-! # K2 the inverse of an atomic cone is typed: examples and axiom audit

`invConeTyped` gives `LocalTypedI` for the inverse cone of a generator marked invertible from lawful
labels and typed boundaries, which the kernel decides (no `native_decide`): for the walking
2-cell, and for a 3-cell of the Eckmann–Hilton scalars in dimension 3. The general lemmas are
audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2OrientConeTest

diagram_signature Walk where
  object A B
  arrow f g : A -> B
  invertible cell alpha : f => g

diagram_signature EH3 where
  object x
  invertible cell a b : id (id x) => id (id x)

/-- The atomic cone of `α : f ⇒ g`. -/
def coneα : Diag 2 := match coneOf Walk ⟨4, 2⟩ with
  | some ⟨2, c⟩ => c
  | _ => Diag.identity (Diag.identity (Diag.point ⟨⟨0, 0⟩, .pos⟩))

/-- The atomic cone of the scalar `a`. -/
def coneA : Diag 3 := match coneOf EH3 ⟨1, 3⟩ with
  | some ⟨3, c⟩ => c
  | _ => Diag.identity (Diag.identity (Diag.identity (Diag.point ⟨⟨0, 0⟩, .pos⟩)))

/-- The inverse of a code, or the code itself. -/
def inv? (P : CheckedPres) {n : Nat} (d : Diag (n + 1)) : Diag (n + 1) :=
  match invD P.sig d with
  | .ok d' => d'
  | .error _ => d

set_option maxRecDepth 100000

example : LocalTypedI Walk (fun _ => true) 2 (inv? Walk coneα) :=
  invConeTyped (labelLawful?_sound (by decide +kernel))
    (boundariesTyped?_sound (by decide +kernel))
    (g := ⟨4, 2⟩) rfl rfl rfl rfl

example : LocalTypedI EH3 (fun _ => true) 3 (inv? EH3 coneA) :=
  invConeTyped (labelLawful?_sound (by decide +kernel))
    (boundariesTyped?_sound (by decide +kernel))
    (g := ⟨1, 3⟩) rfl rfl rfl rfl

/-- info: 'Diagram.Typing.invConeTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms invConeTyped

/-- info: 'Diagram.Typing.invD_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms invD_spec

/-- info: 'Diagram.Typing.ctxOK_rl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ctxOK_rl

/-- info: 'Diagram.Typing.rl_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rl_check

end K2OrientConeTest
