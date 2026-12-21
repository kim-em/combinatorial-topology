import Diagram.Typing.RegMinTyped
import Diagram.Tactic.Internal

/-! # K2 typed 2-diagrams satisfy `RegMin`: example and axiom audit

`regMin_of_localTyped` applied to the atomic cone of the multiplication `m : f f ⇒ f`, with
every hypothesis decided in the kernel (no `native_decide`). The general lemma is audited for
axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2RegMinTypedTest

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

/-- The atomic cone of `m`. -/
def coneM : Diag 2 := match coneOf Mag ⟨2, 2⟩ with
  | some ⟨2, c⟩ => c
  | _ => Diag.identity (Diag.identity (Diag.point ⟨⟨0, 0⟩, .pos⟩))

set_option maxRecDepth 100000

example : RegMin Mag.sig coneM :=
  regMin_of_localTyped (P := Mag) (d := coneM) (labelLawful?_sound (by decide +kernel))
    (by decide +kernel)
    ((checkLocal_iff _ _ _).mp (by decide +kernel))

/-- info: 'Diagram.Typing.regMin_of_localTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regMin_of_localTyped

end K2RegMinTypedTest
