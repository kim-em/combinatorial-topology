import Diagram.Typing.Sound
import Diagram.Typing.Typed
import Diagram.Tactic.Internal

/-! # K2 decode soundness: instances and axiom audit -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2SoundTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f

/-- The checked 1-diagram `f f` decodes to a valid zigzag over the label level. -/
example : ∃ X, decD Mon.sig (sigPortGen Mon.sig) 1 (diagram% Mon (f f)) = some X ∧
    (LL Mon.sig (sigPortGen Mon.sig) 1).ObjOK X :=
  decD_sound_one _ _ (portsAgree_sigPortGen _) (by decide)

/-- K1's port typing (from the atomic cones) agrees with the signature's on `Mon`. -/
example : ∀ b ∈ Mon.sig.gens, ∀ p ∈ b.ports,
    Mon.pg b.gen p.1 = sigPortGen Mon.sig b.gen p.1 := by decide

/-- info: 'Diagram.Typing.decZ_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decZ_sound
/-- info: 'Diagram.Typing.decD_sound_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_sound_one
/-- info: 'Diagram.Core.comp_checkR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Core.comp_checkR

end K2SoundTest
