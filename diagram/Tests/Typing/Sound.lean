import Diagram.Typing.Sound
import Diagram.Typing.SoundMor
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
example : ∃ X, decD Mon.sig 1 (diagram% Mon (f f)) = some X ∧
    (LL Mon.sig 1).ObjOK X :=
  decD_sound_one _ (by decide)

/-- The checked 2-diagram `m` decodes to a valid 2-zigzag: its rewrites of 1-diagrams decode to
valid dense maps (`morSound_one`), given the lawful label table of `Mon`. -/
example : ∃ X, decD Mon.sig 2 Mon.m = some X ∧ (LL Mon.sig 2).ObjOK X :=
  decD_sound_two _ (labelLawful?_sound (by decide +kernel)) (by decide +kernel)

/-- The port typing read off K1's atomic cones agrees with the signature's on `Mon`. -/
example : ∀ b ∈ Mon.sig.gens, ∀ p ∈ b.ports,
    portGen Mon.sig Mon.cones b.gen p.1 = sigPortGen Mon.sig b.gen p.1 := by decide

/-- info: 'Diagram.Typing.decZ_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decZ_sound
/-- info: 'Diagram.Typing.decD_sound_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_sound_one
/-- info: 'Diagram.Core.comp_checkR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Core.comp_checkR

/-- info: 'Diagram.Typing.morSound_succOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms morSound_succOps
/-- info: 'Diagram.Typing.decId_succOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decId_succOps
/-- info: 'Diagram.Typing.decD_sound_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_sound_two

end K2SoundTest
