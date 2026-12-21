import Diagram.Typing.ConeAtomic
import Diagram.Tactic.Internal

/-! # K2 atomic cones: examples and axiom audit

Atomic cones that are their own normal forms are decided by `conesNormal?`
(`Diagram.Typing.ConesNormal`). Under that hypothesis the cospans of regular slices of typed
2-diagrams are words (`Diagram.Typing.Words`), and the cones of typed 2-diagrams without weak
units are the atomic cones of their generators (`Diagram.Typing.ConeAtomic`). The kernel
decides an instance; the theorems are audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2ConeAtomicTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

set_option maxRecDepth 100000

/-- The atomic cones of the monoid presentation are their own normal forms. -/
example : conesNormal? Mon = true := by decide +kernel

/-- So `ConesNormal` holds for it. -/
example : ConesNormal Mon := conesNormal?_sound (by decide +kernel)

/-- info: 'Diagram.Typing.cone_atomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_atomic
/-- info: 'Diagram.Typing.cone_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_count
/-- info: 'Diagram.Typing.slice_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_word
/-- info: 'Diagram.Typing.word1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word1
/-- info: 'Diagram.Typing.conesNormal?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conesNormal?_sound
/-- info: 'Diagram.Typing.nf_of_uf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nf_of_uf
/-- info: 'Diagram.Typing.cone_win_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_win_code
/-- info: 'Diagram.Typing.nbRes2_sing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbRes2_sing

end K2ConeAtomicTest
