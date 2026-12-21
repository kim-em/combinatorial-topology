import Diagram.Typing.Lawful

/-! # K2 typing theorems without the non-degeneracy hypothesis: axiom audit -/

open Diagram.Typing

/-- info: 'Diagram.Typing.localTyped_attachAt_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_attachAt_lawful

/-- info: 'Diagram.Typing.cone_atomic_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_atomic_lawful
