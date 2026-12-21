import Diagram.Typing.ConeSpec

/-! # K2 compiled cones: axiom audit -/

open Diagram.Typing

/-- info: 'Diagram.Typing.cones_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cones_spec

/-- info: 'Diagram.Typing.coneOf_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coneOf_shape

/-- info: 'Diagram.Typing.slices_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slices_sig
