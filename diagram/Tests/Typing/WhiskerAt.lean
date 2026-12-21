import Diagram.Typing.WhiskerDecAt

/-! # K2 whiskering along the `m`-boundary: axiom audit

Whiskering by a typed `(m+1)`-diagram along the `m`-boundary, on either side and in every
dimension, preserves and reflects local typing (`Diagram.Typing.WhiskerAt`,
`Diagram.Typing.WhiskerDecAt`). -/

open Diagram.Typing

namespace K2WhiskerAtTest

/-- info: 'Diagram.Typing.idOK_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idOK_iter
/-- info: 'Diagram.Typing.pb_fullE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pb_fullE_eq
/-- info: 'Diagram.Typing.localTypedD_whiskerL_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_whiskerL_at
/-- info: 'Diagram.Typing.localTypedD_whiskerR_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_whiskerR_at
/-- info: 'Diagram.Typing.decD_whiskerLA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_whiskerLA
/-- info: 'Diagram.Typing.decD_whiskerRA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_whiskerRA
/-- info: 'Diagram.Typing.localTyped_whiskerLA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_whiskerLA
/-- info: 'Diagram.Typing.localTyped_whiskerRA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_whiskerRA

end K2WhiskerAtTest
