import Diagram.Typing.ShiftComp

/-! # Composing shifts: axiom audit -/

open Diagram.Typing

/-- info: 'Diagram.Typing.shift_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shift_shift
