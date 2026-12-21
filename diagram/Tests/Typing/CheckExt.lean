import Diagram.Typing.CheckExt

/-! # K2 checks over extended signatures: axiom audit -/

open Diagram.Typing

/-- info: 'Diagram.Typing.check_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_ext

/-- info: 'Diagram.Typing.coneOf_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coneOf_check
