import Diagram.Typing.PointKind

/-! # K2 the two kinds of typed point: axiom audit -/

open Diagram.Typing

/-- info: 'Diagram.Typing.point_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms point_dichotomy

/-- info: 'Diagram.Typing.cone_pointN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_pointN
