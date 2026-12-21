import Diagram.Typing.Formation
import Diagram.Tactic.Internal

/-! # K2 formation rules: examples and axiom audit

Identities and composites of typed diagrams are typed (`Diagram.Typing.Formation`). The
kernel confirms two instances; the theorems are audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2FormationTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f

set_option maxRecDepth 100000

/-- The identity on `m`, and `m` followed by the identity on its target, are typed. -/
example : LocalTyped Mon 3 (Diag.identity Mon.m) := by decide
example : LocalTyped Mon 2 (Diag.comp Mon.m (Diag.identity Mon.f)) := by decide

/-- info: 'Diagram.Typing.nf_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nf_identity
/-- info: 'Diagram.Typing.localTypedD_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_identity
/-- info: 'Diagram.Typing.localTypedD_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_append
/-- info: 'Diagram.Typing.decD_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_comp
/-- info: 'Diagram.Typing.localTyped_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_identity
/-- info: 'Diagram.Typing.localTyped_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_comp
/-- info: 'Diagram.Typing.localTyped_cellIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_cellIdentity
/-- info: 'Diagram.Typing.localTyped_cellComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_cellComp

end K2FormationTest
