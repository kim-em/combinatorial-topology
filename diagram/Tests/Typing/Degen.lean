import Diagram.Typing.Degen
import Diagram.Tactic.Internal

/-! # K2 degeneracy invariance: examples and axiom audit

Weak units (identity levels) on typed diagrams are typed, checked by the kernel; the
theorems of `Diagram.Typing.Degen` are audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2DegenTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f

set_option maxRecDepth 100000

/-- An identity level on `f`, and on `m`, are typed. -/
example : LocalTyped Mon 2 (Diag.weakUnit Mon.f) := by decide
example : LocalTyped Mon 3 (Diag.weakUnit Mon.m) := by decide

/-- info: 'Diagram.Typing.nf_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nf_deg
/-- info: 'Diagram.Typing.nf_weakUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nf_weakUnit
/-- info: 'Diagram.Typing.localTyped_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_iff_D
/-- info: 'Diagram.Typing.pullback_id_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pullback_id_iter
/-- info: 'Diagram.Typing.localTypedD_topDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_topDeg
/-- info: 'Diagram.Typing.localTyped_topDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_topDeg

end K2DegenTest
