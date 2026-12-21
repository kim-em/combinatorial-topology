import Diagram.Typing.WhiskerDec
import Diagram.Tactic.Internal

/-! # K2 right whiskering: examples and axiom audit

Right whiskering by a typed 1-diagram preserves and reflects local typing
(`Diagram.Typing.Whisker`, `Diagram.Typing.WhiskerDec`). The kernel confirms an instance; the
theorems are audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2WhiskerTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f

set_option maxRecDepth 100000

/-- `m` whiskered on the right by `f` is typed. -/
example : LocalTyped Mon 2 (Diag.whiskerRight0 Mon.f 1 Mon.m) := by decide

/-- info: 'Diagram.Typing.localTypedD_whiskerR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_whiskerR
/-- info: 'Diagram.Typing.LiftHyp.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiftHyp.succ
/-- info: 'Diagram.Typing.decD_whiskerRight0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_whiskerRight0
/-- info: 'Diagram.Typing.decR_whiskerRight0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decR_whiskerRight0
/-- info: 'Diagram.Typing.pr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pr_iff
/-- info: 'Diagram.Typing.vr_of_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vr_of_pr
/-- info: 'Diagram.Typing.localTyped_whiskerRight0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_whiskerRight0

end K2WhiskerTest
