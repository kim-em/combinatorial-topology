import Diagram.Typing.WhiskerDec
import Diagram.Typing.WhiskerDecL
import Diagram.Typing.Tensor
import Diagram.Typing.Attach
import Diagram.Tactic.Internal

/-! # K2 whiskering: examples and axiom audit

Whiskering by a typed 1-diagram, on either side, preserves and reflects local typing
(`Diagram.Typing.Whisker`, `Diagram.Typing.WhiskerDec`, `Diagram.Typing.WhiskerL`,
`Diagram.Typing.WhiskerDecL`). The kernel confirms instances; the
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

/-- `m` whiskered on the left by `f` is typed. -/
example : LocalTyped Mon 2 (Diag.whiskerLeft0 Mon.f 1 Mon.m) := by decide

/-- The horizontal composite `m ⊗ m` is typed. -/
example : ∃ t, Diag.tensor2 Mon.sig Mon.m Mon.m = .ok t ∧ LocalTyped Mon 2 t :=
  ⟨_, rfl, by decide⟩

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
/-- info: 'Diagram.Typing.localTypedD_whiskerL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_whiskerL
/-- info: 'Diagram.Typing.decZM_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decZM_prepend
/-- info: 'Diagram.Typing.decD_whiskerLeft0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_whiskerLeft0
/-- info: 'Diagram.Typing.decR_whiskerLeft0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decR_whiskerLeft0
/-- info: 'Diagram.Typing.pl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pl_iff
/-- info: 'Diagram.Typing.vl_of_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vl_of_pl
/-- info: 'Diagram.Typing.localTyped_whiskerLeft0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_whiskerLeft0
/-- info: 'Diagram.Typing.decD_tgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decD_tgt
/-- info: 'Diagram.Typing.tgt_whiskerRight0_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tgt_whiskerRight0_one
/-- info: 'Diagram.Typing.localTyped_tensor2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_tensor2
/-- info: 'Diagram.Typing.localTyped_attachTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_attachTarget
/-- info: 'Diagram.Typing.localTyped_attachTarget2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_attachTarget2

end K2WhiskerTest
