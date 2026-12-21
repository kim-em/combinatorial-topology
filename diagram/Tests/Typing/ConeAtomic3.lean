import Diagram.Internal.Eval.Classify3
import Diagram.Typing.PassiveCovTyped
import Diagram.Typing.ColCovTyped
import Diagram.Internal.Eval.SpliceInv
import Diagram.Internal.Eval.MergeCoverTyped

/-! # K2 atomic cones of typed 3-diagrams: axiom audit -/

open Diagram.Typing

/-- info: 'Diagram.Typing.nbRes_sing_legs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbRes_sing_legs

/-- info: 'Diagram.Typing.checkR_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkR_win

/-- info: 'Diagram.Typing.decZ_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decZ_win

/-- info: 'Diagram.Typing.decR1_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decR1_win

/-- info: 'Diagram.Typing.code2_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms code2_win

/-- info: 'Diagram.Typing.conesOf_keepOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conesOf_keepOut

/-- info: 'Diagram.Typing.decRS_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decRS_facts

/-- info: 'Diagram.Typing.win1_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms win1_shift

/-- info: 'Diagram.Typing.pb2_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pb2_parts

/-- info: 'Diagram.Typing.cone_win_ne_id2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_win_ne_id2

/-- info: 'Diagram.Typing.comp_whisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms comp_whisk

/-- info: 'Diagram.Typing.cone3_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone3_code

/-- info: 'Diagram.Typing.uf_pb2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uf_pb2

/-- info: 'Diagram.Typing.cone_atomic3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_atomic3

/-- info: 'Diagram.Typing.localTypedD_sing_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_sing_reg

/-- info: 'Diagram.Typing.lab_sing_reg_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lab_sing_reg_dim

/-- info: 'Diagram.Typing.cone_atomic3T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_atomic3T

/-- info: 'Diagram.Typing.cone3_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone3_classify

/-- info: 'Diagram.Typing.mergeSegs_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mergeSegs_at

/-- info: 'Diagram.Typing.comp_keep_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms comp_keep_seg

/-- info: 'Diagram.Typing.colCov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms colCov

/-- info: 'Diagram.Typing.cone_tgt2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_tgt2

/-- info: 'Diagram.Typing.passiveCov_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms passiveCov_of_typed

/-- info: 'Diagram.Typing.cone_atomic3_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone_atomic3_typed

/-- info: 'Diagram.Typing.colCovSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms colCovSet

/-- info: 'Diagram.Typing.covSet_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms covSet_typed

/-- info: 'Diagram.Typing.conesOf_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conesOf_blocks

/-- info: 'Diagram.Typing.splice_eq_spliceC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms splice_eq_spliceC

/-- info: 'Diagram.Typing.cone3_classify_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cone3_classify_typed
