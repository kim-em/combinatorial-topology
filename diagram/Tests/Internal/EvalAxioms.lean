import Tests.Internal.Eval

/-!
# Axiom audit of K1-eval

The evaluation theorems and the test models depend only on the standard axioms (no
`sorryAx`, no `Lean.ofReduceBool`).
-/

open Diagram.Internal.Eval

/-- info: 'Diagram.Internal.Eval.Gens1.evalW_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gens1.evalW_append

/-- info: 'Diagram.Internal.Eval.Gens2.evalEv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gens2.evalEv_eq

/-- info: 'Diagram.Internal.Eval.Gens2.evalSeq_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gens2.evalSeq_append

/-- info: 'Diagram.Internal.Eval.evalCell1_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evalCell1_comp

/-- info: 'Diagram.Internal.Eval.resolve_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resolve_sound

/-- info: 'Diagram.Internal.Eval.resolve_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resolve_complete

/-- info: 'Diagram.Internal.Eval.seqCode_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seqCode_inj

/-- info: 'Diagram.Internal.Eval.Resolution.ext_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Resolution.ext_tagged

/-- info: 'K1EvalMonTest.monModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalMonTest.monModel

/-- info: 'K1EvalEHTest.eh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalEHTest.eh
