import Diagram.Theory.Normalize
import Tests.Normalize.Bundle

/-!
# Tests.Normalize.Axioms — axiom audit of the N1/N2 theorems

Every exported theorem depends only on the standard axioms; the kernel-checked
`decide` tests use none beyond them (no `native_decide`, no `Lean.ofReduceBool`).
-/

open Diagram.Theory.Normalize

/-- info: 'Diagram.Theory.Normalize.normalize_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize_universal

/-- info: 'Diagram.Theory.Normalize.isTerminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTerminal_iff

/-- info: 'Diagram.Theory.Normalize.terminal_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_unique

/-- info: 'Diagram.Theory.Normalize.coarseningEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coarseningEquiv_iff

/-- info: 'Diagram.Theory.Normalize.decideEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decideEquiv_iff

/-- info: 'Diagram.Theory.Normalize.oracle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oracle_eq

/-- info: 'Diagram.Theory.Normalize.candidates_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candidates_complete

/-- info: 'Diagram.Theory.Normalize.forwardClosure_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forwardClosure_least

/-- info: 'Diagram.Theory.Normalize.normalizeB_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalizeB_universal

/-- info: 'Diagram.Theory.Normalize.isTerminalB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTerminalB_iff

/-- info: 'Diagram.Theory.Normalize.oracleB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oracleB_eq

/-- info: 'Diagram.Theory.Normalize.BCoarsening.factor_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BCoarsening.factor_commutes
/-- info: 'Diagram.Theory.Normalize.normalize2_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize2_universal

/-- info: 'Tests.Normalize.agree_thin_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.agree_thin_3

/-- info: 'Tests.Normalize.agreeB_chain_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.agreeB_chain_1
