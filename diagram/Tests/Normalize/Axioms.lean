import Diagram.Theory.Normalize
import Tests.Normalize.Bundle
import Tests.Normalize.Canonical
import Tests.Normalize.Dense
import Tests.Normalize.DenseLawful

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

/-- info: 'Diagram.Theory.Normalize.leastCode_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leastCode_eq_iff

/-- info: 'Diagram.Theory.Normalize.nfCode_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nfCode_eq_iff

/-- info: 'Diagram.Theory.Normalize.FB.code_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FB.code_injective

/-- info: 'Diagram.Theory.Normalize.FB.nf_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FB.nf_relabel

/-- info: 'Diagram.Theory.Normalize.FB.nf_eq_of_coarsens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FB.nf_eq_of_coarsens

/-- info: 'Diagram.Theory.Normalize.FB.canon_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FB.canon_eq_iff

/-- info: 'Diagram.Theory.Normalize.FB.iso_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FB.iso_of_equivalent

/-- info: 'Diagram.Theory.Normalize.Dense.normalizeD_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.normalizeD_universal

/-- info: 'Diagram.Theory.Normalize.Dense.dropped_redundant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.dropped_redundant

/-- info: 'Diagram.Theory.Normalize.Dense.singC_nfD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.singC_nfD

/-- info: 'Diagram.Theory.Normalize.triv_stage1_of_triv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triv_stage1_of_triv

/-- info: 'Diagram.Theory.Normalize.towerC_isTop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms towerC_isTop_iff

/-- info: 'Diagram.Theory.Normalize.normalize2_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize2_isTop

/-- info: 'Diagram.Theory.Normalize.eq_stage1_of_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_stage1_of_isTop

/-- info: 'Tests.Normalize.agree_thin_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.agree_thin_3

/-- info: 'Tests.Normalize.agreeB_chain_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.agreeB_chain_1

/-- info: 'Diagram.Theory.Normalize.desc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms desc_ok

/-- info: 'Diagram.Theory.Normalize.ok_of_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ok_of_pull

/-- info: 'Diagram.Theory.Normalize.Dense.nfD_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.nfD_ok

/-- info: 'Diagram.Theory.Normalize.Dense.nfFull_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.nfFull_ok

/-- info: 'Diagram.Theory.Normalize.Dense.stage2_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.stage2_universal

/-- info: 'Diagram.Theory.Normalize.Dense.stage2_ret_eq_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.stage2_ret_eq_false_iff

/-- info: 'Diagram.Theory.Normalize.Dense.nfD_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.nfD_idem

/-- info: 'Diagram.Theory.Normalize.Dense.nfFull_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.nfFull_idem

/-- info: 'Diagram.Theory.Normalize.Dense.ret_normalizeD_nfFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.ret_normalizeD_nfFull

/-- info: 'Diagram.Theory.Normalize.Dense.isTop_nfFullC_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.isTop_nfFullC_iff

/-- info: 'Diagram.Theory.Normalize.Dense.exists_isTop_iff_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.exists_isTop_iff_compat

/-- info: 'Diagram.Theory.Normalize.Dense.Example.no_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.Example.no_isTop

/-- info: 'Diagram.Theory.Normalize.Dense.Example.D_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.Example.D_ok

/-- info: 'Diagram.Theory.Normalize.regC_eq_of_triv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regC_eq_of_triv

/-- info: 'Diagram.Theory.Normalize.Dense.nfOf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.nfOf_ok

/-- info: 'Diagram.Theory.Normalize.Dense.triv_stage1_of_triv_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.triv_stage1_of_triv_lawful

/-- info: 'Diagram.Theory.Normalize.Dense.nfFullLC_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.nfFullLC_isTop

/-- info: 'Diagram.Theory.Normalize.Dense.denseLC_isTop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.denseLC_isTop_iff

/-- info: 'Diagram.Theory.Normalize.Dense.nfFullL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.nfFullL_ok

/-- info: 'Diagram.Theory.Normalize.Dense.top_eq_of_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dense.top_eq_of_isTop

/-- info: 'Tests.Normalize.DenseLawful.isTop_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.DenseLawful.isTop_example

/-- info: 'Tests.Normalize.DenseLawful.stage2L_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.DenseLawful.stage2L_example
