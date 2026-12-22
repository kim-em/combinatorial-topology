import Diagram.Theory.Normalize
import Tests.Normalize.Bundle
import Tests.Normalize.Canonical
import Tests.Normalize.Dense
import Tests.Normalize.DenseLawful
import Tests.Normalize.LBundle
import Tests.Normalize.TowerN
import Tests.Normalize.ZBundle
import Tests.Normalize.ZTotal
import Tests.Normalize.ZTower
import Tests.Normalize.HRVAgreeN
import Diagram.Typing
import Tests.Internal.Syllepsis
import Tests.Decide.Equiv
import Tests.Decide.Signature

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

/-- info: 'Diagram.Theory.Normalize.normalizeLB_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalizeLB_universal

/-- info: 'Diagram.Theory.Normalize.isTerminalLB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTerminalLB_iff

/-- info: 'Diagram.Theory.Normalize.closureFam_aug_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closureFam_aug_least

/-- info: 'Diagram.Theory.Normalize.LBCoarsening.coarseCross_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LBCoarsening.coarseCross_map

/-- info: 'Diagram.Theory.Normalize.LBCoarsening.cross_eq_of_deleted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LBCoarsening.cross_eq_of_deleted

/-- info: 'Diagram.Theory.Normalize.LBCoarsening.exists_ofB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LBCoarsening.exists_ofB_iff

/-- info: 'Diagram.Theory.Normalize.OBundle.nonTriv_aug' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OBundle.nonTriv_aug

/-- info: 'Diagram.Theory.Normalize.sigDec_sigEnc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sigDec_sigEnc

/-- info: 'Diagram.Theory.Normalize.GBundle.total_tgt_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GBundle.total_tgt_cross

/-- info: 'Diagram.Theory.Normalize.reclassX_triv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reclassX_triv_iff

/-- info: 'Diagram.Theory.Normalize.pin_reclass_eq_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pin_reclass_eq_false_iff

/-- info: 'Tests.Normalize.LBundle.stage2_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.LBundle.stage2_ret

/-- info: 'Tests.Normalize.LBundle.stage3_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.LBundle.stage3_ret

/-- info: 'Diagram.Theory.Normalize.normalizeN_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalizeN_isTop

/-- info: 'Diagram.Theory.Normalize.isTop_iff_eq_normalizeN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTop_iff_eq_normalizeN

/-- info: 'Diagram.Theory.Normalize.towerCN_isTop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms towerCN_isTop_iff

/-- info: 'Diagram.Theory.Normalize.exists_isTop_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isTop_succ_iff

/-- info: 'Diagram.Theory.Normalize.TowerNC.eq_of_fam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TowerNC.eq_of_fam

/-- info: 'Diagram.Theory.Normalize.compat_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compat_one_iff

/-- info: 'Diagram.Theory.Normalize.compat_one_of_seed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compat_one_of_seed_le

/-- info: 'Diagram.Theory.Normalize.exists_LBCoarsening_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_LBCoarsening_iff

/-- info: 'Diagram.Theory.Normalize.not_exists_isTop_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_exists_isTop_one

/-- info: 'Diagram.Theory.Normalize.not_exists_isTop_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_exists_isTop_two

/-- info: 'Tests.Normalize.TowerN.T2_not_exists_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.TowerN.T2_not_exists_isTop

/-- info: 'Tests.Normalize.TowerN.T2_not_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.TowerN.T2_not_compat

/-- info: 'Tests.Normalize.TowerN.T3_not_exists_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.TowerN.T3_not_exists_isTop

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

/-- info: 'Diagram.Theory.Normalize.ZBundle.nfOf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.nfOf_ok

/-- info: 'Diagram.Theory.Normalize.ZBundle.fineId_of_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.fineId_of_eq_id

/-- info: 'Diagram.Theory.Normalize.ZBundle.eq_id_of_fineId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.eq_id_of_fineId

/-- info: 'Diagram.Theory.Normalize.Dense.nfOf_eq_zb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.Dense.nfOf_eq_zb

/-- info: 'Tests.Normalize.ZBundle.nf_ok_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.ZBundle.nf_ok_kernel

/-- info: 'Tests.Normalize.ZBundle.nf_ok_thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.ZBundle.nf_ok_thm

/-- info: 'Diagram.Theory.Normalize.descMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.descMap_comp

/-- info: 'Diagram.Theory.Normalize.ZBundle.unfold_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.unfold_ok

/-- info: 'Diagram.Theory.Normalize.ZBundle.reclass_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.reclass_ok

/-- info: 'Diagram.Theory.Normalize.ZBundle.coarse_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.coarse_square

/-- info: 'Tests.Normalize.ZTotal.R1_ok_thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.ZTotal.R1_ok_thm

/-- info: 'Tests.Normalize.ZTotal.NF_ok_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.ZTotal.NF_ok_kernel

/-- info: 'Diagram.Theory.Normalize.ZBundle.nf_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.nf_pull

/-- info: 'Diagram.Theory.Normalize.ZBundle.nf_nfOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.nf_nfOf

/-- info: 'Diagram.Theory.Normalize.ZBundle.eq_pull_coarseQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.eq_pull_coarseQ

/-- info: 'Diagram.Theory.Normalize.ZBundle.coarseQ_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.coarseQ_open

/-- info: 'Diagram.Theory.Normalize.ZBundle.fold_ok_resp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.ZBundle.fold_ok_resp

/-- info: 'Diagram.Theory.Normalize.unfold_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.unfold_pull

/-- info: 'Diagram.Theory.Normalize.fold_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.fold_pull

/-- info: 'Diagram.Theory.Normalize.NF_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.NF_pull

/-- info: 'Diagram.Theory.Normalize.NF_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.NF_target

/-- info: 'Diagram.Theory.Normalize.TC.isTop_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.TC.isTop_N

/-- info: 'Diagram.Theory.Normalize.TC.isTop_iff_eq_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.TC.isTop_iff_eq_N

/-- info: 'Diagram.Theory.Normalize.NF_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.NF_ok

/-- info: 'Tests.Normalize.ZTower.T3_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.ZTower.T3_isTop

/-- info: 'Diagram.Theory.Normalize.isTop_normalizeZC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.isTop_normalizeZC

/-- info: 'Diagram.Theory.Normalize.normalizeZ_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.normalizeZ_ok

/-- info: 'Diagram.Theory.Normalize.normalizeZ_one_eq_nfFullL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.normalizeZ_one_eq_nfFullL

/-- info: 'Tests.Normalize.ZTower.D3_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Normalize.ZTower.D3_isTop

/-- info: 'Diagram.Theory.Normalize.Relative.normZ_rigid_eq_normalizeZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.Relative.normZ_rigid_eq_normalizeZ

/-- info: 'Diagram.Theory.Normalize.Relative.absNorm_eq_normalizeZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.Relative.absNorm_eq_normalizeZ
/-! Kernel-friendly evaluation (N5) and the 5D syllepsis checks. -/

/-- info: 'Diagram.Typing.decDF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.decDF_eq

/-- info: 'Diagram.Typing.nfF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.nfF_eq

/-- info: 'Diagram.Typing.eqOpsF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.eqOpsF_eq

/-- info: 'Diagram.Typing.NbOps.iterC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.NbOps.iterC_eq

/-- info: 'Diagram.Typing.checkLocalF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.checkLocalF_eq

/-- info: 'Diagram.Theory.Normalize.Relative.NormOps.iterL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Normalize.Relative.NormOps.iterL_eq

/-- info: 'Diagram.Typing.localTyped_of_checkCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.localTyped_of_checkCover

/-- info: 'K1SyllepsisTest.syl_isNF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1SyllepsisTest.syl_isNF

/-- info: 'K1SyllepsisTest.syl_localTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1SyllepsisTest.syl_localTyped

/-! ## N4: decisions (`Diagram.Theory.Decide`) -/

/-- info: 'Diagram.Theory.Decide.equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Decide.equivalent_iff

/-- info: 'Diagram.Theory.Decide.equivalentFix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Decide.equivalentFix_iff

/-- info: 'Diagram.Theory.Decide.canon_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Decide.canon_eq_iff

/-- info: 'Diagram.Theory.Decide.Equivalent.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Decide.Equivalent.source

/-- info: 'Diagram.Theory.Decide.Thin.equivalent_iff_absNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Theory.Decide.Thin.equivalent_iff_absNorm

/-- info: 'Tests.Decide.Equiv.equiv3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Decide.Equiv.equiv3

/-- info: 'Tests.Decide.Equiv.not_equiv3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Decide.Equiv.not_equiv3

/-- info: 'Tests.Decide.Equiv.equiv3_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Decide.Equiv.equiv3_canon

/-- info: 'Diagram.Typing.Sig.canon_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.Sig.canon_eq_iff

/-- info: 'Diagram.Typing.codeEquiv?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.codeEquiv?_iff

/-- info: 'Tests.Decide.Signature.not_equiv_ab_ba' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Decide.Signature.not_equiv_ab_ba

/-- info: 'Tests.Decide.Signature.equiv_pad_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Decide.Signature.equiv_pad_ab
