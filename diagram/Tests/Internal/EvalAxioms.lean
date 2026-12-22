import Tests.Internal.Eval
import Tests.Internal.EvalInterchange
import Tests.Internal.EvalHeight
import Tests.Internal.EvalGComp
import Tests.Internal.EvalResolve
import Tests.Internal.EvalNormal
import Tests.Internal.EvalRegMin
import Tests.Internal.EvalMergeVal
import Tests.Internal.EvalMergeSeg
import Diagram.Internal.Eval.ResolveTyped3
import Diagram.Internal.Eval.MergeSort
import Diagram.Internal.Eval.StepsLand
import Diagram.Internal.Eval.MergeCells
import Diagram.Internal.Eval.Resolve3Main
import Diagram.Internal.Eval.HeightSplice
import Diagram.Internal.Eval.Window
import Diagram.Internal.Eval.Resolve3Checked
import Diagram.Internal.Eval.Resolve3Typed
import Diagram.Internal.Eval.TreeCheck
import Diagram.Internal.Eval.Sides
import Diagram.Internal.Eval.Model3H
import Diagram.Internal.Eval.Resolve3Final
import Diagram.Internal.Eval.Ev3Whisker
import Diagram.Internal.Eval.Model4
import Diagram.Internal.Eval.Resolve4
import Diagram.Internal.Eval.IchgS
import Diagram.Internal.Eval.Shift4
import Diagram.Internal.Eval.MergeValS
import Diagram.Internal.Eval.GrayCohS
import Diagram.Internal.Eval.BlkS
import Diagram.Internal.Eval.Ichg4
import Diagram.Internal.Eval.Resolve4I
import Diagram.Internal.Eval.ThruVal
import Diagram.Internal.Eval.SesquiEval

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

/-- info: 'Diagram.Internal.Eval.strictInterchange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms strictInterchange

/-- info: 'Diagram.Internal.Eval.Gens2.evalSeq_interchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gens2.evalSeq_interchange

/-- info: 'K1EvalInterchangeTest.swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalInterchangeTest.swap

/-- info: 'Diagram.Internal.Eval.resolveH_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resolveH_sound

/-- info: 'Diagram.Internal.Eval.resolveH_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resolveH_complete

/-- info: 'Diagram.Internal.Eval.ResolutionH.ext_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ResolutionH.ext_tagged

/-- info: 'K1EvalHeightTest.contract_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalHeightTest.contract_value

/-- info: 'Diagram.Internal.Eval.Gens2.evalSeq_whisker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gens2.evalSeq_whisker

/-- info: 'Diagram.Internal.Eval.FTree.OK.seqOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FTree.OK.seqOK

/-- info: 'Diagram.Internal.Eval.Gens2.evalSeq_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gens2.evalSeq_gen

/-- info: 'Diagram.Internal.Eval.Split.seqOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Split.seqOK

/-- info: 'Diagram.Internal.Eval.resolveH_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resolveH_of_chain

/-- info: 'Diagram.Internal.Eval.Cell.resolveH?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cell.resolveH?_isSome

/-- info: 'Diagram.Internal.Eval.bdTyped_of_bdTypedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bdTyped_of_bdTypedB

/-- info: 'Diagram.Internal.Eval.atomBdry_of_atomBdryB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms atomBdry_of_atomBdryB

/-- info: 'Diagram.Internal.Eval.atom1Letter_of_atom1LetterB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms atom1Letter_of_atom1LetterB

/-- info: 'Diagram.Internal.Eval.placed_of_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms placed_of_splice

/-- info: 'Diagram.Internal.Eval.hchain_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hchain_of_typed

/-- info: 'Diagram.Internal.Eval.Cell.resolveH?_isSome_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cell.resolveH?_isSome_of_typed

/-- info: 'K1EvalResolveTest.fmm_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalResolveTest.fmm_resolves

/-- info: 'Diagram.Internal.Eval.eq_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_of_equivalent

/-- info: 'Diagram.Internal.Eval.evalCellH_eq_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evalCellH_eq_of_equivalent

/-- info: 'K1EvalNormalTest.interchange_not_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalNormalTest.interchange_not_equivalent

/-- info: 'Diagram.Internal.Eval.drop_idLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.drop_idLevel

/-- info: 'Diagram.Internal.Eval.Cell.dropLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.dropLevels

/-- info: 'Diagram.Internal.Eval.evalCellH_eq_of_equivalent_unitFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalCellH_eq_of_equivalent_unitFree

/-- info: 'K1EvalNormalTest.leftI_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalNormalTest.leftI_eval

/-- info: 'Diagram.Internal.Eval.check_erase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.check_erase2

/-- info: 'Diagram.Internal.Eval.nf_erase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.nf_erase2

/-- info: 'Diagram.Internal.Eval.bdUnitFree_of_bdUnitFreeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.bdUnitFree_of_bdUnitFreeB

/-- info: 'Diagram.Internal.Eval.Gens2.evalSeq_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2.evalSeq_unit

/-- info: 'Diagram.Internal.Eval.heights_erase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.heights_erase2

/-- info: 'Diagram.Internal.Eval.Cell.dropUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.dropUnit

/-- info: 'Diagram.Internal.Eval.evalCellH_eq_of_equivalent_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalCellH_eq_of_equivalent_units

/-- info: 'Diagram.Internal.Eval.decD_enc1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.decD_enc1

/-- info: 'Diagram.Internal.Eval.decR_encM1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.decR_encM1

/-- info: 'Diagram.Internal.Eval.decD_enc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.decD_enc2

/-- info: 'Diagram.Internal.Eval.enc2_nf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.enc2_nf_spec

/-- info: 'Diagram.Internal.Eval.check_enc2_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.check_enc2_nf

/-- info: 'Diagram.Internal.Eval.Cell.nfRes?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.nfRes?_isSome

/-- info: 'Diagram.Internal.Eval.evalNF_heq_evalCellH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalNF_heq_evalCellH

/-- info: 'Diagram.Internal.Eval.evalNF_heq_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalNF_heq_of_equivalent

/-- info: 'Diagram.Typing.UnitDel.unitIns_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.UnitDel.unitIns_deg

/-- info: 'Diagram.Typing.UnitDel.unitDel_uf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.UnitDel.unitDel_uf

/-- info: 'Diagram.Typing.UnitDel.unitDelM_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.UnitDel.unitDelM_ok

/-- info: 'Diagram.Typing.UnitDel.unitDelM_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.UnitDel.unitDelM_nat

/-- info: 'Diagram.Typing.UnitDel.slices_uf_of_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Typing.UnitDel.slices_uf_of_normal

/-- info: 'Diagram.Internal.Eval.unitFree_enc2_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.unitFree_enc2_nf

/-- info: 'Diagram.Internal.Eval.Cell.nfRes?_isSome_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.nfRes?_isSome_typed

/-- info: 'Diagram.Internal.Eval.evalNFT_heq_evalCellH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalNFT_heq_evalCellH

/-- info: 'Diagram.Internal.Eval.evalNFT_heq_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalNFT_heq_of_equivalent

/-- info: 'Diagram.Internal.Eval.Gens2.evalSeq_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2.evalSeq_swap

/-- info: 'Diagram.Internal.Eval.steps_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.steps_sched

/-- info: 'Diagram.Internal.Eval.ResolutionH.steps_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.ResolutionH.steps_sched

/-- info: 'Diagram.Internal.Eval.GrayCategory.interchange_id_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.GrayCategory.interchange_id_left

/-- info: 'Diagram.Internal.Eval.GrayCategory.interchange_id_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.GrayCategory.interchange_id_right

/-- info: 'Diagram.Internal.Eval.StrictGray.interchange_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.StrictGray.interchange_hom

/-- info: 'Diagram.Internal.Eval.Gens2G.evalSeq_whisker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.evalSeq_whisker

/-- info: 'Diagram.Internal.Eval.Gens2.evalSeq_toGray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2.evalSeq_toGray

/-- info: 'Diagram.Internal.Eval.Gens2G.evalSeqTo_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.evalSeqTo_ctx

/-- info: 'Diagram.Internal.Eval.Model2.toModel3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Model2.toModel3

/-- info: 'Diagram.Internal.Eval.bd3Ev?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.bd3Ev?_spec

/-- info: 'Diagram.Internal.Eval.resolve3_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.resolve3_sound

/-- info: 'Diagram.Internal.Eval.resolve3_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.resolve3_complete

/-- info: 'Diagram.Internal.Eval.Resolution3.ext_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Resolution3.ext_tagged

/-- info: 'Diagram.Internal.Eval.evalCell3_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalCell3_unique

/-- info: 'Diagram.Internal.Eval.Gens2G.pair₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.pair₁

/-- info: 'Diagram.Internal.Eval.Gens2G.pair₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.pair₂

/-- info: 'Diagram.Internal.Eval.Gens2G.ichg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.ichg

/-- info: 'Diagram.Internal.Eval.Gens2G.ichgIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.ichgIn

/-- info: 'Diagram.Internal.Eval.Ctr.OK.apply_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Ctr.OK.apply_ok

/-- info: 'Diagram.Internal.Eval.Ctr.OK.apply_tgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Ctr.OK.apply_tgt

/-- info: 'Diagram.Internal.Eval.Ctr.OK.five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Ctr.OK.five

/-- info: 'Diagram.Internal.Eval.Gens2G.ctrIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.ctrIso

/-- info: 'Diagram.Internal.Eval.decodeStep_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.decodeStep_code

/-- info: 'Diagram.Internal.Eval.decodeStep_of_classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.decodeStep_of_classified

/-- info: 'Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_typed

/-- info: 'Diagram.Internal.Eval.resolve3H_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.resolve3H_sound

/-- info: 'Diagram.Internal.Eval.resolve3H_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.resolve3H_complete

/-- info: 'Diagram.Internal.Eval.Resolution3H.ext_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Resolution3H.ext_tagged

/-- info: 'Diagram.Internal.Eval.evalCell3H_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalCell3H_unique

/-- info: 'Diagram.Internal.Eval.Gens3.evalSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3.evalSteps

/-- info: 'Diagram.Internal.Eval.Gens2G.sortSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.sortSteps

/-- info: 'Diagram.Internal.Eval.Gens3.mergeVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3.mergeVal

/-- info: 'K1EvalMergeValTest.okθ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalMergeValTest.okθ

/-- info: 'Diagram.Internal.Eval.Gens3.mstepVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3.mstepVal

/-- info: 'K1EvalMergeSegTest.okC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K1EvalMergeSegTest.okC

/-- info: 'Diagram.Internal.Eval.readMergeG_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.readMergeG_isSome

/-- info: 'Diagram.Internal.Eval.decodeStep_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.decodeStep_code

/-- info: 'Diagram.Internal.Eval.Gens2G.blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.blk

/-- info: 'Diagram.Internal.Eval.Gens2G.blk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.blk_append

/-- info: 'Diagram.Internal.Eval.Gens2G.blk_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.blk_nat

/-- info: 'Diagram.Internal.Eval.Gens2G.blk_braid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.blk_braid

/-- info: 'Diagram.Internal.Eval.Gens2G.far_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.far_comm

/-- info: 'Diagram.Internal.Eval.Ctr.code_toMergeG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Ctr.code_toMergeG

/-- info: 'Diagram.Internal.Eval.MergeG.sorts_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.MergeG.sorts_of_disjoint

/-- info: 'Diagram.Internal.Eval.items_strip_of_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.items_strip_of_target

/-- info: 'Diagram.Internal.Eval.apply_of_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.apply_of_target

/-- info: 'Diagram.Internal.Eval.keep_sorts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.keep_sorts

/-- info: 'Diagram.Internal.Eval.MergeG.cells_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.MergeG.cells_of_window

/-- info: 'Diagram.Internal.Eval.stepsLand_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.stepsLand_of_facts

/-- info: 'Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_facts

/-- info: 'Diagram.Internal.Eval.eval3_wellDefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.eval3_wellDefined

/-- info: 'Diagram.Internal.Eval.MergeG.heightCode_heightAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.MergeG.heightCode_heightAt

/-- info: 'Diagram.Internal.Eval.slices_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.slices_heights

/-- info: 'Diagram.Internal.Eval.MergeG.window_of_checkCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.MergeG.window_of_checkCone

/-- info: 'Diagram.Internal.Eval.next_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.next_of_cells

/-- info: 'Diagram.Internal.Eval.book_pairCones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.book_pairCones

/-- info: 'Diagram.Internal.Eval.stepFacts_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.stepFacts_of_windows

/-- info: 'Diagram.Internal.Eval.stepWindows_of_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.stepWindows_of_checked

/-- info: 'Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_classified

/-- info: 'Diagram.Internal.Eval.eval3_wellDefined_of_classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.eval3_wellDefined_of_classified

/-- info: 'Diagram.Internal.Eval.source_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.source_resolves

/-- info: 'Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_typed3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_typed3

/-- info: 'Diagram.Internal.Eval.eval3_wellDefined_of_typed3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.eval3_wellDefined_of_typed3

/-- info: 'Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_mergeCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.resolve3H?_isSome_of_mergeCover

/-- info: 'Diagram.Internal.Eval.atom2_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.atom2_check

/-- info: 'Diagram.Internal.Eval.ev_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.ev_check

/-- info: 'Diagram.Internal.Eval.seq_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.seq_check

/-- info: 'Diagram.Internal.Eval.FTree.OK.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.FTree.OK.check

/-- info: 'Diagram.Internal.Eval.whiskerRight0_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.whiskerRight0_check

/-- info: 'Diagram.Internal.Eval.whiskerLeft0_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.whiskerLeft0_check

/-- info: 'Diagram.Internal.Eval.localTyped_whiskerRight0'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.localTyped_whiskerRight0'

/-- info: 'Diagram.Internal.Eval.localTyped_whiskerLeft0'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.localTyped_whiskerLeft0'

/-- info: 'Diagram.Internal.Eval.heightsCode_singletons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.heightsCode_singletons

/-- info: 'Diagram.Internal.Eval.sidesResolve_of_sidesResolveB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.sidesResolve_of_sidesResolveB

/-- info: 'Diagram.Internal.Eval.Model2.eq3_of_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Model2.eq3_of_sides

/-- info: 'Diagram.Internal.Eval.Model2.eq3_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Model2.eq3_nonvacuous

/-- info: 'Diagram.Internal.Eval.Model3.rel3_of_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Model3.rel3_of_sides

/-- info: 'Diagram.Internal.Eval.Cell.resolve3H?_isSome_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.resolve3H?_isSome_final

/-- info: 'Diagram.Internal.Eval.eval3_wellDefined_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.eval3_wellDefined_final

/-- info: 'Diagram.Internal.Eval.sidesResolve4_of_sidesResolve4B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.sidesResolve4_of_sidesResolve4B

/-- info: 'Diagram.Internal.Eval.Model3.eq4_of_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Model3.eq4_of_sides

/-- info: 'Diagram.Internal.Eval.Model3.eq4_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Model3.eq4_nonvacuous

/-- info: 'Diagram.Internal.Eval.bd3Read_of_bd3ReadB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.bd3Read_of_bd3ReadB

/-- info: 'Diagram.Internal.Eval.Gens2S.evalSeq_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.evalSeq_append

/-- info: 'Diagram.Internal.Eval.Gens2S.evalSeq_whisker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.evalSeq_whisker

/-- info: 'Diagram.Internal.Eval.Gens2S.evalSeqTo_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.evalSeqTo_ctx

/-- info: 'Diagram.Internal.Eval.Gens2G.evalSeq_toSesqui' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2G.evalSeq_toSesqui

/-- info: 'Diagram.Internal.Eval.cx_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.cx_comp

/-- info: 'Diagram.Internal.Eval.seq3_whisker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.seq3_whisker

/-- info: 'Diagram.Internal.Eval.Gens2S.ctx₃_ctx₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.ctx₃_ctx₃

/-- info: 'Diagram.Internal.Eval.Gens3S.evalEv3_whisker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.evalEv3_whisker

/-- info: 'Diagram.Internal.Eval.Gens3S.evalSeq3_whisker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.evalSeq3_whisker

/-- info: 'Diagram.Internal.Eval.ev4At.apply_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.ev4At.apply_ok

/-- info: 'Diagram.Internal.Eval.ev4At.apply_tgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.ev4At.apply_tgt

/-- info: 'Diagram.Internal.Eval.Gens3S.evalSeq3_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.evalSeq3_append

/-- info: 'Diagram.Internal.Eval.Gens3S.ev4_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.ev4_src

/-- info: 'Diagram.Internal.Eval.Gens3S.ev4_tgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.ev4_tgt

/-- info: 'Diagram.Internal.Eval.Gens3S.evalEv4At' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.evalEv4At

/-- info: 'Diagram.Internal.Eval.Gens4.evalSeq4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens4.evalSeq4

/-- info: 'Diagram.Internal.Eval.resolve4_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.resolve4_sound

/-- info: 'Diagram.Internal.Eval.resolve4_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.resolve4_complete

/-- info: 'Diagram.Internal.Eval.Cell.resolve4?_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.resolve4?_eq

/-- info: 'Diagram.Internal.Eval.evalCell4_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalCell4_unique

/-- info: 'Diagram.Internal.Eval.Gens2S.pair₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.pair₁

/-- info: 'Diagram.Internal.Eval.Gens2S.pair₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.pair₂

/-- info: 'Diagram.Internal.Eval.Gens2S.ichg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.ichg

/-- info: 'Diagram.Internal.Eval.Shift4.evalSeq4_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Shift4.evalSeq4_apply

/-- info: 'Diagram.Internal.Eval.Shift4.evalCell4_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Shift4.evalCell4_apply

/-- info: 'Diagram.Internal.Eval.Shift4.no5_of_no5B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Shift4.no5_of_no5B

/-- info: 'Diagram.Internal.Eval.Gens2S.sortSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.sortSteps

/-- info: 'Diagram.Internal.Eval.Gens2S.ctrIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.ctrIso

/-- info: 'Diagram.Internal.Eval.Gens3S.mergeVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.mergeVal

/-- info: 'Diagram.Internal.Eval.Gens3S.mstepVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.mstepVal

/-- info: 'Diagram.Internal.Eval.Gens3S.evalCell3H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.evalCell3H

/-- info: 'Diagram.Internal.Eval.Gens3S.evalCell3H_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.evalCell3H_unique

/-- info: 'Diagram.Internal.Eval.grayFarIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.grayFarIso

/-- info: 'Diagram.Internal.Eval.Gens2S.farIchg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.farIchg

/-- info: 'Diagram.Internal.Eval.Gens2S.evalEv3At_inCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.evalEv3At_inCtx

/-- info: 'Diagram.Internal.Eval.pair_ok₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.pair_ok₂

/-- info: 'Diagram.Internal.Eval.pair_ok₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.pair_ok₁

/-- info: 'Diagram.Internal.Eval.pair_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.pair_end

/-- info: 'Diagram.Internal.Eval.Gens2S.ichgEv3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.ichgEv3

/-- info: 'Diagram.Internal.Eval.Gens2S.blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.blk

/-- info: 'Diagram.Internal.Eval.Gens2S.blk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.blk_append

/-- info: 'Diagram.Internal.Eval.Gens2S.blkNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.blkNat

/-- info: 'Diagram.Internal.Eval.Gens2S.blkBraid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens2S.blkBraid

/-- info: 'Diagram.Internal.Eval.decodeIchg4_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.decodeIchg4_sound

/-- info: 'Diagram.Internal.Eval.decodeIchg4_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.decodeIchg4_complete

/-- info: 'Diagram.Internal.Eval.Gens3S.evalIchg4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.evalIchg4

/-- info: 'Diagram.Internal.Eval.resolve4I_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.resolve4I_sound

/-- info: 'Diagram.Internal.Eval.resolve4I_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.resolve4I_complete

/-- info: 'Diagram.Internal.Eval.seqS4_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.seqS4_unique

/-- info: 'Diagram.Internal.Eval.Resolution4I.ext_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Resolution4I.ext_tagged

/-- info: 'Diagram.Internal.Eval.Cell.resolve4I?_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Cell.resolve4I?_eq

/-- info: 'Diagram.Internal.Eval.evalCell4I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalCell4I

/-- info: 'Diagram.Internal.Eval.evalCell4I_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.evalCell4I_unique

/-- info: 'Diagram.Internal.Eval.Gens3S.ctrStep_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.ctrStep_blk

/-- info: 'Diagram.Internal.Eval.Gens3S.cellStep_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.cellStep_pre

/-- info: 'Diagram.Internal.Eval.Gens3S.cellStep_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.cellStep_post

/-- info: 'Diagram.Internal.Eval.Gens3S.thru_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.thru_src

/-- info: 'Diagram.Internal.Eval.Gens3S.thru_tgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.thru_tgt

/-- info: 'Diagram.Internal.Eval.Gens3S.thruVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Internal.Eval.Gens3S.thruVal
