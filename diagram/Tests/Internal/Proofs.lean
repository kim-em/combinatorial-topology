import Diagram.Tactic.Internal
import Diagram.Internal.Lens
import Diagram.Internal.Dense
import Diagram.Internal.Cod
import Diagram.Internal.ConeMap
import Diagram.Internal.CompCheck

/-! Ruling (5) of K1: the block lens, the one-level checker/dense agreement and the
sparse/dense composition agreement — concrete instances and an axiom audit. -/

open Diagram.Internal Diagram.Core

namespace K1ProofsTest

diagram_signature LMon where
  object x
  arrow f : x -> x
  cell m : f f => f

/-- `(m f) ; m` and `(f m) ; m` differ only in their first block. -/
example : Diag.replaceBlock (diagram% LMon ((m f) ; m)) 0 1 (diagram% LMon (f m)) =
    diagram% LMon ((f m) ; m) := by decide

/-- Selecting the second block of `(m f) ; m` gives `m` (out of `f f`). -/
example : (Diag.block LMon.sig (diagram% LMon ((m f) ; m)) 1 1).toOption = some LMon.m := by
  decide +kernel

/-- Replacement with fixed interface is checked by the lens theorem, not recomputed. -/
example : Diag.check LMon.sig (Diag.replaceBlock (diagram% LMon ((m f) ; m)) 0 1
    (diagram% LMon (f m))) = .ok () :=
  (replaceBlock_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).1

/-- info: 'Diagram.Internal.block_replaceBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block_replaceBlock
/-- info: 'Diagram.Internal.replaceBlock_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replaceBlock_block
/-- info: 'Diagram.Internal.replaceBlock_replaceBlock' depends on axioms: [propext] -/
#guard_msgs in
#print axioms replaceBlock_replaceBlock
/-- info: 'Diagram.Internal.replaceBlock_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replaceBlock_ok
/-- info: 'Diagram.Internal.walk_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_ok_iff
/-- info: 'Diagram.Internal.check_iff_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_iff_dense
/-- info: 'Diagram.Internal.zigzag_ok_of_sliceOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zigzag_ok_of_sliceOK
/-- info: 'Diagram.Internal.mergeSegs_segMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mergeSegs_segMap
/-- info: 'Diagram.Internal.compS_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compS_dense
/-- info: 'Diagram.Internal.codOK_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms codOK_ops
/-- info: 'Diagram.Internal.check_iff_zigzag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_iff_zigzag

/-- The forward leg of `m`'s atomic cone (the 1-rewrite from `f f` to its singular slice, one
cone) has a valid dense map (`ZMap.OK`): the checker's acceptance, by `decide`, feeds the cone
theorem. -/
example : ∃ sl, slicesAux (ops LMon.sig 0) (Diag.src (diagram% LMon (f f)))
    (Diag.cospans (diagram% LMon (f f))) = .ok sl ∧
    ∀ c ∈ (show List (Cone (Rew 0)) from
      (match Diag.cospans LMon.m with | c :: _ => c.fwd | [] => Rew.id 1)), ∃ ts,
      (ops LMon.sig 0).checkR c.body.target.fwd (sl.getD (2 * c.index) default) = .ok ts ∧
      (coneZMap (ops LMon.sig 0) sl c ts).OK :=
  ops_checkR_coneZMap_ok LMon.sig 0
    (d' := match Diag.slices LMon.sig LMon.m with | .ok (_ :: s :: _) => s | _ => LMon.f)
    (by decide) (by decide)

/-- info: 'Diagram.Internal.coneZMap_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coneZMap_ok
/-- info: 'Diagram.Internal.ops_checkR_coneZMap_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ops_checkR_coneZMap_ok
/-- info: 'Diagram.Internal.compOK_succOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compOK_succOps

end K1ProofsTest
