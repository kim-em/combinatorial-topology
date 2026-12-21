import Diagram.Typing.AttachTyped
import Diagram.Typing.AttachUp
import Diagram.Typing.WhiskChecks
import Diagram.Typing.AttachSource
import Diagram.Tactic.Internal

/-! # K2 attach and tensor from checks: examples and axiom audit

Whiskered codes are checked (`Diagram.Typing.CheckWhisker`), embeddings of 1-diagrams split
their target (`Diagram.Typing.Embed`), and boundaries of typed diagrams are typed
(`Diagram.Typing.Boundary`). Together they give attaching and tensoring in dimension 2 from the
checks alone (`Diagram.Typing.AttachTyped`). The kernel confirms an instance; the theorems are
audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2AttachTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f

set_option maxRecDepth 100000

/-- `m` attached to the target of `m` at the first position of `f f f` is typed. -/
example : ∃ a, attachTarget (Diag.whiskerLeft0 Mon.f 1 Mon.m) Mon.m [0] = .ok a ∧
    LocalTyped Mon 2 a := ⟨_, rfl, by decide⟩

/-- The embeddings of `f f` in `f f f` are the positions `0` and `1`. -/
example : embeddings Mon.sig 1 (Diag.src Mon.m) (Diag.mk (Diag.src Mon.m).src
    ((Diag.src Mon.m).cospans ++ (Diag.src Mon.m).cospans.take 1)) = .ok [[0], [1]] := by
  decide

/-- The monoid's atomic cones are non-degenerate. -/
example : conesNondeg? Mon = true := by decide

/-- So the boundary hypothesis of `localTyped_attach2` holds for the monoid. -/
example : ConesNondeg Mon := conesNondeg?_sound (by decide)

diagram_signature EH where
  object x
  cell a b : id x => id x

/-- The Eckmann–Hilton scalars' atomic cones are non-degenerate. -/
example : ConesNondeg EH := conesNondeg?_sound (by decide)

/-- info: 'Diagram.Typing.conesNondeg?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conesNondeg?_sound
/-- info: 'Diagram.Typing.checkR_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkR_append
/-- info: 'Diagram.Typing.checkR_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkR_prepend
/-- info: 'Diagram.Typing.checkD_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkD_append
/-- info: 'Diagram.Typing.checkD_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkD_split
/-- info: 'Diagram.Typing.walkEnd_checkR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walkEnd_checkR
/-- info: 'Diagram.Typing.walk_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_glob
/-- info: 'Diagram.Typing.walkCheck_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walkCheck_map
/-- info: 'Diagram.Typing.checkD_whiskR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkD_whiskR
/-- info: 'Diagram.Typing.checkD_whiskL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkD_whiskL
/-- info: 'Diagram.Typing.check_whiskerRight0_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_whiskerRight0_one
/-- info: 'Diagram.Typing.check_whiskerLeft0_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_whiskerLeft0_one
/-- info: 'Diagram.Typing.mem_embeddings1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_embeddings1
/-- info: 'Diagram.Typing.split_of_embeddings1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_of_embeddings1
/-- info: 'Diagram.Typing.check_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_prefix
/-- info: 'Diagram.Typing.check_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_suffix
/-- info: 'Diagram.Typing.localTypedD_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_reg
/-- info: 'Diagram.Typing.localTyped_tgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_tgt
/-- info: 'Diagram.Typing.localTyped_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_src
/-- info: 'Diagram.Typing.localTyped_comp_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_comp_check
/-- info: 'Diagram.Typing.tgt_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tgt_glob
/-- info: 'Diagram.Typing.localTyped_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_three
/-- info: 'Diagram.Typing.localTyped_attach2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_attach2
/-- info: 'Diagram.Typing.localTyped_tensor2_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_tensor2_of_check

/-- info: 'Diagram.Typing.shift_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shift_shift
/-- info: 'Diagram.Typing.sh_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sh_cons
/-- info: 'Diagram.Typing.split_of_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_of_embeddings
/-- info: 'Diagram.Typing.localTyped_sh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_sh
/-- info: 'Diagram.Typing.localTyped_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_attach

/-- info: 'Diagram.Typing.CtxOK.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CtxOK.succ
/-- info: 'Diagram.Typing.compS_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compS_prepend
/-- info: 'Diagram.Typing.compS_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compS_append
/-- info: 'Diagram.Typing.ctxOK_LA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ctxOK_LA
/-- info: 'Diagram.Typing.ctxOK_RA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ctxOK_RA
/-- info: 'Diagram.Typing.whiskChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms whiskChecks
/-- info: 'Diagram.Typing.localTyped_attach'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_attach'

/-- info: 'Diagram.Typing.attachSource_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms attachSource_eq
/-- info: 'Diagram.Typing.source_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms source_ctx
/-- info: 'Diagram.Typing.localTyped_attachSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_attachSource
/-- info: 'Diagram.Typing.localTyped_attachAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_attachAt

end K2AttachTest
