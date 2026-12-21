import Diagram.Typing.NbhdMin
import Diagram.Typing.SoundAll
import Diagram.Typing.PointDec
import Diagram.Tactic.Internal

/-! # K2 neighbourhood minimality: instance and axiom audit -/

open Diagram.Internal Diagram.Typing Diagram.Core Diagram.Theory.Shape

namespace K2NbhdTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f

/-- On the decoded atomic cone of `m`, the neighbourhood of every point is cut out, and is
exactly the down-set of the point. -/
example : ∃ X, decD Mon.sig 2 Mon.m = some X ∧ ∀ p, (PtOps.iter (labLevel Mon.sig) 2).le X p p →
    ∃ e, (NbOps.iter (labLevel Mon.sig) 2).nbhd X p = some e ∧
      (∃ N, (NbOps.iter (labLevel Mon.sig) 2).restrict X e = some N) ∧
      ∀ q, inImg q e ↔ (PtOps.iter (labLevel Mon.sig) 2).le X q p := by
  obtain ⟨X, hX, hok⟩ := decD_sound (sig := Mon.sig) (labelLawful?_sound (by decide +kernel)) 2
    (d := Mon.m) (by decide +kernel)
  exact ⟨X, hX, fun p hp => nbhd_spec _ 2 hok hp⟩

/-- Code points are Dorn's points: on `m`, every code point has its minimal neighbourhood. -/
example : ∀ p ∈ Diagram.Typing.points Mon.sig 2 Mon.m, ∃ D, decD Mon.sig 2 Mon.m = some D ∧
    ∃ e, (NbOps.iter (labLevel Mon.sig) 2).nbhd D p = some e ∧
      (∃ N, (NbOps.iter (labLevel Mon.sig) 2).restrict D e = some N) ∧
      ∀ q, inImg q e ↔ (PtOps.iter (labLevel Mon.sig) 2).le D q p :=
  fun _ hp => nbhd_points (labelLawful?_sound (by decide +kernel)) 2 (by decide +kernel) hp

/-- The two label readings agree on concrete points of `m` (the centre and a regular point). -/
example : ((decD Mon.sig 2 Mon.m).bind fun D => labD Mon.sig 2 D [.singular 0, .singular 0]) =
    labelAt Mon.sig 2 Mon.m [.singular 0, .singular 0] := by decide +kernel
example : ((decD Mon.sig 2 Mon.m).bind fun D => labD Mon.sig 2 D [.regular 0, .singular 1]) =
    labelAt Mon.sig 2 Mon.m [.regular 0, .singular 1] := by decide +kernel
example : (labelAt Mon.sig 2 Mon.m [.singular 0, .singular 0]).isSome := by decide +kernel

/-- info: 'Diagram.Typing.mem_points_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_points_iff
/-- info: 'Diagram.Typing.labelAt_eq_labD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms labelAt_eq_labD
/-- info: 'Diagram.Typing.localTyped_iff_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_iff_dense
/-- info: 'Diagram.Typing.nbhd_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbhd_points
/-- info: 'Diagram.Typing.PtBnd.iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PtBnd.iter
/-- info: 'Diagram.Typing.nbhd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbhd_spec
/-- info: 'Diagram.Typing.nbhd_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbhd_minimal
/-- info: 'Diagram.Typing.nbhd_downClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbhd_downClosed

end K2NbhdTest
