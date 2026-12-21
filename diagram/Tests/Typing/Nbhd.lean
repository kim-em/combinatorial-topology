import Diagram.Typing.NbhdMin
import Diagram.Typing.SoundAll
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
