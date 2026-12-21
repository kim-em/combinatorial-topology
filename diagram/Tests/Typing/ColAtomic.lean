import Diagram.Typing.ColAtomicShape
import Diagram.Tactic.Internal

/-! # K2 per-column atomicity from typing: an instance of `ConesUF` and the axiom audit -/

open Diagram.Typing

namespace K2ColAtomicTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

set_option maxRecDepth 100000

/-- The atomic cones of the monoid presentation, up to the associator, are unit-free. -/
theorem mon_uf : ConesUF Mon := conesUF?_sound (by decide +kernel)

end K2ColAtomicTest

/-- info: 'Diagram.Typing.ufB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ufB_iff

/-- info: 'Diagram.Typing.conesUF?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conesUF?_sound

/-- info: 'Diagram.Typing.refSide_ok_uf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refSide_ok_uf

/-- info: 'Diagram.Typing.point_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms point_nf

/-- info: 'Diagram.Typing.colAtomic_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms colAtomic_of_typed

/-- info: 'Diagram.Typing.topDeg_of_rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms topDeg_of_rigid

/-- info: 'Diagram.Typing.deg3_topDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deg3_topDeg

/-- info: 'Diagram.Typing.colAtomic_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms colAtomic_shape

/-- info: 'Diagram.Typing.restrict_slUF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restrict_slUF

/-- info: 'Diagram.Typing.pb_slUF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pb_slUF

/-- info: 'Diagram.Typing.dec3_slUF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dec3_slUF

/-- info: 'Diagram.Typing.nbRes_slices1UF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbRes_slices1UF

/-- info: 'Diagram.Typing.colAtomic_shape_uf3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms colAtomic_shape_uf3

/-- info: 'Diagram.Typing.topDeg_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms topDeg_square

/-- info: 'Diagram.Typing.unhit_topDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unhit_topDeg

/-- info: 'Diagram.Typing.colAtomic_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms colAtomic_full

