import Diagram.Typing.ConeApex
import Diagram.Tactic.Internal

/-! # K2 apex of atomic cones and non-degeneracy: an example and axiom audit -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2ConeApexTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

set_option maxRecDepth 100000

/-- Non-degeneracy from the general theorem: only label lawfulness is decided. -/
example : ConesNondeg Mon := conesNondeg_of_lawful (labelLawful?_sound (by decide +kernel))

end K2ConeApexTest

/-- info: 'Diagram.Typing.apex_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms apex_typed

/-- info: 'Diagram.Typing.conesNondeg_of_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conesNondeg_of_lawful
