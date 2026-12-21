import Diagram.Typing.ConesTyped
import Diagram.Tactic.Internal

/-! # K2 atomic cones are typed: examples and axiom audit

The kernel decides `conesTyped?` (no `native_decide`) for the monoid with its associator and for
the Eckmann–Hilton scalars, and `conesTyped?_sound` turns that into `ConesTyped`. The general
lemmas are audited for axioms. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2ConesTypedTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

diagram_signature EH where
  object x
  cell a b : id x => id x

set_option maxRecDepth 100000

/-- Every atomic cone of the monoid, the associator's included, is typed. -/
example : ConesTyped Mon := conesTyped?_sound (by decide +kernel)

/-- Every atomic cone of the Eckmann–Hilton scalars is typed. -/
example : ConesTyped EH := conesTyped?_sound (by decide +kernel)

/-- info: 'Diagram.Typing.conesTyped?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conesTyped?_sound

/-- info: 'Diagram.Typing.pointTypedD_reg_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pointTypedD_reg_up

/-- info: 'Diagram.Typing.localTypedD_iff_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_iff_parts

end K2ConesTypedTest
