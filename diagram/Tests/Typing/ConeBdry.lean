import Diagram.Typing.ConeBdry
import Diagram.Tactic.Internal
import Diagram.Tactic.Template.Internal

/-! # K2 atomic cones typed from typed boundaries: examples and axiom audit

The kernel decides `boundariesTyped?` (no `native_decide`) for the shipped test signatures of
`Tests/Typing/ConesTyped.lean`, relations included, and `boundariesTyped?_sound` turns the
checks into `BoundariesTyped`. The general theorem `conesTyped_of_boundaries` then gives
`ConesTyped` from `BoundariesTyped` and lawful labels, which the kernel decides too. The
monoid and the adjunction are left out of this second step: deciding `LabelLawful` for their
label tables in the kernel costs more memory than a test file may use. Their cones are decided
directly in `Tests/Typing/ConesTyped.lean`. -/

open Diagram.Internal Diagram.Typing Diagram.Core Diagram.Theory.Template Free

namespace K2ConeBdryTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

diagram_signature EH where
  object x
  cell a b : id x => id x

diagram_signature EH3 where
  object x
  cell a b : id (id x) => id (id x)

diagram_signature EH4 where
  object x
  cell a b : id x => id x
  cell h : a ; b => b ; a
  cell k : b ; a => a ; b
  cell w : h ; k => id (a ; b)

diagram_signature Walk where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

diagram_signature Beads where
  object x
  arrow a b : x -> x
  cell α : a => a
  cell β : b => b

diagram_signature UC where
  object x
  arrow f g : x -> x
  cell e : f => id x
  cell u : id x => f

diagram_signature Adj3 where
  object x y
  arrow f : x -> y
  arrow g : y -> x
  cell eta : id x => f g
  cell eps : g f => id y
  cell alpha : f => f
  cell alphaM : g => g
  cell cuspL : (eta f) ; (f eps) => id f
  cell cuspL' : id f => (eta f) ; (f eps)
  cell cuspR : (g eta) ; (eps g) => id g
  cell cuspR' : id g => (g eta) ; (eps g)
  cell rotCup : eta ; (alpha g) => eta ; (f alphaM)
  cell rotCap : (alphaM f) ; eps => (g alpha) ; eps
  relation cuspL_inv : cuspL' ; cuspL = id (id f)

/-- The walking monoid as a T0 internal template, compiled to a K1 presentation. -/
diagram_template IMonoid internal where
  object a
  generator mu : a a → a
  generator eta : → a
  relation assoc : (mu ⊗ᶠ wires [a]) ≫ᶠ mu = (wires [a] ⊗ᶠ mu) ≫ᶠ mu
  relation unit_left : (eta ⊗ᶠ wires [a]) ≫ᶠ mu = wires [a]

diagram_signature IMonoidK from IMonoid

set_option maxRecDepth 100000

/-! ### Declared boundaries, relations included -/

theorem bdryMon : BoundariesTyped Mon := boundariesTyped?_sound (by decide +kernel)
theorem bdryEH : BoundariesTyped EH := boundariesTyped?_sound (by decide +kernel)
theorem bdryEH3 : BoundariesTyped EH3 := boundariesTyped?_sound (by decide +kernel)
theorem bdryEH4 : BoundariesTyped EH4 := boundariesTyped?_sound (by decide +kernel)
theorem bdryWalk : BoundariesTyped Walk := boundariesTyped?_sound (by decide +kernel)
theorem bdryBeads : BoundariesTyped Beads := boundariesTyped?_sound (by decide +kernel)
theorem bdryUC : BoundariesTyped UC := boundariesTyped?_sound (by decide +kernel)
theorem bdryAdj3 : BoundariesTyped Adj3 := boundariesTyped?_sound (by decide +kernel)
theorem bdryIMonoidK : BoundariesTyped IMonoidK := boundariesTyped?_sound (by decide +kernel)

/-! ### Atomic cones from typed boundaries -/

example : ConesTyped EH :=
  conesTyped_of_boundaries (labelLawful?_sound (by decide +kernel)) bdryEH
example : ConesTyped EH3 :=
  conesTyped_of_boundaries (labelLawful?_sound (by decide +kernel)) bdryEH3
example : ConesTyped EH4 :=
  conesTyped_of_boundaries (labelLawful?_sound (by decide +kernel)) bdryEH4
example : ConesTyped Walk :=
  conesTyped_of_boundaries (labelLawful?_sound (by decide +kernel)) bdryWalk
example : ConesTyped Beads :=
  conesTyped_of_boundaries (labelLawful?_sound (by decide +kernel)) bdryBeads
example : ConesTyped UC :=
  conesTyped_of_boundaries (labelLawful?_sound (by decide +kernel)) bdryUC
example : ConesTyped IMonoidK :=
  conesTyped_of_boundaries (labelLawful?_sound (by decide +kernel)) bdryIMonoidK

/-- info: 'Diagram.Typing.conesTyped_of_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conesTyped_of_boundaries

/-- info: 'Diagram.Typing.pointTypedD_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pointTypedD_end

/-- info: 'Diagram.Typing.glob_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms glob_dec

end K2ConeBdryTest
