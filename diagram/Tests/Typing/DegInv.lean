import Diagram.Typing.DegInv

/-! # K2 pullback theory and degeneracy invariance: axiom audit

The theorems of `Diagram.Typing.Pullback` (restriction and pullback of valid maps) and
`Diagram.Typing.DegInv` (invariance of local typing under every degeneracy) use only the
standard axioms. -/

open Diagram.Typing

namespace K2DegInvTest

/-- info: 'Diagram.Typing.goodZ_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goodZ_uniq
/-- info: 'Diagram.Typing.restrictZ_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restrictZ_ok
/-- info: 'Diagram.Typing.pullbackZ_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pullbackZ_ok
/-- info: 'Diagram.Typing.pullbackZ_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pullbackZ_comp
/-- info: 'Diagram.Typing.PbBnd.iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PbBnd.iter
/-- info: 'Diagram.Typing.nbhd_restrict_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbhd_restrict_ok
/-- info: 'Diagram.Typing.nbhdValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbhdValid
/-- info: 'Diagram.Typing.localTypedD_topDeg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_topDeg'
/-- info: 'Diagram.Typing.pbDeg_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pbDeg_iter
/-- info: 'Diagram.Typing.degImg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms degImg
/-- info: 'Diagram.Typing.nbRes_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nbRes_deg
/-- info: 'Diagram.Typing.localTypedD_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_deg
/-- info: 'Diagram.Typing.localTypedD_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedD_nf
/-- info: 'Diagram.Typing.localTyped_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_deg
/-- info: 'Diagram.Typing.localTyped_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_nf
/-- info: 'Diagram.Typing.localTyped_iff_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTyped_iff_nf

end K2DegInvTest
