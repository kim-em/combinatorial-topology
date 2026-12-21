import Diagram.Theory.Shape
import Diagram.Core.Address
import Diagram.Core.Codec
import Diagram.Core.Examples

/-! Axiom audit of the K0 theorems: standard axioms only. -/

open Diagram.Core Diagram.Theory.Shape

/--
info: 'Diagram.Theory.Shape.denseToSparse_sparseToDense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms denseToSparse_sparseToDense

/--
info: 'Diagram.Theory.Shape.sparseToDense_denseToSparse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms sparseToDense_denseToSparse

/--
info: 'Diagram.Theory.Shape.denseMap_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms denseMap_mono

/--
info: 'Diagram.Theory.Shape.regDual_denseMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms regDual_denseMap

/--
info: 'Diagram.Theory.Shape.bodiesMap_eq_ofFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bodiesMap_eq_ofFn

/--
info: 'Diagram.Theory.Shape.ZMap.id_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZMap.id_ok

/--
info: 'Diagram.Core.Address.ofNats?_toNats' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Address.ofNats?_toNats

/--
info: 'Diagram.Core.Diag.ofTree?_toTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Diag.ofTree?_toTree

/--
info: 'Diagram.Core.HeightIn.ofNat?_toNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HeightIn.ofNat?_toNat

/-! A small concrete instance of the decode theorem: the sparse forward leg of
`m` against `f ⊗ f` decodes to one body over both source cospans, singular map
`[0, 0]`, regular map `[0, 2]`. -/

section
open Diagram.Core.Examples

example : (sparseToDense (Rew.id 0) [cf, cf] mFwd).map (bodiesMap 0) = some [0, 0] := by
  decide
end
