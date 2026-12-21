import Diagram.Tactic.Internal
import Diagram.Tactic.Template.Internal
import Diagram.Core.Examples

/-!
# Internal presentations in the T0 registry; T0 internal templates as K1 presentations

`diagram_signature` registers its presentation as a template of mode `internal` in the single
T0 registry.  `diagram_signature P from T` compiles a T0 internal template `T` (declared with
`diagram_template T internal where …`) to a checked K1 presentation: its relations become
checked parallel equations (relations of the truncated presentation), its generators 2-cells
with the declared ordered ports.
-/

open Diagram.Core Diagram.Internal Diagram.Theory.Template Free

namespace K1RegistryTest

diagram_signature Walk where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

/--
info: template K1RegistryTest.Walk (schema 1, version 1)
binding: none
parents: []
uses: []
telescope:
  ⏎
generators:
  A : [] → [] [box]
  B : [] → [] [box]
  f : [] → [] [box]
  g : [] → [] [box]
  alpha : [f] → [g] [box]
laws:
-/
#guard_msgs in
#diagram_template Walk

/-- The walking monoid, as a T0 internal template. -/
diagram_template IMonoid internal where
  object a
  generator mu : a a → a
  generator eta : → a
  relation assoc : (mu ⊗ᶠ wires [a]) ≫ᶠ mu = (wires [a] ⊗ᶠ mu) ≫ᶠ mu
  relation unit_left : (eta ⊗ᶠ wires [a]) ≫ᶠ mu = wires [a]

/-- …compiled to a K1 presentation: `star`, the arrow `a`, the 2-cells `mu`, `eta`, and the
two relations as checked equations of 2-diagrams. -/
diagram_signature IMonoidK from IMonoid

example : IMonoidK.pres.gens.map (·.name) = ["star", "a", "mu", "eta", "assoc", "unit_left"] := by
  decide
example : IMonoidK.pres.gens.map (·.kind) = [.cell, .cell, .cell, .cell, .relation, .relation] := by
  decide
/-- The relation's two sides are parallel 2-diagrams over the lower signature. -/
example : IMonoidK.assoc.n = 2 := rfl
/-- `mu` is K0's multiplication, up to renaming: the same shape and labels. -/
example : (IMonoidK.mu : Diag 2) = Diagram.Core.Examples.mult := by decide

-- A relation is not a cell.
/-- error: diagram [rule/unlicensed]: `assoc` is a relation, not a cell -/
#guard_msgs in
example : Cell IMonoidK 2 (diagram% IMonoidK (a a)) IMonoidK.a := by
  diagram internal using IMonoidK
    start diagram% IMonoidK (a a)
    attach assoc at target
    finish IMonoidK.a

example : Cell IMonoidK 2 (diagram% IMonoidK (a a a)) IMonoidK.a := by
  diagram internal using IMonoidK
    start diagram% IMonoidK (a a a)
    attach mu at target #1
    attach mu at target
    finish IMonoidK.a

-- The `uses` field records the source template.
/--
info: template K1RegistryTest.IMonoidK (schema 1, version 1)
binding: none
parents: []
uses: [K1RegistryTest.IMonoid]
telescope:
  ⏎
generators:
  star : [] → [] [box]
  a : [] → [] [box]
  mu : [a, a] → [a] [merge]
  eta : [] → [a] [unit]
laws:
  assoc ↔ : [] ⟶ []
  unit_left ↔ : [] ⟶ []
-/
#guard_msgs in
#diagram_template IMonoidK

end K1RegistryTest
