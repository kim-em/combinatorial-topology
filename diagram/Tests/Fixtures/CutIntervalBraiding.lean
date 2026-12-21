module

public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Fixture `cut-interval-braiding`: Lean side

The denotation recorded in `Fixtures/examples/cut-interval-braiding.json`: one braiding
followed by a multiplication with two equal input ports, `(β_ A A).hom ≫ μ : A ⊗ A ⟶ A`.

* `denotation` fixes the statement every package must read the fixture as.
* `comm_close` is the expected `InterpEq` witness under the `CommMonoid` template.
  Without `IsCommMonObj` the fixture expects `close` to fail with `coherence/failed`
  (an error, not a refutation).
-/

@[expose] public section

namespace Diagram.Fixtures.CutIntervalBraiding

open CategoryTheory MonoidalCategory MonObj

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (A : C) [MonObj A]

/-- The fixture's denotation, layer 1 then layer 2 (diagrammatic order). -/
abbrev denotation : A ⊗ A ⟶ A := (β_ A A).hom ≫ μ

/-- Expected `InterpEq` witness in the commutative case. -/
theorem comm_close [IsCommMonObj A] : denotation A = μ := IsCommMonObj.mul_comm A

end Diagram.Fixtures.CutIntervalBraiding
