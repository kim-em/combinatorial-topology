module

public meta import Diagram.Tactic.Braided
public import Diagram.Tactic.Braided
public meta import Diagram.Tactic.Select
public import Diagram.Tactic.Select

/-!
# The diagram tactics on 2-cells of a bicategory (T1 breadth)

The tactics `diagram_show`, `diagram_rw … at i j`, `diagram_rw … at {i, j, …}`,
`diagram_rw [rule] (occ n)?` (pattern-directed), `diagram_exchange`, `diagram_insert` and
`diagram_close` accept goals between 2-cells of a bicategory (whose hom-category is not
monoidal).  Nothing new to learn: the same syntax, the same occurrence invariant (layer `k` is the
`k`-th displayed `≫`-factor), with regions being the objects of the bicategory (shown by
`diagram_show`), and coherence proved by the compiled bicategory prover with Mathlib's
`bicategory` as the fallback.

There is no bicategory-specific elaborator: the tactics of `Diagram.Tactic.Conventional`,
`Diagram.Tactic.Braided` and `Diagram.Tactic.Select` run on the shared engine
(`Diagram.Conventional.Layered`), which dispatches on the kind of morphism.  This module only
gathers them, as the entry point for bicategory users.
-/
