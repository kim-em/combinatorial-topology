import Diagram.Tactic.Internal
import Tests.Internal.EckmannHilton

/-!
# Fixtures of the n-dimensional viewer (M3): Eckmann–Hilton in dimensions 3 and 4

Independent Lean fixtures (PLAN §9.2: no H runtime or file fixture): every diagram here is a
literal code over a `diagram_signature`, checked by the kernel.

* `K1EckmannHiltonTest.halfBraidCell : Cell EH 3 ab ba` — the Eckmann–Hilton half braid
  (contract `a ; b` onto the side-by-side diagram, then expand onto `b ; a`), the M3 headline
  example, imported from `Tests.Internal.EckmannHilton`.
* `EH4` — the scalars `a b`, the two half braids as generating 3-cells `h : a ; b ⇛ b ; a`,
  `k : b ; a ⇛ a ; b`, and a 4-cell `w : h ; k ⇛ id (a ; b)` cancelling the full braid.
  `wCell : Cell EH4 4 (h ; k) (id (a ; b))` is its atomic double cone: a 4-diagram with one
  event, whose 3-dimensional frames are `h ; k`, the singular slice of `w`, and `id (a ; b)`.
* `Mon` — a monoid object `m : f f ⇒ f` with associativity as a 3-cell: `assocCell` has frames
  with wires (`(m f) ; m`, the singular slice of `assoc`, `(f m) ; m`).
-/

open Diagram.Core Diagram.Internal

namespace Diagram.Tests.NScene

diagram_signature EH4 where
  object x
  cell a b : id x => id x
  cell h : a ; b => b ; a
  cell k : b ; a => a ; b
  cell w : h ; k => id (a ; b)

/-- `a ; b`. -/
def ab4 : Diag 2 := diagram% EH4 (a ; b)
/-- `h ; k`, the full braid. -/
def hk : Diag 3 := diagram% EH4 (h ; k)
/-- `id (a ; b)`. -/
def idab : Diag 3 := diagram% EH4 (id (a ; b))

/-- The 4-cell `w`, checked. -/
def wCell : Cell EH4 4 hk idab := ⟨EH4.w, by decide, by decide⟩

/-- A monoid object, with associativity as a generating 3-cell: frames with wires. -/
diagram_signature Mon where
  object A
  arrow f : A -> A
  cell m : f f => f
  cell assoc : (m f) ; m => (f m) ; m

/-- `assoc`, checked: `(m ⊗ f) ; m ⇛ (f ⊗ m) ; m`. -/
def assocCell : Cell Mon 3 (diagram% Mon ((m f) ; m)) (diagram% Mon ((f m) ; m)) :=
  ⟨Mon.assoc, by decide, by decide⟩

/-- Boundaries of the internal-editor fixtures: `f f f ⇛ f` (two multiplications) and
`(m f) ; m ⇛ (f m) ; m` (associativity). -/
def fff : Diag 1 := diagram% Mon (f f f)
def f1 : Diag 1 := diagram% Mon (f)
def monL : Diag 2 := diagram% Mon ((m f) ; m)
def monR : Diag 2 := diagram% Mon ((f m) ; m)

/-- The half braid of `Tests.Internal.EckmannHilton`, re-exported. -/
abbrev halfBraidCell := K1EckmannHiltonTest.halfBraidCell

end Diagram.Tests.NScene
