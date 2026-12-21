module

public meta import Diagram.Conventional.Convolution
public import Diagram.Conventional.Convolution

/-!
# `diagram_convolution around a`

Reduces an equation `l = r` of morphisms `M ⟶ N` (with `M` a comonoid and `N` a monoid) to the two
string-diagram goals `left : l ⋆ a = 1` and `right : a ⋆ r = 1` of the convolution monoid, written
out as `Δ ≫ l ▷ M ≫ N ◁ a ≫ μ = ε ≫ η` and `Δ ≫ a ▷ M ≫ N ◁ r ≫ μ = ε ≫ η`
("left inverse equals right inverse", via `Diagram.Conventional.conv_eq_of_inverses`).
-/

public meta section

/-- `diagram_convolution around a` turns `l = r` into the goals `left : l ⋆ a = 1` and
`right : a ⋆ r = 1` in the convolution monoid, as string diagrams. -/
macro "diagram_convolution" " around " a:term : tactic =>
  `(tactic| refine Diagram.Conventional.conv_eq_of_inverses $a ?left ?right)
