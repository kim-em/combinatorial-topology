module

public import FCT.Alexander.NecklaceTurn

/-!
# Tests for the straightness of polygons along the middle square

Checks for `FCT.Alexander.NecklaceTurn`: dropping a vertex of a simple polygon, and the points of
the line through two points with the same chart coordinates off one coordinate.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- Dropping the first vertex of a simple polygon leaves a path with distinct vertices. -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] {p : E} {l : List E}
    (h : IsSimplePolygon (p :: l)) : l.Nodup :=
  h.isSimplePath_of_cons.1

/-- A point agreeing with `x` in the chart is the start of the line through `x` and any `y` with
the same coordinates off `j`. -/
example {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {x y : Fin 3 → ℝ} {j : Fin 3}
    (h : ∀ k, k ≠ j → e x k = e y k) : x = AffineMap.lineMap x y (0 : ℝ) :=
  chart_eq_lineMap_of_coord (fun k hk => ⟨h k hk, (h k hk)⟩) (by ring)

end FCT.Geometry.AlexanderTests
