module

public import FCT.Alexander.NecklaceChain

/-!
# Tests for arc systems and wall edges

Checks for `FCT.Alexander.NecklaceChain`: a simple polygon is recovered from its edges as a
system with no crossing arcs, and joining two simple paths at a common end gives a simple path
whose reverse is simple.
-/

open Set

namespace FCT.Geometry.AlexanderTests

/-- All edges of a simple polygon, with no crossing arcs, make up the polygon again. -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {g : List E}
    (hg : IsSimplePolygon g) :
    ∃ N : Finset (List E), (∀ l ∈ N, IsSimplePolygon l) ∧ ⋃ l ∈ N, polygonSet l = polygonSet g := by
  obtain ⟨N, hN, -, hU⟩ := exists_simplePolygons_of_edges hg (cycleEdges g).toFinset
    (fun e he => List.mem_toFinset.1 he) ∅ (by simp) (by simp) (by simp) (by simp)
    (fun e he f hf _ => ⟨fun ⟨a, ha, _⟩ => absurd ha (Finset.notMem_empty a),
      fun _ => by simp [he, hf]⟩)
  refine ⟨N, hN, ?_⟩
  rw [hU, polygonSet_eq_biUnion hg.ne_nil]
  ext x
  simp

/-- Two simple paths meeting only in a common end join up to a simple path, and so does the
reverse. -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] {x y z : E} {A B : List E}
    (hA : IsSimplePath (x :: (A ++ [y]))) (hB : IsSimplePath (y :: (B ++ [z])))
    (hmeet : pathSet (x :: (A ++ [y])) ∩ pathSet (y :: (B ++ [z])) ⊆ {y}) :
    IsSimplePath (x :: (A ++ y :: (B ++ [z]))).reverse :=
  (hA.join hB hmeet).reverse

end FCT.Geometry.AlexanderTests
