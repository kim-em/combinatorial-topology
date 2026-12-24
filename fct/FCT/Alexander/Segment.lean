module

public import Mathlib.Analysis.Convex.Between

/-!
# Splitting a segment at an interior point

For a point `y` of the segment `[x, z]` in a module over a linearly ordered field,
`[x, y] ∪ [y, z] = [x, z]` (`segment_union_segment_of_mem`). Mathlib has the betweenness calculus
(`Wbtw.trans_left_right`, `wbtw_smul_vadd_smul_vadd_of_nonneg_of_le`) but not this identity of
sets. Together with `image_segment` it is how the planar ear move of the native Alexander theorem
(PLAN §5.2 W3, step 5) straightens the two edges at an ear onto the diagonal.

Only Mathlib is imported; the statements are written in Mathlib's generality and naming, to move
upstream to `Mathlib.Analysis.Convex.Between`.
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- Of two points of a segment `[x, z]`, one lies between `x` and the other. -/
theorem Wbtw.wbtw_or_wbtw {x y p z : E} (hy : Wbtw 𝕜 x y z) (hp : Wbtw 𝕜 x p z) :
    Wbtw 𝕜 x p y ∨ Wbtw 𝕜 y p z := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hp
  rcases le_total t s with hts | hst
  · left
    simpa only [AffineMap.lineMap_apply] using
      wbtw_smul_vadd_smul_vadd_of_nonneg_of_le (R := 𝕜) x (z -ᵥ x) ht.1 hts
  · right
    refine Wbtw.trans_left_right (w := x) ⟨t, ht, rfl⟩ ?_
    simpa only [AffineMap.lineMap_apply] using
      wbtw_smul_vadd_smul_vadd_of_nonneg_of_le (R := 𝕜) x (z -ᵥ x) hs.1 hst

/-- **Splitting a segment.** If `y ∈ [x, z]` then `[x, y] ∪ [y, z] = [x, z]`. -/
theorem segment_union_segment_of_mem {x y z : E} (hy : y ∈ segment 𝕜 x z) :
    segment 𝕜 x y ∪ segment 𝕜 y z = segment 𝕜 x z := by
  refine union_subset ((convex_segment x z).segment_subset (left_mem_segment 𝕜 x z) hy)
    ((convex_segment x z).segment_subset hy (right_mem_segment 𝕜 x z)) |>.antisymm fun p hp => ?_
  rw [mem_segment_iff_wbtw] at hy hp
  rcases Wbtw.wbtw_or_wbtw hy hp with h | h
  · exact Or.inl (mem_segment_iff_wbtw.2 h)
  · exact Or.inr (mem_segment_iff_wbtw.2 h)

/-- The two halves of a segment at its midpoint. -/
theorem segment_union_segment_midpoint (x z : E) :
    segment 𝕜 x (midpoint 𝕜 x z) ∪ segment 𝕜 (midpoint 𝕜 x z) z = segment 𝕜 x z :=
  segment_union_segment_of_mem (mem_segment_iff_wbtw.2 (wbtw_midpoint 𝕜 x z))

end FCT.Geometry
