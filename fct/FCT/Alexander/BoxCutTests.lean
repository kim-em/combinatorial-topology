module

public import FCT.Alexander.BoxCut

/-!
# Checks for box excision and the pinched stack statement

Tests for `FCT.Alexander.BoxCut` (session 27): the cone over a face of the cube boundary, gluing
two stacked prisms along part of a level, and the one-run statement from the pinched one.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Session 27 -/

/-- The cone from the centre over the top face of the cube fills the face together with the cone
over its rim: this is the pyramid. -/
example : IsPLBallFilling 3 (FCT.Geometry.prism {1} (closedDisk 2) ∪
    insert 0 (convexJoin ℝ {0} (chartRim (PLHomeo.levelPrism 1 (closedDisk 2))))) (pyramid 2) := by
  rw [← insert_convexJoin_topFace]
  exact isPLBallFilling_cone_of_subset_diskBoundary _ topFace_subset_diskBoundary

/-- **Two stacked prisms glued along the middle level.** -/
example : ∃ B, IsPLBallFilling 3
    (((FCT.Geometry.prism {0} (closedDisk 2) ∪ FCT.Geometry.prism (Icc 0 1) (diskBoundary 2) ∪
      FCT.Geometry.prism {1} (closedDisk 2)) ∪
      (FCT.Geometry.prism {1} (closedDisk 2) ∪ FCT.Geometry.prism (Icc 1 2) (diskBoundary 2) ∪
      FCT.Geometry.prism {2} (closedDisk 2))) \
      FCT.Geometry.prism {1} (closedDisk 2 \ diskBoundary 2)) B := by
  have hD : IsPLBallFilling 2 (diskBoundary 2) (closedDisk 2) := by
    have := (PLHomeo.refl (closedDisk 2)).isPLBallFilling_frontier
    rwa [frontier_closedDisk] at this
  have hCD : diskBoundary 2 ⊆ closedDisk 2 := sphere_subset_closedBall
  refine ⟨_, IsPLBallFilling.union_level (hD.prism_Icc one_pos) (hD.prism_Icc one_lt_two) hD
    ?_ ?_ ?_ (fun x hx => Or.inr hx) (fun x hx => Or.inl (Or.inl hx))⟩
  · rintro x ((⟨h0, -⟩ | ⟨h0, -⟩) | ⟨h0, -⟩)
    · rw [mem_singleton_iff.1 h0]; norm_num
    · exact h0.2
    · exact (mem_singleton_iff.1 h0).le
  · rintro x ((⟨h0, -⟩ | ⟨h0, -⟩) | ⟨h0, -⟩)
    · exact (mem_singleton_iff.1 h0).ge
    · exact h0.1
    · rw [mem_singleton_iff.1 h0]; norm_num
  · rintro x ((⟨h0, hx⟩ | ⟨-, hx⟩) | hx) hx1
    · rw [mem_singleton_iff.1 h0] at hx1; norm_num at hx1
    · exact ⟨mem_singleton_iff.2 hx1, hCD hx⟩
    · exact hx

/-- The one-run statement, and hence the rim-disk case, from the pinched statement. -/
example (h : StackPinchThinFilling) : RimDiskFillingZero :=
  rimDiskFillingZero_of_stackRunThinFilling (stackRunThinFilling_of_stackPinchThinFilling h)

/-- The merged loop of a one-run stack is its merged polygon. -/
example (P w : ℕ → Fin 2 → ℝ) :
    stackLoop P w 0 (stackVertex P w 0 3) 0 2 = stackPolygon 4 P w 0 :=
  stackLoop_zero_eq_stackPolygon P w 0 (k := 3) (by norm_num)

end FCT.Geometry
