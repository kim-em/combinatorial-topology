module

public import FCT.Alexander.WalledBlocked

/-!
# Tests for localization, the hole measure and the inner induction of walled pieces

Checks for `FCT.Alexander.WalledLocalize`, `FCT.Alexander.WalledHole` and
`FCT.Alexander.WalledBlocked`: the open square minus a smaller closed square is preconnected; a
PL sphere minus no disks is preconnected; a set on one side of every level of the empty set lies
below all of them; the closed square minus nothing has a cover by preconnected sets; a cover by
one set gives a preconnected set; and the three named Props of the inner induction follow from
Alexander's theorem, so `WalledBlockedAt` is recovered from them.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry.AlexanderTests

open FCT.Geometry

/-- **The open unit square minus a closed square of radius `1/2` is preconnected**
(`isPreconnected_ball_sdiff`). -/
example : IsPreconnected (ball (0 : Fin 2 → ℝ) 1 \ closedBall 0 (1 / 2)) := by
  refine isPreconnected_ball_sdiff (isCompact_closedBall _ _)
    (isPreconnected_compl_closedBall (by norm_num)) fun x hx => ?_
  have := mem_closedBall_zero_iff.1 hx
  exact mem_ball_zero_iff.2 (by linarith)

/-- A PL sphere minus no disks is preconnected (`PLHomeo.isPreconnected_sdiff_sUnion`). -/
example {X : Set (Fin 3 → ℝ)} (R : PLHomeo X (diskBoundary 3)) : IsPreconnected X := by
  simpa using R.isPreconnected_sdiff_sUnion (𝓕 := ∅) finite_empty (by simp) (by simp)
    (pairwiseDisjoint_empty)

/-- With no levels, every set lies below all of them (`localize_of_forall_subset_or_subset`). -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {Y : Set (Fin 3 → ℝ)} :
    (∀ r ∈ (∅ : Finset ℝ), Y ⊆ {x | ℓ x ≤ r}) := by
  simp

/-- **The closed square has a finite cover by nonempty preconnected sets**
(`exists_hasPreconnectedCover_sdiff`). -/
example : ∃ n, HasPreconnectedCover (closedDisk 2) n := by
  obtain ⟨n, hn⟩ := exists_hasPreconnectedCover_sdiff
    (isConvexPolyhedron_closedDisk 2).isPolyhedralSet (isCompact_closedDisk 2) (isPolyhedralSet_empty : IsPolyhedralSet (∅ : Set (Fin 2 → ℝ)))
  exact ⟨n, by simpa using hn⟩

/-- A cover by at most one nonempty preconnected set gives a preconnected set. -/
example {Y : Set (Fin 2 → ℝ)} (h : HasPreconnectedCover Y 1) : IsPreconnected Y := by
  obtain ⟨𝓠, hcard, hQ, rfl⟩ := h
  rcases Finset.card_le_one_iff_subset_singleton.1 hcard with ⟨Q, hsub⟩
  rcases Finset.subset_singleton_iff.1 hsub with h | h
  · simpa [h] using isPreconnected_empty
  · rw [h]
    simpa using (hQ Q (by simp [h])).1

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- The localized base pieces bound balls once Alexander's theorem holds. -/
example (hB : BallFilling 3) : WalledSlabBaseAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 hI _ _ _
  obtain ⟨φ⟩ := hI.sphere
  exact hB ⟨φ⟩

/-- The steps for blocked pieces with curves hold once Alexander's theorem holds (as a
lexicographic reduction). -/
example (hB : BallFilling 3) : WalledCurveStepAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 N hI _ _ _
  obtain ⟨φ⟩ := hI.sphere
  exact Or.inr (Or.inr (Or.inr fun _ => hB ⟨φ⟩))

/-- **`WalledBlockedAt` from the steps** (`walledBlockedAt_of_steps`), with the hole disks as a
hypothesis. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hB : BallFilling 3)
    (hhole : WalledHoleDisks ℓ R) : WalledBlockedAt K₀ ℓ p δ U W R :=
  walledBlockedAt_of_steps hℓ hK₀f
    (fun H a b X 𝓔 N hI _ _ _ => Or.inr (Or.inr (Or.inr fun _ => by
      obtain ⟨φ⟩ := hI.sphere
      exact hB ⟨φ⟩)))
    hhole (fun H a b X 𝓔 hI _ _ _ => by
      obtain ⟨φ⟩ := hI.sphere
      exact hB ⟨φ⟩)

end FCT.Geometry.AlexanderTests
