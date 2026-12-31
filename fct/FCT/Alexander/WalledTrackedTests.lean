module

public import FCT.Alexander.WalledTrackedEntry

/-!
# Tests for the walled induction keeping the caps off the levels pairwise disjoint

Checks for `FCT.Alexander.WalledOffLevel`, `FCT.Alexander.WalledTrackedInduction` and
`FCT.Alexander.WalledTrackedEntry`: pairwise disjoint families have the invariant, which passes to
subfamilies and to new caps at the levels; caps at a height off the levels form a merge chain; the
blocked pieces with the invariant bound balls under Alexander's theorem and from the planar cases;
the planar cases off merge chains give the planar cases; the planar steps for all pieces give the
flat-box nested petals through the tracked induction.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open Set FCT.Geometry Metric

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- Pairwise disjoint families have the invariant. -/
example {𝓔 : Set (Set (Fin 3 → ℝ))} (h : 𝓔.PairwiseDisjoint id) :
    IsWalledOffLevelDisjoint ℓ R 𝓔 :=
  IsWalledOffLevelDisjoint.of_pairwiseDisjoint h

/-- The empty family has the invariant. -/
example : IsWalledOffLevelDisjoint ℓ R ∅ :=
  IsWalledOffLevelDisjoint.of_pairwiseDisjoint (pairwiseDisjoint_empty)

/-- The invariant passes to subfamilies. -/
example {𝓔 𝓕 : Set (Set (Fin 3 → ℝ))} (h : IsWalledOffLevelDisjoint ℓ R 𝓔) (hs : 𝓕 ⊆ 𝓔) :
    IsWalledOffLevelDisjoint ℓ R 𝓕 :=
  h.mono hs

/-- A cap at a level of `R` can be added. -/
example {𝓔 : Set (Set (Fin 3 → ℝ))} {E : Set (Fin 3 → ℝ)} {r : ℝ}
    (h : IsWalledOffLevelDisjoint ℓ R 𝓔) (hr : r ∈ R) (hE : E ⊆ {x | ℓ x = r}) :
    IsWalledOffLevelDisjoint ℓ R (insert E 𝓔) :=
  h.insert_of_level hr hE

/-- Caps at a height off the levels form a merge chain. -/
example {H : Finset ℝ} {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hf : IsWalledCapFamily ℓ H S 𝓔) (h : IsWalledOffLevelDisjoint ℓ R 𝓔) {t : ℝ} (ht : t ∉ R) :
    IsMergeChain ℓ H S {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = t}} :=
  isMergeChain_of_offLevel hf h ht

/-- The blocked pieces with the invariant bound balls under Alexander's theorem. -/
example (hB : BallFilling 3) : WalledTrackedBlockedAt K₀ ℓ p δ U W R :=
  walledTrackedBlockedAt_of_ballFilling hB

/-- The untracked base pieces give the tracked ones. -/
example (h : WalledSlabBaseAt K₀ ℓ p δ U W R) : WalledSlabBaseTrackedAt K₀ ℓ p δ U W R :=
  h.tracked

/-- The planar cases off merge chains give the planar cases without curves. -/
example (h : WalledNoCurveHoleTrackedAt K₀ ℓ p δ U W R) :
    WalledNoCurvePlanarTrackedAt K₀ ℓ p δ U W R :=
  h.walledNoCurvePlanarTrackedAt

/-- The blocked pieces with the invariant from the planar cases, the complexes of the flat moves
and the base pieces from Alexander's theorem. -/
example (hB : BallFilling 3) (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK : WalledIsolatedCapComplexTrackedAt K₀ ℓ p δ U W R)
    (hstep : WalledInnermostPlanarTrackedAt K₀ ℓ p δ U W R)
    (hnc : WalledNoCurveHoleTrackedAt K₀ ℓ p δ U W R) : WalledTrackedBlockedAt K₀ ℓ p δ U W R :=
  walledTrackedBlockedAt_of_planar hℓ hK₀f hK hstep hnc.walledNoCurvePlanarTrackedAt
    fun _ _ _ _ _ hI _ _ _ _ => hB hI.sphere

/-- The planar steps for all pieces give the flat-box nested petals through the tracked
induction. -/
example (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hpK : p ∈ K₀.vertices)
    (h : PetalWalledPlanarStepsInAt K₀ ℓ p δ) : PetalNestFlatBoxAt K₀ ℓ p δ :=
  petalNestFlatBoxAt_of_petalWalledPlanarStepsTrackedAt hK₀ hpK h.tracked

end FCT.Geometry.AlexanderTests
