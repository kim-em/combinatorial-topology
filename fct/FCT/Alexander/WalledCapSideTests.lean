module

public import FCT.Alexander.WalledCapSide
public import FCT.Alexander.WalledChainLevels

/-!
# Tests for one-sided caps, hole meets, innermost cases and merge chains by levels

Checks for `FCT.Alexander.WalledCapSide` and `FCT.Alexander.WalledChainLevels`: the annulus is
preconnected; a disk which is the whole slice of a PL sphere at its level is one-sided; hole step
data give the fourth step of `WalledCurveStepAt`; `WalledBlockedAt` is recovered from the case
analyses with the base pieces and the steps for pieces with curves from Alexander's theorem; the
empty family is a merge chain level by level, and merge chains whose caps miss each other combine.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open Set FCT.Geometry Filter Topology

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- The open annulus of the plane is preconnected. -/
example : IsPreconnected {u : Fin 2 → ℝ | 1 - 1 / 2 < ‖u‖ ∧ ‖u‖ < 1} :=
  isPreconnected_annulus_two (by norm_num)

/-- A disk of a PL sphere which is the whole slice of the sphere at its level is one-sided
(`exists_side_of_inter_level_subset` with `F = ∅`). -/
example {X E : Set (Fin 3 → ℝ)} (φ : PLHomeo X (diskBoundary 3)) (e : PLHomeo E (closedDisk 2))
    (hEX : E ⊆ X) {r : ℝ} (hEl : E ⊆ {x | ℓ x = r}) (hXE : X ∩ {x | ℓ x = r} ⊆ E) :
    ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
      ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x :=
  exists_side_of_inter_level_subset φ e hEX hEl isClosed_empty (disjoint_empty _)
    (hXE.trans subset_union_left)

/-- Hole step data of a piece with curves give its fourth step. -/
example (hℓ : ℓ ≠ 0) {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (h : WalledHoleMeetData ℓ R X 𝓔 N) :
    WalledRegionData ℓ R X 𝓔 N ∨ WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 N ∨
      WalledLexReduction K₀ ℓ p δ a b U W R X 𝓔 N :=
  Or.inr (Or.inr (Or.inr (WalledHoleStepData.walledLexReduction hℓ hI hN (Or.inr h))))

/-- The steps without hole disks give the general steps for pieces without curves. -/
example (hℓ : ℓ ≠ 0) (h : WalledNoCurveStepAt K₀ ℓ p δ U W R) :
    WalledNoCurveLexStepAt K₀ ℓ p δ U W R :=
  h.walledNoCurveLexStepAt hℓ

/-- **`WalledBlockedAt` from the case analyses** (`walledBlockedAt_of_innermost_steps`), with the
cases for pieces without curves as a hypothesis. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hB : BallFilling 3)
    (hstep : WalledInnermostStepAt K₀ ℓ p δ U W R) (hnc : WalledNoCurveCaseAt K₀ ℓ p δ U W R) :
    WalledBlockedAt K₀ ℓ p δ U W R :=
  walledBlockedAt_of_innermost_steps hℓ hK₀f hstep hnc (fun H a b X 𝓔 hI _ _ _ => by
    obtain ⟨φ⟩ := hI.sphere
    exact hB ⟨φ⟩)

/-- `WalledBlockedAt` from the general steps (`walledBlockedAt_of_lex_steps`), with both kinds of
steps from Alexander's theorem. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hB : BallFilling 3) :
    WalledBlockedAt K₀ ℓ p δ U W R :=
  walledBlockedAt_of_lex_steps hℓ hK₀f
    (fun H a b X 𝓔 N hI _ _ _ => Or.inr (Or.inr (Or.inr fun _ => by
      obtain ⟨φ⟩ := hI.sphere
      exact hB ⟨φ⟩)))
    (fun H a b X 𝓔 hI _ _ => Or.inr (Or.inr fun _ => by
      obtain ⟨φ⟩ := hI.sphere
      exact hB ⟨φ⟩))
    (fun H a b X 𝓔 hI _ _ _ => by
      obtain ⟨φ⟩ := hI.sphere
      exact hB ⟨φ⟩)

/-- The empty family is a merge chain level by level. -/
example (hℓ : ℓ ≠ 0) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)} :
    IsMergeChain ℓ H S (∅ : Set (Set (Fin 3 → ℝ))) := by
  have hf : IsWalledCapFamily ℓ H S (∅ : Set (Set (Fin 3 → ℝ))) :=
    ⟨finite_empty, by simp, by simp, by simp, by simp⟩
  exact isMergeChain_of_levels_insert hℓ hf fun r _ => Or.inl (by simp)

/-- Merge chains with caps missing each other combine. -/
example (hℓ : ℓ ≠ 0) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)} {𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ))}
    (h₁ : IsMergeChain ℓ H S 𝓔₁) (h₂ : IsMergeChain ℓ H S 𝓔₂)
    (hf : IsWalledCapFamily ℓ H S (𝓔₁ ∪ 𝓔₂)) (hx : ∀ E ∈ 𝓔₁, ∀ E' ∈ 𝓔₂, Disjoint E E') :
    IsMergeChain ℓ H S (𝓔₂ ∪ 𝓔₁) := by
  rw [union_comm]
  exact h₁.union hℓ h₂ hf hx

end FCT.Geometry.AlexanderTests
