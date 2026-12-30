module

public import FCT.Alexander.CapMerge
public import FCT.Alexander.WalledReroute

/-!
# Tests for merging caps and rerouting curves

Checks for `FCT.Alexander.CapMerge` and `FCT.Alexander.WalledReroute`: the flip of the square
exchanges its left and right sides; the squares `[-1, 1]²` and `[1, 3] × [-1, 1]`, meeting in a
common side, merge into a PL disk; the free step of `FCT.Alexander.PetalWalled` is the case of the
free step with its pieces; and a curve of walled level data covered by caps can be dropped.
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry.AlexanderTests

open FCT.Geometry

theorem norm_fin_two (y : Fin 2 → ℝ) : ‖y‖ = max |y 0| |y 1| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i => ?_)
    (max_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1))
  fin_cases i
  · simp [Real.norm_eq_abs]
  · simp [Real.norm_eq_abs]

theorem mem_closedDisk_two_iff_max (y : Fin 2 → ℝ) :
    y ∈ closedDisk 2 ↔ |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
  rw [closedDisk, mem_closedBall_zero_iff, norm_fin_two, max_le_iff]

/-- The flip of the square carries a point of the left side to the right side. -/
example : ((PLHomeo.firstFlip 1).homeo ⟨![-1, 0], by
    rw [mem_closedDisk_two_iff_max]; norm_num⟩ : Fin 2 → ℝ) ∈
      FCT.Geometry.prism {1} (closedDisk 1) := by
  rw [PLHomeo.firstFlip_apply, mem_prism, firstAffine_apply_zero, tail_firstAffine]
  refine ⟨by norm_num, ?_⟩
  change Fin.tail (![-1, 0] : Fin 2 → ℝ) ∈ closedBall 0 1
  rw [mem_closedBall_zero_iff, norm_fin_one]
  norm_num [Fin.tail]

/-- **Two squares with a common side merge into a PL disk** (`IsPLBallFilling.union_of_arc`):
`[-1, 1]²` and its translate by `(2, 0)` meet exactly in the side `{1} × [-1, 1]`. -/
example : ∃ S, IsPLBallFilling 2 S
    (closedDisk 2 ∪ ContinuousAffineEquiv.constVAdd ℝ (Fin 2 → ℝ) ![2, 0] '' closedDisk 2) := by
  set τ := ContinuousAffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (![2, 0] : Fin 2 → ℝ) with hτdef
  have hτ : ∀ x, τ x = ![2, 0] + x := fun x => rfl
  have h₁ := isPLBallFilling_closedDisk 2
  have h₂ := h₁.image τ
  have hγ : squareLoop '' Icc 0 2 = {x : Fin 2 → ℝ | x 0 = 1 ∧ |x 1| ≤ 1} :=
    image_squareLoop_Icc_zero_two
  have hmemτ : ∀ (A : Set (Fin 2 → ℝ)) (z : Fin 2 → ℝ), z ∈ τ '' A ↔ ![-2, 0] + z ∈ A := by
    intro A z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hτ]
      convert hw using 1
      ext i
      fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
    · intro hz
      refine ⟨_, hz, ?_⟩
      rw [hτ]
      ext i
      fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  have hbd : ∀ y : Fin 2 → ℝ, y ∈ diskBoundary 2 ↔ max |y 0| |y 1| = 1 := fun y => by
    rw [diskBoundary, mem_sphere_zero_iff_norm, norm_fin_two]
  have hγ₁ : squareLoop '' Icc 0 2 ⊆ diskBoundary 2 := by
    rw [← image_squareLoop]
    exact image_mono (Icc_subset_Icc le_rfl (by norm_num))
  have hγ₂ : squareLoop '' Icc 0 2 ⊆ τ '' diskBoundary 2 := by
    rw [hγ]
    rintro z ⟨h0, h1⟩
    rw [hmemτ, hbd]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h0]
    norm_num
    exact h1
  have hc : IsCompact (squareLoop '' Icc 0 2) :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_squareLoop.mono (Icc_subset_Icc le_rfl (by norm_num)))
  have hp : IsPreconnected (squareLoop '' Icc 0 2) :=
    isPreconnected_Icc.image _ (continuousOn_squareLoop.mono (Icc_subset_Icc le_rfl (by norm_num)))
  have hn : (squareLoop '' Icc 0 2).Nontrivial := by
    rw [hγ]
    refine ⟨![1, 1], by norm_num, ![1, -1], by norm_num, fun h => ?_⟩
    have := congrFun h 1
    norm_num at this
  have hne₁ : squareLoop '' Icc 0 2 ≠ diskBoundary 2 := fun h => by
    have hm : (![-1, 0] : Fin 2 → ℝ) ∈ diskBoundary 2 := by rw [hbd]; norm_num
    rw [← h, hγ] at hm
    norm_num at hm
  have hne₂ : squareLoop '' Icc 0 2 ≠ τ '' diskBoundary 2 := fun h => by
    have hm : (![3, 0] : Fin 2 → ℝ) ∈ τ '' diskBoundary 2 := by
      rw [hmemτ, hbd]
      norm_num
    rw [← h, hγ] at hm
    norm_num at hm
  have hB : closedDisk 2 ∩ τ '' closedDisk 2 = squareLoop '' Icc 0 2 := by
    rw [hγ]
    ext z
    rw [mem_inter_iff, hmemτ, mem_closedDisk_two_iff_max, mem_closedDisk_two_iff_max]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, h1⟩, h0', -⟩
      rw [abs_le] at h0 h0'
      exact ⟨by linarith [h0.2, h0'.1], h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨⟨by rw [h0]; norm_num, h1⟩, by rw [h0]; norm_num, by simpa using h1⟩
  obtain ⟨_, -, _, -, -, h⟩ := h₁.union_of_arc h₂ hγ₁ hγ₂ hc hp hn hne₁ hne₂ hB
  exact ⟨_, h⟩

/-- The free step of `FCT.Alexander.PetalWalled` (`exists_walled_free_step`, the curve counts)
follows from the free step with its pieces. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hℓ : ℓ ≠ 0) (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N) {C₀ : Set (Fin 3 → ℝ)}
    (hC₀ : C₀ ∈ N) {r₀ : ℝ} (hr₀ : r₀ ∈ R) {E : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
    (hE : E ⊆ {x | ℓ x = r₀}) (hrim : chartRim Ψ = C₀) (hEX : E ∩ X = C₀) :
    ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
      (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
      N₁.card < N.card ∧ N₂.card < N.card := by
  classical
  obtain ⟨D₁, D₂, -, -, hI₁, hN₁, hI₂, hN₂, -⟩ :=
    exists_walled_free_step_filter hℓ hI hN hC₀ hr₀ Ψ hE hrim hEX
  have hlt : ∀ D : Set (Fin 3 → ℝ), ((N.erase C₀).filter fun C => C ⊆ D).card < N.card :=
    fun D => (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt
      (Finset.card_erase_lt_of_mem hC₀)
  exact ⟨_, _, _, _, _, _, hI₁, hN₁, hI₂, hN₂, hlt D₁, hlt D₂⟩

/-- **A curve covered by caps can be dropped** (`IsWalledLevelData.reroute` with no new curves). -/
example {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {R : Finset ℝ} {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N)
    {C₀ : Set (Fin 3 → ℝ)} (hcover : C₀ ⊆ ⋃₀ {E | E ∈ 𝓔 ∧ ∃ r, E ⊆ {x | ℓ x = r}}) :
    IsWalledLevelData X 𝓔 ℓ R (N.erase C₀) := by
  classical
  have h := hN.reroute (C₀ := C₀) (F := ∅) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simpa using hcover)
  simpa using h

end FCT.Geometry.AlexanderTests
