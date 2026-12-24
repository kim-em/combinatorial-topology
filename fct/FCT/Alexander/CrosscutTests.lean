module

public import FCT.Alexander.Crosscut

/-!
# Tests for planar disks cut by crosscuts

Checks for `FCT.Alexander.Crosscut`: a disk split along one crosscut, the regions of finitely many
crosscuts (with no crosscut, the disk itself is a region), the regions of caps in a level, and the
dimension bound for sphere complexes.
-/

open Set

namespace FCT.Geometry.AlexanderTests

/-- Splitting along one crosscut: the two disks lie in `B` and meet in the crosscut. -/
example {C B : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 C B) {L : List (Fin 2 → ℝ)}
    {x y : Fin 2 → ℝ} {m : List (Fin 2 → ℝ)} (hc : IsCrosscut L C B x y m) :
    ∃ B₁ B₂ : Set (Fin 2 → ℝ), (∃ C₁, IsPLBallFilling 2 C₁ B₁) ∧ (∃ C₂, IsPLBallFilling 2 C₂ B₂) ∧
      B₁ ⊆ B ∧ B₂ ⊆ B ∧ B₁ ∩ B₂ = pathSet (x :: (m ++ [y])) := by
  obtain ⟨C₁, C₂, B₁, B₂, h₁, h₂, -, hU, hI⟩ := h.exists_split_of_crosscut hc
  exact ⟨B₁, B₂, ⟨_, h₁⟩, ⟨_, h₂⟩, hU ▸ subset_union_left, hU ▸ subset_union_right, hI⟩

/-- The regions of finitely many disjoint crosscuts are disks covering `B`, and each lies in `B`. -/
example {C B : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 C B) (s : Finset ℕ)
    {L : ℕ → List (Fin 2 → ℝ)} {x y : ℕ → Fin 2 → ℝ} {m : ℕ → List (Fin 2 → ℝ)}
    (hc : ∀ i ∈ s, IsCrosscut (L i) C B (x i) (y i) (m i))
    (hd : (s : Set ℕ).PairwiseDisjoint fun i => pathSet (x i :: (m i ++ [y i]))) :
    ∃ 𝓡 : Set (Set (Fin 2 → ℝ)), 𝓡.Finite ∧ (∀ R ∈ 𝓡, R ⊆ B ∧ (interior R).Nonempty) ∧
      ⋃₀ 𝓡 = B := by
  obtain ⟨𝓡, hf, hU, hfill, -, -, -⟩ := h.exists_regions_of_crosscuts s hc hd
  exact ⟨𝓡, hf, fun R hR => ⟨hU ▸ subset_sUnion_of_mem hR, (hfill R hR).interior_nonempty⟩, hU⟩

/-- With no crosscut, every region has its frontier in `C`. -/
example {C B : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 C B) :
    ∃ 𝓡 : Set (Set (Fin 2 → ℝ)), ⋃₀ 𝓡 = B ∧ ∀ R ∈ 𝓡, frontier R ⊆ C := by
  obtain ⟨𝓡, -, hU, -, hfr, -, -⟩ := h.exists_regions_of_crosscuts (∅ : Finset ℕ)
    (L := fun _ => []) (x := fun _ => 0) (y := fun _ => 0) (m := fun _ => [])
    (by simp) (by simp)
  exact ⟨𝓡, hU, fun R hR => (hfr R hR).trans (by simp)⟩

/-- Regions of a cap in a level are disks of the level, and two of them meet only in rims: they
form a walled cap family as soon as they lie in the sphere. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x)
    {r : ℝ} {B X : Set (Fin 3 → ℝ)} (hB : B ⊆ {x | ℓ x = r}) (hBX : B ⊆ X)
    (Ψ : PLHomeo B (closedDisk 2)) (s : Finset ℕ) {L : ℕ → List (Fin 3 → ℝ)}
    {x y : ℕ → Fin 3 → ℝ} {m : ℕ → List (Fin 3 → ℝ)}
    (hc : ∀ i ∈ s, IsCrosscut (L i) (chartRim Ψ) B (x i) (y i) (m i))
    (hL : ∀ i ∈ s, polygonSet (L i) ⊆ {x | ℓ x = r})
    (hd : (s : Set ℕ).PairwiseDisjoint fun i => pathSet (x i :: (m i ++ [y i]))) :
    ∃ 𝓡 : Set (Set (Fin 3 → ℝ)), IsWalledCapFamily ℓ {r} X 𝓡 ∧ ⋃₀ 𝓡 = B := by
  obtain ⟨𝓡, hf, hU, hdisk, -, -, hpw⟩ := Ψ.exists_level_regions_of_crosscuts he hB s hc hL hd
  have hsub : ∀ R ∈ 𝓡, R ⊆ B := fun R hR => hU ▸ subset_sUnion_of_mem hR
  exact ⟨𝓡, ⟨hf, fun R hR => (hsub R hR).trans hBX,
    fun R hR => ⟨r, Finset.mem_singleton_self r, (hsub R hR).trans hB⟩, hdisk, hpw⟩, hU⟩

/-- Faces of a complex whose space is a PL 2-sphere have at most three vertices. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K₀.faces.Finite)
    (φ : PLHomeo K₀.space (diskBoundary 3)) {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K₀.faces) :
    σ.card ≤ 3 :=
  card_le_three_of_plHomeo_space hKf φ σ hσ

end FCT.Geometry.AlexanderTests
