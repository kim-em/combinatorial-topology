module

public import FCT.Alexander.WalledFace

/-!
# Tests for the mixed caps and the walled level data at the faces of the flat box

Checks for `FCT.Alexander.WalledFace`: the box boundary near an open face, the faces in the box
boundary, and the mixed caps forming a walled cap family at a face level.
-/

open Set Metric

namespace FCT.Geometry.AlexanderTests

/-- A point of the unit box boundary around the origin over the open square, near the top face,
lies on the top face. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p x : Fin 3 → ℝ}
    (he : ∀ x, e x 0 = ℓ x) (hx : e x ∈ sphere (e p) 1)
    (hxt : chartTail e x ∈ ball (chartTail e p) 1) (hxr : |ℓ x - (ℓ p + 1)| < 1) :
    ℓ x = ℓ p + 1 :=
  level_eq_of_mem_sphere he (by rw [add_sub_cancel_left, abs_one]) hx hxt (by linarith)

/-- The top face of the box lies in the box boundary. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) :
    {x | ℓ x = ℓ p + ρ ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} ⊆
      e ⁻¹' sphere (e p) ρ :=
  face_subset_sphere he (by rw [add_sub_cancel_left, abs_of_pos hρ])

/-- The mixed caps of a face form a walled cap family at the face level. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    {ρ r : ℝ} {S D₁ D₂ : Set (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ)
    (hr : |r - ℓ p| = ρ) (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (h₁ : chartRim d₁ = S ∩ e ⁻¹' sphere (e p) ρ) (hU : D₁ ∪ D₂ = e ⁻¹' sphere (e p) ρ)
    (hII : D₁ ∩ D₂ = S ∩ e ⁻¹' sphere (e p) ρ) {L : Finset (List (Fin 3 → ℝ))}
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLU : ⋃ l ∈ L, polygonSet l = S ∩ {x | ℓ x = r})
    (hcross : ∀ l ∈ L, ∃ L' : List (Fin 3 → ℝ), IsSimplePolygon L' ∧
      polygonSet L' = polygonSet l ∧
      ∃ (s : Finset ℕ) (x y : ℕ → Fin 3 → ℝ) (M : ℕ → List (Fin 3 → ℝ)),
        (∀ i ∈ s, IsCrosscut L' (chartRim (PLHomeo.boxFace (p := p) he hρ r))
          {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} (x i) (y i) (M i)) ∧
        (s : Set ℕ).PairwiseDisjoint (fun i => pathSet (x i :: (M i ++ [y i]))) ∧
        ⋃ i ∈ s, pathSet (x i :: (M i ++ [y i])) =
          polygonSet l ∩ {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ}) :
    ∃ 𝓡 : Set (Set (Fin 3 → ℝ)), IsWalledCapFamily ℓ {r} D₁ 𝓡 ∧
      D₁ ∩ {x | ℓ x = r} ⊆ ⋃₀ 𝓡 := by
  obtain ⟨𝓡, hf, hsub, hdisk, hpw, -, hcov⟩ :=
    exists_mixed_caps he hρ hr d₁ d₂ h₁ hU hII hLd hLU hcross
  exact ⟨𝓡, ⟨hf, fun R hR => (hsub R hR).trans inter_subset_left,
    fun R hR => ⟨r, Finset.mem_singleton_self r, (hsub R hR).trans inter_subset_right⟩, hdisk,
    hpw⟩, hcov⟩

end FCT.Geometry.AlexanderTests
