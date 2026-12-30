module

public import FCT.Alexander.WalledFlatMove
public import FCT.Alexander.WalledTube

/-!
# Tests for local rim stacks, walled flat moves and closed-slab tubes

Checks for `FCT.Alexander.WalledRimStack`, `FCT.Alexander.WalledFlatMove` and
`FCT.Alexander.WalledTube`: the local rim stack recovers the rim stack of a surface complex with
one vertex near the level; the edge condition of a surface; faces away from the empty set; the
caps at no levels; and the closed-slab base case for a surface complex without vertices in the
closed slab.
-/

open Set Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- The faces away from the empty set are all the faces. -/
example {m : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) :
    (awaySetComplex K ∅).faces = K.faces := by
  ext s
  simp [mem_awaySetComplex_faces]

/-- A locally planar finite complex satisfies the edge condition at every level, through the
local form. -/
example {m : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} (hm : 1 < m)
    (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space) (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ) :
    IsSurfaceEdgeAt K ℓ r :=
  isSurfaceEdgeAt_of_isLocallyPlanarAt hm hKf fun _ hx _ => hS.isLocallyPlanarAt hx

/-- No caps lie at the levels of the empty set. -/
example (𝓔 : Set (Set (Fin 3 → ℝ))) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) : levelsCaps 𝓔 ℓ ∅ = ∅ := by
  ext E
  simp [levelsCaps]

/-- **The local rim stack recovers `exists_rimStack`**: a locally planar complex with a single
vertex `p ∉ E` near the level of `E`. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} {a b : ℝ} (hpa : a < p 0) (hpb : p 0 < b)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {S C R E : Set (Fin 3 → ℝ)} {H : Finset ℝ}
    (hSl : IsLocallyPlanar S) (hSc : IsClosed S) (hC : IsClosed C) (hCH : ∀ y ∈ C, y 0 ∈ H)
    (hcov : S ⊆ K.space ∪ C) (Ψ : PLHomeo E (closedDisk 2)) (hES : E ⊆ S)
    (hEl : ∀ x ∈ E, x 0 = p 0) (hpE : p ∉ E)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ S → x ∉ E → p 0 < x 0) (hR : IsClosed R)
    (hER : Disjoint E R) (hSR : ∀ x ∈ S, x 0 = p 0 → x ∈ E ∨ x ∈ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (q w : ℕ → Fin 2 → ℝ) (x₁ : ℝ), p 0 < x₁ ∧ x₁ < p 0 + ε ∧ IsStackPlanar m q w ∧
      (∀ t ∈ Icc (p 0) x₁, IsSimplePolygon (stackPolygon m q w t)) ∧
      stackSide m q w (p 0) x₁ ⊆ S ∧ stackLevel m q w (p 0) ⊆ E :=
  exists_rimStack_of_local hKf hpa hpb (fun v hvK hvI => by
      by_cases hvp : v = p
      · exact ⟨by rw [hvp], hvp ▸ hpE⟩
      · exact absurd hvI (hv v hvK hvp))
    (fun _ hx _ => hKS.isLocallyPlanarAt hx) hSl hSc hC hCH hcov Ψ hES hEl hside hR hER hSR hε

/-- **The closed-slab base case for a surface complex with no vertex in the closed slab**: the
condition on the vertices at the end levels is void. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : IsLocallyPlanar K₀.space) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (hv : ∀ v ∈ K₀.vertices, ℓ v ∉ Icc a b) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) {𝓔 : Set (Set (Fin 3 → ℝ))}
    (h𝓔 : IsCapFamily ℓ H S 𝓔) (hSab : S ⊆ {x | a ≤ ℓ x ∧ ℓ x ≤ b})
    (hends : ∀ x ∈ S, (ℓ x = a ∨ ℓ x = b) → x ∈ ⋃₀ 𝓔) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔) :
    ∃ B, IsPLBallFilling 3 S B :=
  exists_isPLBallFilling_of_closedSlab hK₀f hℓ (fun v hvK hvI => hv v hvK (Ioo_subset_Icc_self hvI))
    hS h𝓔 (fun v hvK hvab => absurd (show ℓ v ∈ Icc a b by
      rcases hvab with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩) (hv v hvK))
    (fun _ hx _ => hK₀.isLocallyPlanarAt hx) hSab hends hcov

end FCT.Geometry.AlexanderTests
