module

public import FCT.Alexander.WalledTrackedTransverse

/-!
# Tests for the tracked walled induction with one-sided and transverse complexes

Checks for `FCT.Alexander.WalledTrackedTransverse`: the localized flat move applies to pieces whose
caps are pairwise disjoint; the untracked planar cases and base pieces give the tracked blocked
pieces with one-sided complexes; the tracked step Props pass to smaller walls; merge chains at the
levels hold when the caps at the levels are pairwise disjoint; and the tracked saddle reduction
with transverse complexes gives Alexander's theorem.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open Set FCT.Geometry Filter Topology

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b : ℝ} {U W W' : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- The localized flat move applies to a piece with pairwise disjoint caps, and the new family is
again tracked. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hd : 𝓔.PairwiseDisjoint id) {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ} (hr : r ∈ R)
    (hEl : E ⊆ {x | ℓ x = r}) (hisoN : ∀ C ∈ N, Disjoint E C)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ y < ℓ x)
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite) {η : ℝ} (hη : 0 < η)
    (hXK : ∀ x ∈ X, ℓ x ∈ Ioo r (r + η) → x ∈ K.space ∪ ⋃₀ 𝓔)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, ℓ x ∈ Ioo r (r + η) → IsLocallyPlanarAt K.space x) :
    ∃ (r' : ℝ) (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ)))
      (N' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
      IsWalledLevelData X' 𝓔' ℓ R N' ∧ IsWalledOffLevelDisjoint ℓ R 𝓔' ∧
      ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) := by
  obtain ⟨r', X', 𝓔', N', -, -, -, -, hI', hN', hQ', -, -, -, hglue⟩ :=
    exists_walled_flatMove_of_slab_offLevel hℓ hK₀f hI
      (IsWalledOffLevelDisjoint.of_pairwiseDisjoint hd) hN hE𝓔 hr hEl
      (fun E₂ hE₂ hne _ => hd hE𝓔 hE₂ hne.symm) hisoN (Or.inl rfl) hside (fun x hx => hx) hKf hη
      hXK hKv hKl
  exact ⟨r', X', 𝓔', N', hI', hN', hQ', hglue⟩

/-- The untracked planar cases and base pieces, with one-sided complexes, give the tracked blocked
pieces. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hK : WalledLevelComplexAt ℓ W R)
    (hs : WalledInnermostPlanarAt K₀ ℓ p δ univ W R) (hnc : WalledNoCurvePlanarAt K₀ ℓ p δ univ W R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ univ W R) : WalledTrackedBlockedAt K₀ ℓ p δ univ W R :=
  walledTrackedBlockedAt_of_levelComplex hℓ hK₀f hK hs.tracked hnc.tracked hbase.tracked

/-- The tracked step Props for a wall hold for every smaller wall. -/
example (hW : W ⊆ W') (hs : WalledInnermostPlanarTrackedAt K₀ ℓ p δ U W' R)
    (hnc : WalledNoCurveHoleTrackedAt K₀ ℓ p δ U W' R)
    (hbase : WalledSlabBaseTrackedAt K₀ ℓ p δ U W' R)
    (hch : WalledLevelMergeChainTrackedAt K₀ ℓ p δ W' R) :
    WalledInnermostPlanarTrackedAt K₀ ℓ p δ U W R ∧ WalledNoCurveHoleTrackedAt K₀ ℓ p δ U W R ∧
      WalledSlabBaseTrackedAt K₀ ℓ p δ U W R ∧ WalledLevelMergeChainTrackedAt K₀ ℓ p δ W R :=
  ⟨hs.mono_wall hW, hnc.mono_wall hW, hbase.mono_wall hW, hch.mono_wall hW⟩

/-- Merge chains at the levels hold when the caps of the localized tracked pieces at the levels are
pairwise disjoint. -/
example (h : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ R ∅ → IsWalledOffLevelDisjoint ℓ R 𝓔 →
      (∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ r ∈ R, ({E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} : Set (Set (Fin 3 → ℝ))).PairwiseDisjoint id) :
    WalledLevelMergeChainTrackedAt K₀ ℓ p δ W R :=
  fun H a b X 𝓔 hI hN hQ hc r hr =>
    IsMergeChain.disjoint (hI.caps.subfamily (sep_subset _ _)) (h H a b X 𝓔 hI hN hQ hc r hr)

/-- The tracked walled saddle reduction with transverse complexes gives Alexander's theorem. -/
example (h : AlexanderSaddleWalledTransverseTrackedReduction) : BallFilling 3 :=
  ballFilling_three_of_saddleWalledTransverseTrackedReduction h

end FCT.Geometry.AlexanderTests
