module

public import FCT.Alexander.WalledFlatMove
public import FCT.Alexander.WalledTube

/-!
# One-sided caps of walled pieces are isolated

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (`FCT.Alexander.PetalWalled`, W3 brief §39b, steps 3b and 3c).

The walled flat move (`exists_walled_flatMove`) asks for a cap `E` that `X` leaves on one side,
disjoint from the other caps of its level and from the curves. The second and third hypotheses
follow from the first: a connected subset `T` of `X` in the level of `E` that meets `E` lies in
`E`, because near a point of `E` every point of `X` off `E` is strictly on the side of `E`. So a
one-sided cap cannot touch a curve or another cap of its level, not even in finitely many points;
another cap of the level would lie in `E` and so in the rim of its own chart, and a curve meeting
`E` lies in `E` and can be dropped from the level data, its points being covered by the cap `E`.

* **`subset_of_side_of_level`**: the connectedness argument.
* **`IsWalledCapFamily.disjoint_of_side`**, **`IsWalledLevelData.subset_of_side`**: a one-sided
  cap misses the other caps of its level, and the curves meeting it lie in it.
* **`IsWalledLevelData.filter_disjoint`**: the curves inside a cap can be dropped.
* **`exists_walled_flatMove_of_side`**: the walled flat move without the isolation hypotheses;
  it covers the caps touching curves or other caps of their level.
* **`IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab`**: a walled piece with no curves,
  lying between two levels of `R`, with pairwise disjoint caps and an ambient complex whose
  vertices at the two levels miss the caps, bounds a PL ball
  (`exists_isPLBallFilling_of_closedSlab`).
  For the inner pieces of the walled design the complex is a triangulation of the part of the
  sphere off the open box together with the walls extended beyond the faces of the box, so that it
  crosses the levels of the faces transversally at the rims of the caps (W3 brief §42c).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-- **A connected set in the level of a one-sided cap that meets the cap lies in it.** Let `X`
leave the closed set `E` strictly on the side where `ℓ'` grows, and let `T ⊆ X` be preconnected
with `ℓ'` constant on `T ∪ E`. If `T` meets `E` then `T ⊆ E`: near a point of `T ∩ E`, the points
of `T` are points of `X` at the height of `E`, so they lie in `E`. -/
theorem subset_of_side_of_level {X E T : Set (Fin 3 → ℝ)} {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} {c : ℝ}
    (hEc : IsClosed E) (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x)
    (hT : IsPreconnected T) (hTX : T ⊆ X) (hTl : ∀ x ∈ T, ℓ' x = c) (hEl : ∀ y ∈ E, ℓ' y = c)
    (hne : (T ∩ E).Nonempty) :
    T ⊆ E := by
  set A : Set (Fin 3 → ℝ) := {y | ∀ᶠ x in 𝓝 y, x ∈ T → x ∈ E} with hA
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hcov : T ⊆ A ∪ Eᶜ := by
    intro y hyT
    by_cases hyE : y ∈ E
    · refine Or.inl ((hside y hyE).mono fun x hx hxT => ?_)
      by_contra hxE
      have h := hx (hTX hxT) hxE
      rw [hEl y hyE, hTl x hxT] at h
      exact lt_irrefl c h
    · exact Or.inr hyE
  have hdis : T ∩ (A ∩ Eᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun y ⟨hyT, hyA, hyE⟩ => hyE (hyA.self_of_nhds hyT)
  rcases isPreconnected_iff_subset_of_disjoint.1 hT A Eᶜ hAo hEc.isOpen_compl hcov hdis with h | h
  · exact fun y hy => (h hy).self_of_nhds hy
  · obtain ⟨y, hyT, hyE⟩ := hne
    exact absurd hyE (h hyT)

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

open scoped Classical in
/-- **Curves inside a cap can be dropped from walled level data.** If every curve meeting the cap
`E ∈ 𝓔` of the level `r` lies in `E`, the curves disjoint from `E` still form walled level data:
the points of the other curves are points of the cap `E`. -/
theorem IsWalledLevelData.filter_disjoint {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ}
    (hEl : E ⊆ {x | ℓ x = r}) (hsub : ∀ C ∈ N, ¬ Disjoint E C → C ⊆ E) :
    IsWalledLevelData X 𝓔 ℓ R (N.filter fun C => Disjoint E C) := by
  have hmem : ∀ C ∈ N.filter (fun C => Disjoint E C), C ∈ N := fun C hC =>
    (Finset.mem_filter.1 hC).1
  refine ⟨fun C hC => hN.circle C (hmem C hC), fun C hC => hN.level C (hmem C hC),
    hN.pairwiseDisjoint.mono fun C hC => hmem C hC, fun C hC => hN.subset C (hmem C hC),
    fun C hC => hN.rim C (hmem C hC), fun r₁ hr₁ x hx => ?_⟩
  rcases hN.slice r₁ hr₁ hx with h | h
  · exact Or.inl h
  obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
  by_cases hd : Disjoint E C
  · exact Or.inr (mem_sUnion.2 ⟨C, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hC, hd⟩), hxC⟩)
  · have hxE : x ∈ E := hsub C hC hd hxC
    have hr : r = r₁ := (hEl hxE).symm.trans hx.2
    refine Or.inl (mem_sUnion.2 ⟨E, ⟨hE𝓔, fun y hy => ?_⟩, hxE⟩)
    have h1 : ℓ y = r := hEl hy
    show ℓ y = r₁
    rw [h1, hr]

/-- **A one-sided cap misses the other caps of its level.** If `X` leaves the cap `E` of the
level `r` strictly on one side of the height `ℓ'` (constant on the level), every other cap of the
level misses `E`: it would lie in `E` (`subset_of_side_of_level`), hence in the rim of its own
chart, which misses the open part of that chart. -/
theorem IsWalledCapFamily.disjoint_of_side (hcaps : IsWalledCapFamily ℓ H X 𝓔)
    {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ} (hEl : E ⊆ {x | ℓ x = r})
    {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} {c : ℝ} (hc : ∀ x, ℓ x = r → ℓ' x = c)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x) :
    ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ ⊆ {x | ℓ x = r} → Disjoint E E₂ := by
  intro E₂ hE₂ hne hE₂l
  by_contra hnd
  obtain ⟨Ψ⟩ := hcaps.disk E hE𝓔
  obtain ⟨Ψ₂⟩ := hcaps.disk E₂ hE₂
  have hsub : E₂ ⊆ E := subset_of_side_of_level (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
    hside Ψ₂.isPreconnected_of_closedDisk (hcaps.subset E₂ hE₂) (fun x hx => hc x (hE₂l hx))
    (fun y hy => hc y (hEl hy)) (by rw [inter_comm]; exact not_disjoint_iff_nonempty_inter.1 hnd)
  have h0 : chartInterior Ψ₂ ∩ E = ∅ := chartInterior_inter_eq_empty_of_subset_chartRim Ψ₂
    fun x hx => (hcaps.touch hE𝓔 hE₂ (Ne.symm hne) Ψ Ψ₂ hx).2
  obtain ⟨z, hz⟩ := chartInterior_nonempty Ψ₂
  have hzE₂ : z ∈ E₂ := hz.1
  exact (eq_empty_iff_forall_notMem.1 h0 z) ⟨hz, hsub hzE₂⟩

/-- **A curve meeting a one-sided cap lies in it.** If `X` leaves the closed cap `E` of the level
`r` strictly on one side of the height `ℓ'` (constant on the level), every curve of walled level
data meeting `E` lies in `E` (`subset_of_side_of_level`). -/
theorem IsWalledLevelData.subset_of_side {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hEc : IsClosed E) {r : ℝ}
    (hEl : E ⊆ {x | ℓ x = r}) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} {c : ℝ}
    (hc : ∀ x, ℓ x = r → ℓ' x = c)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x) :
    ∀ C ∈ N, ¬ Disjoint E C → C ⊆ E := by
  intro C hC hnd
  obtain ⟨φC⟩ := hN.circle C hC
  obtain ⟨r₁, -, hCr₁⟩ := hN.level C hC
  obtain ⟨z, hzE, hzC⟩ := not_disjoint_iff_nonempty_inter.1 hnd
  have hr₁ : r₁ = r := (hCr₁ hzC).symm.trans (hEl hzE)
  exact subset_of_side_of_level hEc hside φC.isJordanCurve.isConnected.isPreconnected
    (hN.subset C hC) (fun x hx => hc x ((hCr₁ hx).trans hr₁)) (fun y hy => hc y (hEl hy))
    ⟨z, hzC, hzE⟩

/-- **The flat move of a walled piece, for a cap touching curves or caps.** As
`exists_walled_flatMove`, without the hypotheses that the cap `E` misses the other caps of its
level and the curves. They follow from one-sidedness (`subset_of_side_of_level`): another cap of
the level meeting `E` would lie in `E`, hence in the rim of its own chart, and a curve meeting `E`
lies in `E` and is dropped from the level data (`IsWalledLevelData.filter_disjoint`). In
particular a cap that `X` leaves on one side touches no curve and no cap of its level, not even in
finitely many points. -/
theorem exists_walled_flatMove_of_side (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ}
    (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r}) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ'or : ℓ' = ℓ ∨ ℓ' = -ℓ) (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x)
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hXK : X ⊆ K.space ∪ ⋃₀ 𝓔) {η : ℝ} (hη : 0 < η)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x) :
    ∃ (r' : ℝ) (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ)))
      (N' : Finset (Set (Fin 3 → ℝ))),
      0 < |r' - r| ∧ |r' - r| < η ∧ r' ∉ H ∧ X' ⊆ X ∪ {x | ℓ x = r'} ∧
      IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
      IsWalledLevelData X' 𝓔' ℓ R N' ∧ N' ⊆ N ∧
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) := by
  classical
  obtain ⟨Ψ⟩ := hI.caps.disk E hE𝓔
  have hEc : IsClosed E := (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  -- the height `ℓ'` is constant on the level of `E`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, ℓ x = r → ℓ' x = c := by
    rcases hℓ'or with h | h
    · exact ⟨r, fun x hx => by rw [h]; exact hx⟩
    · exact ⟨-r, fun x hx => by rw [h, neg_apply, hx]⟩
  have hisoE := hI.caps.disjoint_of_side hE𝓔 hEl hc hside
  have hsubN := hN.subset_of_side hEc hEl hc hside
  obtain ⟨r', X', 𝓔', N', h1, h2, h3, h4, h5, h6, hN', h8, h9⟩ :=
    exists_walled_flatMove hℓ hK₀f hI (hN.filter_disjoint hE𝓔 hEl hsubN) hE𝓔 hr hEl hisoE
      (fun C hC => (Finset.mem_filter.1 hC).2) hℓ'or hside hKf hXK hη hKv hKl
  exact ⟨r', X', 𝓔', N', h1, h2, h3, h4, h5, h6, hN'.trans (Finset.filter_subset _ _), h8, h9⟩

/-- **Walled base pieces between two levels.** A walled piece with walled level data without
curves, lying between two levels `r₁ ≤ ℓ ≤ r₂` of `R`, with pairwise disjoint caps, bounds a PL
ball as soon as a finite complex `K` covers it off the caps, has no vertex height in `(r₁, r₂)`,
has its vertices at the heights `r₁`, `r₂` off the caps, and is locally planar at its points with
heights in `(r₁, r₂)` (`exists_isPLBallFilling_of_closedSlab`). The piece meets the two levels only
in caps, since it has no curves. -/
theorem IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hX : X ⊆ {x | r₁ ≤ ℓ x ∧ ℓ x ≤ r₂})
    (hd : 𝓔.PairwiseDisjoint id) {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hv : ∀ v ∈ K.vertices, ℓ v ∉ Ioo r₁ r₂)
    (hvC : ∀ v ∈ K.vertices, (ℓ v = r₁ ∨ ℓ v = r₂) → v ∉ ⋃₀ 𝓔)
    (hKl : ∀ x ∈ K.space, ℓ x ∈ Ioo r₁ r₂ → IsLocallyPlanarAt K.space x)
    (hcov : X ⊆ K.space ∪ ⋃₀ 𝓔) : ∃ B, IsPLBallFilling 3 X B := by
  have hends : ∀ x ∈ X, (ℓ x = r₁ ∨ ℓ x = r₂) → x ∈ ⋃₀ 𝓔 := by
    intro x hx hxr
    have key : ∀ r ∈ R, ℓ x = r → x ∈ ⋃₀ 𝓔 := by
      intro r hr hxl
      rcases hN.slice r hr ⟨hx, hxl⟩ with h | h
      · obtain ⟨E, ⟨hE, -⟩, hxE⟩ := mem_sUnion.1 h
        exact mem_sUnion.2 ⟨E, hE, hxE⟩
      · simp at h
    rcases hxr with h | h
    · exact key r₁ hr₁ h
    · exact key r₂ hr₂ h
  exact FCT.Geometry.exists_isPLBallFilling_of_closedSlab hKf hℓ hv hI.sphere
    (hI.caps.isCapFamily_of_pairwiseDisjoint hd) hvC hKl hX hends hcov

end FCT.Geometry
