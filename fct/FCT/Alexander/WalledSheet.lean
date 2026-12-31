module

public import FCT.Alexander.WalledCapSide
public import FCT.Alexander.WalledEntryPiece

/-!
# The sheet wall of the walled induction

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (`FCT.Alexander.PetalWalled`, `FCT.Alexander.WalledEntryPiece`).
The class `IsWalledPieceInput` covers a piece by `K₀.space` off the open box, the wall `W` and the
caps. This is too weak for the complexes `K` of the flat moves and of the inner base pieces (W3
brief §42c item 2, §44c finding 4): a piece of the class may use any sheet of `K₀` at `p`, also
the sheets the thin piece `S` has replaced by caps, and the traces of these sheets on the box meet
the wall in T-junctions. A piece may switch from one pair of sheets to another at the level of a
cap, so no complex without vertices in a slab and locally planar there covers it. The class is
generic in `U` and `W`, which enter only through `cover`, so the fix needs no new induction:

* **The sheet wall.** Run the walled induction with the box `univ` and the wall
  `W' = ((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ D₁`, the part of the excised sphere in `K₀.space`
  or in the wall. Then `cover` says that a piece lies in `W'` off its caps, and every step of the
  induction keeps this, since they all stay in the class. `W'` is part of the PL sphere
  `X = (S \ e⁻¹' ball (e p) ρ) ∪ D₁`, so the complexes of the flat moves and of the base pieces
  can be built from `X` alone, independently of the piece. `IsWalledPieceInput.of_cover` changes
  `U`, `W`; **`PetalWalledBlockedInAt`** (named Prop) is `PetalWalledBlockedAt` for the sheet
  wall, and **`petalNestFlatBoxAt_of_petalWalledBlockedInAt`**,
  **`ballFilling_three_of_saddleWalledInReduction`** run the entry with it.
* **The steps** (`PetalWalledStepsInAt`, named Prop): the case analysis at innermost disks
  (`WalledInnermostStepAt`), the cases for pieces without curves (`WalledNoCurveCaseAt`) and the
  localized base pieces (`WalledSlabBaseAt`) for the sheet wall give `PetalWalledBlockedInAt`
  (`petalWalledBlockedInAt_of_steps`, by `walledBlockedAt_of_innermost_steps`).
* **The complexes of the flat moves** (`IsWalledPieceInput.subset_space_union_of_univ`): with the
  box `univ`, any complex containing the wall covers every piece off its caps, so the covering
  condition of the isolated cap case (`WalledIsolatedCapData`, case (b) of
  `WalledInnermostCaseData`) holds for one complex built from the excised sphere, for all pieces.
* **Traces in one vertical face** (`IsGenericFlatBoxChart.exists_face_of_isPreconnected`): a
  preconnected part of a simplex of the star of `p` on the boundary of a box, strictly between the
  levels of its top and bottom faces, lies in one vertical face. So the chart condition "a trace
  stays in one vertical face" (W3 brief §39b, §42c) is already part of `IsGenericFlatBoxChart`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Traces in one vertical face -/

section Face

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **Traces of the star stay in one vertical face.** For a generic flat box chart, a preconnected
part of a simplex of the star of `p` on the boundary of the box `e⁻¹' closedBall (e p) ρ`,
strictly between the levels `ℓ p ± ρ`, lies in one vertical face `e x k - e p k = s` (`k ≠ 0`,
`|s| = ρ`): it misses the vertical edges (`IsGenericFlatBoxChart.lt_of_corner`). -/
theorem IsGenericFlatBoxChart.exists_face_of_isPreconnected (he : IsGenericFlatBoxChart K₀ ℓ p e)
    {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K₀.faces) (hpσ : p ∈ σ) {ρ : ℝ} (hρ : 0 < ρ)
    {T : Set (Fin 3 → ℝ)} (hT : IsPreconnected T)
    (hTσ : T ⊆ convexHull ℝ (σ : Set (Fin 3 → ℝ))) (hTs : T ⊆ e ⁻¹' sphere (e p) ρ)
    (hTl : ∀ x ∈ T, |ℓ x - ℓ p| < ρ) :
    ∃ k : Fin 3, k ≠ 0 ∧ ∃ s : ℝ, |s| = ρ ∧ ∀ x ∈ T, e x k - e p k = s := by
  have hcont : ∀ k : Fin 3, Continuous fun x : Fin 3 → ℝ => e x k - e p k := fun k =>
    ((continuous_apply k).comp e.continuous).sub continuous_const
  -- inside one face pair `|e x k - e p k| = ρ`, the sign is constant
  have step : ∀ k : Fin 3, k ≠ 0 → T ⊆ {x | |e x k - e p k| = ρ} →
      ∃ s : ℝ, |s| = ρ ∧ ∀ x ∈ T, e x k - e p k = s := by
    intro k _ hTk
    have hc : ∀ s : ℝ, IsClosed {x : Fin 3 → ℝ | e x k - e p k = s} := fun s =>
      isClosed_eq (hcont k) continuous_const
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT _ _ (hc ρ) (hc (-ρ))
      (fun x hx => (abs_eq hρ.le).1 (hTk hx))
      (eq_empty_of_forall_notMem fun x ⟨_, h₁, h₂⟩ => by
        have h₁' : e x k - e p k = ρ := h₁
        have h₂' : e x k - e p k = -ρ := h₂
        linarith) with h | h
    · exact ⟨ρ, abs_of_pos hρ, fun x hx => h hx⟩
    · exact ⟨-ρ, by rw [abs_neg, abs_of_pos hρ], fun x hx => h hx⟩
  have hc' : ∀ k : Fin 3, IsClosed {x : Fin 3 → ℝ | |e x k - e p k| = ρ} := fun k =>
    isClosed_eq (hcont k).abs continuous_const
  -- every point lies on a vertical face
  have hcov : T ⊆ {x | |e x 1 - e p 1| = ρ} ∪ {x | |e x 2 - e p 2| = ρ} := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_abs_eq_of_mem_sphere (hTs hx)
    fin_cases k
    · have h0 : |e x 0 - e p 0| = |ℓ x - ℓ p| := by rw [he.height, he.height]
      have := hTl x hx
      simp only [Fin.zero_eta] at hk
      linarith
    · exact Or.inl hk
    · exact Or.inr hk
  -- and on no vertical edge
  have hemp : T ∩ ({x | |e x 1 - e p 1| = ρ} ∩ {x | |e x 2 - e p 2| = ρ}) = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨hx, h₁, h₂⟩ =>
      (he.lt_of_corner hσ hpσ (hTσ hx) hρ h₁ h₂).not_gt (hTl x hx)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT _ _ (hc' 1) (hc' 2) hcov hemp with
    h | h
  · exact ⟨1, by decide, step 1 (by decide) h⟩
  · exact ⟨2, by decide, step 2 (by decide) h⟩

end Face

/-! ### Changing the box and the wall -/

section Cover

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **The box and the wall enter a walled piece only through its cover**: a walled piece is a
walled piece for every box `U'` and wall `W'` that cover it with `K₀.space` and the caps. -/
theorem IsWalledPieceInput.of_cover (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    {U' W' : Set (Fin 3 → ℝ)} (h : X ⊆ (K₀.space \ interior U') ∪ W' ∪ ⋃₀ 𝓔) :
    IsWalledPieceInput K₀ ℓ p δ H a b U' W' R X 𝓔 :=
  ⟨hI.heights, hI.levels, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hI.sphere, hI.slab,
    hI.caps, h⟩

/-- With the box `univ`, a walled piece lies in the wall off its caps. -/
theorem IsWalledPieceInput.subset_wall_of_univ
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔) : X ⊆ W ∪ ⋃₀ 𝓔 := by
  intro x hx
  rcases hI.cover hx with (h | h) | h
  · rw [interior_univ] at h
    exact (h.2 (mem_univ x)).elim
  · exact Or.inl h
  · exact Or.inr h

/-- **One complex for all pieces.** With the box `univ`, a complex whose space contains the wall
covers every walled piece off its caps (the condition `X ⊆ K.space ∪ ⋃₀ 𝓔` of the flat moves). -/
theorem IsWalledPieceInput.subset_space_union_of_univ
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔)
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hWK : W ⊆ K.space) :
    X ⊆ K.space ∪ ⋃₀ 𝓔 :=
  hI.subset_wall_of_univ.trans (union_subset_union_left _ hWK)

end Cover

/-! ### The entry with the sheet wall -/

section Entry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The blocked walled pieces of the nested petals with the sheet wall** (named Prop). As
`PetalWalledBlockedAt`, with the box `univ` and the wall `((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ D₁`
(the part of the excised sphere in `K₀.space` or in the cut disk) in `WalledBlockedAt`. So the
pieces lie in the excised sphere off their caps. -/
def PetalWalledBlockedInAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ e, IsGenericFlatBoxChart K₀ ℓ p e → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) →
      ∀ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
        (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        WalledBlockedAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
          {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- The blocked walled pieces with the sheet wall bound balls once Alexander's theorem holds. -/
theorem petalWalledBlockedInAt_of_ballFilling (hB : BallFilling 3) :
    PetalWalledBlockedInAt K₀ ℓ p δ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ => walledBlockedAt_of_ballFilling hB

/-- **The excised sphere lies in the sheet wall off its caps**: a walled piece with box
`e⁻¹' closedBall (e p) ρ` and wall `D₁` whose sphere is `(S \ e⁻¹' ball (e p) ρ) ∪ D₁` is a walled
piece with box `univ` and the sheet wall. -/
theorem IsWalledPieceInput.sheetWall {H : Finset ℝ} {a b ρ : ℝ} {R : Finset ℝ}
    {S D₁ : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (hρ : 0 < ρ)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b (e ⁻¹' closedBall (e p) ρ) D₁ R
      ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔) :
    IsWalledPieceInput K₀ ℓ p δ H a b univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) R
      ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔 := by
  refine hI.of_cover fun x hx => ?_
  rcases hI.cover hx with (h | h) | h
  · rw [interior_preimage_closedBall hρ] at h
    rcases hx with hx | hx
    · exact Or.inl (Or.inr (Or.inl ⟨⟨hx.1, h.1⟩, hx.2⟩))
    · exact Or.inl (Or.inr (Or.inr hx))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr h

/-- **The flat-box nested petals from the blocked walled pieces with the sheet wall.** As
`petalNestFlatBoxAt_of_petalWalledBlockedAt`, with `PetalWalledBlockedInAt`: the excised sphere is a
walled piece for the sheet wall (`IsWalledPieceInput.sheetWall`). -/
theorem petalNestFlatBoxAt_of_petalWalledBlockedInAt
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hpK : p ∈ K₀.vertices)
    (hbl : PetalWalledBlockedInAt K₀ ℓ p δ) : PetalNestFlatBoxAt K₀ ℓ p δ := by
  intro hKf hℓ H a b c d S 𝓔 L P hI hD hcap _ _ hinn _
  obtain ⟨l₀, hl₀, -⟩ := hinn
  obtain ⟨e, he⟩ := exists_isGenericFlatBoxChart_of_plHomeo hKf hK₀.some hℓ hI.apply_ne
  obtain ⟨ρ, ⟨⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, 𝓔', N, hW, hN⟩, hb⟩, hρ⟩ :=
    (((hI.eventually_walledPiece hKf hK₀ hℓ hD he hpK hcap hl₀).and
      (hbl H a b c d S 𝓔 L P hI hD e he)).and self_mem_nhdsWithin).exists
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_walled hℓ
    (hb hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII) (hW.sheetWall hρ) hN
  exact ⟨e, he.toIsFlatBoxChart, ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, B, hB⟩

/-- **The walled saddle reduction with the sheet wall** (named Prop): the rim-disk case, the touching
rim case and, at every saddle vertex `p`, for one radius `δ`, `PetalWalledBlockedInAt`. -/
def AlexanderSaddleWalledInReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalWalledBlockedInAt K₀ ℓ p δ

/-- **Alexander's theorem from the walled saddle reduction with the sheet wall.** -/
theorem ballFilling_three_of_saddleWalledInReduction (h : AlexanderSaddleWalledInReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddlePetalFlatBoxReduction ⟨h.1, h.2.1,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
      obtain ⟨δ, hδ, hbl⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
      exact ⟨δ, hδ, petalNestFlatBoxAt_of_petalWalledBlockedInAt hK₀ hp hbl⟩⟩

/-- The walled saddle reduction with the sheet wall holds once Alexander's theorem does. -/
theorem alexanderSaddleWalledInReduction_of_ballFilling (hB : BallFilling 3) :
    AlexanderSaddleWalledInReduction :=
  ⟨rimDiskFillingZero_of_ballFilling hB, rimTouchFillingZero_of_ballFilling hB,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, petalWalledBlockedInAt_of_ballFilling hB⟩⟩

/-! ### The steps with the sheet wall -/

/-- **The steps of the walled induction with the sheet wall** (named Prop). For every relaxed thin
piece `S` at `p` with vertex level data, every generic flat box chart, every small `ρ` with the cone
and every cut of the box boundary along the link: the steps for blocked pieces with curves
(the case analysis at innermost disks, `WalledInnermostStepAt`), the cases for pieces without
curves (`WalledNoCurveCaseAt`) and the
localized base pieces (`WalledSlabBaseAt`), for the box `univ`, the sheet wall and the levels
`{ℓ p - ρ, ℓ p, ℓ p + ρ}`. -/
def PetalWalledStepsInAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ e, IsGenericFlatBoxChart K₀ ℓ p e → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) →
      ∀ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
        (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        WalledInnermostStepAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurveCaseAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabBaseAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- **`PetalWalledBlockedInAt` from the steps** (`walledBlockedAt_of_innermost_steps`). -/
theorem petalWalledBlockedInAt_of_steps (hK₀f : K₀.faces.Finite) (hℓ : ℓ ≠ 0)
    (h : PetalWalledStepsInAt K₀ ℓ p δ) : PetalWalledBlockedInAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 L P hI hD e he =>
    (h H a b c d S 𝓔 L P hI hD e he).mono fun _ hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII => by
      obtain ⟨hs, hnc, hbase⟩ := hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII
      exact walledBlockedAt_of_innermost_steps hℓ hK₀f hs hnc hbase

end Entry

end FCT.Geometry
