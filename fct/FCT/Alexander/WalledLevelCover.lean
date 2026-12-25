module

public import FCT.Alexander.WalledSlabFlat
public import FCT.Alexander.SheetSelect
public import FCT.Alexander.StripComplex

/-!
# Transverse complexes from covering complexes

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the
transverse complexes of the nested-petal entry (`WalledLevelTransverseAt`,
`WalledSlabTransverseAt` in `FCT.Alexander.WalledSlabFlat`; W3 brief §49b). By sheet selection
(`exists_simplicialComplex_space_inter_eq`) a complex whose space only *contains* a closed locally
planar set `X₀` on an open slab can be cut down to one whose space *agrees* with `X₀` there, without
new vertices. So:

* **Covering complexes** (`WalledLevelCoverAt`, `WalledSlabCoverAt`, named Props): as the
  transverse ones, with `K.space ∩ slab = X₀ ∩ slab` weakened to `X₀ ∩ slab ⊆ K.space` and `K` of
  dimension at most two; they give the transverse ones for closed locally planar `X₀`
  (**`walledLevelTransverseAt_of_cover`**, **`walledSlabTransverseAt_of_cover`**).
* **Strip covers** (**`exists_cover_of_slabStrips`**): strips of a slab around the band
  (`FCT.Alexander.StripComplex`) give covering complexes.
* **The outer sides of the face levels** for the excised sphere `X₀ = (S \ e⁻¹' ball (e p) ρ) ∪ D₁`
  of the entry: above `ℓ p + ρ` and below `ℓ p - ρ`, `X₀` is a part of `S` off its caps, so `K₀`
  itself covers it there, and `K₀` has no vertex near those levels
  (**`IsPetalThinInput.levelCover_above_face`**, **`IsPetalThinInput.levelCover_below_face`**).
* **The entry with the remaining sides** (`WalledLevelInnerCoverAt`, named Prop: covers of the
  side of `ℓ p + ρ` and of `ℓ p - ρ` towards `ℓ p` and of both sides of `ℓ p`;
  **`IsPetalThinInput.walledLevelTransverseAt_of_innerCover`**; `PetalWalledCoverStepsOffAt`, named
  Prop, **`PetalWalledCoverStepsOffAt.petalWalledTransverseStepsOffAt`**,
  `AlexanderSaddleWalledCoverReduction`, **`ballFilling_three_of_saddleWalledCoverReduction`**), and
  the base pieces from covering slab complexes (`walledSlabBaseAt_sheetWallOff_of_cover`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

section Cover

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}

/-- **Covering complexes near the levels** (named Prop). For every level `r ∈ R` and each side of
it, some `η > 0` and a finite complex of dimension at most two without vertices with heights in
`[r - η, r + η]` whose space contains `X₀` strictly between `r` and `r ± η`. -/
def WalledLevelCoverAt (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (X₀ : Set (Fin 3 → ℝ)) (R : Finset ℝ) : Prop :=
  ∀ r ∈ R,
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧ (∀ v ∈ K.vertices, ℓ v ∉ Icc (r - η) (r + η)) ∧
      X₀ ∩ {x | ℓ x ∈ Ioo r (r + η)} ⊆ K.space) ∧
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧ (∀ v ∈ K.vertices, ℓ v ∉ Icc (r - η) (r + η)) ∧
      X₀ ∩ {x | ℓ x ∈ Ioo (r - η) r} ⊆ K.space)

/-- **Covering complexes of the inner slabs** (named Prop). For two consecutive levels `r₁ < r₂`
of `R`, a finite complex of dimension at most two without vertices with heights in `[r₁, r₂]`
whose space contains `X₀` in the open slab. -/
def WalledSlabCoverAt (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (X₀ : Set (Fin 3 → ℝ)) (R : Finset ℝ) : Prop :=
  ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ < r₂ → (∀ r ∈ R, r ≤ r₁ ∨ r₂ ≤ r) →
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧ (∀ v ∈ K.vertices, ℓ v ∉ Icc r₁ r₂) ∧
      X₀ ∩ {x | ℓ x ∈ Ioo r₁ r₂} ⊆ K.space

/-- An open slab of heights is open and convex. -/
theorem isOpen_convex_slab (s₁ s₂ : ℝ) :
    IsOpen {x : Fin 3 → ℝ | ℓ x ∈ Ioo s₁ s₂} ∧ Convex ℝ {x : Fin 3 → ℝ | ℓ x ∈ Ioo s₁ s₂} :=
  ⟨isOpen_Ioo.preimage ℓ.continuous, (convex_Ioo s₁ s₂).linear_preimage ℓ.toLinearMap⟩

/-- **A covering complex on an open slab gives an agreeing one** without new vertices
(`exists_simplicialComplex_space_inter_eq`). -/
theorem exists_inter_eq_of_cover {X₀ : Set (Fin 3 → ℝ)} (hX : IsLocallyPlanar X₀)
    (hXc : IsClosed X₀) {s₁ s₂ : ℝ} {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 3)
    (hcov : X₀ ∩ {x | ℓ x ∈ Ioo s₁ s₂} ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K'.faces.Finite ∧
      K'.vertices ⊆ K.vertices ∧
      K'.space ∩ {x | ℓ x ∈ Ioo s₁ s₂} = X₀ ∩ {x | ℓ x ∈ Ioo s₁ s₂} :=
  exists_simplicialComplex_space_inter_eq hKf hdim hX hXc (isOpen_convex_slab s₁ s₂).1
    (isOpen_convex_slab s₁ s₂).2 hcov

/-- **Transverse complexes near the levels from covering ones.** -/
theorem walledLevelTransverseAt_of_cover {X₀ : Set (Fin 3 → ℝ)} (hX : IsLocallyPlanar X₀)
    (hXc : IsClosed X₀) {R : Finset ℝ} (h : WalledLevelCoverAt ℓ X₀ R) :
    WalledLevelTransverseAt ℓ X₀ R := fun r hr => by
  obtain ⟨⟨η₁, hη₁, K₁, hK₁f, hK₁d, hK₁v, hK₁⟩, ⟨η₂, hη₂, K₂, hK₂f, hK₂d, hK₂v, hK₂⟩⟩ := h r hr
  obtain ⟨K₁', hK₁'f, hK₁'v, hK₁'⟩ := exists_inter_eq_of_cover hX hXc hK₁f hK₁d hK₁
  obtain ⟨K₂', hK₂'f, hK₂'v, hK₂'⟩ := exists_inter_eq_of_cover hX hXc hK₂f hK₂d hK₂
  exact ⟨⟨η₁, hη₁, K₁', hK₁'f, fun v hv => hK₁v v (hK₁'v hv), hK₁'⟩,
    ⟨η₂, hη₂, K₂', hK₂'f, fun v hv => hK₂v v (hK₂'v hv), hK₂'⟩⟩

/-- **Transverse complexes of the inner slabs from covering ones.** -/
theorem walledSlabTransverseAt_of_cover {X₀ : Set (Fin 3 → ℝ)} (hX : IsLocallyPlanar X₀)
    (hXc : IsClosed X₀) {R : Finset ℝ} (h : WalledSlabCoverAt ℓ X₀ R) :
    WalledSlabTransverseAt ℓ X₀ R := fun r₁ hr₁ r₂ hr₂ hr hR => by
  obtain ⟨K, hKf, hKd, hKv, hK⟩ := h r₁ hr₁ r₂ hr₂ hr hR
  obtain ⟨K', hK'f, hK'v, hK'⟩ := exists_inter_eq_of_cover hX hXc hKf hKd hK
  exact ⟨K', hK'f, fun v hv => hKv v (hK'v hv), hK'⟩

/-- **Strip covers**: finitely many strips of a slab `t₁ ≤ ℓ ≤ t₂` around the band `[s₁, s₂]`,
meeting as in `exists_simplicialComplex_of_slabStrips`, whose union contains `X₀` in an open slab,
give a covering complex there without vertices in the band. -/
theorem exists_cover_of_slabStrips {ι : Type*} [Finite ι] {t₁ t₂ s₁ s₂ : ℝ} (ht : t₁ < t₂)
    (h₁ : t₁ < s₁) (h₂ : s₂ < t₂) {a b c d : ι → Fin 3 → ℝ}
    (hs : ∀ i, IsSlabStrip ℓ.toLinearMap t₁ t₂ (a i) (b i) (c i) (d i))
    (hm : ∀ i j, i ≠ j → ∃ W : Finset (Fin 3 → ℝ), W ⊆ {a i, b i, c i, d i} ∧
      W ⊆ {a j, b j, c j, d j} ∧ (b i ∉ W ∨ d i ∉ W) ∧ (b j ∉ W ∨ d j ∉ W) ∧
      convexHull ℝ ({a i, b i, c i, d i} : Set (Fin 3 → ℝ)) ∩
          convexHull ℝ {a j, b j, c j, d j} ⊆ convexHull ℝ (W : Set (Fin 3 → ℝ)))
    {X₀ : Set (Fin 3 → ℝ)} {u₁ u₂ : ℝ}
    (hX : X₀ ∩ {x | ℓ x ∈ Ioo u₁ u₂} ⊆ ⋃ i, convexHull ℝ ({a i, b i, c i, d i} : Set _)) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧ (∀ v ∈ K.vertices, ℓ v ∉ Icc s₁ s₂) ∧
      X₀ ∩ {x | ℓ x ∈ Ioo u₁ u₂} ⊆ K.space := by
  classical
  obtain ⟨K, hKf, hK, hKv, hKd⟩ := exists_simplicialComplex_of_slabStrips_band ht h₁ h₂ hs hm
  exact ⟨K, hKf, hKd, hKv, hK ▸ hX⟩

end Cover

/-! ### The outer sides of the face levels -/

section Entry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- The heights of the sphere of a box chart lie within `ρ` of the height of the centre. -/
theorem abs_sub_le_of_mem_sphere {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x)
    {ρ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ e ⁻¹' Metric.sphere (e p) ρ) : |ℓ x - ℓ p| ≤ ρ := by
  have h := norm_le_pi_norm (e x - e p) 0
  rw [← dist_eq_norm, mem_sphere.1 (mem_preimage.1 hx)] at h
  simpa [he] using h

/-- **Off the caps of a thin piece**: a point of `S` strictly between `ℓ p` and `d` (or between `c`
and `ℓ p`) lies in `K₀.space`. -/
theorem IsPetalThinInput.mem_space_of_ne {H : Finset ℝ}
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) {x : Fin 3 → ℝ} (hx : x ∈ S)
    (hne : ℓ x ≠ ℓ p) (hxc : c ≤ ℓ x) (hxd : ℓ x ≤ d) : x ∈ K₀.space := by
  rcases hI.cover hx with h | ⟨E, hE, hxE⟩
  · exact h
  · obtain ⟨h, hH, hEh⟩ := hI.caps.level E hE
    have hxh : ℓ x = h := hEh hxE
    exact absurd ⟨hxh ▸ hxc, hxh ▸ hxd⟩ (hI.off h hH (hxh ▸ hne))

/-- **The side of `ℓ p + ρ` away from `ℓ p`**: `K₀` covers the excised sphere there, and has no
vertex near `ℓ p + ρ`. -/
theorem IsPetalThinInput.levelCover_above_face (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ)
    (hρb : ℓ p + ρ < b) (hρd : ℓ p + ρ < d) {D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ) :
    ∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (ℓ p + ρ - η) (ℓ p + ρ + η)) ∧
      ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) ∩ {x | ℓ x ∈ Ioo (ℓ p + ρ) (ℓ p + ρ + η)} ⊆
        K.space := by
  set η := min ρ (min (b - (ℓ p + ρ)) (d - (ℓ p + ρ))) / 2
  have hη : 0 < η := by
    simp only [η]
    have := lt_min hρ (lt_min (sub_pos.2 hρb) (sub_pos.2 hρd))
    linarith
  have hη₁ : η < ρ := by
    simp only [η]; linarith [min_le_left ρ (min (b - (ℓ p + ρ)) (d - (ℓ p + ρ)))]
  have hm := min_le_right ρ (min (b - (ℓ p + ρ)) (d - (ℓ p + ρ)))
  have hη₂ : ℓ p + ρ + η < b := by
    simp only [η] at *; linarith [min_le_left (b - (ℓ p + ρ)) (d - (ℓ p + ρ))]
  have hη₃ : ℓ p + ρ + η < d := by
    simp only [η] at *; linarith [min_le_right (b - (ℓ p + ρ)) (d - (ℓ p + ρ))]
  refine ⟨η, hη, K₀, hK₀f,
    fun s hs => IsLocallyPlanar.card_le_three (by norm_num) hK₀f
      (isLocallyPlanar_of_homeomorph_diskBoundary hK₀.some.homeo) hs, fun v hv hvI => ?_, ?_⟩
  · have hvp := hI.unique v hv ⟨by linarith [hI.a_lt, hvI.1], by linarith [hvI.2]⟩
    subst hvp
    linarith [hvI.1]
  · rintro x ⟨hx | hx, hxs⟩
    · exact hI.mem_space_of_ne hx.1 (by linarith [hxs.1]) (by linarith [hI.c_lt, hxs.1])
        (by linarith [hxs.2])
    · have := abs_sub_le_of_mem_sphere he (hD₁ hx)
      linarith [le_abs_self (ℓ x - ℓ p), hxs.1]

/-- **The side of `ℓ p - ρ` away from `ℓ p`**: as `IsPetalThinInput.levelCover_above_face`. -/
theorem IsPetalThinInput.levelCover_below_face (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ)
    (hρa : a < ℓ p - ρ) (hρc : c < ℓ p - ρ) {D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ) :
    ∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (ℓ p - ρ - η) (ℓ p - ρ + η)) ∧
      ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) ∩ {x | ℓ x ∈ Ioo (ℓ p - ρ - η) (ℓ p - ρ)} ⊆
        K.space := by
  set η := min ρ (min ((ℓ p - ρ) - a) ((ℓ p - ρ) - c)) / 2
  have hη : 0 < η := by
    simp only [η]
    have := lt_min hρ (lt_min (sub_pos.2 hρa) (sub_pos.2 hρc))
    linarith
  have hη₁ : η < ρ := by
    simp only [η]; linarith [min_le_left ρ (min ((ℓ p - ρ) - a) ((ℓ p - ρ) - c))]
  have hm := min_le_right ρ (min ((ℓ p - ρ) - a) ((ℓ p - ρ) - c))
  have hη₂ : a < ℓ p - ρ - η := by
    simp only [η] at *; linarith [min_le_left ((ℓ p - ρ) - a) ((ℓ p - ρ) - c)]
  have hη₃ : c < ℓ p - ρ - η := by
    simp only [η] at *; linarith [min_le_right ((ℓ p - ρ) - a) ((ℓ p - ρ) - c)]
  refine ⟨η, hη, K₀, hK₀f,
    fun s hs => IsLocallyPlanar.card_le_three (by norm_num) hK₀f
      (isLocallyPlanar_of_homeomorph_diskBoundary hK₀.some.homeo) hs, fun v hv hvI => ?_, ?_⟩
  · have hvp := hI.unique v hv ⟨by linarith [hvI.1], by linarith [hI.lt_b, hvI.2]⟩
    subst hvp
    linarith [hvI.2]
  · rintro x ⟨hx | hx, hxs⟩
    · exact hI.mem_space_of_ne hx.1 (by linarith [hxs.2]) (by linarith [hxs.1])
        (by linarith [hI.lt_d, hxs.2])
    · have := abs_sub_le_of_mem_sphere he (hD₁ hx)
      linarith [neg_abs_le (ℓ x - ℓ p), hxs.2]

/-- **The remaining covering complexes near the levels** (named Prop): for the excised sphere
`X₀`, covers of the side of `ℓ p + ρ` towards `ℓ p`, of the side of `ℓ p - ρ` towards `ℓ p`, and of
both sides of `ℓ p`. -/
def WalledLevelInnerCoverAt (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (X₀ : Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ)
    (ρ : ℝ) : Prop :=
  (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (ℓ p + ρ - η) (ℓ p + ρ + η)) ∧
      X₀ ∩ {x | ℓ x ∈ Ioo (ℓ p + ρ - η) (ℓ p + ρ)} ⊆ K.space) ∧
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc (ℓ p - ρ - η) (ℓ p - ρ + η)) ∧
      X₀ ∩ {x | ℓ x ∈ Ioo (ℓ p - ρ) (ℓ p - ρ + η)} ⊆ K.space) ∧
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧ (∀ v ∈ K.vertices, ℓ v ∉ Icc (ℓ p - η) (ℓ p + η)) ∧
      X₀ ∩ {x | ℓ x ∈ Ioo (ℓ p) (ℓ p + η)} ⊆ K.space) ∧
    (∃ η > 0, ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧ (∀ v ∈ K.vertices, ℓ v ∉ Icc (ℓ p - η) (ℓ p + η)) ∧
      X₀ ∩ {x | ℓ x ∈ Ioo (ℓ p - η) (ℓ p)} ⊆ K.space)

/-- **The covering complexes at the three levels** from the remaining ones: the outer sides of the
face levels are covered by `K₀` (`IsPetalThinInput.levelCover_above_face`,
`IsPetalThinInput.levelCover_below_face`). -/
theorem IsPetalThinInput.walledLevelCoverAt_of_innerCover
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) (hρb : ℓ p + ρ < b) (hρd : ℓ p + ρ < d)
    (hρa : a < ℓ p - ρ) (hρc : c < ℓ p - ρ) {D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ)
    (h : WalledLevelInnerCoverAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) p ρ) :
    WalledLevelCoverAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨h₂, hI.levelCover_below_face hK₀f hK₀ he hρ hρa hρc hD₁⟩
  · exact ⟨h₃, h₄⟩
  · exact ⟨hI.levelCover_above_face hK₀f hK₀ he hρ hρb hρd hD₁, h₁⟩

/-- **The transverse complexes at the three levels from the remaining covers**
(`walledLevelTransverseAt_of_cover`; the excised sphere is a closed surface). -/
theorem IsPetalThinInput.walledLevelTransverseAt_of_innerCover
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) (hρb : ℓ p + ρ < b) (hρd : ℓ p + ρ < d)
    (hρa : a < ℓ p - ρ) (hρc : c < ℓ p - ρ) {D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ)
    (hX₀ : Nonempty (PLHomeo ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) (diskBoundary 3)))
    (h : WalledLevelInnerCoverAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) p ρ) :
    WalledLevelTransverseAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} :=
  walledLevelTransverseAt_of_cover (isLocallyPlanar_of_homeomorph_diskBoundary hX₀.some.homeo)
    hX₀.some.isPolyhedralSet_of_diskBoundary.2.isClosed
    (hI.walledLevelCoverAt_of_innerCover hK₀f hK₀ he hρ hρb hρd hρa hρc hD₁ h)

/-- **The walled steps of the nested petals with the remaining covering complexes** (named Prop).
As `PetalWalledTransverseStepsOffAt`, with the transverse complexes at the three levels
(`WalledLevelTransverseAt`) replaced by the covering complexes of the four sides towards `ℓ p`
(`WalledLevelInnerCoverAt`); the two outer sides are covered by `K₀`. -/
def PetalWalledCoverStepsOffAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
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
        Nonempty (PLHomeo ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) (diskBoundary 3)) →
        WalledLevelInnerCoverAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) p ρ ∧
          WalledInnermostPlanarAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurvePlanarAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabBaseAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- **`PetalWalledTransverseStepsOffAt` from the remaining covering complexes**
(`IsPetalThinInput.walledLevelTransverseAt_of_innerCover`, for every radius below the gaps of the
thin piece). -/
theorem PetalWalledCoverStepsOffAt.petalWalledTransverseStepsOffAt (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (h : PetalWalledCoverStepsOffAt K₀ ℓ p δ) : PetalWalledTransverseStepsOffAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD e he
  have hε : 0 < min (min (b - ℓ p) (d - ℓ p)) (min (ℓ p - a) (ℓ p - c)) :=
    lt_min (lt_min (sub_pos.2 hI.lt_b) (sub_pos.2 hI.lt_d))
      (lt_min (sub_pos.2 hI.a_lt) (sub_pos.2 hI.c_lt))
  filter_upwards [h H a b c d S 𝓔 L P hI hD e he, Ioo_mem_nhdsGT hε] with ρ hρ hρε
    hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII hX₀
  obtain ⟨hcov, hs, hnc, hbase⟩ := hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII hX₀
  have hm₁ := min_le_left (min (b - ℓ p) (d - ℓ p)) (min (ℓ p - a) (ℓ p - c))
  have hm₂ := min_le_right (min (b - ℓ p) (d - ℓ p)) (min (ℓ p - a) (ℓ p - c))
  have := min_le_left (b - ℓ p) (d - ℓ p)
  have := min_le_right (b - ℓ p) (d - ℓ p)
  have := min_le_left (ℓ p - a) (ℓ p - c)
  have := min_le_right (ℓ p - a) (ℓ p - c)
  have hρ2 := hρε.2
  refine ⟨hI.walledLevelTransverseAt_of_innerCover hK₀f hK₀ he.height hρε.1 (by linarith)
    (by linarith) (by linarith) (by linarith) (hU ▸ subset_union_left) hX₀ hcov, hs, hnc, hbase⟩

/-- **The walled saddle reduction with covering complexes** (named Prop): the rim-disk case, the
touching rim case and, at every saddle vertex `p`, for one radius `δ`,
`PetalWalledCoverStepsOffAt`. -/
def AlexanderSaddleWalledCoverReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalWalledCoverStepsOffAt K₀ ℓ p δ

/-- **Alexander's theorem from the walled saddle reduction with covering complexes**
(`ballFilling_three_of_saddleWalledTransverseReduction`). -/
theorem ballFilling_three_of_saddleWalledCoverReduction
    (h : AlexanderSaddleWalledCoverReduction) : BallFilling 3 :=
  ballFilling_three_of_saddleWalledTransverseReduction ⟨h.1, h.2.1,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
      obtain ⟨δ, hδ, hs⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
      exact ⟨δ, hδ, hs.petalWalledTransverseStepsOffAt hKf hK₀⟩⟩

/-- **The localized base pieces for the sheet wall off the faces from covering slab complexes** of
the excised sphere (`walledSlabBaseAt_sheetWallOff_of_transverse`,
`walledSlabTransverseAt_of_cover`), given merge chains of the caps of the localized pieces at each
height. -/
theorem walledSlabBaseAt_sheetWallOff_of_cover (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) {S D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ)
    (hX₀ : Nonempty (PLHomeo ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) (diskBoundary 3)))
    (hch : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ
        (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} ∅ →
      (∀ r ∈ ({ℓ p - ρ, ℓ p, ℓ p + ρ} : Finset ℝ),
        IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ h ∈ H, IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = h}})
    (hC : WalledSlabCoverAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ}) :
    WalledSlabBaseAt K₀ ℓ p δ univ
      (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
      {ℓ p - ρ, ℓ p, ℓ p + ρ} :=
  walledSlabBaseAt_sheetWallOff_of_transverse hℓ hK₀f hK₀ he hρ hD₁ hX₀ hch
    (walledSlabTransverseAt_of_cover (isLocallyPlanar_of_homeomorph_diskBoundary hX₀.some.homeo)
      hX₀.some.isPolyhedralSet_of_diskBoundary.2.isClosed hC)

end Entry

end FCT.Geometry
