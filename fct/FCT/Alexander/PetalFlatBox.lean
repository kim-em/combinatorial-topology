module

public import FCT.Alexander.PetalBox

/-!
# Flat-box excision at a vertex, and the nested petals

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10). Box excision at
a point of a PL sphere (`FCT.Alexander.PetalBox`) cuts out a small sup-norm cube. For the nested
petals at a saddle vertex `p` the cube is the wrong shape: its vertices and the edges of the
triangulation crossing its faces add critical heights of `ℓ` on the excised sphere off the level
of `p`. This file transports the box cut through a continuous affine automorphism `e` of `ℝ³`,
so that the box `e ⁻¹' closedBall (e p) ρ` can be a **flat box** aligned with the height.

* **Affine box excision** (`PLHomeo.eventually_affineBoxCut`, `PLHomeo.nonempty_plHomeo_affineBoxCut`,
  **`PLHomeo.exists_isPLBallFilling_of_affineBoxCut`**): the three results of `PetalBox` for the box
  `e ⁻¹' closedBall (e x) δ`, by transport through `e` (`IsPLBallFilling.image`,
  `chartRim_ofContinuousAffineEquiv_trans`).
* **Flat box charts** (`IsFlatBoxChart`, **`exists_isFlatBoxChart`**): `e` has first coordinate the
  height `ℓ`, and every edge of `K₀` at `p` is steeper than the box, so the boxes are
  `{|ℓ - ℓ p| ≤ ρ} × square` and every edge at `p` leaves them through the top or the bottom face.
  Such charts exist when `K₀` is finite, `ℓ ≠ 0` and no neighbour of `p` has the height of `p`.
* **The flat-box nested petals** (`PetalNestFlatBoxAt`, named Prop): the nested-petal
  configuration of `PetalNestedAt`, excised along a flat box at `p` for a flat box chart, bounds a
  ball for one side of the cut. It holds once Alexander's theorem does
  (`petalNestFlatBoxAt_of_ballFilling`), and **`petalNestedAt_of_petalNestFlatBoxAt`** reduces
  `PetalNestedAt` to it directly (not through `PetalNestBoxAt`). So Alexander's theorem follows
  from `RimDiskFillingZero`, `RimTouchFillingZero` and `PetalNestFlatBoxAt`
  (`AlexanderSaddlePetalFlatBoxReduction`, `ballFilling_three_of_saddlePetalFlatBoxReduction`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Transport of the box cut -/

section Transport

variable {S : Set (Fin 3 → ℝ)}

/-- Affine images of cones. -/
theorem image_insert_convexJoin (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (L : Set (Fin 3 → ℝ)) :
    f '' insert x (convexJoin ℝ {x} L) = insert (f x) (convexJoin ℝ {f x} (f '' L)) := by
  rw [image_insert_eq, convexJoin_singleton_left, convexJoin_singleton_left, image_iUnion₂,
    biUnion_image]
  congr 1
  refine iUnion₂_congr fun y _ => ?_
  exact image_segment ℝ f.toContinuousAffineMap.toAffineMap x y

/-- Disk cuts are carried by affine automorphisms. -/
theorem HasDiskCut.image {T C : Set (Fin 3 → ℝ)} (h : HasDiskCut T C)
    (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) : HasDiskCut (f '' T) (f '' C) := by
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hI⟩ := h
  refine ⟨f '' D₁, f '' D₂, (PLHomeo.ofContinuousAffineEquiv f D₁).symm.trans d₁,
    (PLHomeo.ofContinuousAffineEquiv f D₂).symm.trans d₂, ?_, ?_, ?_, ?_⟩
  · rw [chartRim_ofContinuousAffineEquiv_trans, h₁]
  · rw [chartRim_ofContinuousAffineEquiv_trans, h₂]
  · rw [← image_union, hU]
  · rw [← image_inter f.injective, hI]

/-- The cone condition at `x` for the box `f ⁻¹' C₁` with boundary `f ⁻¹' C₂`, carried by `f`. -/
theorem image_inter_cone_of_preimage (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) {x : Fin 3 → ℝ}
    {C₁ C₂ : Set (Fin 3 → ℝ)}
    (h : S ∩ f ⁻¹' C₁ = insert x (convexJoin ℝ {x} (S ∩ f ⁻¹' C₂))) :
    f '' S ∩ C₁ = insert (f x) (convexJoin ℝ {f x} (f '' S ∩ C₂)) := by
  rw [← image_inter_preimage, h, image_insert_convexJoin, image_inter_preimage]

/-- **The affine box cut at a point of a PL sphere.** For a continuous affine automorphism `f` and
every small `δ > 0`, a PL 2-sphere `S` is, inside the box `f ⁻¹' closedBall (f x) δ` about one of
its points, the cone from `x` over its link, and the link cuts the box boundary into two PL
disks. -/
theorem PLHomeo.eventually_affineBoxCut (φ : PLHomeo S (diskBoundary 3))
    (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) {x : Fin 3 → ℝ} (hx : x ∈ S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      S ∩ f ⁻¹' closedBall (f x) δ = insert x (convexJoin ℝ {x} (S ∩ f ⁻¹' sphere (f x) δ)) ∧
        HasDiskCut (f ⁻¹' sphere (f x) δ) (S ∩ f ⁻¹' sphere (f x) δ) := by
  set φ' : PLHomeo (f '' S) (diskBoundary 3) := (PLHomeo.ofContinuousAffineEquiv f S).symm.trans φ
  filter_upwards [φ'.eventually_boxCut (mem_image_of_mem f hx)] with δ ⟨hcone, hcut⟩
  have hback : ∀ C : Set (Fin 3 → ℝ), f.symm '' (f '' S ∩ C) = S ∩ f ⁻¹' C := fun C => by
    rw [image_inter f.symm.injective, f.symm_image_image, f.image_symm]
  refine ⟨?_, ?_⟩
  · rw [← hback, ← hback, hcone, image_insert_convexJoin, f.symm_apply_apply]
  · have := hcut.image f.symm
    rwa [hback, f.image_symm] at this

/-- **The affine excised spheres are PL spheres.** -/
theorem PLHomeo.nonempty_plHomeo_affineBoxCut (φ : PLHomeo S (diskBoundary 3))
    (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) {x : Fin 3 → ℝ} (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ f ⁻¹' closedBall (f x) δ =
      insert x (convexJoin ℝ {x} (S ∩ f ⁻¹' sphere (f x) δ)))
    {D : Set (Fin 3 → ℝ)} (dd : PLHomeo D (closedDisk 2)) (hD : D ⊆ f ⁻¹' sphere (f x) δ)
    (hdd : chartRim dd = S ∩ f ⁻¹' sphere (f x) δ) :
    Nonempty (PLHomeo ((S \ f ⁻¹' ball (f x) δ) ∪ D) (diskBoundary 3)) := by
  set φ' : PLHomeo (f '' S) (diskBoundary 3) := (PLHomeo.ofContinuousAffineEquiv f S).symm.trans φ
  have h := φ'.nonempty_plHomeo_boxCut (mem_image_of_mem f hx) hδ
    (image_inter_cone_of_preimage f hcone) ((PLHomeo.ofContinuousAffineEquiv f D).symm.trans dd)
    (image_subset_iff.2 hD)
    (by rw [chartRim_ofContinuousAffineEquiv_trans, hdd, image_inter_preimage])
  rw [← image_sdiff_preimage, ← image_union] at h
  exact (nonempty_plHomeo_image_iff f).1 h

/-- **Affine box excision at a point of a PL sphere, for either side.** For a continuous affine
automorphism `f`: if `S` is the cone from `x` over its link inside the box `f ⁻¹' closedBall (f x) δ`,
`D₁ ∪ D₂` is a cut of the box boundary along the link into two PL disks, and the excised sphere
`(S \ f ⁻¹' ball (f x) δ) ∪ D₁` bounds a ball, then `S` bounds a ball
(`PLHomeo.exists_isPLBallFilling_of_boxCut`, transported through `f`). -/
theorem PLHomeo.exists_isPLBallFilling_of_affineBoxCut {D₁ D₂ B : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) {x : Fin 3 → ℝ}
    (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ f ⁻¹' closedBall (f x) δ =
      insert x (convexJoin ℝ {x} (S ∩ f ⁻¹' sphere (f x) δ)))
    (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (h₁ : chartRim d₁ = S ∩ f ⁻¹' sphere (f x) δ) (h₂ : chartRim d₂ = S ∩ f ⁻¹' sphere (f x) δ)
    (hU : D₁ ∪ D₂ = f ⁻¹' sphere (f x) δ) (hI : D₁ ∩ D₂ = S ∩ f ⁻¹' sphere (f x) δ)
    (hB : IsPLBallFilling 3 ((S \ f ⁻¹' ball (f x) δ) ∪ D₁) B) : ∃ B', IsPLBallFilling 3 S B' := by
  set φ' : PLHomeo (f '' S) (diskBoundary 3) := (PLHomeo.ofContinuousAffineEquiv f S).symm.trans φ
  have hrim : ∀ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)),
      chartRim d = S ∩ f ⁻¹' sphere (f x) δ →
      chartRim ((PLHomeo.ofContinuousAffineEquiv f D).symm.trans d) = f '' S ∩ sphere (f x) δ :=
    fun D d h => by rw [chartRim_ofContinuousAffineEquiv_trans, h, image_inter_preimage]
  have hB' := hB.image f
  rw [image_union, image_sdiff_preimage] at hB'
  obtain ⟨B', hB''⟩ := φ'.exists_isPLBallFilling_of_boxCut (mem_image_of_mem f hx) hδ
    (image_inter_cone_of_preimage f hcone) _ _ (hrim D₁ d₁ h₁) (hrim D₂ d₂ h₂)
    (by rw [← image_union, hU, f.image_preimage])
    (by rw [← image_inter f.injective, hI, image_inter_preimage]) hB'
  have := hB''.image f.symm
  rw [f.symm_image_image] at this
  exact ⟨_, this⟩

end Transport

/-! ### Flat box charts -/

section FlatChart

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ}

/-- A **flat box chart** at `p`: a continuous affine automorphism `e` of `ℝ³` whose first
coordinate is the height `ℓ`, in which every edge `[p, v]` of `K₀` at `p` is steeper than the
diagonal. So the box `e ⁻¹' closedBall (e p) ρ` is the flat box `{|ℓ - ℓ p| ≤ ρ} × square`, and
every edge of `K₀` at `p` leaves it through the top or the bottom face (height below every edge
slope at `p`). -/
structure IsFlatBoxChart (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) : Prop where
  height : ∀ x, e x 0 = ℓ x
  steep : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ∀ i : Fin 3, i ≠ 0 →
    |e v i - e p i| < |ℓ v - ℓ p|

/-- **Flat box charts exist** for a finite complex and a nonzero height under which no neighbour of
`p` has the height of `p`: take the height and two coordinates scaled down far enough. -/
theorem exists_isFlatBoxChart (hKf : K₀.faces.Finite) (hℓ : ℓ ≠ 0)
    (hne : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v ≠ ℓ p) :
    ∃ e, IsFlatBoxChart K₀ ℓ p e := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, ℓ (Pi.single k 1) ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hℓ (ContinuousLinearMap.ext fun x => ?_)
    rw [pi_eq_sum_univ' x, map_sum]
    simp [hno]
  -- the differences `v - p` along the edges at `p`
  set V : Set (Fin 3 → ℝ) := {w | ∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, v ≠ p ∧ w = v - p} with hVdef
  have hVf : V.Finite := by
    refine ((hKf.biUnion fun σ _ => σ.finite_toSet).image (· - p)).subset ?_
    rintro w ⟨σ, hσ, -, v, hv, -, rfl⟩
    exact ⟨v, mem_iUnion₂.2 ⟨σ, hσ, hv⟩, rfl⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w ∈ V, ∀ j : Fin 3, |t * w j| < |ℓ w| := by
    rw [hVf.eventually_all]
    rintro w ⟨σ, hσ, hpσ, v, hv, hvp, rfl⟩
    rw [eventually_all]
    intro j
    have hpos : 0 < |ℓ (v - p)| := by
      rw [map_sub]
      exact abs_pos.2 (sub_ne_zero.2 (hne σ hσ hpσ v hv hvp))
    have ht : Tendsto (fun t : ℝ => |t * (v - p) j|) (𝓝 0) (𝓝 0) := by
      have := ((continuous_id.mul continuous_const).abs (f := fun t : ℝ => t * (v - p) j)).tendsto 0
      simpa using this
    exact nhdsWithin_le_nhds (ht.eventually (gt_mem_nhds hpos))
  obtain ⟨t, hV, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  set g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i =>
    if i = 0 then (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) else t • LinearMap.proj (k + i) with hgdef
  have hg : ∀ x i, g x i = if i = 0 then ℓ x else t * x (k + i) := by
    intro x i
    by_cases hi : i = 0 <;> simp [hgdef, hi]
  have hFin : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    intro j
    fin_cases j <;> fin_cases k <;> decide
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : ℓ x = 0 := by
      have := hg x 0
      rw [congrFun hx 0, ite_eq_left rfl] at this
      exact this.symm
    have h1 : x (k + 1) = 0 := by
      have := hg x 1
      rw [congrFun hx 1, ite_eq_right (by decide)] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ht0.ne'
    have h2 : x (k + 2) = 0 := by
      have := hg x 2
      rw [congrFun hx 2, ite_eq_right (by decide)] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ht0.ne'
    have hx' : x = x k • Pi.single k 1 := by
      funext j
      rcases hFin j with rfl | rfl | rfl
      · simp
      · rw [h1, Pi.smul_apply, Pi.single_eq_of_ne (by fin_cases k <;> decide), smul_zero]
      · rw [h2, Pi.smul_apply, Pi.single_eq_of_ne (by fin_cases k <;> decide), smul_zero]
    have hxk : x k = 0 := by
      rw [hx', map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_right hk
    rw [hx', hxk, zero_smul]
  set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofInjectiveEndo g hinj).toContinuousLinearEquiv.toContinuousAffineEquiv with hedef
  have he : ∀ x, e x = g x := fun x => rfl
  refine ⟨e, ⟨fun x => by rw [he, hg, ite_eq_left rfl], ?_⟩⟩
  intro σ hσ hpσ v hv hvp i hi
  rw [he, he, ← Pi.sub_apply, ← map_sub, hg, ite_eq_right hi, ← map_sub]
  exact hV (v - p) ⟨σ, hσ, hpσ, v, hv, hvp, rfl⟩ (k + i)

end FlatChart

/-! ### The flat-box nested petals -/

section Petal

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The flat-box nested petals** (named Prop). For a finite complex `K₀`, a nonzero height `ℓ`
and the nested-petal configuration of `PetalNestedAt` (a relaxed thin piece `S` with level data,
every flat level cap through `p`, a blocked innermost petal, and the induction hypothesis), there
are a flat box chart `e` at `p` (`IsFlatBoxChart`: first coordinate `ℓ`, every edge of `K₀` at `p`
leaving the boxes through the top or the bottom face), a radius `ρ` such that inside the flat box
`e ⁻¹' closedBall (e p) ρ` the sphere `S` is the cone from `p` over its link
`S ∩ e ⁻¹' sphere (e p) ρ`, a cut `D₁ ∪ D₂` of the box boundary along the link into two PL disks,
and a ball filling of the excised sphere `(S \ e ⁻¹' ball (e p) ρ) ∪ D₁`. The prover picks the chart
(so the square and its sides), the radius and the side.

`PetalNestedAt` follows (`petalNestedAt_of_petalNestFlatBoxAt`) by affine box excision
(`PLHomeo.exists_isPLBallFilling_of_affineBoxCut`), and the Prop holds once Alexander's theorem
does (`petalNestFlatBoxAt_of_ballFilling`: flat box charts exist, `exists_isFlatBoxChart`, small
boxes give the cone and the cut, `PLHomeo.eventually_affineBoxCut`, and the excised spheres are PL
spheres, `PLHomeo.nonempty_plHomeo_affineBoxCut`). -/
def PetalNestFlatBoxAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  K₀.faces.Finite → ℓ ≠ 0 →
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    (∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → p ∈ E) →
    (∃ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p}) →
    (∀ l ∈ L ∪ P, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = ℓ p} → chartRim Ψ = polygonSet l → E ∩ S ≠ chartRim Ψ) →
    (∃ l₀ ∈ P, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)),
      D ⊆ {x | ℓ x = ℓ p} ∧ chartRim Ψ = polygonSet l₀ ∧
      ∀ l ∈ L ∪ P, ∀ x ∈ polygonSet l, x ∈ D → x ∈ chartRim Ψ) →
    (∀ H' c' d' S' 𝓔' (L' P' : Finset (List (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' →
      IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L' P' →
      thinPieceCount S' 𝓔' ℓ p < thinPieceCount S 𝓔 ℓ p → ∃ B', IsPLBallFilling 3 S' B') →
    ∃ e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ), IsFlatBoxChart K₀ ℓ p e ∧
      ∃ ρ > 0, S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' sphere (e p) ρ)) ∧
        ∃ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
          (d₂ : PLHomeo D₂ (closedDisk 2)),
          chartRim d₁ = S ∩ e ⁻¹' sphere (e p) ρ ∧ chartRim d₂ = S ∩ e ⁻¹' sphere (e p) ρ ∧
          D₁ ∪ D₂ = e ⁻¹' sphere (e p) ρ ∧ D₁ ∩ D₂ = S ∩ e ⁻¹' sphere (e p) ρ ∧
          ∃ B, IsPLBallFilling 3 ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) B

/-- On a relaxed thin piece, no neighbour of `p` in `K₀` has the height of `p`. -/
theorem IsPetalThinInput.apply_ne {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) :
    ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v ≠ ℓ p := by
  intro σ hσ _ v hv hvp h
  have hvK : v ∈ K₀.vertices :=
    K₀.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  exact hvp (hI.unique v hvK (by rw [h]; exact ⟨hI.a_lt, hI.lt_b⟩))

/-- **The nested petals from the flat-box nested petals**, by affine box excision at `p` with
cancellation (`PLHomeo.exists_isPLBallFilling_of_affineBoxCut`), for a finite complex and a
nonzero height. -/
theorem petalNestedAt_of_petalNestFlatBoxAt (hKf : K₀.faces.Finite) (hℓ : ℓ ≠ 0)
    (h : PetalNestFlatBoxAt K₀ ℓ p δ) : PetalNestedAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD hcap hE hblock hinn ih
  obtain ⟨e, -, ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, B, hB⟩ :=
    h hKf hℓ H a b c d S 𝓔 L P hI hD hcap hE hblock hinn ih
  obtain ⟨l₀, hl₀, -⟩ := hinn
  exact hI.sphere.some.exists_isPLBallFilling_of_affineBoxCut e (hD.mem_of_petal hl₀) hρ hcone
    d₁ d₂ h₁ h₂ hU hII hB

/-- The flat-box nested petals hold once Alexander's theorem does. -/
theorem petalNestFlatBoxAt_of_ballFilling (hB : BallFilling 3) : PetalNestFlatBoxAt K₀ ℓ p δ := by
  intro hKf hℓ H a b c d S 𝓔 L P hI hD _ _ _ hinn _
  obtain ⟨l₀, hl₀, -⟩ := hinn
  have hp := hD.mem_of_petal hl₀
  obtain ⟨e, he⟩ := exists_isFlatBoxChart hKf hℓ hI.apply_ne
  obtain ⟨ρ, ⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII⟩, hρ⟩ :=
    ((hI.sphere.some.eventually_affineBoxCut e hp).and self_mem_nhdsWithin).exists
  have hD₁ : D₁ ⊆ e ⁻¹' sphere (e p) ρ := hU ▸ subset_union_left
  exact ⟨e, he, ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII,
    hB (hI.sphere.some.nonempty_plHomeo_affineBoxCut e hp hρ hcone d₁ hD₁ h₁)⟩

/-- **The petal flat-box reduction**: the rim-disk case (`RimDiskFillingZero`), the touching rim
case (`RimTouchFillingZero`), and at every saddle vertex the flat-box nested petals
(`PetalNestFlatBoxAt`), for one radius. -/
def AlexanderSaddlePetalFlatBoxReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalNestFlatBoxAt K₀ ℓ p δ

/-- The petal flat-box reduction gives the petal-nest reduction. -/
theorem alexanderSaddlePetalNestReduction_of_petalFlatBoxReduction
    (h : AlexanderSaddlePetalFlatBoxReduction) : AlexanderSaddlePetalNestReduction :=
  ⟨h.1, h.2.1, fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
    obtain ⟨δ, hδ, hn⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
    exact ⟨δ, hδ, petalNestedAt_of_petalNestFlatBoxAt hKf hℓ hn⟩⟩

/-- **Alexander's theorem from the petal flat-box reduction.** -/
theorem ballFilling_three_of_saddlePetalFlatBoxReduction
    (h : AlexanderSaddlePetalFlatBoxReduction) : BallFilling 3 :=
  ballFilling_three_of_saddlePetalNestReduction
    (alexanderSaddlePetalNestReduction_of_petalFlatBoxReduction h)

end Petal

end FCT.Geometry
