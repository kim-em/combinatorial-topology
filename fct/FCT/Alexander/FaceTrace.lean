module

public import FCT.Alexander.FaceCrosscut

/-!
# The trace of a vertex star on the faces of a flat box

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10).
The crosscuts of the faces of the flat box (`exists_face_crosscuts`, `FCT.Alexander.FaceCrosscut`)
need, at each point where the slice of the sphere crosses the boundary square of a face, a piece
of the slice coming from inside and going outside, and finitely many such points. This file
proves this for the slice of a complex at the level of a face, when the box is small: every
simplex meeting the box contains the vertex `p`, and the edges at `p` are steep.

* **Planar convexity** (`lineMap_mem_ball_of_lt_one`, `eq_of_mem_segment_sphere`,
  `notMem_closedBall_of_mem_openSegment`): on a segment from a point of an open ball, the points
  before the last point of the closed ball are inside, there is at most one point of the sphere,
  and after a point of the sphere the segment is outside.
* **Small boxes** (`eventually_notMem_closedBall_of_notMem`): for a finite complex, the boxes
  `e⁻¹' closedBall (e p) ρ` around a vertex `p` eventually miss every simplex not containing `p`.
* **Steep edges** (`norm_chartTail_sub_lt`): a point at the level `ℓ p ± ρ` of a steep edge at
  `p` lies over the open square of the face.
* **The crossing points** (`exists_openSegment_of_mem_rim`): a point of the slice on the boundary
  square of the face lies inside the slice segment of a triangle at `p`, between a crossing point
  over the open square and a crossing point outside the closed square. There are finitely many
  such points (`finite_slice_inter_rim`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Planar convexity -/

section Convexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E} {ρ : ℝ}

/-- A point of a segment from a point of the open ball to a point of the closed ball, other than
the far end, is in the open ball. -/
theorem lineMap_mem_ball_of_lt_one {a b : E} (ha : a ∈ ball c ρ) (hb : b ∈ closedBall c ρ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : AffineMap.lineMap a b t ∈ ball c ρ := by
  rw [mem_ball, dist_eq_norm, AffineMap.lineMap_apply_module]
  have ha' : ‖a - c‖ < ρ := by rw [← dist_eq_norm]; exact ha
  have hb' : ‖b - c‖ ≤ ρ := by rw [← dist_eq_norm]; exact hb
  calc ‖(1 - t) • a + t • b - c‖ = ‖(1 - t) • (a - c) + t • (b - c)‖ := by
        congr 1; module
    _ ≤ (1 - t) * ‖a - c‖ + t * ‖b - c‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ < (1 - t) * ρ + t * ρ := by nlinarith
    _ = ρ := by ring

/-- **One point on the sphere**: a segment from a point of the open ball meets the sphere at most
once. -/
theorem eq_of_mem_segment_sphere {a z q q' : E} (ha : a ∈ ball c ρ) (hq : q ∈ segment ℝ a z)
    (hq' : q' ∈ segment ℝ a z) (hqS : q ∈ sphere c ρ) (hq'S : q' ∈ sphere c ρ) : q = q' := by
  rw [segment_eq_image_lineMap] at hq hq'
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
  obtain ⟨s', ⟨hs0', hs1'⟩, rfl⟩ := hq'
  have hns : ∀ w ∈ sphere c ρ, w ∉ ball c ρ := fun w hw hb =>
    (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hw)
  -- a point of the sphere before another one would be inside
  have key : ∀ {s s' : ℝ}, 0 ≤ s → s < s' → AffineMap.lineMap a z s' ∈ sphere c ρ →
      AffineMap.lineMap a z s ∉ sphere c ρ := fun {s s'} hs0 hss h' hS => by
    have hs'0 : 0 < s' := lt_of_le_of_lt hs0 hss
    have e : AffineMap.lineMap a z s = AffineMap.lineMap a (AffineMap.lineMap a z s') (s / s') := by
      rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ s hs'0.ne']
    rw [e] at hS
    exact hns _ hS (lineMap_mem_ball_of_lt_one ha (sphere_subset_closedBall h')
      (div_nonneg hs0 hs'0.le) ((div_lt_one hs'0).2 hss))
  rcases lt_trichotomy s s' with h | rfl | h
  · exact absurd hqS (key hs0 h hq'S)
  · rfl
  · exact absurd hq'S (key hs0' h hqS)

/-- **After the sphere, outside**: on a segment from a point of the open ball through a point of
the sphere, the points after it are outside the closed ball. -/
theorem notMem_closedBall_of_mem_openSegment {a z q w : E} (ha : a ∈ ball c ρ)
    (hq : q ∈ openSegment ℝ a z) (hqS : q ∈ sphere c ρ) (hw : w ∈ openSegment ℝ q z) :
    w ∉ closedBall c ρ := by
  intro hwB
  rw [openSegment_eq_image_lineMap] at hq hw
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
  obtain ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩ := hw
  set σ := 1 - (1 - μ) * (1 - s) with hσ
  have hσ0 : 0 < σ := by nlinarith
  have hsσ : s < σ := by nlinarith
  have e₁ : AffineMap.lineMap (AffineMap.lineMap a z s) z μ = AffineMap.lineMap a z σ :=
    AffineMap.lineMap_lineMap_left a z s μ
  have e₂ : AffineMap.lineMap a z s = AffineMap.lineMap a (AffineMap.lineMap a z σ) (s / σ) := by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ s hσ0.ne']
  rw [e₁] at hwB
  have := lineMap_mem_ball_of_lt_one ha hwB (div_nonneg hs0.le hσ0.le) ((div_lt_one hσ0).2 hsσ)
  rw [← e₂] at this
  exact (ne_of_lt (mem_ball.1 this)) (mem_sphere.1 hqS)

end Convexity

/-! ### Small boxes around a vertex -/

section Box

variable {m : ℕ} {e : (Fin m → ℝ) ≃ᴬ[ℝ] (Fin m → ℝ)}

/-- **Small boxes miss the simplices not containing the vertex.** For a finite complex and a
vertex `p`, eventually for small `ρ > 0` no point of a simplex not containing `p` lies in the box
`e⁻¹' closedBall (e p) ρ`. -/
theorem eventually_notMem_closedBall_of_notMem {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}
    (hKf : K.faces.Finite) {p : Fin m → ℝ} (hp : p ∈ K.vertices) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ σ ∈ K.faces, p ∉ σ →
      ∀ x ∈ convexHull ℝ (σ : Set (Fin m → ℝ)), e x ∉ closedBall (e p) ρ := by
  rw [hKf.eventually_all]
  intro σ hσ
  by_cases hpσ : p ∈ σ
  · exact Eventually.of_forall fun _ h => absurd hpσ h
  · have hcpt : IsCompact (e '' convexHull ℝ (σ : Set (Fin m → ℝ))) :=
      ((Set.Finite.isCompact_convexHull (𝕜 := ℝ) σ.finite_toSet)).image e.continuous
    have hnot : e p ∉ e '' convexHull ℝ (σ : Set (Fin m → ℝ)) := by
      rintro ⟨x, hx, hxp⟩
      rw [e.injective hxp] at hx
      exact hpσ ((Geometry.SimplicialComplex.vertex_mem_convexHull_iff hp hσ).1 hx)
    obtain ⟨δ, hδ, hδs⟩ := hcpt.exists_thickening_subset_open
      (isOpen_compl_singleton (x := e p)) (fun y hy (h : y = e p) => hnot (h ▸ hy))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ hρ _ x hx hxB
    have : e p ∈ thickening δ (e '' convexHull ℝ (σ : Set (Fin m → ℝ))) := by
      rw [mem_thickening_iff]
      exact ⟨e x, ⟨x, hx, rfl⟩, by rw [dist_comm]; exact lt_of_le_of_lt (mem_closedBall.1 hxB) hρ⟩
    exact hδs this rfl

end Box

/-! ### The crossing points on the faces -/

section Trace

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ r : ℝ}

/-- **Steep edges cross the face levels over the open square.** If `|e v i - e p i| <
|ℓ v - ℓ p|` for `i = 1, 2`, the point of the segment `[p, v]` at a level `r` with
`|r - ℓ p| = ρ > 0` lies over the open square of radius `ρ`. -/
theorem norm_chartTail_sub_lt (hρ : 0 < ρ) (hr : |r - ℓ p| = ρ)
    {v : Fin 3 → ℝ} (hv : ∀ i : Fin 3, i ≠ 0 → |e v i - e p i| < |ℓ v - ℓ p|)
    {y : Fin 3 → ℝ} (hy : y ∈ segment ℝ p v) (hyr : ℓ y = r) :
    chartTail e y ∈ ball (chartTail e p) ρ := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hy
  have hel : e (AffineMap.lineMap p v θ) = AffineMap.lineMap (e p) (e v) θ := by
    have h := (e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)).toAffineMap.apply_lineMap p v θ
    simpa only [AffineEquiv.coe_toAffineMap, ContinuousAffineEquiv.coe_coe] using h
  have hey : ∀ i, e (AffineMap.lineMap p v θ) i - e p i = θ * (e v i - e p i) := fun i => by
    rw [hel, AffineMap.lineMap_apply_module]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlev : θ * (ℓ v - ℓ p) = r - ℓ p := by
    rw [← hyr, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  have hθρ : θ * |ℓ v - ℓ p| = ρ := by rw [← hr, ← hlev, abs_mul, abs_of_nonneg hθ0]
  have hθpos : 0 < θ := by
    rcases eq_or_lt_of_le hθ0 with h | h
    · rw [← h, zero_mul] at hθρ; exact absurd hθρ hρ.ne
    · exact h
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
  intro j
  rw [Pi.sub_apply, chartTail_apply, chartTail_apply, Fin.tail, Fin.tail, Real.norm_eq_abs, hey,
    abs_mul, abs_of_nonneg hθ0, ← hθρ]
  exact mul_lt_mul_of_pos_left (hv j.succ (Fin.succ_ne_zero j)) hθpos

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- **A crossing point on the boundary square of a face.** Let the faces of `K` have at most three
vertices, no vertex of `K` lie on the level `r` with `|r - ℓ p| = ρ > 0`, the edges at `p` be
steep, and every simplex meeting the box contain `p`. Then a point of the slice `K.space ∩
{ℓ = r}` over the boundary square of the face lies inside a segment of the slice between a
crossing point of `K` over the open square and one outside the closed square. -/
theorem exists_openSegment_of_mem_rim (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (hr : |r - ℓ p| = ρ)
    (hcard : ∀ σ ∈ K.faces, σ.card ≤ 3) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    (hsteep : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ∀ i : Fin 3, i ≠ 0 →
      |e v i - e p i| < |ℓ v - ℓ p|)
    (hbox : ∀ σ ∈ K.faces, p ∉ σ → ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)),
      e x ∉ closedBall (e p) ρ)
    {q : Fin 3 → ℝ} (hqK : q ∈ K.space) (hqr : ℓ q = r)
    (hqS : chartTail e q ∈ sphere (chartTail e p) ρ) :
    ∃ y z, y ∈ slicePoints K ℓ r ∧ z ∈ slicePoints K ℓ r ∧
      chartTail e y ∈ ball (chartTail e p) ρ ∧ chartTail e z ∉ closedBall (chartTail e p) ρ ∧
      q ∈ openSegment ℝ y z ∧ segment ℝ y z ⊆ K.space ∩ {x | ℓ x = r} := by
  classical
  set c := chartTail e p
  have hns : ∀ {w}, chartTail e w ∈ ball c ρ → chartTail e w ∉ sphere c ρ := fun hb hs =>
    (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hs)
  -- points of the level over the closed square are in the box
  have hboxlev : ∀ {x}, ℓ x = r → chartTail e x ∈ closedBall c ρ → e x ∈ closedBall (e p) ρ :=
    fun {x} hx hxB => by
      have : x ∈ e ⁻¹' closedBall (e p) ρ ∩ {x | ℓ x = r} := by
        rw [preimage_closedBall_inter_level he hr.le]; exact ⟨hx, hxB⟩
      exact this.1
  obtain ⟨t, ht, hqt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hqK
  have hpt : p ∈ t := by
    by_contra h
    exact hbox t ht h q hqt (hboxlev hqr (sphere_subset_closedBall hqS))
  -- a crossing point of an edge of `t` is over the open square or outside the closed square
  have hcross : ∀ y ∈ slicePoints K ℓ r, y ∈ convexHull ℝ (t : Set (Fin 3 → ℝ)) →
      (chartTail e y ∈ ball c ρ ∧ ∃ w ∈ t, w ≠ p ∧ y ∈ segment ℝ p w) ∨
        (chartTail e y ∉ closedBall c ρ ∧ ∃ f ∈ K.faces, f ⊆ t ∧ f.card = 2 ∧ p ∉ f ∧
          y ∈ convexHull ℝ (f : Set (Fin 3 → ℝ))) := by
    intro y hy hyt
    obtain ⟨f, hf, hf2, hft, hyf⟩ := exists_edge_subset_of_mem_slicePoints hoff hy ht hyt
    by_cases hpf : p ∈ f
    · left
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hf2
      rw [Finset.coe_pair, convexHull_pair] at hyf
      rcases Finset.mem_insert.1 hpf with rfl | hpb
      · exact ⟨norm_chartTail_sub_lt hρ hr (hsteep t ht hpt b (hft (by simp)) hab.symm) hyf hy.1,
          b, hft (by simp), hab.symm, hyf⟩
      · obtain rfl := Finset.mem_singleton.1 hpb
        rw [segment_symm] at hyf
        exact ⟨norm_chartTail_sub_lt hρ hr (hsteep t ht hpt a (hft (by simp)) hab) hyf hy.1,
          a, hft (by simp), hab, hyf⟩
    · right
      exact ⟨fun hB => hbox f hf hpf y hyf (hboxlev hy.1 hB), f, hf, hft, hf2, hpf, hyf⟩
  -- the carrier `t` is a triangle
  have ht3 : t.card = 3 := by
    rcases Nat.lt_or_ge t.card 3 with h | h
    · exfalso
      rcases Nat.lt_or_ge t.card 2 with h' | h'
      · obtain ⟨u, rfl⟩ := (Finset.card_eq_one (s := t)).1 (by
          have := Finset.card_pos.2 (K.nonempty_of_mem_faces ht); omega)
        rw [Finset.coe_singleton, convexHull_singleton] at hqt
        rw [mem_singleton_iff.1 hqt] at hqr
        exact hoff u ht hqr
      · have hy : q ∈ slicePoints K ℓ r := ⟨hqr, t, ht, by omega, hqt⟩
        rcases hcross q hy hqt with ⟨hb, -⟩ | ⟨hb, -⟩
        · exact hns hb hqS
        · exact hb (sphere_subset_closedBall hqS)
    · exact le_antisymm (hcard t ht) h
  rcases slice_face_triangle hoff ht ht3 with h0 | ⟨y, z, hyz, hSP, hseg⟩
  · exact absurd (show q ∈ (∅ : Set (Fin 3 → ℝ)) from h0 ▸ ⟨hqt, hqr⟩) (notMem_empty q)
  have hy : y ∈ slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin 3 → ℝ)) := hSP ▸ Or.inl rfl
  have hz : z ∈ slicePoints K ℓ r ∩ convexHull ℝ (t : Set (Fin 3 → ℝ)) := hSP ▸ Or.inr rfl
  have hq : q ∈ segment ℝ y z := hseg ▸ ⟨hqt, hqr⟩
  have hsub : segment ℝ y z ⊆ K.space ∩ {x | ℓ x = r} := fun x hx => by
    rw [← hseg] at hx
    exact ⟨Geometry.SimplicialComplex.convexHull_subset_space ht hx.1, hx.2⟩
  -- over the open square at both ends is impossible
  have hTseg : ∀ {a b}, chartTail e a ∈ ball c ρ → chartTail e b ∈ ball c ρ →
      q ∈ segment ℝ a b → False := fun {a b} ha hb hqab => by
    have : chartTail e q ∈ segment ℝ (chartTail e a) (chartTail e b) := by
      rw [← image_segment]; exact ⟨q, hqab, rfl⟩
    exact hns ((convex_ball c ρ).segment_subset ha hb this) hqS
  -- outside at both ends is impossible: the two crossing edges would agree
  have hFF : ∀ {f f' : Finset (Fin 3 → ℝ)}, f ⊆ t → f.card = 2 → p ∉ f → f' ⊆ t → f'.card = 2 →
      p ∉ f' → y ∈ convexHull ℝ (f : Set (Fin 3 → ℝ)) →
      z ∈ convexHull ℝ (f' : Set (Fin 3 → ℝ)) → False := by
    intro f f' hft hf2 hpf hf't hf'2 hpf' hyf hzf'
    have hsub₁ : f ⊆ t.erase p := fun x hx => Finset.mem_erase.2 ⟨fun h => hpf (h ▸ hx), hft hx⟩
    have hsub₂ : f' ⊆ t.erase p := fun x hx =>
      Finset.mem_erase.2 ⟨fun h => hpf' (h ▸ hx), hf't hx⟩
    have hcard2 : (t.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpt, ht3]
    have e₁ := Finset.eq_of_subset_of_card_le hsub₁ (by omega)
    have e₂ := Finset.eq_of_subset_of_card_le hsub₂ (by omega)
    rw [← e₂] at e₁
    rw [e₁] at hyf
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hf'2
    rw [Finset.coe_pair, convexHull_pair] at hyf hzf'
    have ha : ℓ a ≠ r := apply_of_mem_vertices hoff ht (hf't (by simp))
    exact hyz (subsingleton_segment_inter_level ha ⟨hyf, hy.1.1⟩ ⟨hzf', hz.1.1⟩)
  have hy' := hcross y hy.1 hy.2
  have hz' := hcross z hz.1 hz.2
  rcases hy' with ⟨hyb, -⟩ | ⟨hyb, f, -, hft, hf2, hpf, hyf⟩ <;>
    rcases hz' with ⟨hzb, -⟩ | ⟨hzb, f', -, hf't, hf'2, hpf', hzf'⟩
  · exact absurd (hTseg hyb hzb hq) id
  · refine ⟨y, z, hy.1, hz.1, hyb, hzb, mem_openSegment_of_ne_left_right ?_ ?_ hq, hsub⟩
    · rintro rfl; exact hns hyb hqS
    · rintro rfl; exact hzb (sphere_subset_closedBall hqS)
  · refine ⟨z, y, hz.1, hy.1, hzb, hyb, mem_openSegment_of_ne_left_right ?_ ?_
      (segment_symm ℝ y z ▸ hq), segment_symm ℝ y z ▸ hsub⟩
    · rintro rfl; exact hns hzb hqS
    · rintro rfl; exact hyb (sphere_subset_closedBall hqS)
  · exact absurd (hFF hft hf2 hpf hf't hf'2 hpf' hyf hzf') id

/-- **Finitely many crossing points on the boundary square of a face.** -/
theorem finite_slice_inter_rim (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (hr : |r - ℓ p| = ρ)
    (hKf : K.faces.Finite) (hcard : ∀ σ ∈ K.faces, σ.card ≤ 3) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    (hsteep : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ∀ i : Fin 3, i ≠ 0 →
      |e v i - e p i| < |ℓ v - ℓ p|)
    (hbox : ∀ σ ∈ K.faces, p ∉ σ → ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)),
      e x ∉ closedBall (e p) ρ) :
    (K.space ∩ {x | ℓ x = r} ∩ {x | chartTail e x ∈ sphere (chartTail e p) ρ}).Finite := by
  set c := chartTail e p
  have hSP := finite_slicePoints hKf hoff
  refine ((hSP.biUnion fun y _ => hSP.biUnion fun z _ =>
    (show ({q | ℓ q = r ∧ q ∈ segment ℝ y z ∧ chartTail e y ∈ ball c ρ ∧
      chartTail e q ∈ sphere c ρ} : Set (Fin 3 → ℝ)).Subsingleton from ?_).finite)).subset ?_
  · rintro q ⟨hqr, hq, hy, hqS⟩ q' ⟨hq'r, hq', -, hq'S⟩
    have hT : ∀ {w}, w ∈ segment ℝ y z →
        chartTail e w ∈ segment ℝ (chartTail e y) (chartTail e z) := fun hw => by
      rw [← image_segment]; exact ⟨_, hw, rfl⟩
    exact injOn_chartTail he r hqr hq'r (eq_of_mem_segment_sphere hy (hT hq) (hT hq') hqS hq'S)
  · rintro q ⟨⟨hqK, hqr⟩, hqS⟩
    obtain ⟨y, z, hy, hz, hyb, -, hq, -⟩ :=
      exists_openSegment_of_mem_rim he hρ hr hcard hoff hsteep hbox hqK hqr hqS
    exact mem_iUnion₂.2 ⟨y, hy, mem_iUnion₂.2 ⟨z, hz, hqr, openSegment_subset_segment _ _ _ hq,
      hyb, hqS⟩⟩

/-- A preconnected set inside a finite union of pairwise disjoint closed polygons, meeting one of
them, lies in it. -/
theorem subset_polygonSet_of_isPreconnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Finset (List E)} (hLd : (L : Set (List E)).PairwiseDisjoint polygonSet) {l : List E}
    (hl : l ∈ L) {A : Set E} (hA : IsPreconnected A) (hAL : A ⊆ ⋃ l' ∈ L, polygonSet l')
    {q : E} (hqA : q ∈ A) (hql : q ∈ polygonSet l) : A ⊆ polygonSet l := by
  classical
  have hcl : ∀ l' : List E, IsClosed (polygonSet l') := fun l' =>
    (isCompact_polygonSet l').isClosed
  set D := ⋃ l' ∈ L.erase l, polygonSet l'
  have hD : IsClosed D := (Finset.finite_toSet _).isClosed_biUnion fun l' _ => hcl l'
  have hsub : A ⊆ polygonSet l ∪ D := fun x hx => by
    obtain ⟨l', hl', hxl'⟩ := mem_iUnion₂.1 (hAL hx)
    by_cases h : l' = l
    · exact Or.inl (h ▸ hxl')
    · exact Or.inr (mem_iUnion₂.2 ⟨l', Finset.mem_erase.2 ⟨h, hl'⟩, hxl'⟩)
  have hdisj : polygonSet l ∩ D = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x ⟨hx, hxD⟩ => ?_
    obtain ⟨l', hl', hxl'⟩ := mem_iUnion₂.1 hxD
    obtain ⟨hne, hl'L⟩ := Finset.mem_erase.1 hl'
    exact Set.disjoint_left.1 (hLd hl hl'L (Ne.symm hne)) hx hxl'
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA _ _ (hcl l) hD hsub
    (by rw [hdisj, inter_empty]) with h | h
  · exact h
  · exact absurd (h hqA) fun hqD => (Set.eq_empty_iff_forall_notMem.1 hdisj) q ⟨hql, hqD⟩

/-- **The crosscuts of a face of the flat box from a slice polygon.** Under the hypotheses of
`exists_openSegment_of_mem_rim`, let `L` be finitely many pairwise disjoint simple polygons with
union the slice `K.space ∩ {ℓ = r}`, and let `l ∈ L` not lie over the open square of the face.
Then, along a simple polygon with the same set as `l`, the part of `l` in the face is the union of
finitely many pairwise disjoint crosscuts of the face rel. its rim. -/
theorem exists_face_crosscuts_of_slice (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (hr : |r - ℓ p| = ρ)
    (hKf : K.faces.Finite) (hcard : ∀ σ ∈ K.faces, σ.card ≤ 3) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    (hsteep : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ∀ i : Fin 3, i ≠ 0 →
      |e v i - e p i| < |ℓ v - ℓ p|)
    (hbox : ∀ σ ∈ K.faces, p ∉ σ → ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)),
      e x ∉ closedBall (e p) ρ)
    {L : Finset (List (Fin 3 → ℝ))} (hL : ∀ l ∈ L, IsSimplePolygon l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLU : ⋃ l ∈ L, polygonSet l = K.space ∩ {x | ℓ x = r}) {l : List (Fin 3 → ℝ)} (hl : l ∈ L)
    (hnot : ∃ q ∈ polygonSet l, chartTail e q ∉ ball (chartTail e p) ρ) :
    ∃ L' : List (Fin 3 → ℝ), IsSimplePolygon L' ∧ polygonSet L' = polygonSet l ∧
      ∃ (s : Finset ℕ) (x y : ℕ → Fin 3 → ℝ) (M : ℕ → List (Fin 3 → ℝ)),
        (∀ i ∈ s, IsCrosscut L' (chartRim (PLHomeo.boxFace (p := p) he hρ r))
          {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} (x i) (y i) (M i)) ∧
        (s : Set ℕ).PairwiseDisjoint (fun i => pathSet (x i :: (M i ++ [y i]))) ∧
        ⋃ i ∈ s, pathSet (x i :: (M i ++ [y i])) =
          polygonSet l ∩ {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} := by
  set c := chartTail e p
  have hlT : polygonSet l ⊆ K.space ∩ {x | ℓ x = r} := fun x hx => hLU ▸ mem_biUnion hl hx
  have hT : ∀ {w y z : Fin 3 → ℝ}, w ∈ segment ℝ y z →
      chartTail e w ∈ segment ℝ (chartTail e y) (chartTail e z) := fun hw => by
    rw [← image_segment]; exact ⟨_, hw, rfl⟩
  -- the segment through a crossing point lies in `l`
  have hseg : ∀ q ∈ polygonSet l, chartTail e q ∈ sphere c ρ → ∃ y z,
      chartTail e y ∈ ball c ρ ∧ chartTail e z ∉ closedBall c ρ ∧ q ∈ openSegment ℝ y z ∧
      segment ℝ y z ⊆ polygonSet l := by
    intro q hq hqS
    obtain ⟨y, z, -, -, hyb, hzb, hqyz, hsub⟩ :=
      exists_openSegment_of_mem_rim he hρ hr hcard hoff hsteep hbox (hlT hq).1 (hlT hq).2 hqS
    exact ⟨y, z, hyb, hzb, hqyz, subset_polygonSet_of_isPreconnected hLd hl
      (convex_segment y z).isPreconnected (hLU ▸ hsub) (openSegment_subset_segment _ _ _ hqyz) hq⟩
  refine exists_face_crosscuts he hρ r (hL l hl) (fun x hx => (hlT hx).2) ?_ ?_ ?_ hnot
  · exact (finite_slice_inter_rim he hρ hr hKf hcard hoff hsteep hbox).subset
      fun x ⟨hx, hxS⟩ => ⟨hlT hx, hxS⟩
  · intro q hq hqS
    obtain ⟨y, z, hyb, -, hqyz, hsub⟩ := hseg q hq hqS
    have hcl : q ∈ closure (openSegment ℝ y q) := by
      rw [closure_openSegment]; exact right_mem_segment ℝ y q
    have hsub' : openSegment ℝ y q ⊆ polygonSet l ∩ {x | chartTail e x ∈ ball c ρ} := by
      intro w hw
      refine ⟨hsub ?_, ?_⟩
      · exact (convex_segment y z).segment_subset (left_mem_segment ℝ y z)
          (openSegment_subset_segment _ _ _ hqyz) (openSegment_subset_segment _ _ _ hw)
      · rw [openSegment_eq_image_lineMap] at hw
        obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw
        show chartTail e (AffineMap.lineMap y q t) ∈ ball c ρ
        rw [AffineMap.apply_lineMap]
        exact lineMap_mem_ball_of_lt_one hyb (sphere_subset_closedBall hqS) ht0.le ht1
    exact closure_mono hsub' hcl
  · intro q hq hqS
    obtain ⟨y, z, hyb, -, hqyz, hsub⟩ := hseg q hq hqS
    have hcl : q ∈ closure (openSegment ℝ q z) := by
      rw [closure_openSegment]; exact left_mem_segment ℝ q z
    have hsub' : openSegment ℝ q z ⊆
        polygonSet l ∩ {x | chartTail e x ∉ closedBall c ρ} := by
      intro w hw
      refine ⟨hsub ?_, ?_⟩
      · exact (convex_segment y z).segment_subset (openSegment_subset_segment _ _ _ hqyz)
          (right_mem_segment ℝ y z) (openSegment_subset_segment _ _ _ hw)
      · have hq' : chartTail e q ∈ openSegment ℝ (chartTail e y) (chartTail e z) := by
          rw [← image_openSegment]; exact ⟨q, hqyz, rfl⟩
        have hw' : chartTail e w ∈ openSegment ℝ (chartTail e q) (chartTail e z) := by
          rw [← image_openSegment]; exact ⟨w, hw, rfl⟩
        exact notMem_closedBall_of_mem_openSegment hyb hq' hqS hw'
    exact closure_mono hsub' hcl

end Trace

/-! ### The face inputs of a relaxed thin piece -/

section Thin

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The face inputs of a relaxed thin piece.** For a flat box chart `e` at a vertex `p` of a
sphere complex `K₀`, eventually for small `ρ > 0`, at each level `r = ℓ p ± ρ` of a face of the
box the slice of the piece is a finite disjoint union of simple polygons, and each of them not
lying over the open square of the face meets the face in finitely many pairwise disjoint
crosscuts of the face rel. its rim, along a simple polygon with the same set. -/
theorem IsPetalThinInput.eventually_face_crosscuts (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) (he : IsFlatBoxChart K₀ ℓ p e)
    (hpK : p ∈ K₀.vertices) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (hρ : 0 < ρ) (r : ℝ), |r - ℓ p| = ρ →
      ∃ L : Finset (List (Fin 3 → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
        (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
        ⋃ l ∈ L, polygonSet l = S ∩ {x | ℓ x = r} ∧
        ∀ l ∈ L, (∃ q ∈ polygonSet l, chartTail e q ∉ ball (chartTail e p) ρ) →
          ∃ L' : List (Fin 3 → ℝ), IsSimplePolygon L' ∧ polygonSet L' = polygonSet l ∧
            ∃ (s : Finset ℕ) (x y : ℕ → Fin 3 → ℝ) (M : ℕ → List (Fin 3 → ℝ)),
              (∀ i ∈ s, IsCrosscut L' (chartRim (PLHomeo.boxFace (p := p) he.height hρ r))
                {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ}
                (x i) (y i) (M i)) ∧
              (s : Set ℕ).PairwiseDisjoint (fun i => pathSet (x i :: (M i ++ [y i]))) ∧
              ⋃ i ∈ s, pathSet (x i :: (M i ++ [y i])) =
                polygonSet l ∩ {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} := by
  obtain ⟨φ₀⟩ := hK₀
  have hcard₀ := card_le_three_of_plHomeo_space hKf φ₀
  have hlo : max a c < ℓ p := max_lt hI.a_lt hI.c_lt
  have hhi : ℓ p < min b d := lt_min hI.lt_b hI.lt_d
  filter_upwards [eventually_notMem_closedBall_of_notMem (e := e) hKf hpK,
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hlo)),
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hhi))] with ρ hbox hρlo hρhi hρ r hr
  rw [mem_Iio] at hρlo hρhi
  -- the slab of the level, on one side of `ℓ p`
  obtain ⟨lo, hi, hlo', hhi', hp, hrI⟩ : ∃ lo hi, max a c ≤ lo ∧ hi ≤ min b d ∧
      ℓ p ∉ Ioo lo hi ∧ r ∈ Ioo lo hi := by
    rcases le_total r (ℓ p) with h | h
    · rw [abs_of_nonpos (by linarith)] at hr
      exact ⟨max a c, ℓ p, le_rfl, hhi.le, fun h' => lt_irrefl _ h'.2,
        ⟨by linarith, by linarith [hρ]⟩⟩
    · rw [abs_of_nonneg (by linarith)] at hr
      exact ⟨ℓ p, min b d, hlo.le, le_rfl, fun h' => lt_irrefl _ h'.1,
        ⟨by linarith [hρ], by linarith⟩⟩
  obtain ⟨K, hKK₀, hKf', hKU, hoff, L, hL, hLd, hLU⟩ :=
    hI.exists_slice_polygons hKf ⟨φ₀⟩ hlo' hhi' hp hrI
  have hslice : S ∩ {x | ℓ x = r} = K.space ∩ {x | ℓ x = r} := by
    have hlev : {x : Fin 3 → ℝ | ℓ x = r} ⊆ {x | lo < ℓ x ∧ ℓ x < hi} := fun x hx => by
      rw [mem_ofPred_eq] at hx ⊢; rw [hx]; exact hrI
    rw [← inter_eq_right.2 hlev, ← inter_assoc, ← inter_assoc, hKU]
  refine ⟨L, hL, hLd, hLU, fun l hl hnot => ?_⟩
  exact exists_face_crosscuts_of_slice he.height hρ hr hKf' (fun σ hσ => hcard₀ σ (hKK₀ hσ)) hoff
    (fun σ hσ => he.steep σ (hKK₀ hσ)) (fun σ hσ => hbox σ (hKK₀ hσ)) hL hLd
    (hLU.trans hslice) hl hnot

end Thin

end FCT.Geometry
