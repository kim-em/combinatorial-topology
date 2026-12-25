module

public import FCT.Alexander.NecklaceCrossing
public import FCT.Alexander.FaceTrace
public import FCT.Alexander.WalledEntry

/-!
# The slice of the excised sphere at the vertex level: circles, cap traces and crossings

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10):
the pieces of the slice at `ℓ p` of the excised sphere `X = (S \ e⁻¹' ball (e p) ρ) ∪ D₁`.

* **The excised slice** (`excised_inter_vertexLevel`): `X ∩ {ℓ = ℓ p}` is the slice of `S` off
  the open box together with the trace of `D₁` on the level.
* **The circles miss small boxes** (`IsVertexLevelData.eventually_disjoint_box`): the polygons of
  `L` are compact and miss `p`.
* **The trace of the cut on the middle square** (**`IsVertexLevelData.eventually_trace`**): for
  small `ρ`, `S ∩ ∂U ∩ {ℓ = ℓ p}` is the trace of the caps of the level on `∂U` together with a
  finite set of petal crossing points, which lie on petals and off the caps.
* **The crossing hypotheses at a petal crossing** (`IsVertexLevelData.notMem_levelCaps_of_petal`,
  `IsPetalThinInput.abs_ne_of_petal`, **`IsPetalThinInput.subset_and_subset_or_of_petal`**): a
  crossing point of a petal with the box boundary is off the caps, and for a generic flat box chart
  off the corners of the square; so the two arcs of the middle square at it lie in opposite disks
  of the cut.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

section Slice

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
  {ρ : ℝ} {S A : Set (Fin 3 → ℝ)} {L P : Finset (List (Fin 3 → ℝ))}

/-- **The excised sphere at the level of the vertex**: the slice of `S` off the open box and the
trace of `D₁` on the level. -/
theorem excised_inter_vertexLevel (S D₁ : Set (Fin 3 → ℝ)) :
    ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) ∩ {x | ℓ x = ℓ p} =
      ((S ∩ {x | ℓ x = ℓ p}) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ ∩ {x | ℓ x = ℓ p}) := by
  ext x
  simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
  tauto

/-- **The circles of the level data miss small boxes about `p`.** -/
theorem IsVertexLevelData.eventually_disjoint_box (hD : IsVertexLevelData S A ℓ p L P) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ l ∈ L, Disjoint (polygonSet l) (e ⁻¹' closedBall (e p) ρ) := by
  rw [Finset.eventually_all]
  intro l hl
  have hK : IsCompact (e '' polygonSet l) := (isCompact_polygonSet l).image e.continuous
  have hpK : e p ∉ e '' polygonSet l := fun ⟨y, hy, hye⟩ =>
    (hD.polygons l hl).2 (e.injective hye ▸ hy)
  obtain ⟨r, hr, hdisj⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (e p) hpK
  have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r := nhdsWithin_le_nhds (gt_mem_nhds hr)
  filter_upwards [this] with ρ hρ
  refine Set.disjoint_left.2 fun x hxl hxb => ?_
  have hxb' : e x ∈ ball (e p) r := closedBall_subset_ball hρ hxb
  exact hdisj hxb' ⟨x, hxl, rfl⟩

/-- **The slice on the box boundary.** If the circles of the level data miss the box and `ρ > 0`,
the sphere meets the middle square in the trace of `A` and the traces of the petals. -/
theorem IsVertexLevelData.inter_sphere_level (hD : IsVertexLevelData S A ℓ p L P) (hρ : 0 < ρ)
    (hL : ∀ l ∈ L, Disjoint (polygonSet l) (e ⁻¹' closedBall (e p) ρ)) :
    S ∩ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p} =
      (A ∩ e ⁻¹' sphere (e p) ρ) ∪ ⋃ l ∈ P, polygonSet l ∩ e ⁻¹' sphere (e p) ρ := by
  have hpU : p ∉ e ⁻¹' sphere (e p) ρ := fun h => by
    rw [mem_preimage, mem_sphere, dist_self] at h
    exact hρ.ne h
  have hA : A ⊆ S ∩ {x | ℓ x = ℓ p} ∪ {p} := fun x hx => by
    have : x ∈ insert p (A ∪ ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) :=
      Or.inr (Or.inl hx)
    rw [hD.slice] at this
    rcases this with h | h
    · exact Or.inr h
    · exact Or.inl h
  ext x
  constructor
  · rintro ⟨⟨hxS, hxU⟩, hxl⟩
    have : x ∈ insert p (S ∩ {x | ℓ x = ℓ p}) := Or.inr ⟨hxS, hxl⟩
    rw [← hD.slice] at this
    rcases this with h | h | h | h
    · exact absurd (h ▸ hxU) hpU
    · exact Or.inl ⟨h, hxU⟩
    · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 h
      exact absurd (sphere_subset_closedBall hxU) (Set.disjoint_left.1 (hL l hl) hxl')
    · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨l, hl, hxl', hxU⟩)
  · rintro (⟨hxA, hxU⟩ | h)
    · rcases hA hxA with h | h
      · exact ⟨⟨h.1, hxU⟩, h.2⟩
      · exact absurd (mem_singleton_iff.1 h ▸ hxU) hpU
    · obtain ⟨l, hl, hxl', hxU⟩ := mem_iUnion₂.1 h
      exact ⟨⟨hD.subset l (Finset.mem_union_right _ hl) hxl', hxU⟩,
        hD.polygonSet_subset_level (Finset.mem_union_right _ hl) hxl'⟩

/-- **The trace of the cut on the middle square.** For every small `ρ > 0`, the sphere meets the
middle square `e⁻¹' sphere (e p) ρ ∩ {ℓ = ℓ p}` in the trace of the caps `A` on the box boundary
and a finite set `C` of petal crossing points: each lies on a petal, off `A`. -/
theorem IsVertexLevelData.eventually_trace (hD : IsVertexLevelData S A ℓ p L P) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ C : Set (Fin 3 → ℝ), C.Finite ∧
      S ∩ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p} = (A ∩ e ⁻¹' sphere (e p) ρ) ∪ C ∧
      ∀ q ∈ C, q ∉ A ∧ ∃ l ∈ P, q ∈ polygonSet l := by
  have hbox : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ l ∈ P,
      (polygonSet l ∩ e ⁻¹' sphere (e p) ρ).Finite := by
    rw [Finset.eventually_all]
    intro l hl
    filter_upwards [(hD.petals l hl).1.eventually_box_arc (hD.petals l hl).2 e] with ρ
      ⟨c, a, M, _, _, h3, _⟩
    rw [h3]
    exact (finite_singleton a).insert c
  filter_upwards [hbox, hD.eventually_disjoint_box (e := e), self_mem_nhdsWithin] with ρ hfin hL hρ
  refine ⟨(⋃ l ∈ P, polygonSet l ∩ e ⁻¹' sphere (e p) ρ) \ A,
    ((P.finite_toSet.biUnion fun l hl => hfin l hl).subset sdiff_subset), ?_, ?_⟩
  · rw [hD.inter_sphere_level hρ hL]
    ext x
    by_cases hxA : x ∈ A <;> simp [hxA]
  · rintro q ⟨hq, hqA⟩
    obtain ⟨l, hl, hql, -⟩ := mem_iUnion₂.1 hq
    exact ⟨hqA, l, hl, hql⟩

end Slice

/-! ### The crossing hypotheses at a petal crossing -/

section PetalCrossing

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
  {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {ρ : ℝ}

/-- A point `q ≠ p` of a petal is off the caps of the level. -/
theorem IsVertexLevelData.notMem_levelCaps_of_petal
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {l : List (Fin 3 → ℝ)} (hl : l ∈ P)
    {q : Fin 3 → ℝ} (hql : q ∈ polygonSet l) (hqp : q ≠ p) : q ∉ levelCaps 𝓔 ℓ p := fun h =>
  hqp (hD.inter_caps l (Finset.mem_union_right _ hl) ⟨hql, h⟩)

/-- **A petal point near `p` is off the diagonals of a generic flat box chart**: it lies in `|K₀|`
(it is off the caps), so in the hull of a face through `p`. -/
theorem IsPetalThinInput.abs_ne_of_petal (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) (he : IsGenericFlatBoxChart K₀ ℓ p e)
    {l : List (Fin 3 → ℝ)} (hl : l ∈ P) {q : Fin 3 → ℝ} (hql : q ∈ polygonSet l) (hqp : q ≠ p)
    (hfar : ∀ σ ∈ K₀.faces, p ∉ σ → q ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ))) :
    |e q 1 - e p 1| ≠ |e q 2 - e p 2| := by
  have hqS : q ∈ S := hD.subset l (Finset.mem_union_right _ hl) hql
  have hqlev : ℓ q = ℓ p := hD.polygonSet_subset_level (Finset.mem_union_right _ hl) hql
  have hqcap : q ∉ ⋃₀ 𝓔 := fun h => by
    obtain ⟨E, hE, hqE⟩ := mem_sUnion.1 h
    obtain ⟨r, -, hEr⟩ := hI.caps.level E hE
    have hr : r = ℓ p := (hEr hqE).symm.trans hqlev
    subst hr
    exact hD.notMem_levelCaps_of_petal hl hql hqp (mem_sUnion.2 ⟨E, ⟨hE, hEr⟩, hqE⟩)
  have hqK : q ∈ K₀.space := (hI.cover hqS).resolve_right hqcap
  obtain ⟨σ, hσ, hqσ⟩ := (Geometry.SimplicialComplex.mem_space_iff).1 hqK
  have hpσ : p ∈ σ := by
    by_contra h
    exact hfar σ hσ h hqσ
  exact he.abs_ne_of_level hσ hpσ hqσ hqp hqlev

/-- **Opposite sides at a petal crossing, for a generic flat box chart.** Let `q` be a point where
a petal crosses the boundary of a flat box of radius `ρ > 0` for a generic flat box chart, and let
the box boundary be cut along `T = S ∩ ∂U` into planar PL disks `D₁`, `D₂`. If the box is small
(every face whose hull contains `q` contains `p`) and `q` lies strictly between `u` and `w` with
the open segments from `u` to `q` and from `q` to `w` on the middle square off `T`, then `[u, q]`
and `[q, w]` lie in opposite disks. -/
theorem IsPetalThinInput.subset_and_subset_or_of_petal (hKf : K₀.faces.Finite)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) (he : IsGenericFlatBoxChart K₀ ℓ p e)
    (hρ : 0 < ρ) {D₁ D₂ : Set (Fin 3 → ℝ)}
    (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (h₁ : chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ)
    (h₂ : chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ)
    (hU : D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ)
    (hII : D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ) {l : List (Fin 3 → ℝ)} (hl : l ∈ P)
    {q : Fin 3 → ℝ} (hql : q ∈ polygonSet l) (hq : q ∈ e ⁻¹' Metric.sphere (e p) ρ)
    (hfar : ∀ σ ∈ K₀.faces, p ∉ σ → q ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ)))
    {u w : Fin 3 → ℝ} (hquw : q ∈ openSegment ℝ u w)
    (hus : openSegment ℝ u q ⊆
      (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ (S ∩ e ⁻¹' Metric.sphere (e p) ρ))
    (hws : openSegment ℝ q w ⊆
      (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) :
    (segment ℝ u q ⊆ D₁ ∧ segment ℝ q w ⊆ D₂) ∨ (segment ℝ u q ⊆ D₂ ∧ segment ℝ q w ⊆ D₁) := by
  have hqp : q ≠ p := fun h => by
    rw [h, mem_preimage, Metric.mem_sphere, dist_self] at hq
    exact hρ.ne hq
  exact hI.subset_and_subset_or_of_petal_crossing hKf hdim he.height hρ d₁ d₂ h₁ h₂ hU hII
    (hD.subset l (Finset.mem_union_right _ hl) hql) hq
    (hD.polygonSet_subset_level (Finset.mem_union_right _ hl) hql)
    (hI.abs_ne_of_petal hD he hl hql hqp hfar) (hD.notMem_levelCaps_of_petal hl hql hqp) hfar
    hquw hus hws

end PetalCrossing

end FCT.Geometry
