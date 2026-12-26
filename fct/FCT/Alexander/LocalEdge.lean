module

public import FCT.Alexander.SurfaceEdge

/-!
# Local planarity at a point, and the edge lemma at any interior point of an edge

Part of step S1 of the saddle vertex model of the native Alexander theorem (PLAN §5.2 W3,
step 10). `FCT.Alexander.SurfaceEdge` proves that an edge of a finite complex with locally planar
space lies in exactly two triangles (`IsLocallyPlanar.edge_faces`), using a planar chart at the
*midpoint* of the edge. In the base case of the height induction the complex is only known to
agree with the sphere near one level, and the midpoint of a crossing edge may lie far from it. This
file localises the argument:

* `IsLocallyPlanarAt S x`: a planar chart of `S` around the single point `x` (so
  `IsLocallyPlanar S ↔ ∀ x ∈ S, IsLocallyPlanarAt S x`, `isLocallyPlanar_iff`). It depends only on
  the germ of `S` at `x` (`IsLocallyPlanarAt.congr`), and it holds on a neighbourhood of `x` in
  `S` (`IsLocallyPlanarAt.eventually`).
* **Invariance of domain between two charts** (`IsLocallyPlanarAt.exists_open_inter_subset`): if
  `S` and `T` are both locally planar at `x ∈ S` and `S ⊆ T` near `x`, then `S` contains a
  neighbourhood of `x` in `T`.
* **The edge lemma at any point of the open edge** (`IsLocallyPlanarAt.edge_faces`): if the space
  of a finite complex is locally planar at one point of the open edge `(a, b)`, the edge lies in
  exactly two triangles and in no other face but itself. The proofs of
  `not_forall_subset_triangle` and `subset_or_subset_of_two_triangles` go through with the
  midpoint `![1/2, 0]` replaced by `![μ, 0]` in triangle coordinates
  (`IsLocallyPlanarAt.not_forall_subset_triangle`,
  `IsLocallyPlanarAt.subset_or_subset_of_two_triangles`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology Module

namespace FCT.Geometry

/-! ### Local planarity at a point -/

section LocallyPlanarAt

variable {E : Type*} [TopologicalSpace E]

/-- A set is **locally planar at `x`** when a neighbourhood of `x` in the set is carried onto an
open set of the plane by a map `χ`, continuous on the neighbourhood, with an inverse `ψ`
continuous on the open set. -/
def IsLocallyPlanarAt (S : Set E) (x : E) : Prop :=
  ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ (χ : E → Fin 2 → ℝ) (ψ : (Fin 2 → ℝ) → E),
    ContinuousOn χ (S ∩ W) ∧ ContinuousOn ψ (χ '' (S ∩ W)) ∧ IsOpen (χ '' (S ∩ W)) ∧
      ∀ y ∈ S ∩ W, ψ (χ y) = y

theorem isLocallyPlanar_iff {S : Set E} : IsLocallyPlanar S ↔ ∀ x ∈ S, IsLocallyPlanarAt S x :=
  Iff.rfl

theorem IsLocallyPlanar.isLocallyPlanarAt {S : Set E} (h : IsLocallyPlanar S) {x : E}
    (hx : x ∈ S) : IsLocallyPlanarAt S x :=
  h x hx

omit [TopologicalSpace E] in
/-- The image of a relatively open part of a chart domain, in terms of the inverse chart. -/
theorem image_inter_eq_of_chart {S W U : Set E} {χ : E → Fin 2 → ℝ} {ψ : (Fin 2 → ℝ) → E}
    (hψχ : ∀ y ∈ S ∩ W, ψ (χ y) = y) :
    χ '' (S ∩ (W ∩ U)) = χ '' (S ∩ W) ∩ ψ ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨y, ⟨hyS, hyW, hyU⟩, rfl⟩
    exact ⟨⟨y, ⟨hyS, hyW⟩, rfl⟩, by rw [mem_preimage, hψχ y ⟨hyS, hyW⟩]; exact hyU⟩
  · rintro ⟨⟨y, hy, rfl⟩, hzU⟩
    rw [mem_preimage, hψχ y hy] at hzU
    exact ⟨y, ⟨hy.1, hy.2, hzU⟩, rfl⟩

/-- A chart can be shrunk to any open set around the point. -/
theorem IsLocallyPlanarAt.shrink {S : Set E} {x : E} (h : IsLocallyPlanarAt S x) {U : Set E}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∃ (χ : E → Fin 2 → ℝ) (ψ : (Fin 2 → ℝ) → E),
      ContinuousOn χ (S ∩ W) ∧ ContinuousOn ψ (χ '' (S ∩ W)) ∧ IsOpen (χ '' (S ∩ W)) ∧
        ∀ y ∈ S ∩ W, ψ (χ y) = y := by
  obtain ⟨W, hW, hxW, χ, ψ, hχ, hψ, hV, hψχ⟩ := h
  have himg := image_inter_eq_of_chart (U := U) hψχ
  refine ⟨W ∩ U, hW.inter hU, ⟨hxW, hxU⟩, inter_subset_right, χ, ψ,
    hχ.mono (inter_subset_inter_right _ inter_subset_left), hψ.mono ?_, ?_, ?_⟩
  · rw [himg]; exact inter_subset_left
  · rw [himg]; exact hψ.isOpen_inter_preimage hV hU
  · exact fun y hy => hψχ y ⟨hy.1, hy.2.1⟩

/-- **Local planarity depends only on the germ at the point.** -/
theorem IsLocallyPlanarAt.congr {S T : Set E} {x : E} (h : IsLocallyPlanarAt S x) {U : Set E}
    (hU : IsOpen U) (hxU : x ∈ U) (hST : S ∩ U = T ∩ U) : IsLocallyPlanarAt T x := by
  obtain ⟨W, hW, hxW, hWU, χ, ψ, hχ, hψ, hV, hψχ⟩ := h.shrink hU hxU
  have hTW : T ∩ W = S ∩ W := by
    rw [← inter_eq_right.2 hWU, ← inter_assoc, ← inter_assoc, hST]
  exact ⟨W, hW, hxW, χ, ψ, hTW ▸ hχ, hTW ▸ hψ, hTW ▸ hV, hTW ▸ hψχ⟩

/-- A chart at `x` is a chart at every nearby point of the set. -/
theorem IsLocallyPlanarAt.eventually {S : Set E} {x : E} (h : IsLocallyPlanarAt S x) :
    ∀ᶠ y in 𝓝 x, y ∈ S → IsLocallyPlanarAt S y := by
  obtain ⟨W, hW, hxW, χ, ψ, hχ, hψ, hV, hψχ⟩ := h
  filter_upwards [hW.mem_nhds hxW] with y hyW _
  exact ⟨W, hW, hyW, χ, ψ, hχ, hψ, hV, hψχ⟩

/-- **Invariance of domain between two planar charts.** If `S` and `T` are locally planar at
`x ∈ S` and `S ⊆ T` near `x`, then `S` contains a neighbourhood of `x` in `T`. -/
theorem IsLocallyPlanarAt.exists_open_inter_subset {S T : Set E} {x : E}
    (hS : IsLocallyPlanarAt S x) (hT : IsLocallyPlanarAt T x) (hxS : x ∈ S) {V : Set E}
    (hV : IsOpen V) (hxV : x ∈ V) (hSV : S ∩ V ⊆ T) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ T ∩ O ⊆ S := by
  obtain ⟨W₂, hW₂, hxW₂, χ₂, ψ₂, hχ₂, -, -, hψχ₂⟩ := hT
  obtain ⟨W₁, hW₁, hxW₁, hW₁sub, χ₁, ψ₁, hχ₁, hψ₁, hV₁, hψχ₁⟩ :=
    hS.shrink (hV.inter hW₂) ⟨hxV, hxW₂⟩
  -- the chart domain of `S` lies in the chart domain of `T`
  have hST : ∀ y ∈ S ∩ W₁, y ∈ T ∩ W₂ := fun y hy =>
    ⟨hSV ⟨hy.1, (hW₁sub hy.2).1⟩, (hW₁sub hy.2).2⟩
  set A := χ₁ '' (S ∩ W₁)
  have hψA : ∀ z ∈ A, ψ₁ z ∈ S ∩ W₁ := by
    rintro z ⟨y, hy, rfl⟩
    rw [hψχ₁ y hy]; exact hy
  have hcont : ContinuousOn (χ₂ ∘ ψ₁) A :=
    hχ₂.comp hψ₁ fun z hz => hST _ (hψA z hz)
  have hχ₂inj : InjOn χ₂ (T ∩ W₂) := fun y hy z hz hyz => by
    rw [← hψχ₂ y hy, ← hψχ₂ z hz, hyz]
  have hinj : InjOn (χ₂ ∘ ψ₁) A := by
    intro z₁ hz₁ z₂ hz₂ hz
    have h1 := hχ₂inj (hST _ (hψA z₁ hz₁)) (hST _ (hψA z₂ hz₂)) hz
    obtain ⟨y₁, hy₁, rfl⟩ := hz₁
    obtain ⟨y₂, hy₂, rfl⟩ := hz₂
    rw [hψχ₁ y₁ hy₁, hψχ₁ y₂ hy₂] at h1
    rw [h1]
  have hO := hV₁.image_of_continuousOn_of_injOn (E := Fin 2 → ℝ) (F := Fin 2 → ℝ) hcont hinj rfl
  -- pull the open image back to `T`
  obtain ⟨O', hO', hO'eq⟩ := (_root_.continuousOn_iff'.1 hχ₂) _ hO
  refine ⟨O' ∩ W₂, hO'.inter hW₂, ?_, ?_⟩
  · have hxT : x ∈ T ∩ W₂ := hST x ⟨hxS, hxW₁⟩
    have : x ∈ χ₂ ⁻¹' ((χ₂ ∘ ψ₁) '' A) ∩ (T ∩ W₂) :=
      ⟨⟨χ₁ x, ⟨x, ⟨hxS, hxW₁⟩, rfl⟩, by simp [hψχ₁ x ⟨hxS, hxW₁⟩]⟩, hxT⟩
    rw [hO'eq] at this
    exact ⟨this.1, hxW₂⟩
  · rintro y ⟨hyT, hyO', hyW₂⟩
    have : y ∈ χ₂ ⁻¹' ((χ₂ ∘ ψ₁) '' A) ∩ (T ∩ W₂) := by
      rw [hO'eq]; exact ⟨hyO', hyT, hyW₂⟩
    obtain ⟨⟨z, hz, hzy⟩, -⟩ := this
    have := hχ₂inj (hST _ (hψA z hz)) ⟨hyT, hyW₂⟩ hzy
    rw [← this]
    exact (hψA z hz).1

end LocallyPlanarAt

/-! ### The edge lemma at any interior point of an edge -/

section Edge

variable {m : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}

/-- A point of the line through `a`, `b` in triangle coordinates. -/
theorem lineMap_eq_triangle (a b c : Fin m → ℝ) (μ : ℝ) :
    AffineMap.lineMap a b μ =
      a + (![μ, 0] : Fin 2 → ℝ) 0 • (b - a) + (![μ, 0] : Fin 2 → ℝ) 1 • (c - a) := by
  simp only [AffineMap.lineMap_apply_module, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero]
  module

/-- **No boundary edges, locally.** If the space of a finite complex is locally planar at a point
`x = a + μ (b - a)` and all faces through `x` lie in one triangle `abc`, a contradiction: near `x`
the space would be a neighbourhood of a point on the edge of a closed half-plane. -/
theorem IsLocallyPlanarAt.not_forall_subset_triangle (hKf : K.faces.Finite) {a b c : Fin m → ℝ}
    {μ : ℝ} (hS : IsLocallyPlanarAt K.space (AffineMap.lineMap a b μ))
    (hli : LinearIndependent ℝ ![b - a, c - a]) (hx : AffineMap.lineMap a b μ ∈ K.space)
    (h : ∀ s ∈ K.faces, AffineMap.lineMap a b μ ∈ convexHull ℝ (s : Set (Fin m → ℝ)) →
      convexHull ℝ (s : Set (Fin m → ℝ)) ⊆ convexHull ℝ {a, b, c}) : False := by
  set x := AffineMap.lineMap a b μ with hxdef
  obtain ⟨W, hW, hxW, χ, ψ, hχ, hψ, hV, hψχ⟩ := hS
  obtain ⟨L, hLc, hLw, hLrep⟩ := exists_triangleCoord hli
  -- the faces missing `x` are at positive distance
  set I : Set (Finset (Fin m → ℝ)) := {s | s ∈ K.faces ∧ x ∉ convexHull ℝ (s : Set (Fin m → ℝ))}
  have hI : ∀ s, s ∈ I ↔ s ∈ K.faces ∧ x ∉ convexHull ℝ (s : Set (Fin m → ℝ)) := fun _ => Iff.rfl
  set F := ⋃ s ∈ I, convexHull ℝ (s : Set (Fin m → ℝ))
  have hF : IsClosed F :=
    (hKf.subset fun s hs => ((hI s).1 hs).1).isClosed_biUnion fun s _ =>
      s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
  have hsub : ∀ y ∈ K.space, y ∉ F → y ∈ convexHull ℝ {a, b, c} := by
    intro y hy hyF
    obtain ⟨s, hs, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    by_cases hxs : x ∈ convexHull ℝ (s : Set (Fin m → ℝ))
    · exact h s hs hxs hys
    · exact absurd (mem_biUnion ((hI s).2 ⟨hs, hxs⟩) hys) hyF
  have hxF : x ∉ F := by
    simp only [F, mem_iUnion, not_exists]
    exact fun s hs => ((hI s).1 hs).2
  set V := χ '' (K.space ∩ W) ∩ ψ ⁻¹' Fᶜ
  have hVo : IsOpen V := hψ.isOpen_inter_preimage hV hF.isOpen_compl
  have hψV : ∀ z ∈ V, ψ z ∈ K.space ∧ ψ z ∉ F ∧ χ (ψ z) = z := by
    rintro z ⟨⟨y, hy, rfl⟩, hz⟩
    rw [hψχ y hy]
    exact ⟨hy.1, by simpa [hψχ y hy] using hz, rfl⟩
  have hcont : ContinuousOn (L ∘ ψ) V := hLc.comp_continuousOn (hψ.mono inter_subset_left)
  have hinj : InjOn (L ∘ ψ) V := by
    intro z₁ hz₁ z₂ hz₂ hz
    obtain ⟨h1S, h1F, h1⟩ := hψV z₁ hz₁
    obtain ⟨h2S, h2F, h2⟩ := hψV z₂ hz₂
    obtain ⟨w₁, hw₁, -⟩ := hLrep _ (hsub _ h1S h1F)
    obtain ⟨w₂, hw₂, -⟩ := hLrep _ (hsub _ h2S h2F)
    have : w₁ = w₂ := by
      have := hz
      simp only [Function.comp_apply, hw₁, hw₂, hLw] at this
      exact this
    rw [← h1, ← h2, hw₁, hw₂, this]
  have hO := hVo.image_of_continuousOn_of_injOn (E := Fin 2 → ℝ) (F := Fin 2 → ℝ) hcont hinj rfl
  have hxV : χ x ∈ V := ⟨⟨x, ⟨hx, hxW⟩, rfl⟩, by simpa [hψχ x ⟨hx, hxW⟩] using hxF⟩
  have hLx : L x = ![μ, 0] := by rw [hxdef, lineMap_eq_triangle a b c, hLw]
  have hLxO : L x ∈ (L ∘ ψ) '' V := ⟨χ x, hxV, by simp [hψχ x ⟨hx, hxW⟩]⟩
  -- move down from `L x` inside the open image
  have ht : Tendsto (fun δ : ℝ => L x - δ • Pi.single 1 1) (𝓝[>] 0) (𝓝 (L x)) := by
    have : Continuous fun δ : ℝ => L x - δ • (Pi.single 1 1 : Fin 2 → ℝ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδO, hδ⟩ := ((ht.eventually (hO.mem_nhds hLxO)).and self_mem_nhdsWithin).exists
  obtain ⟨z, hz, hzeq⟩ := hδO
  obtain ⟨hzS, hzF, -⟩ := hψV z hz
  obtain ⟨w, hw, -, hw1, -⟩ := hLrep _ (hsub _ hzS hzF)
  have : L (ψ z) 1 = -δ := by
    rw [show L (ψ z) = (L ∘ ψ) z from rfl, hzeq, hLx]
    simp
  rw [hw, hLw] at this
  have hδ' : (0 : ℝ) < δ := hδ
  linarith

/-- **No branching edges, locally.** Let `abc` and `abd` be two triangles of a complex meeting
only in the edge `[a, b]`, and suppose the space is locally planar at `x = a + μ (b - a)` with
`0 < μ < 1`. Then every face through `x` is a face of one of the two triangles. -/
theorem IsLocallyPlanarAt.subset_or_subset_of_two_triangles {a b c d : Fin m → ℝ} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hS : IsLocallyPlanarAt K.space (AffineMap.lineMap a b μ))
    (hli₁ : LinearIndependent ℝ ![b - a, c - a])
    (hli₂ : LinearIndependent ℝ ![b - a, d - a]) {t₁ t₂ : Finset (Fin m → ℝ)}
    (ht₁ : t₁ ∈ K.faces) (ht₂ : t₂ ∈ K.faces) (ht₁e : (t₁ : Set (Fin m → ℝ)) = {a, b, c})
    (ht₂e : (t₂ : Set (Fin m → ℝ)) = {a, b, d})
    (h₁₂ : convexHull ℝ {a, b, c} ∩ convexHull ℝ {a, b, d} ⊆ segment ℝ a b)
    {s : Finset (Fin m → ℝ)} (hs : s ∈ K.faces)
    (hxs : AffineMap.lineMap a b μ ∈ convexHull ℝ (s : Set (Fin m → ℝ))) : s ⊆ t₁ ∨ s ⊆ t₂ := by
  set x := AffineMap.lineMap a b μ with hxdef
  obtain ⟨W, hW, hxW, χ, ψ, hχ, -, -, hψχ⟩ := hS
  have hf : Continuous (unfoldMap a b c d) := continuous_unfoldMap a b c d
  have hsp₁ : convexHull ℝ {a, b, c} ⊆ K.space := by
    rw [← ht₁e]; exact Geometry.SimplicialComplex.convexHull_subset_space ht₁
  have hsp₂ : convexHull ℝ {a, b, d} ⊆ K.space := by
    rw [← ht₂e]; exact Geometry.SimplicialComplex.convexHull_subset_space ht₂
  -- the unfolding of the open diamond half near `x`
  have hDo : IsOpen {p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_abs.comp (continuous_apply 1)))
        continuous_const)
  have hVo : IsOpen ({p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} ∩ unfoldMap a b c d ⁻¹' W) :=
    hDo.inter (hW.preimage hf)
  have hfD : ∀ p : Fin 2 → ℝ, 0 < p 0 ∧ p 0 + |p 1| < 1 →
      unfoldMap a b c d p ∈ convexHull ℝ {a, b, c} ∪ convexHull ℝ {a, b, d} := by
    intro p hp
    rcases le_total 0 (p 1) with hp1 | hp1
    · left
      rw [unfoldMap_of_nonneg _ _ _ _ hp1]
      exact mem_convexHull_triangle hp.1.le hp1 (by rw [abs_of_nonneg hp1] at hp; exact hp.2.le)
    · right
      rw [unfoldMap_of_nonpos _ _ _ _ hp1]
      exact mem_convexHull_triangle (by simpa using hp.1.le) (by simpa using hp1)
        (by simpa [abs_of_nonpos hp1] using hp.2.le)
  have hmaps : MapsTo (unfoldMap a b c d)
      ({p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} ∩ unfoldMap a b c d ⁻¹' W) (K.space ∩ W) :=
    fun p (hp : (0 < p 0 ∧ p 0 + |p 1| < 1) ∧ unfoldMap a b c d p ∈ W) =>
      ⟨(hfD p hp.1).elim (fun h => hsp₁ h) (fun h => hsp₂ h), hp.2⟩
  have hχinj : InjOn χ (K.space ∩ W) := fun y hy z hz hyz => by
    rw [← hψχ y hy, ← hψχ z hz, hyz]
  have hfinj : InjOn (unfoldMap a b c d)
      ({p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} ∩ unfoldMap a b c d ⁻¹' W) :=
    (injOn_unfoldMap hli₁ hli₂ h₁₂).mono
      fun p (hp : (0 < p 0 ∧ p 0 + |p 1| < 1) ∧ unfoldMap a b c d p ∈ W) =>
        show 0 ≤ p 0 ∧ p 0 + |p 1| ≤ 1 from ⟨hp.1.1.le, hp.1.2.le⟩
  have hfx : unfoldMap a b c d ![μ, 0] = x := by
    rw [unfoldMap_of_nonneg _ _ _ _ (by simp), hxdef, lineMap_eq_triangle a b c μ]
  have hpx : (![μ, 0] : Fin 2 → ℝ) ∈
      {p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} ∩ unfoldMap a b c d ⁻¹' W := by
    refine ⟨show 0 < (![μ, 0] : Fin 2 → ℝ) 0 ∧ _ from ⟨by simpa using hμ0, by simpa using hμ1⟩,
      ?_⟩
    show unfoldMap a b c d ![μ, 0] ∈ W
    rw [hfx]
    exact hxW
  have hnhds := IsOpen.image_mem_nhdsWithin_of_continuousOn_of_injOn (E := Fin 2 → ℝ)
    (F := Fin 2 → ℝ) hVo hχ hχinj hmaps (hχ.comp hf.continuousOn hmaps) (hχinj.comp hfinj hmaps)
    rfl hpx
  rw [hfx] at hnhds
  obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.1 hnhds
  -- a point of the open simplex of `s` near `x`
  have hne : (convexHull ℝ (s : Set (Fin m → ℝ))).Nonempty :=
    convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 (K.nonempty_of_mem_faces hs))
  obtain ⟨β, hβ⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hne
  have hlim : Tendsto (fun ε : ℝ => AffineMap.lineMap x β ε) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun ε : ℝ => AffineMap.lineMap x β ε := by
      exact AffineMap.lineMap_continuous
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := by
    exact nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  obtain ⟨ε, ⟨hεO, hεW⟩, hε1, hε0⟩ :=
    ((hlim.eventually ((hO.inter hW).mem_nhds ⟨hxO, hxW⟩)).and (hev.and self_mem_nhdsWithin)).exists
  have hε0' : (0 : ℝ) < ε := hε0
  set y := AffineMap.lineMap x β ε
  have hyint : y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin m → ℝ))) := by
    refine (convex_convexHull ℝ _).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hβ (subset_intrinsicClosure hxs) ?_
    rw [openSegment_symm, openSegment_eq_image_lineMap]
    exact ⟨ε, ⟨hε0', hε1⟩, rfl⟩
  have hyS : y ∈ K.space :=
    Geometry.SimplicialComplex.convexHull_subset_space hs (intrinsicInterior_subset hyint)
  obtain ⟨p, hp, hpy⟩ := hOsub ⟨hεO, hyS, hεW⟩
  rcases hfD p (show (0 < p 0 ∧ p 0 + |p 1| < 1) ∧ _ from hp).1 with h | h
  · left
    rw [← ht₁e] at h
    exact Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull hs ht₁ hyint
      (hpy ▸ h)
  · right
    rw [← ht₂e] at h
    exact Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull hs ht₂ hyint
      (hpy ▸ h)

/-- **The edge lemma at one point of the open edge.** If the space of a finite complex is locally
planar at some point `x` of the open edge `(a, b)`, the edge lies in exactly two triangles, and in
no other face but itself. -/
theorem IsLocallyPlanarAt.edge_faces (hm : 1 < m) (hKf : K.faces.Finite) {a b x : Fin m → ℝ}
    (hab : a ≠ b) (he : ({a, b} : Finset (Fin m → ℝ)) ∈ K.faces)
    (hxint : x ∈ intrinsicInterior ℝ
      (convexHull ℝ ((({a, b} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ))))
    (hS : IsLocallyPlanarAt K.space x) :
    ∃ c d : Fin m → ℝ, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      ({a, b, c} : Finset (Fin m → ℝ)) ∈ K.faces ∧ ({a, b, d} : Finset (Fin m → ℝ)) ∈ K.faces ∧
      ∀ s ∈ K.faces, ({a, b} : Finset (Fin m → ℝ)) ⊆ s →
        s = {a, b} ∨ s = {a, b, c} ∨ s = {a, b, d} := by
  classical
  -- `x` in the coordinate of the edge
  obtain ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩ : ∃ μ ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap a b μ = x := by
    have := hxint
    rw [Finset.coe_pair, convexHull_pair, TauCeti.intrinsicInterior_segment hab,
      openSegment_eq_image_lineMap] at this
    exact this
  set x := AffineMap.lineMap a b μ
  have hxK : x ∈ K.space :=
    Geometry.SimplicialComplex.convexHull_subset_space he (intrinsicInterior_subset hxint)
  -- faces through `x` are the faces containing the edge
  have hthrough : ∀ s ∈ K.faces, x ∈ convexHull ℝ (s : Set (Fin m → ℝ)) →
      ({a, b} : Finset (Fin m → ℝ)) ⊆ s := fun s hs hxs =>
    Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull he hs hxint hxs
  -- a third vertex of a face containing the edge spans a triangle of the complex
  have htri : ∀ s ∈ K.faces, ({a, b} : Finset (Fin m → ℝ)) ⊆ s → ∀ c ∈ s, c ≠ a → c ≠ b →
      ({a, b, c} : Finset (Fin m → ℝ)) ∈ K.faces := fun s hs hes c hc hca hcb =>
    K.down_closed hs (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hes (by simp)
      · exact hes (by simp)
      · exact hc) (by simp)
  have hconv : ∀ c : Fin m → ℝ, ∀ s : Finset (Fin m → ℝ), s ⊆ {a, b, c} →
      convexHull ℝ (s : Set (Fin m → ℝ)) ⊆ convexHull ℝ {a, b, c} := fun c s hs =>
    convexHull_mono (by simpa using Finset.coe_subset.2 hs)
  -- a first triangle
  obtain ⟨c, hca, hcb, hc⟩ : ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset (Fin m → ℝ)) ∈ K.faces := by
    by_contra hno
    push Not at hno
    have hfin : 1 < finrank ℝ (Fin m → ℝ) := by simpa using hm
    obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_finrank hfin (sub_ne_zero.2 hab.symm)
    refine hS.not_forall_subset_triangle hKf (c := a + v) (by simpa using hv) hxK
      fun s hs hxs => ?_
    have hes := hthrough s hs hxs
    have : s = {a, b} := by
      refine (Finset.Subset.antisymm hes ?_).symm
      intro y hy
      by_contra hy'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
      exact hno y hy'.1 hy'.2 (htri s hs hes y hy hy'.1 hy'.2)
    rw [this]
    exact hconv _ _ (by intro y; simp; tauto)
  have hli₁ := linearIndependent_of_mem_faces hc hab hca.symm hcb.symm
  -- a second triangle
  obtain ⟨d, hda, hdb, hdc, hd⟩ : ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      ({a, b, d} : Finset (Fin m → ℝ)) ∈ K.faces := by
    by_contra hno
    push Not at hno
    refine hS.not_forall_subset_triangle hKf hli₁ hxK fun s hs hxs => hconv _ _ ?_
    have hes := hthrough s hs hxs
    intro y hy
    by_contra hy'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    exact hno y hy'.1 hy'.2.1 hy'.2.2 (htri s hs hes y hy hy'.1 hy'.2.1)
  have hli₂ := linearIndependent_of_mem_faces hd hab hda.symm hdb.symm
  -- the two triangles meet in the edge
  have h₁₂ : convexHull ℝ {a, b, c} ∩ convexHull ℝ {a, b, d} ⊆ segment ℝ a b := by
    have := K.convexHull_inter_convexHull hc hd
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    rw [this, ← convexHull_pair]
    refine convexHull_mono ?_
    rintro y ⟨hy₁, hy₂⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hy₁ hy₂ ⊢
    rcases hy₁ with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hy₂ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h.symm hdc
  refine ⟨c, d, hca, hcb, hda, hdb, hdc.symm, hc, hd, fun s hs hes => ?_⟩
  have hxs : x ∈ convexHull ℝ (s : Set (Fin m → ℝ)) :=
    convexHull_mono (Finset.coe_subset.2 hes) (intrinsicInterior_subset hxint)
  have key : ∀ e : Fin m → ℝ, s ⊆ {a, b, e} → s = {a, b} ∨ s = {a, b, e} := fun e hse => by
    by_cases hes' : e ∈ s
    · right
      refine Finset.Subset.antisymm hse ?_
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hes (by simp)
      · exact hes (by simp)
      · exact hes'
    · left
      refine Finset.Subset.antisymm ?_ hes
      intro y hy
      have := hse hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hy) hes'
  rcases hS.subset_or_subset_of_two_triangles hμ0 hμ1 hli₁ hli₂ hc hd (by simp) (by simp) h₁₂ hs
      hxs with h | h
  · rcases key c h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · rcases key d h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

/-- Faces containing an edge at one of whose interior points the space is locally planar have at
most three vertices. -/
theorem IsLocallyPlanarAt.card_le_three_of_edge (hm : 1 < m) (hKf : K.faces.Finite)
    {a b x : Fin m → ℝ} (hab : a ≠ b) (he : ({a, b} : Finset (Fin m → ℝ)) ∈ K.faces)
    (hxint : x ∈ intrinsicInterior ℝ
      (convexHull ℝ ((({a, b} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ))))
    (hS : IsLocallyPlanarAt K.space x) {s : Finset (Fin m → ℝ)} (hs : s ∈ K.faces)
    (hes : ({a, b} : Finset (Fin m → ℝ)) ⊆ s) : s.card ≤ 3 := by
  obtain ⟨c, d, -, -, -, -, -, -, -, hall⟩ := hS.edge_faces hm hKf hab he hxint
  rcases hall s hs hes with rfl | rfl | rfl
  · exact Finset.card_le_two.trans (by norm_num)
  · exact Finset.card_le_three
  · exact Finset.card_le_three

end Edge

end FCT.Geometry
