module

public import FCT.Alexander.RimDisk
public import TauCeti.Analysis.Convex.Extreme

/-!
# Selecting the sheets of a surface in a complex

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the
transverse complexes near the levels (`WalledLevelTransverseAt`, `WalledSlabTransverseAt` in
`FCT.Alexander.WalledSlabFlat`; W3 brief §49b). Those ask for a complex whose space *agrees* with a
surface `X` on an open slab. Here agreement is reduced to *containment*:

* **Sheet selection** (**`exists_simplicialComplex_space_inter_eq`**): if a closed locally planar
  set `X` lies, on an open convex set `V`, in the space of a finite complex `K` of dimension at most
  two in `ℝ³`, then the triangles of `K` whose open part in `V` meets `X` span a finite complex `K'`
  with `K'.space ∩ V = X ∩ V`, whose vertices are vertices of `K`. The open part
  `(hull τ ∩ V) \ F_τ` of a triangle `τ` (with `F_τ` the faces not containing `τ`) is convex, and
  `X` meets it in an open and closed subset (invariance of domain against the plane of `τ`), so `X`
  contains it as soon as it meets it, and then contains `hull τ ∩ V`. A point of `X ∩ V` in no
  selected triangle would have a neighbourhood in `X` inside finitely many segments through it,
  hence near another point inside a line, which a locally planar set cannot do
  (`IsLocallyPlanarAt.false_of_subset_line`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

section Select

/-- **A point of a locally planar set is not isolated** in it. -/
theorem IsLocallyPlanarAt.exists_mem_ne {E : Type*} [TopologicalSpace E] {S : Set E} {x : E}
    (h : IsLocallyPlanarAt S x) (hx : x ∈ S) {O : Set E} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ y ∈ S ∩ O, y ≠ x := by
  obtain ⟨W, -, hxW, χ, ψ, -, hψ, hV, hψχ⟩ := h
  have hxA : χ x ∈ χ '' (S ∩ W) := mem_image_of_mem χ ⟨hx, hxW⟩
  have h1 : ψ ⁻¹' O ∈ 𝓝 (χ x) := by
    rw [← hV.nhdsWithin_eq hxA]
    exact hψ _ hxA (hO.mem_nhds (by rw [hψχ x ⟨hx, hxW⟩]; exact hxO))
  have H : ∀ᶠ w in 𝓝[{χ x}ᶜ] (χ x), w ∈ ψ ⁻¹' O ∩ χ '' (S ∩ W) :=
    mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 (hV.mem_nhds hxA))
  obtain ⟨w, ⟨hwO, hwA⟩, hwne⟩ := (H.and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, rfl⟩ := hwA
  refine ⟨y, ⟨hy.1, ?_⟩, fun hyx => hwne (hyx ▸ rfl)⟩
  have := hψχ y hy
  rw [mem_preimage, this] at hwO
  exact hwO

/-- **A locally planar set does not lie in a line** near any of its points: otherwise, by
invariance of domain against a plane through the line, it would contain a piece of that plane. -/
theorem IsLocallyPlanarAt.false_of_subset_line {S O : Set (Fin 3 → ℝ)} {y u : Fin 3 → ℝ}
    (hS : IsLocallyPlanarAt S y) (hy : y ∈ S) (hO : IsOpen O) (hyO : y ∈ O) (hu : u ≠ 0)
    (hsub : S ∩ O ⊆ {z | ∃ t : ℝ, z = y + t • u}) : False := by
  obtain ⟨e, he⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (by simp : 1 < Module.finrank ℝ (Fin 3 → ℝ)) hu
  have he' : LinearIndependent ℝ ![(y + u) - y, (y + e) - y] := by simpa using he
  set P := (fun w : Fin 2 → ℝ => y + w 0 • ((y + u) - y) + w 1 • ((y + e) - y)) '' univ
  have hP : IsLocallyPlanar P := isLocallyPlanar_image_triangle he' isOpen_univ
  have hmem : ∀ s t : ℝ, y + s • u + t • e ∈ P := fun s t =>
    ⟨![s, t], mem_univ _, by simp⟩
  have hyP : y ∈ P := by simpa using hmem 0 0
  have hSP : S ∩ O ⊆ P := by
    intro z hz
    obtain ⟨t, rfl⟩ := hsub hz
    simpa using hmem t 0
  obtain ⟨O', hO', hyO', hPO'⟩ := hS.exists_open_inter_subset (hP.isLocallyPlanarAt hyP) hy hO hyO
    hSP
  have hc : Tendsto (fun ε : ℝ => y + ε • e) (𝓝[>] 0) (𝓝 y) := by
    have : Continuous fun ε : ℝ => y + ε • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hεO, hεO'⟩, hε⟩ :=
    ((hc.eventually ((hO.inter hO').mem_nhds ⟨hyO, hyO'⟩)).and self_mem_nhdsWithin).exists
  have hzS : y + ε • e ∈ S := hPO' ⟨by simpa using hmem 0 ε, hεO'⟩
  obtain ⟨t, ht⟩ := hsub ⟨hzS, hεO⟩
  have h0 : (-t) • u + ε • e = 0 := by
    have : ε • e = t • u := add_left_cancel ht
    rw [this, neg_smul, neg_add_cancel]
  exact (ne_of_gt (mem_Ioi.1 hε)) ((LinearIndependent.pair_iff.1 he _ _ h0).2)

/-- Two distinct points of a segment span the line of every point of it. -/
theorem exists_eq_add_smul_of_mem_segment {u v x y z : Fin 3 → ℝ} (hx : x ∈ segment ℝ u v)
    (hy : y ∈ segment ℝ u v) (hz : z ∈ segment ℝ u v) (hxy : x ≠ y) :
    ∃ t : ℝ, z = y + t • (y - x) := by
  rw [segment_eq_image_lineMap] at hx hy hz
  obtain ⟨α, -, rfl⟩ := hx
  obtain ⟨β, -, rfl⟩ := hy
  obtain ⟨γ, -, rfl⟩ := hz
  have hαβ : β - α ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hxy (h ▸ rfl)
  refine ⟨(γ - β) / (β - α), ?_⟩
  simp only [AffineMap.lineMap_apply_module]
  rw [show (1 - γ) • u + γ • v = (1 - β) • u + β • v + (γ - β) • (v - u) by module,
    show (1 - β) • u + β • v - ((1 - α) • u + α • v) = (β - α) • (v - u) by module, smul_smul,
    div_mul_cancel₀ _ hαβ]

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- The faces of `K` not containing `τ`. -/
def offFaces (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (τ : Finset (Fin 3 → ℝ)) :
    Set (Fin 3 → ℝ) :=
  ⋃ s ∈ {s : Finset (Fin 3 → ℝ) | s ∈ K.faces ∧ ¬ τ ⊆ s}, convexHull ℝ (s : Set (Fin 3 → ℝ))

theorem isClosed_offFaces (hKf : K.faces.Finite) (τ : Finset (Fin 3 → ℝ)) :
    IsClosed (offFaces K τ) :=
  (hKf.subset fun s (hs : s ∈ {s : Finset (Fin 3 → ℝ) | s ∈ K.faces ∧ ¬ τ ⊆ s}) =>
    hs.1).isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)

/-- A point of a face which is also in a face not containing it lies in a proper face, which is
extreme: so an open segment of the face through such a point has its ends there. -/
theorem mem_offFaces_of_mem_openSegment {τ : Finset (Fin 3 → ℝ)} (hτ : τ ∈ K.faces)
    {x y w : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ)))
    (hy : y ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ))) (hw : w ∈ openSegment ℝ x y)
    (hwF : w ∈ offFaces K τ) : x ∈ offFaces K τ := by
  classical
  obtain ⟨s, ⟨hs, hτs⟩, hws⟩ := mem_iUnion₂.1 hwF
  have hwτ : w ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ)) :=
    (convex_convexHull ℝ _).openSegment_subset hx hy hw
  have hG := K.inter_subset_convexHull hτ hs ⟨hwτ, hws⟩
  have hext := AffineIndependent.isExtreme_convexHull_inter (𝕜 := ℝ)
    (s := (τ : Set (Fin 3 → ℝ))) (K.indep hτ) (s : Set (Fin 3 → ℝ))
  have hxG := hext.left_mem_of_mem_openSegment hx hy hG hw
  exact mem_iUnion₂.2 ⟨s, ⟨hs, hτs⟩, convexHull_mono inter_subset_right hxG⟩

/-- The open part of a face in an open set `V`: its points in `V` in no face not containing it. -/
def openPart (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (τ : Finset (Fin 3 → ℝ))
    (V : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  (convexHull ℝ (τ : Set (Fin 3 → ℝ)) ∩ V) \ offFaces K τ

theorem convex_openPart {τ : Finset (Fin 3 → ℝ)} (hτ : τ ∈ K.faces) {V : Set (Fin 3 → ℝ)}
    (hV : Convex ℝ V) : Convex ℝ (openPart K τ V) := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨convex_convexHull ℝ _ hx.1.1 hy.1.1 ha hb hab, hV hx.1.2 hy.1.2 ha hb hab⟩,
    fun hF => ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simp only [zero_smul, one_smul, zero_add] at hF
    exact hy.2 hF
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab
    subst hab
    simp only [zero_smul, one_smul, add_zero] at hF
    exact hx.2 hF
  exact hx.2 (mem_offFaces_of_mem_openSegment hτ hx.1.1 hy.1.1 ⟨a, b, ha', hb', hab, rfl⟩ hF)

/-- Near a point of the open part of a triangle, the space of a complex of dimension at most two
is the triangle. -/
theorem space_inter_compl_offFaces_subset {τ : Finset (Fin 3 → ℝ)} (hτ3 : τ.card = 3)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) :
    K.space ∩ (offFaces K τ)ᶜ ⊆ convexHull ℝ (τ : Set (Fin 3 → ℝ)) := by
  rintro z ⟨hz, hzF⟩
  obtain ⟨s, hs, hzs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
  by_cases hτs : τ ⊆ s
  · rwa [← Finset.eq_of_subset_of_card_le hτs ((hdim s hs).trans hτ3.ge)] at hzs
  · exact absurd (mem_iUnion₂.2 ⟨s, ⟨hs, hτs⟩, hzs⟩) hzF

/-- **A surface containing a point of the open part of a triangle contains the whole open part.**
The open part is convex, and the surface meets it in an open subset (invariance of domain against
the plane of the triangle) which is closed in it. -/
theorem openPart_subset_of_inter_nonempty (hKf : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {τ : Finset (Fin 3 → ℝ)} (hτ : τ ∈ K.faces)
    (hτ3 : τ.card = 3) {X V : Set (Fin 3 → ℝ)} (hX : IsLocallyPlanar X) (hXc : IsClosed X)
    (hV : IsOpen V) (hVc : Convex ℝ V) (hXK : X ∩ V ⊆ K.space)
    (hne : (openPart K τ V ∩ X).Nonempty) : openPart K τ V ⊆ X := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hτ3
  have hli := linearIndependent_of_mem_faces hτ hab hac hbc
  set P := (fun w : Fin 2 → ℝ => a + w 0 • (b - a) + w 1 • (c - a)) '' univ
  have hP : IsLocallyPlanar P := isLocallyPlanar_image_triangle hli isOpen_univ
  have hτP : convexHull ℝ (({a, b, c} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ⊆ P := by
    intro y hy
    obtain ⟨L, -, -, hrep⟩ := exists_triangleCoord hli
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hy
    obtain ⟨w, rfl, -⟩ := hrep y hy
    exact ⟨w, mem_univ _, rfl⟩
  -- every point of the surface in the open part has a neighbourhood in the plane inside `X`
  set O := ⋃ y ∈ openPart K {a, b, c} V ∩ X, ⋃₀ {O : Set (Fin 3 → ℝ) | IsOpen O ∧ y ∈ O ∧
    P ∩ O ⊆ X}
  have hOo : IsOpen O := isOpen_biUnion fun _ _ => isOpen_sUnion fun _ h => h.1
  have hmemO : ∀ y ∈ openPart K {a, b, c} V ∩ X, y ∈ O := by
    rintro y ⟨hyU, hyX⟩
    have hsub : X ∩ (V ∩ (offFaces K {a, b, c})ᶜ) ⊆ P := fun z hz =>
      hτP (space_inter_compl_offFaces_subset hτ3 hdim ⟨hXK ⟨hz.1, hz.2.1⟩, hz.2.2⟩)
    obtain ⟨O', hO', hyO', hPO'⟩ := (hX.isLocallyPlanarAt hyX).exists_open_inter_subset
      (hP.isLocallyPlanarAt (hτP hyU.1.1)) hyX
      (hV.inter (isClosed_offFaces hKf _).isOpen_compl) ⟨hyU.1.2, hyU.2⟩ hsub
    exact mem_iUnion₂.2 ⟨y, ⟨hyU, hyX⟩, ⟨O', ⟨hO', hyO', hPO'⟩, hyO'⟩⟩
  have hOX : openPart K {a, b, c} V ∩ O ⊆ X := by
    rintro z ⟨hzU, hzO⟩
    obtain ⟨y, -, hz⟩ := mem_iUnion₂.1 hzO
    obtain ⟨O', ⟨-, -, hPO'⟩, hzO'⟩ := hz
    exact hPO' ⟨hτP hzU.1.1, hzO'⟩
  intro z hz
  by_contra hzX
  obtain ⟨w, hwU, hwO, hwX⟩ := (convex_openPart hτ hVc).isPreconnected O
    Xᶜ hOo hXc.isOpen_compl (fun y hy => by
      by_cases hyX : y ∈ X
      · exact Or.inl (hmemO y ⟨hy, hyX⟩)
      · exact Or.inr hyX)
    (by obtain ⟨y, hy⟩ := hne; exact ⟨y, hy.1, hmemO y hy⟩) ⟨z, hz, hzX⟩
  exact hwX (hOX ⟨hwU, hwO⟩)

/-- **A surface containing the open part of a triangle contains the whole triangle in `V`**: a
point of the triangle is a limit of points of the open part along a segment. -/
theorem convexHull_inter_subset_of_openPart_subset {τ : Finset (Fin 3 → ℝ)} (hτ : τ ∈ K.faces)
    {X V : Set (Fin 3 → ℝ)} (hXc : IsClosed X) (hV : IsOpen V)
    (hne : (openPart K τ V).Nonempty) (hsub : openPart K τ V ⊆ X) :
    convexHull ℝ (τ : Set (Fin 3 → ℝ)) ∩ V ⊆ X := by
  rintro z ⟨hzτ, hzV⟩
  obtain ⟨m, hm⟩ := hne
  have hc : Tendsto (fun t : ℝ => AffineMap.lineMap z m t) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => AffineMap.lineMap z m t := AffineMap.lineMap_continuous
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hXc.mem_of_tendsto hc ?_
  filter_upwards [hc.eventually (hV.mem_nhds hzV), Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t htV ht
  refine hsub ⟨⟨(convex_convexHull ℝ _).lineMap_mem hzτ hm.1.1 ⟨ht.1.le, ht.2.le⟩, htV⟩,
    fun hF => hm.2 ?_⟩
  -- `lineMap z m t` lies in the open segment from `z` to `m`
  have hseg : AffineMap.lineMap z m t ∈ openSegment ℝ z m := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  exact mem_offFaces_of_mem_openSegment hτ hm.1.1 hzτ (by rwa [openSegment_symm] at hseg) hF

/-- Two distinct points of the convex hull of at most two points span its line. -/
theorem exists_eq_add_smul_of_card_le_two {s : Finset (Fin 3 → ℝ)} (hs : s.card ≤ 2)
    {x y z : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)))
    (hy : y ∈ convexHull ℝ (s : Set (Fin 3 → ℝ))) (hz : z ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)))
    (hxy : x ≠ y) : ∃ t : ℝ, z = y + t • (y - x) := by
  classical
  interval_cases h : s.card
  · rw [Finset.card_eq_zero] at h
    subst h
    simp at hx
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h
    simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.coe_pair, convexHull_pair] at hx hy hz
    exact exists_eq_add_smul_of_mem_segment hx hy hz hxy

/-- The faces of a finite complex with a given property have a closed union. -/
theorem isClosed_biUnion_faces (hKf : K.faces.Finite) (P : Finset (Fin 3 → ℝ) → Prop) :
    IsClosed (⋃ s ∈ {s : Finset (Fin 3 → ℝ) | s ∈ K.faces ∧ P s},
      convexHull ℝ (s : Set (Fin 3 → ℝ))) :=
  (hKf.subset fun s (hs : s ∈ {s : Finset (Fin 3 → ℝ) | s ∈ K.faces ∧ P s}) =>
    hs.1).isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)

/-- **Sheet selection.** A closed locally planar set `X` lying, on an open convex set `V`, in the
space of a finite complex `K` of dimension at most two is, on `V`, the space of a finite complex
`K'` spanned by triangles of `K`; in particular every vertex of `K'` is a vertex of `K`. -/
theorem exists_simplicialComplex_space_inter_eq (hKf : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {X V : Set (Fin 3 → ℝ)} (hX : IsLocallyPlanar X)
    (hXc : IsClosed X) (hV : IsOpen V) (hVc : Convex ℝ V) (hXK : X ∩ V ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K'.faces.Finite ∧
      K'.vertices ⊆ K.vertices ∧ K'.space ∩ V = X ∩ V := by
  classical
  set Sel := {τ : Finset (Fin 3 → ℝ) | τ ∈ K.faces ∧ τ.card = 3 ∧ (openPart K τ V ∩ X).Nonempty}
  have hSelf : Sel.Finite := hKf.subset fun τ h => h.1
  have hsel : ∀ τ ∈ Sel, convexHull ℝ (τ : Set (Fin 3 → ℝ)) ∩ V ⊆ X := fun τ h =>
    convexHull_inter_subset_of_openPart_subset h.1 hXc hV (h.2.2.mono inter_subset_left)
      (openPart_subset_of_inter_nonempty hKf hdim h.1 h.2.1 hX hXc hV hVc hXK h.2.2)
  -- every point of `X ∩ V` lies in a selected triangle
  have hcov : X ∩ V ⊆ ⋃ τ ∈ Sel, convexHull ℝ (τ : Set (Fin 3 → ℝ)) := by
    rintro x ⟨hxX, hxV⟩
    by_contra hx
    simp only [mem_iUnion, not_exists] at hx
    set G₀ := ⋃ s ∈ {s : Finset (Fin 3 → ℝ) | s ∈ K.faces ∧
      x ∉ convexHull ℝ (s : Set (Fin 3 → ℝ))}, convexHull ℝ (s : Set (Fin 3 → ℝ))
    have hG₀ : IsClosed G₀ := isClosed_biUnion_faces hKf _
    have hxG₀ : x ∉ G₀ := fun h => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 h
      exact hs.2 hxs
    have hmemG₀ : ∀ z ∉ G₀, ∀ s ∈ K.faces, z ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)) →
        x ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)) := fun z hz s hs hzs => by
      by_contra hxs
      exact hz (mem_iUnion₂.2 ⟨s, ⟨hs, hxs⟩, hzs⟩)
    set U := V ∩ G₀ᶜ
    have hU : IsOpen U := hV.inter hG₀.isOpen_compl
    -- near `x`, the set `X` lies in the edges through `x`
    have hXU : ∀ z ∈ X ∩ U, ∃ s ∈ K.faces, s.card ≤ 2 ∧ x ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)) ∧
        z ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)) := by
      rintro z ⟨hzX, hzV, hzG⟩
      by_contra hno
      push Not at hno
      obtain ⟨τ, hτ, hzτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hXK ⟨hzX, hzV⟩)
      have hxτ := hmemG₀ z hzG τ hτ hzτ
      have hτ3 : τ.card = 3 := by
        rcases (hdim τ hτ).lt_or_eq with h | h
        · exact absurd hzτ (hno τ hτ (by omega) hxτ)
        · exact h
      have hzU : z ∈ openPart K τ V := by
        refine ⟨⟨hzτ, hzV⟩, fun hF => ?_⟩
        obtain ⟨t, ⟨ht, hτt⟩, hzt⟩ := mem_iUnion₂.1 hF
        have hzi : z ∈ convexHull ℝ ((τ ∩ t : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
          rw [Finset.coe_inter]; exact K.inter_subset_convexHull hτ ht ⟨hzτ, hzt⟩
        have hne : (τ ∩ t).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hem] at hzi
          simp at hzi
        have hit : τ ∩ t ∈ K.faces := K.down_closed hτ Finset.inter_subset_left hne
        have hcard : (τ ∩ t).card ≤ 2 := by
          have := Finset.card_lt_card (s := τ ∩ t) (t := τ)
            ⟨Finset.inter_subset_left, fun h => hτt (h.trans Finset.inter_subset_right)⟩
          omega
        exact hno _ hit hcard (hmemG₀ z hzG _ hit hzi) hzi
      exact hx τ ⟨hτ, hτ3, z, hzU, hzX⟩ hxτ
    obtain ⟨y, ⟨hyX, hyU⟩, hyx⟩ := (hX.isLocallyPlanarAt hxX).exists_mem_ne hxX hU ⟨hxV, hxG₀⟩
    set G₁ := ⋃ s ∈ {s : Finset (Fin 3 → ℝ) | s ∈ K.faces ∧
      y ∉ convexHull ℝ (s : Set (Fin 3 → ℝ))}, convexHull ℝ (s : Set (Fin 3 → ℝ))
    have hG₁ : IsClosed G₁ := isClosed_biUnion_faces hKf _
    have hyG₁ : y ∉ G₁ := fun h => by
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 h
      exact hs.2 hys
    refine (hX.isLocallyPlanarAt hyX).false_of_subset_line hyX (hU.inter hG₁.isOpen_compl)
      ⟨hyU, hyG₁⟩ (sub_ne_zero.2 hyx) ?_
    rintro z ⟨hzX, hzU, hzG₁⟩
    obtain ⟨s, hs, hs2, hxs, hzs⟩ := hXU z ⟨hzX, hzU⟩
    have hys : y ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)) := by
      by_contra hys
      exact hzG₁ (mem_iUnion₂.2 ⟨s, ⟨hs, hys⟩, hzs⟩)
    exact exists_eq_add_smul_of_card_le_two hs2 hxs hys hzs (Ne.symm hyx)
  have : Finite Sel := hSelf.to_subtype
  refine ⟨Geometry.SimplicialComplex.ofSimplices (ι := Sel) (fun τ => τ.1)
    (fun τ => K.indep τ.2.1) (fun τ σ => K.inter_subset_convexHull τ.2.1 σ.2.1), ?_, ?_, ?_⟩
  · refine (Set.finite_iUnion fun τ : Sel => (τ.1).powerset.finite_toSet).subset ?_
    intro t ht
    obtain ⟨-, k, hk⟩ := Geometry.SimplicialComplex.mem_ofSimplices_faces.1 ht
    exact mem_iUnion.2 ⟨k, Finset.mem_coe.2 (Finset.mem_powerset.2 hk)⟩
  · rw [Geometry.SimplicialComplex.vertices_ofSimplices]
    intro v hv
    obtain ⟨τ, hvτ⟩ := mem_iUnion.1 hv
    exact K.down_closed τ.2.1 (Finset.singleton_subset_iff.2 hvτ) (Finset.singleton_nonempty v)
  · rw [Geometry.SimplicialComplex.space_ofSimplices]
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro x ⟨hx, hxV⟩
      obtain ⟨τ, hxτ⟩ := mem_iUnion.1 hx
      exact ⟨hsel τ.1 τ.2 ⟨hxτ, hxV⟩, hxV⟩
    · obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 (hcov hx)
      exact ⟨mem_iUnion.2 ⟨⟨τ, hτ⟩, hxτ⟩, hx.2⟩

end Select

end FCT.Geometry
