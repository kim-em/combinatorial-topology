module

public import FCT.Alexander.FlatMove
public import FCT.Alexander.LocalEdge

/-!
# Rim stacks and flat compressions for complexes that are surfaces only near a level

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (`FCT.Alexander.PetalWalled`). The flat move of
`FCT.Alexander.FlatMove` pushes a flat cap `E` off its level along a stack of level polygons
through the rim of `E` (`exists_rimStack`, `exists_flatCompression`). There the ambient complex is
the sphere complex `K₀`, a surface, with a single vertex `p ∉ E` near the level. For walled pieces
the ambient complex is a triangulation of the part of `|K₀|` off the box together with the wall,
which branches along the traces of `K₀` on the box and has several vertices at the level of the
cap. This file proves the rim stack and the flat compression under hypotheses that only see the
complex near the level, on the side where the piece leaves `E`:

* **The tube argument with a local inclusion** (`IsLevelFamily.subset_of_inter_nonempty_of_loc`,
  `IsLevelFamily.eventually_subset_of_loc`, `IsLevelFamily.exists_good_below_of_loc`): as
  `IsLevelFamily.exists_good_below_of_isClosed`, with invariance of domain replaced by its
  conclusion at the points of `S` off the caps in the levels of the family.
* **The edge condition from local planarity at the level**
  (`isSurfaceEdgeAt_of_isLocallyPlanarAt`): an edge crossing a level at whose points the space is
  locally planar lies in exactly two triangles (`IsLocallyPlanarAt.edge_faces` at the crossing
  point).
* **Faces away from a set** (`awaySetComplex`, `IsCrossCycle.awaySetComplex`): the faces missing a
  set `V` form a subcomplex, and a cross cycle whose edges miss `V` is one of its cross cycles.
* **Transport** (`IsLocallyPlanarAt.image_affineEquiv`).
* **Rim stacks** (**`exists_rimStack_of_local`**): the vertices of `K` near the level `c₀` of `E`
  lie at that level and off `E`, and `|K|` is locally planar at its points just above the level.
  Then the conclusion of `exists_rimStack` holds.
* **Flat compressions** (**`exists_flatCompression_of_local`**): the conclusion of
  `exists_flatCompression` at a general height under the same local hypotheses.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### The tube argument with a local inclusion -/

namespace IsLevelFamily

variable {T S : Set (Fin 3 → ℝ)} {P : ℝ → Set (Fin 3 → ℝ)} {u t : ℝ} {H : Finset ℝ}
  {C : Set (Fin 3 → ℝ)}

variable (hP : IsLevelFamily T P u t) (hSc : IsClosed S) (hCH : ∀ y ∈ C, heightZero y ∈ H)
  (hloc : ∀ y ∈ S, y ∉ C → y 0 ∈ Icc u t → ∃ O, IsOpen O ∧ y ∈ O ∧ T ∩ O ⊆ S)
include hP hSc hCH hloc

/-- **Off the cap heights, a level set is inside `S` or disjoint from it**, given that near every
point of `S` off the caps in the levels of the family, `T` lies in `S`. -/
theorem subset_of_inter_nonempty_of_loc {s : ℝ} (hs : s ∈ Icc u t) (hsH : s ∉ H)
    (hne : (P s ∩ S).Nonempty) : P s ⊆ S := by
  classical
  have hoff : ∀ y ∈ P s, y ∉ C := fun y hy hyC => hsH (hP.level s hs y hy ▸ hCH y hyC)
  have hopen : ∀ y, y ∈ P s → y ∈ S → ∃ O, IsOpen O ∧ y ∈ O ∧ T ∩ O ⊆ S :=
    fun y hy hyS => hloc y hyS (hoff y hy) (by rw [hP.level s hs y hy]; exact hs)
  choose! O hO hyO hOS using hopen
  by_contra hns
  obtain ⟨z, hzP, hzS⟩ := not_subset.1 hns
  obtain ⟨q, hqP, hqU, hqS⟩ := hP.isPreconnected s hs (⋃ y ∈ P s ∩ S, O y) Sᶜ
    (isOpen_biUnion fun y hy => hO y hy.1 hy.2) hSc.isOpen_compl
    (fun y hy => by
      by_cases hyS : y ∈ S
      · exact Or.inl (mem_biUnion ⟨hy, hyS⟩ (hyO y hy hyS))
      · exact Or.inr hyS)
    (by
      obtain ⟨y, hyP, hyS⟩ := hne
      exact ⟨y, hyP, mem_biUnion ⟨hyP, hyS⟩ (hyO y hyP hyS)⟩) ⟨z, hzP, hzS⟩
  obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 hqU
  exact hqS (hOS y hy.1 hy.2 ⟨hP.subset s hs hqP, hqy⟩)

/-- **The property spreads to nearby levels** through a point off the caps. -/
theorem eventually_subset_of_loc {s : ℝ} (hs : s ∈ Icc u t) (hPS : P s ⊆ S)
    {y : Fin 3 → ℝ} (hyP : y ∈ P s) (hyC : y ∉ C) :
    ∃ δ > 0, ∀ s' ∈ Icc u t, |s' - s| < δ → P s' ⊆ S := by
  classical
  have hyS := hPS hyP
  obtain ⟨O, hO, hyO, hOS⟩ := hloc y hyS hyC (by rw [hP.level s hs y hyP]; exact hs)
  obtain ⟨γ, hγc, hγs, hγP⟩ := hP.curve s hs y hyP
  have hev : ∀ᶠ s' in 𝓝 s, γ s' ∈ O :=
    hγc.continuousAt.preimage_mem_nhds (hγs ▸ hO.mem_nhds hyO)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ₂, hδ₂, hH⟩ := exists_pos_forall_le (H.filter (· ≠ s)) (fun h => |h - s|)
    fun h hh => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hh).2)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s' hs' hss => ?_⟩
  by_cases he : s' = s
  · rw [he]
    exact hPS
  have hs'H : s' ∉ H := fun hm => by
    have := hH s' (Finset.mem_filter.2 ⟨hm, he⟩)
    linarith [min_le_right δ₁ δ₂]
  refine hP.subset_of_inter_nonempty_of_loc hSc hCH hloc hs' hs'H ⟨γ s', hγP s' hs', ?_⟩
  refine hOS ⟨hP.subset s' hs' (hγP s' hs'), hball ?_⟩
  rw [Real.dist_eq]
  linarith [min_le_left δ₁ δ₂]

/-- **The good levels below a point of `S` off the caps**, with a local inclusion. -/
theorem exists_good_below_of_loc {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxP : x ∈ P (x 0))
    (hxH : x 0 ∉ H) (hx : x 0 ∈ Icc u t) :
    (∀ s ∈ Icc u (x 0), P s ⊆ S) ∨
      ∃ α ∈ Ioo u (x 0), (∀ s ∈ Icc α (x 0), P s ⊆ S) ∧ P α ⊆ C := by
  have hsub : Icc u (x 0) ⊆ Icc u t := fun s hs => ⟨hs.1, hs.2.trans hx.2⟩
  have hx0 : P (x 0) ⊆ S :=
    hP.subset_of_inter_nonempty_of_loc hSc hCH hloc hx hxH ⟨x, hxP, hxS⟩
  have hxC : x ∉ C := fun h => hxH (hCH x h)
  obtain h | ⟨α, hα, hall, hc⟩ := exists_end_below_of_good (g := fun s => P s ⊆ S)
    (c := fun s => P s ⊆ C) hx.1 hx0
    (fun s hs hg hc => by
      obtain ⟨y, hyP, hyC⟩ := not_subset.1 hc
      obtain ⟨δ, hδ, hδP⟩ :=
        hP.eventually_subset_of_loc hSc hCH hloc (hsub hs) hg hyP hyC
      exact ⟨δ, hδ, fun s' hs' hss => hδP s' (hsub hs') hss⟩)
    (fun s hs h => hP.subset_of_mem_closure hSc (A := Ioc s (x 0)) (hsub ⟨hs.1, hs.2.le⟩)
      (fun s' hs' => hsub ⟨hs.1.trans hs'.1.le, hs'.2⟩)
      ((closure_Ioc hs.2.ne).symm ▸ left_mem_Icc.2 hs.2.le) h)
  · exact Or.inl h
  · refine Or.inr ⟨α, ⟨hα.1, lt_of_le_of_ne hα.2 fun he => hxC (hc (he ▸ hxP))⟩, hall, hc⟩

end IsLevelFamily

/-! ### The edge condition from local planarity -/

section Edge

variable {m : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}

/-- **The edge condition at a level where the space is locally planar.** If `|K|` is locally
planar at its points of the level `r`, every edge crossing `r` lies in exactly two triangles and in
no other face but itself (`IsLocallyPlanarAt.edge_faces` at the crossing point). -/
theorem isSurfaceEdgeAt_of_isLocallyPlanarAt (hm : 1 < m) (hKf : K.faces.Finite)
    {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}
    (hK : ∀ x ∈ K.space, ℓ x = r → IsLocallyPlanarAt K.space x) : IsSurfaceEdgeAt K ℓ r := by
  intro u v huv he hcross
  have hne : ℓ u ≠ ℓ v := fun h => by
    rw [h] at hcross
    nlinarith [mul_self_nonneg (ℓ v - r)]
  have hμ : (r - ℓ u) / (ℓ v - ℓ u) ∈ Ioo (0 : ℝ) 1 := by
    rcases mul_neg_iff.1 hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
    · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hxint : crossPoint ℓ r u v ∈ intrinsicInterior ℝ
      (convexHull ℝ ((({u, v} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ))) := by
    rw [Finset.coe_pair, convexHull_pair, TauCeti.intrinsicInterior_segment huv,
      openSegment_eq_image_lineMap]
    exact ⟨_, hμ, rfl⟩
  have hxK : crossPoint ℓ r u v ∈ K.space :=
    Geometry.SimplicialComplex.convexHull_subset_space he (intrinsicInterior_subset hxint)
  exact (hK _ hxK (apply_crossPoint hne)).edge_faces hm hKf huv he hxint

end Edge

/-! ### Faces away from a set -/

section Away

variable {m : ℕ}

/-- The subcomplex of the faces of `K` missing the set `V`. -/
def awaySetComplex (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (V : Set (Fin m → ℝ)) :
    Geometry.SimplicialComplex ℝ (Fin m → ℝ) where
  faces := {s | s ∈ K.faces ∧ ∀ v ∈ s, v ∉ V}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hp⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun u hus hu =>
      ⟨K.down_closed hs hus hu, fun v hv => hp v (hus hv)⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {V : Set (Fin m → ℝ)}

theorem mem_awaySetComplex_faces {s : Finset (Fin m → ℝ)} :
    s ∈ (awaySetComplex K V).faces ↔ s ∈ K.faces ∧ ∀ v ∈ s, v ∉ V :=
  Iff.rfl

theorem mem_vertices_of_mem_awaySetComplex {v : Fin m → ℝ}
    (hv : v ∈ (awaySetComplex K V).vertices) : v ∈ K.vertices ∧ v ∉ V :=
  ⟨hv.1, hv.2 v (Finset.mem_singleton_self v)⟩

/-- **A cross cycle whose edges miss `V` is a cross cycle of the faces missing `V`**: the triangle
of two adjacent crossing edges is spanned by their ends. -/
theorem IsCrossCycle.awaySetComplex {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {a b : ℝ} {n : ℕ}
    {E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)} (hE : IsCrossCycle K ℓ a b n E) (hab : a ≤ b)
    (hp : ∀ i < n, (E i).1 ∉ V ∧ (E i).2 ∉ V) :
    IsCrossCycle (awaySetComplex K V) ℓ a b n E := by
  classical
  refine ⟨hE.three_le, fun i hi => ⟨⟨(hE.isCrossEdge i hi).1, ?_⟩,
    (hE.isCrossEdge i hi).2.1, (hE.isCrossEdge i hi).2.2⟩, hE.injOn, fun i hi => ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (hp i hi).1
    · exact (hp i hi).2
  obtain ⟨hne, T, hT, h3, h1, h2, h1', h2'⟩ := hE.adj i hi
  refine ⟨hne, T, ⟨hT, fun w hwT hwV => ?_⟩, h3, h1, h2, h1', h2'⟩
  have hj := cycSucc_lt (n := n) (i := i) hE.ne_zero
  have hq := hE.isCrossEdge i hi
  have hq' := hE.isCrossEdge _ hj
  set q := E i
  set q' := E (cycSucc n i)
  have hq12 : q.1 ≠ q.2 := fun h => by
    have := hq.2.1; have := hq.2.2; rw [h] at *; linarith
  have hq1w : q.1 ≠ w := fun h => (hp i hi).1 (h ▸ hwV)
  have hq2w : q.2 ≠ w := fun h => (hp i hi).2 (h ▸ hwV)
  have hsub : ({q.1, q.2, w} : Finset (Fin m → ℝ)) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact hwT
  have hcard : ({q.1, q.2, w} : Finset (Fin m → ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hq2w]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hq12, hq1w⟩
  have hTe : ({q.1, q.2, w} : Finset (Fin m → ℝ)) = T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [h3, hcard])
  rw [← hTe] at h1' h2'
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
  have e1 : q'.1 = q.1 := by
    rcases h1' with h | h | h
    · exact h
    · have := hq'.2.1; have := hq.2.2; rw [h] at *; linarith
    · exact absurd (h ▸ hwV) (hp _ hj).1
  have e2 : q'.2 = q.2 := by
    rcases h2' with h | h | h
    · have := hq'.2.2; have := hq.2.1; rw [h] at *; linarith
    · exact h
    · exact absurd (h ▸ hwV) (hp _ hj).2
  exact hne (Prod.ext e1.symm e2.symm)

end Away

/-! ### Transport of local planarity -/

/-- **Local planarity is invariant under affine equivalences.** -/
theorem IsLocallyPlanarAt.image_affineEquiv {T : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (h : IsLocallyPlanarAt T x) (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) :
    IsLocallyPlanarAt (e '' T) (e x) := by
  obtain ⟨W, hW, hxW, χ, ψ, hχ, hψ, hV, hψχ⟩ := h
  have himg : e '' T ∩ e '' W = e '' (T ∩ W) := (image_inter e.injective).symm
  have hχimg : (χ ∘ e.symm) '' (e '' T ∩ e '' W) = χ '' (T ∩ W) := by
    rw [himg, image_image]
    simp
  refine ⟨e '' W, e.toHomeomorph.isOpenMap W hW, mem_image_of_mem e hxW, χ ∘ e.symm, e ∘ ψ,
    ?_, ?_, ?_, ?_⟩
  · rw [himg]
    refine hχ.comp e.symm.continuous.continuousOn ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz
  · rw [hχimg]
    exact e.continuous.comp_continuousOn hψ
  · rw [hχimg]
    exact hV
  · rw [himg]
    rintro _ ⟨z, hz, rfl⟩
    simp [hψχ z hz]

/-! ### Rim stacks -/

section RimStack

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- **The stack along the rim of a flat cap, for a complex that is a surface just above the
level** (first coordinate as height). As `exists_rimStack`, with the single vertex `p ∉ E`
replaced by any vertices at the level `c₀` of `E` off `E` (the other vertices of `K` have heights
off `[a, b]`), and the local planarity of `|K|` required only at its points with heights in
`(c₀, b)`. Let `E ⊆ S` be a PL disk in the level `c₀` which `S` leaves upwards, with
`S ⊆ |K| ∪ C` (`C` closed at the heights `H`), and the slice of `S` at the level in `E ∪ R`
(`R` closed, disjoint from `E`). Then for every `ε > 0` there is a planar stack over `[c₀, x₁]`,
`x₁ < c₀ + ε`, simple at every level, whose side lies in `S` and whose bottom polygon lies in `E`.

The proof is that of `exists_rimStack`. The edge condition above the level comes from
`isSurfaceEdgeAt_of_isLocallyPlanarAt`, invariance of domain from
`IsLocallyPlanarAt.exists_open_inter_subset`, and the cross cycle misses the vertices at the level
because the bottom polygon lies in `E`; so it is a cross cycle of the faces away from the level
(`IsCrossCycle.awaySetComplex`) over a slab around the level. -/
theorem exists_rimStack_of_local (hKf : K.faces.Finite) {c₀ a b : ℝ} (hac : a < c₀)
    (hcb : c₀ < b) {S C R E : Set (Fin 3 → ℝ)} {H : Finset ℝ}
    (hv : ∀ v ∈ K.vertices, v 0 ∈ Icc a b → v 0 = c₀ ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, x 0 ∈ Ioo c₀ b → IsLocallyPlanarAt K.space x)
    (hSl : IsLocallyPlanar S) (hSc : IsClosed S) (hC : IsClosed C) (hCH : ∀ y ∈ C, y 0 ∈ H)
    (hcov : S ⊆ K.space ∪ C) (Ψ : PLHomeo E (closedDisk 2)) (hES : E ⊆ S)
    (hEl : ∀ x ∈ E, x 0 = c₀)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ S → x ∉ E → c₀ < x 0) (hR : IsClosed R)
    (hER : Disjoint E R) (hSR : ∀ x ∈ S, x 0 = c₀ → x ∈ E ∨ x ∈ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (q w : ℕ → Fin 2 → ℝ) (x₁ : ℝ), c₀ < x₁ ∧ x₁ < c₀ + ε ∧ IsStackPlanar m q w ∧
      (∀ t ∈ Icc c₀ x₁, IsSimplePolygon (stackPolygon m q w t)) ∧
      stackSide m q w c₀ x₁ ⊆ S ∧ stackLevel m q w c₀ ⊆ E := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_crossStackDir_bound hKf
  set M := max M₀ 0 with hMdef
  have hM : ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, ‖Fin.tail (crossDir heightZero (u, v))‖ ≤ M :=
    fun u hu v hv' => (hM₀ u hu v hv').trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  -- no cap height just above the level
  obtain ⟨g, hg, hgH⟩ : ∃ g > 0, ∀ h ∈ H, h ∉ Ioo c₀ (c₀ + g) := by
    obtain ⟨δ, hδ, hH⟩ := exists_pos_forall_le (H.filter (c₀ < ·)) (fun h => h - c₀)
      fun h hh => sub_pos.2 (Finset.mem_filter.1 hh).2
    refine ⟨δ, hδ, fun h hh hI => ?_⟩
    have := hH h (Finset.mem_filter.2 ⟨hh, hI.1⟩)
    linarith [hI.2]
  -- a rim point and a nearby point of `S` off `E`
  obtain ⟨y, hyR⟩ := chartRim_nonempty Ψ
  have hyE : y ∈ E := chartRim_subset Ψ hyR
  have hyR' : y ∉ R := Set.disjoint_left.1 hER hyE
  obtain ⟨ρ, hρ, hρR⟩ := Metric.isOpen_iff.1 hR.isOpen_compl y hyR'
  obtain ⟨r₁, hr₁, hside'⟩ := Metric.eventually_nhds_iff.1 (hside y hyE)
  set r := min (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)) / 2 with hrdef
  have h2M : 0 < 2 + M := by linarith
  have hr : 0 < r := by
    rw [hrdef]
    have : 0 < ρ / (2 + M) := div_pos hρ h2M
    have : 0 < b - c₀ := by linarith
    positivity
  have hr₁' : r < r₁ := by
    rw [hrdef]; linarith [min_le_left (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
      min_le_left r₁ (ρ / (2 + M)), hr]
  have hrρ : r * (2 + M) < ρ := by
    have h1 : r < ρ / (2 + M) := by
      rw [hrdef]; linarith [min_le_left (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
        min_le_right r₁ (ρ / (2 + M)), hr]
    rwa [lt_div_iff₀ h2M] at h1
  have hrε : r < ε := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
      min_le_left (min ε g) (b - c₀), min_le_left ε g, hr]
  have hrg : r < g := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
      min_le_left (min ε g) (b - c₀), min_le_right ε g, hr]
  have hrb : r < b - c₀ := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - c₀)),
      min_le_right (min ε g) (b - c₀), hr]
  have hcl : y ∈ closure (S \ E) :=
    chartRim_subset_closure_sdiff (ℓ := heightZero) heightZero_ne_zero hSl Ψ hEl hES hyR
  obtain ⟨x, ⟨hxS, hxE⟩, hxy⟩ := Metric.mem_closure_iff.1 hcl r hr
  rw [dist_comm] at hxy
  have hx0 : c₀ < x 0 := hside' (hxy.trans hr₁') hxS hxE
  have hx0' : x 0 - c₀ < r := by
    have h1 : dist (x 0) (y 0) ≤ dist x y := dist_le_pi_dist x y 0
    rw [Real.dist_eq, hEl y hyE] at h1
    linarith [le_abs_self (x 0 - c₀)]
  have hxH : x 0 ∉ H := fun h => hgH _ h ⟨hx0, by linarith⟩
  have hxC : x ∉ C := fun h => hxH (hCH x h)
  have hxK : x ∈ K.space := (hcov hxS).resolve_right hxC
  have hxb : x 0 < b := by linarith
  -- no vertex in the slabs above the level
  have hvs : ∀ s, c₀ < s → ∀ v ∈ K.vertices, heightZero v ∉ Icc s (x 0) := by
    intro s hs v hvK hvI
    rw [heightZero_apply] at hvI
    have := (hv v hvK ⟨by linarith [hvI.1], by linarith [hvI.2]⟩).1
    linarith [hvI.1]
  set s₀ := (c₀ + x 0) / 2 with hs₀def
  have hs₀ : c₀ < s₀ := by rw [hs₀def]; linarith
  have hs₀x : s₀ < x 0 := by rw [hs₀def]; linarith
  have hedge : ∀ t ∈ Icc s₀ (x 0), IsSurfaceEdgeAt K heightZero t := fun t ht =>
    isSurfaceEdgeAt_of_isLocallyPlanarAt (by norm_num) hKf fun z hz hzt => by
      have hz0 : z 0 = t := hzt
      exact hKl z hz ⟨by rw [hz0]; linarith [ht.1], by rw [hz0]; linarith [ht.2]⟩
  obtain ⟨m, Ec, hEc, hcomp⟩ := connectedComponentIn_slab_eq_crossSide_of_edge (ℓ := heightZero)
    hKf hedge (hvs s₀ hs₀) hs₀x.le hxK
    (show heightZero x ∈ Icc s₀ (x 0) from ⟨hs₀x.le, le_rfl⟩)
  have hxCs : x ∈ crossSide heightZero m Ec s₀ (x 0) := by
    rw [← hcomp]
    exact mem_connectedComponentIn ⟨hxK, ⟨hs₀x.le, le_rfl⟩⟩
  -- every crossing edge starts at the level or below the slab, and ends above it
  have hvert : ∀ i < m, (Ec i).1 ∈ K.vertices ∧ (Ec i).2 ∈ K.vertices := fun i hi =>
    ⟨K.down_closed (hEc.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (by simp),
     K.down_closed (hEc.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by simp)⟩
  have hlow : ∀ i < m, (Ec i).1 0 = c₀ ∨ (Ec i).1 0 < a := by
    intro i hi
    by_cases h : (Ec i).1 0 < a
    · exact Or.inr h
    refine Or.inl (hv _ (hvert i hi).1 ⟨le_of_not_gt h, ?_⟩).1
    have h1 := (hEc.isCrossEdge i hi).2.1
    rw [heightZero_apply] at h1
    linarith
  have hhigh : ∀ i < m, b < (Ec i).2 0 := by
    intro i hi
    have h1 := (hEc.isCrossEdge i hi).2.2
    rw [heightZero_apply] at h1
    by_contra h
    have := (hv _ (hvert i hi).2 ⟨by linarith, le_of_not_gt h⟩).1
    linarith
  have hcyc : ∀ s ∈ Ioc c₀ (x 0), IsCrossCycle K heightZero s (x 0) m Ec := fun s hs =>
    hEc.of_apply_lt (fun i hi => by
      rcases hlow i hi with h | h
      · rw [heightZero_apply, h]; exact hs.1
      · rw [heightZero_apply]; linarith [hs.1]) fun i hi => (hEc.isCrossEdge i hi).2.2
  set qq := crossStackBase Ec
  set ww := crossStackDir Ec
  have hm : m ≠ 0 := hEc.ne_zero
  have hxP : x ∈ stackLevel m qq ww (x 0) := by
    rw [hEc.crossSide_eq_stackSide (hvs s₀ hs₀)] at hxCs
    exact mem_stackLevel_of_mem_stackSide hxCs
  have hsideK : ∀ s ∈ Ioc c₀ (x 0), stackSide m qq ww s (x 0) ⊆ K.space := by
    intro s hs
    rw [← (hcyc s hs).crossSide_eq_stackSide (hvs s hs.1)]
    intro z hz
    exact ((hcyc s hs).polygonSet_subset (hvs s hs.1) hz.1 hz.2).1
  -- invariance of domain just above the level
  have hloc : ∀ s ∈ Ioc c₀ (x 0), ∀ z ∈ S, z ∉ C → z 0 ∈ Icc s (x 0) →
      ∃ O, IsOpen O ∧ z ∈ O ∧ K.space ∩ O ⊆ S := by
    intro s hs z hzS hzC hz
    have hzK : z ∈ K.space := (hcov hzS).resolve_right hzC
    exact (hSl.isLocallyPlanarAt hzS).exists_open_inter_subset
      (hKl z hzK ⟨by linarith [hs.1, hz.1], by linarith [hz.2]⟩) hzS hC.isOpen_compl hzC
      fun w hw => (hcov hw.1).resolve_right hw.2
  -- the levels above the level lie in `S`: no cap height in between
  have hgood : ∀ s ∈ Ioc c₀ (x 0), stackLevel m qq ww s ⊆ S := by
    intro s hs
    have hP := (IsLevelFamily.stackLevel (u := s) (t := x 0) (p := qq) (w := ww) hm).mono_set
      (hsideK s hs)
    rcases hP.exists_good_below_of_loc hSc hCH (hloc s hs) hxS hxP hxH
        ⟨hs.2, le_rfl⟩ with hall | ⟨α, hα, -, hαC⟩
    · exact hall s ⟨le_rfl, hs.2⟩
    · exfalso
      obtain ⟨z, hz⟩ := stackLevel_nonempty hm (p := qq) (w := ww) α
      have h1 := hCH z (hαC hz)
      rw [apply_zero_of_mem_stackLevel hz] at h1
      exact hgH α h1 ⟨by linarith [hα.1, hs.1], by linarith [hα.2]⟩
  have hbot : stackLevel m qq ww c₀ ⊆ S :=
    (IsLevelFamily.stackLevel (u := c₀) (t := x 0) (p := qq) (w := ww) hm).subset_of_mem_closure
      hSc ⟨le_rfl, hx0.le⟩ (A := Ioc c₀ (x 0)) (fun s hs => ⟨hs.1.le, hs.2⟩)
      (by rw [closure_Ioc hx0.ne]; exact left_mem_Icc.2 hx0.le) hgood
  -- the bottom polygon comes close to `y`, so it lies in `E`
  have hww : ∀ i < m, ‖ww i‖ ≤ M := fun i hi => hM _ (hvert i hi).1 _ (hvert i hi).2
  obtain ⟨y', hy'P, hy'⟩ := exists_mem_stackLevel_norm_sub_le hm hww hxP (t := c₀)
  have hy'R : y' ∉ R := by
    refine hρR ?_
    rw [Metric.mem_ball]
    have h1 : dist y' y ≤ dist y' x + dist x y := dist_triangle _ _ _
    rw [dist_eq_norm y' x] at h1
    have h2 : |c₀ - x 0| = x 0 - c₀ := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    rw [h2] at hy'
    have h3 : (x 0 - c₀) * (1 + M) ≤ r * (1 + M) :=
      mul_le_mul_of_nonneg_right hx0'.le (by linarith)
    have h4 : r * (2 + M) = r * (1 + M) + r := by ring
    linarith
  have hy'E : y' ∈ E :=
    (hSR y' (hbot hy'P) (apply_zero_of_mem_stackLevel hy'P)).resolve_right hy'R
  have hEc' : IsClosed E := (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  have hbotE : stackLevel m qq ww c₀ ⊆ E := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_stackLevel (n := m) (p := qq) (w := ww) c₀) E R hEc' hR
        (fun z hz => hSR z (hbot hz) (apply_zero_of_mem_stackLevel hz))
        (by rw [hER.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h hy'P) hy'R
  -- so no crossing edge starts at the level
  have hnp : ∀ i < m, (Ec i).1 0 < a := by
    intro i hi
    rcases hlow i hi with hip | hip
    · exfalso
      apply (hv _ (hvert i hi).1 ⟨by linarith, by linarith⟩).2
      apply hbotE
      refine mem_prism.2 ⟨mem_singleton_iff.2 hip, ?_⟩
      have hvx : stackVertex qq ww c₀ i = Fin.tail (Ec i).1 := by
        rw [stackVertex_crossStack, crossPoint_eq]
        simp [hip]
      rw [← hvx]
      exact mem_polygonSet_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    · exact hip
  -- the cross cycle of the faces away from the level over a slab around the level
  set V : Set (Fin 3 → ℝ) := {v | v 0 = c₀} with hV
  set a₂ := (a + c₀) / 2 with ha₂
  have ha₂p : a₂ < c₀ := by rw [ha₂]; linarith
  have haa₂ : a < a₂ := by rw [ha₂]; linarith
  have hE' : IsCrossCycle (awaySetComplex K V) heightZero a₂ (x 0) m Ec :=
    (hEc.of_apply_lt (a' := a₂) (b' := x 0) (fun i hi => by
        rw [heightZero_apply]; linarith [hnp i hi])
      fun i hi => (hEc.isCrossEdge i hi).2.2).awaySetComplex (by linarith) fun i hi =>
        ⟨fun h => by
          have h' : (Ec i).1 0 = c₀ := h
          linarith [hnp i hi],
         fun h => by
          have h' : (Ec i).2 0 = c₀ := h
          linarith [hhigh i hi]⟩
  have hva : ∀ v ∈ (awaySetComplex K V).vertices, heightZero v ∉ Icc a₂ (x 0) := by
    intro v hv' hI
    obtain ⟨hvK, hvV⟩ := mem_vertices_of_mem_awaySetComplex hv'
    rw [heightZero_apply] at hI
    exact hvV (hv v hvK ⟨by linarith [hI.1], by linarith [hI.2]⟩).1
  refine ⟨m, qq, ww, x 0, hx0, by linarith, hE'.isStackPlanar (by linarith),
    fun t ht => hE'.isSimplePolygon_stack hva ⟨by linarith [ht.1], ht.2⟩, fun z hz => ?_, hbotE⟩
  have hzP : z ∈ stackLevel m qq ww (z 0) := mem_stackLevel_of_mem_stackSide hz
  rcases eq_or_lt_of_le hz.1.1 with h | h
  · rw [← h] at hzP
    exact hbot hzP
  · exact hgood (z 0) ⟨h, hz.1.2⟩ hzP

end RimStack

/-! ### Flat compressions at a general height -/

/-- **The flat compression at a flat cap, for a complex that is a surface just above the level**
(general height `ℓ'`). As `exists_flatCompression`, with the hypotheses on the sphere complex
replaced by local ones on any finite complex `K₀`: its vertices with heights in `[a', b']` lie at
the level `c` of `E` and off `E`, and `|K₀|` is locally planar at its points with heights in
`(c, b')`. In coordinates this is `exists_rimStack_of_local` followed by
`exists_flatCompression_zero`. -/
theorem exists_flatCompression_of_local {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ' : ℓ' ≠ 0) {c a' b' : ℝ}
    (hac : a' < c) (hcb : c < b') {S C R E : Set (Fin 3 → ℝ)}
    (hv : ∀ v ∈ K₀.vertices, ℓ' v ∈ Icc a' b' → ℓ' v = c ∧ v ∉ E)
    (hKl : ∀ x ∈ K₀.space, ℓ' x ∈ Ioo c b' → IsLocallyPlanarAt K₀.space x)
    {H : Finset ℝ} (φ : PLHomeo S (diskBoundary 3)) (hC : IsClosed C)
    (hCH : ∀ y ∈ C, ℓ' y ∈ H) (hcov : S ⊆ K₀.space ∪ C) (Ψ : PLHomeo E (closedDisk 2))
    (hES : E ⊆ S) (hEl : E ⊆ {x | ℓ' x = c})
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ S → x ∉ E → c < ℓ' x) (hR : IsClosed R)
    (hER : Disjoint E R) (hSR : ∀ x ∈ S, ℓ' x = c → x ∈ E ∨ x ∈ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧ ∃ (E' : Set (Fin 3 → ℝ)) (Ψ' : PLHomeo E' (closedDisk 2)),
      E' ⊆ {x | ℓ' x = c + τ} ∧ E' ∩ S = chartRim Ψ' ∧
      ∀ D₁ D₂ : Set (Fin 3 → ℝ), D₁ ∪ D₂ = S → D₁ ∩ D₂ = chartRim Ψ' → IsClosed D₁ →
        IsClosed D₂ → E ⊆ D₁ → Nonempty (PLHomeo (D₁ ∪ E') (diskBoundary 3)) →
        (∀ x ∈ D₁, ℓ' x = c → x ∈ E) ∧ ∃ B, IsPLBallFilling 3 (D₁ ∪ E') B := by
  classical
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ' hℓ'
  set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) := A.toContinuousAffineEquiv
  have he : ∀ x, e x 0 = ℓ' x := fun x => hA x
  have hes : ∀ x, ℓ' (e.symm x) = x 0 := fun x => by rw [← he, e.apply_symm_apply]
  set K := K₀.map e e.injective.injOn fun _ _ => ⟨e.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hKs : K.space = e '' K₀.space := Geometry.SimplicialComplex.space_map
  have hKv : K.vertices = e '' K₀.vertices := Geometry.SimplicialComplex.vertices_map
  have hKl₀ : ∀ x ∈ K.space, x 0 ∈ Ioo c b' → IsLocallyPlanarAt K.space x := by
    rw [hKs]
    rintro _ ⟨x, hx, rfl⟩ hx0
    rw [he] at hx0
    exact (hKl x hx hx0).image_affineEquiv e
  obtain ⟨φ₀⟩ := (nonempty_plHomeo_image_iff e (S := S)).2 ⟨φ⟩
  have hSl : IsLocallyPlanar (e '' S) := isLocallyPlanar_of_homeomorph_diskBoundary φ₀.homeo
  have hSc : IsClosed (e '' S) := (φ.isPolyhedralSet_of_diskBoundary.2.image e.continuous).isClosed
  have hv₀ : ∀ v ∈ K.vertices, v 0 ∈ Icc a' b' → v 0 = c ∧ v ∉ e '' E := by
    rw [hKv]
    rintro _ ⟨v, hv', rfl⟩ hvI
    rw [he] at hvI ⊢
    exact ⟨(hv v hv' hvI).1, fun h => (hv v hv' hvI).2 (e.injective.mem_set_image.1 h)⟩
  have hC₀ : IsClosed (e '' C) := e.toHomeomorph.isClosedMap C hC
  have hCH₀ : ∀ y ∈ e '' C, y 0 ∈ H := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he]
    exact hCH y hy
  have hcov₀ : e '' S ⊆ K.space ∪ e '' C := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hcov hy with h | h
    · exact Or.inl (hKs ▸ mem_image_of_mem e h)
    · exact Or.inr (mem_image_of_mem e h)
  set Ψ₀ := (PLHomeo.ofContinuousAffineEquiv e E).symm.trans Ψ
  have hE₀S : e '' E ⊆ e '' S := image_mono hES
  have hE₀l : ∀ x ∈ e '' E, x 0 = c := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he]
    exact hEl hy
  have hside₀ : ∀ y ∈ e '' E, ∀ᶠ x in 𝓝 y, x ∈ e '' S → x ∉ e '' E → c < x 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have := e.symm.continuous.tendsto (e y)
      rwa [e.symm_apply_apply] at this
    filter_upwards [ht.eventually (hside y hy)] with x hx hxS hxE
    have hxS' : e.symm x ∈ S := by
      obtain ⟨z, hz, rfl⟩ := hxS
      rwa [e.symm_apply_apply]
    have hxE' : e.symm x ∉ E := fun h => hxE ⟨e.symm x, h, e.apply_symm_apply x⟩
    have := hx hxS' hxE'
    rwa [hes] at this
  have hR₀ : IsClosed (e '' R) := e.toHomeomorph.isClosedMap R hR
  have hER₀ : Disjoint (e '' E) (e '' R) := (Set.disjoint_image_iff e.injective).2 hER
  have hSR₀ : ∀ x ∈ e '' S, x 0 = c → x ∈ e '' E ∨ x ∈ e '' R := by
    rintro _ ⟨y, hy, rfl⟩ hy0
    rw [he] at hy0
    rcases hSR y hy hy0 with h | h
    · exact Or.inl (mem_image_of_mem e h)
    · exact Or.inr (mem_image_of_mem e h)
  obtain ⟨m, q, w, x₁, hx₁, -, hpl, hsimple, hsideS, hbot⟩ := exists_rimStack_of_local hKf hac hcb
    hv₀ hKl₀ hSl hSc hC₀ hCH₀ hcov₀ Ψ₀ hE₀S hE₀l hside₀ hR₀ hER₀ hSR₀ one_pos
  obtain ⟨τ, hτ, hτε, E₀', Ψ₀', hE₀'l, hE₀'S, hD⟩ :=
    exists_flatCompression_zero φ₀ Ψ₀ hE₀S hE₀l hx₁ hpl hsimple hsideS hbot hε
  -- back to the original coordinates
  set Ψ' := (PLHomeo.ofContinuousAffineEquiv e.symm E₀').symm.trans Ψ₀'
  have hrim : chartRim Ψ' = e.symm '' chartRim Ψ₀' := chartRim_ofContinuousAffineEquiv_trans _ _
  have hsymm : ∀ X : Set (Fin 3 → ℝ), e.symm '' (e '' X) = X := fun X => by
    rw [image_image]
    simp
  have hsymm' : ∀ X : Set (Fin 3 → ℝ), e '' (e.symm '' X) = X := fun X => by
    rw [image_image]
    simp
  refine ⟨τ, hτ, hτε, e.symm '' E₀', Ψ', ?_, ?_, fun D₁ D₂ hU hI hD₁ hD₂ hED₁ hsph => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    show ℓ' (e.symm y) = c + τ
    rw [hes, hE₀'l y hy]
  · rw [hrim, ← hE₀'S, image_inter e.symm.injective, hsymm]
  · have hU₀ : e '' D₁ ∪ e '' D₂ = e '' S := by rw [← image_union, hU]
    have hI₀ : e '' D₁ ∩ e '' D₂ = chartRim Ψ₀' := by
      rw [← image_inter e.injective, hI, hrim, hsymm']
    have hsph₀ : Nonempty (PLHomeo (e '' D₁ ∪ E₀') (diskBoundary 3)) := by
      have := (nonempty_plHomeo_image_iff e (S := D₁ ∪ e.symm '' E₀')).2 hsph
      rwa [image_union, hsymm'] at this
    obtain ⟨hlev, B₀, hB₀⟩ := hD (e '' D₁) (e '' D₂) hU₀ hI₀ (e.toHomeomorph.isClosedMap _ hD₁)
      (e.toHomeomorph.isClosedMap _ hD₂) (image_mono hED₁) hsph₀
    refine ⟨fun x hx hx0 => ?_, e.symm '' B₀, ?_⟩
    · have := hlev (e x) (mem_image_of_mem e hx) (by rw [he]; exact hx0)
      exact e.injective.mem_set_image.1 this
    · have := hB₀.image e.symm
      rwa [image_union, hsymm] at this

end FCT.Geometry
