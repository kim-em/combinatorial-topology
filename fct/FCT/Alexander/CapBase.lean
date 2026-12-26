module

public import FCT.Alexander.SlabStack
public import FCT.Alexander.HeightInduction

/-!
# The vertex-free base case with caps

Part of the base case of the height induction of the native Alexander theorem (PLAN §5.2 W3,
step 10; Hatcher, *Notes on Basic 3-Manifold Topology*, Lemma 1.2). The pieces of measure zero of
the height induction are PL spheres `S` in an open slab `a < ℓ < b` made of pieces of the
triangulated sphere `K₀.space` and of horizontal caps. The caps come in clusters at several nearby
heights. Here they are recorded as a **cap family** (`IsCapFamily`): finitely many pairwise
disjoint planar PL disks of `S`, each in a level `{ℓ = h}` with `h` in a finite set `H`, with
`S ⊆ K₀.space ∪ ⋃ caps`. The main result is the **vertex-free case**: if no vertex of `K₀` has its
height in `(a, b)`, then `S` bounds a PL ball (`exists_isPLBallFilling_of_vertexFree`), whatever the
number of cap heights.

The proof finds one *long tube* of `S` and shows that it, with two caps, is all of `S`:

* **Invariance of domain for locally planar sets** (`IsLocallyPlanar.exists_isOpen_inter_subset`):
  if a relatively open part of a locally planar set `S` lies in a locally planar `T`, then near each
  of its points `T` lies in `S`. Hence a closed nonempty locally planar subset of a connected locally
  planar set is all of it (`IsLocallyPlanar.eq_of_subset`), and a PL sphere is not planar.
* A point `x` of `S` off the cap heights lies in `K₀.space`; its component in a vertex-free slab of
  `K₀` is a planar stack (15a, `exists_stack_of_slab`) with level polygons `P s`. The polygons
  contained in `S` form an interval of levels `[α, β]` around the height of `x`: off the cap
  heights `P s` is either inside `S` or disjoint from it, and the property spreads to nearby levels
  through any point of `P s` off the caps. At the ends, `P α` and `P β` lie in caps, hence each in
  one cap disk, and the planar fillings of the end polygons lie in those disks
  (`IsPLBallFilling.subset_of_subset_chart`).
* The component over `[α, β]`, capped by those fillings, bounds a PL ball (15a,
  `exists_isPLBallFilling_slab`), and it lies in `S`, so it is `S`.

A general height is reduced to the first coordinate by a linear change of coordinates
(`exists_continuousLinearEquiv_apply_zero`) and the image complex (Tau Ceti
`SimplicialComplex.map`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology Metric

namespace FCT.Geometry

/-! ### Invariance of domain for locally planar sets -/

section LocallyPlanar

variable {E : Type*} [TopologicalSpace E]

/-- **Invariance of domain for locally planar sets.** If a relatively open part `S ∩ O` of a
locally planar set `S` lies in a locally planar set `T`, then near every point of `S ∩ O` the set
`T` lies in `S`. -/
theorem IsLocallyPlanar.exists_isOpen_inter_subset {S T : Set E} (hS : IsLocallyPlanar S)
    (hT : IsLocallyPlanar T) {O : Set E} (hO : IsOpen O) (hST : S ∩ O ⊆ T) {x : E}
    (hx : x ∈ S ∩ O) : ∃ O' : Set E, IsOpen O' ∧ x ∈ O' ∧ T ∩ O' ⊆ S := by
  obtain ⟨WS, -, hxWS, χS, ψS, -, hψS, hVS, hψχS⟩ := hS x hx.1
  have hxT : x ∈ T := hST hx
  obtain ⟨WT, hWT, hxWT, χT, ψT, hχT, -, -, hψχT⟩ := hT x hxT
  set A := χS '' (S ∩ WS) ∩ ψS ⁻¹' (O ∩ WT)
  have hAo : IsOpen A := hψS.isOpen_inter_preimage hVS (hO.inter hWT)
  have hψA : ∀ z ∈ A, ψS z ∈ S ∩ WS ∧ ψS z ∈ O ∩ WT ∧ χS (ψS z) = z := by
    rintro z ⟨⟨y, hy, rfl⟩, hz⟩
    rw [mem_preimage, hψχS y hy] at hz
    rw [hψχS y hy]
    exact ⟨hy, hz, rfl⟩
  have hψT : ∀ z ∈ A, ψS z ∈ T ∩ WT := fun z hz => by
    obtain ⟨h1, h2, -⟩ := hψA z hz
    exact ⟨hST ⟨h1.1, h2.1⟩, h2.2⟩
  have hcont : ContinuousOn (χT ∘ ψS) A :=
    hχT.comp (hψS.mono inter_subset_left) fun z hz => hψT z hz
  have hinj : InjOn (χT ∘ ψS) A := by
    intro z₁ hz₁ z₂ hz₂ h
    have e1 := hψχT _ (hψT z₁ hz₁)
    have e2 := hψχT _ (hψT z₂ hz₂)
    have : ψS z₁ = ψS z₂ := by
      rw [← e1, ← e2]
      exact congrArg ψT h
    rw [← (hψA z₁ hz₁).2.2, ← (hψA z₂ hz₂).2.2, this]
  have hFo := hAo.image_of_continuousOn_of_injOn (E := Fin 2 → ℝ) (F := Fin 2 → ℝ) hcont hinj rfl
  obtain ⟨u, hu, hueq⟩ := continuousOn_iff'.1 hχT _ hFo
  have hxA : χS x ∈ A := by
    refine ⟨⟨x, ⟨hx.1, hxWS⟩, rfl⟩, ?_⟩
    rw [mem_preimage, hψχS x ⟨hx.1, hxWS⟩]
    exact ⟨hx.2, hxWT⟩
  refine ⟨u ∩ WT, hu.inter hWT, ⟨?_, hxWT⟩, ?_⟩
  · have : x ∈ χT ⁻¹' ((χT ∘ ψS) '' A) ∩ (T ∩ WT) :=
      ⟨⟨χS x, hxA, by simp [hψχS x ⟨hx.1, hxWS⟩]⟩, hxT, hxWT⟩
    rw [hueq] at this
    exact this.1
  · rintro y ⟨hyT, hyu, hyW⟩
    have : y ∈ u ∩ (T ∩ WT) := ⟨hyu, hyT, hyW⟩
    rw [← hueq] at this
    obtain ⟨⟨z, hz, hzy⟩, -⟩ := this
    have e1 := hψχT _ (hψT z hz)
    have e2 := hψχT y ⟨hyT, hyW⟩
    have : ψS z = y := by
      rw [← e1, ← e2]
      exact congrArg ψT hzy
    rw [← this]
    exact (hψA z hz).1.1

/-- **A closed nonempty locally planar subset of a connected locally planar set is all of it.** -/
theorem IsLocallyPlanar.eq_of_subset {S T : Set E} (hS : IsLocallyPlanar S)
    (hT : IsLocallyPlanar T) (hST : S ⊆ T) (hSc : IsClosed S) (hTp : IsPreconnected T)
    (hSn : S.Nonempty) : S = T := by
  refine Subset.antisymm hST fun y hyT => ?_
  by_contra hyS
  choose! O hO hxO hOS using fun x (hx : x ∈ S) =>
    hS.exists_isOpen_inter_subset hT isOpen_univ (fun z hz => hST hz.1) ⟨hx, mem_univ x⟩
  obtain ⟨x, hx⟩ := hSn
  obtain ⟨z, hzT, hzU, hzS⟩ := hTp (⋃ x ∈ S, O x) Sᶜ (isOpen_biUnion fun x hx => hO x hx)
    hSc.isOpen_compl (fun w hw => by
      by_cases hwS : w ∈ S
      · exact Or.inl (mem_biUnion hwS (hxO w hwS))
      · exact Or.inr hwS)
    ⟨x, hST hx, mem_biUnion hx (hxO x hx)⟩ ⟨y, hyT, hyS⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hzU
  exact hzS (hOS w hw ⟨hzT, hzw⟩)

end LocallyPlanar

/-- A level `{x₀ = h}` of `ℝ³` is locally planar. -/
theorem isLocallyPlanar_level (h : ℝ) : IsLocallyPlanar {x : Fin 3 → ℝ | x 0 = h} := by
  intro x hx
  refine ⟨univ, isOpen_univ, mem_univ x, Fin.tail, fun z => (Fin.cons h z : Fin 3 → ℝ), ?_, ?_,
    ?_, ?_⟩
  · exact (show Continuous (Fin.tail : (Fin 3 → ℝ) → Fin 2 → ℝ) by fun_prop).continuousOn
  · exact (show Continuous fun z : Fin 2 → ℝ => (Fin.cons h z : Fin 3 → ℝ) by fun_prop).continuousOn
  · convert isOpen_univ
    refine eq_univ_of_forall fun z => ⟨Fin.cons h z, ⟨by simp, mem_univ _⟩, Fin.tail_cons _ _⟩
  · rintro y ⟨hy, -⟩
    rw [← (show y 0 = h from hy)]
    exact Fin.cons_self_tail y

/-- **A PL sphere is not planar**: a nonempty compact locally planar subset of `ℝ³` lies in no
level `{x₀ = h}`. -/
theorem not_subset_level {S : Set (Fin 3 → ℝ)} (hS : IsLocallyPlanar S) (hSc : IsCompact S)
    (hSn : S.Nonempty) (h : ℝ) : ¬ S ⊆ {x : Fin 3 → ℝ | x 0 = h} := by
  intro hsub
  have hconv : Convex ℝ {x : Fin 3 → ℝ | x 0 = h} :=
    convex_hyperplane (f := fun x : Fin 3 → ℝ => x 0) (by
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).isLinear) h
  have he := hS.eq_of_subset (isLocallyPlanar_level h) hsub hSc.isClosed hconv.isPreconnected hSn
  have hc : IsCompact (Fin.tail '' {x : Fin 3 → ℝ | x 0 = h}) :=
    (he ▸ hSc).image (by fun_prop)
  have huniv : Fin.tail '' {x : Fin 3 → ℝ | x 0 = h} = univ :=
    eq_univ_of_forall fun z => ⟨Fin.cons h z, by simp, Fin.tail_cons _ _⟩
  rw [huniv] at hc
  exact noncompact_univ (Fin 2 → ℝ) hc

/-- A set PL homeomorphic to a closed disk is preconnected. -/
theorem PLHomeo.isPreconnected_of_closedDisk {m k : ℕ} {X : Set (Fin m → ℝ)}
    (Ψ : PLHomeo X (closedDisk k)) : IsPreconnected X := by
  have h1 : IsPreconnected (closedDisk k) := (convex_closedBall (0 : Fin k → ℝ) 1).isPreconnected
  have := isPreconnected_iff_preconnectedSpace.1 h1
  have : PreconnectedSpace X :=
    Ψ.homeo.symm.surjective.denseRange.preconnectedSpace Ψ.homeo.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 this

/-- A preconnected set inside a finite union of pairwise disjoint closed sets lies in one of them. -/
theorem IsPreconnected.exists_subset_of_subset_sUnion {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : IsPreconnected T) (hTn : T.Nonempty) {𝓔 : Set (Set X)} (hf : 𝓔.Finite)
    (hc : ∀ E ∈ 𝓔, IsClosed E) (hd : 𝓔.PairwiseDisjoint id) (hsub : T ⊆ ⋃₀ 𝓔) :
    ∃ E ∈ 𝓔, T ⊆ E := by
  obtain ⟨x, hx⟩ := hTn
  obtain ⟨E₀, hE₀, hxE₀⟩ := mem_sUnion.1 (hsub hx)
  refine ⟨E₀, hE₀, ?_⟩
  have hV : IsClosed (⋃₀ (𝓔 \ {E₀})) := by
    rw [sUnion_eq_biUnion]
    exact (hf.subset sdiff_subset).isClosed_biUnion fun E hE => hc E hE.1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT E₀ _ (hc E₀ hE₀) hV
    (fun y hy => by
      obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 (hsub hy)
      by_cases h : E = E₀
      · exact Or.inl (h ▸ hyE)
      · exact Or.inr (mem_sUnion.2 ⟨E, ⟨hE, h⟩, hyE⟩))
    (eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨-, hy₀, hyV⟩ := hy
      obtain ⟨E, ⟨hE, hne⟩, hyE⟩ := mem_sUnion.1 hyV
      exact Set.disjoint_left.1 (hd hE hE₀ hne) hyE hy₀) with h | h
  · exact h
  · obtain ⟨E, ⟨hE, hne⟩, hxE⟩ := mem_sUnion.1 (h hx)
    exact absurd hxE₀ (Set.disjoint_left.1 (hd hE hE₀ hne) hxE)

/-! ### Planar fillings inside planar disks -/

/-- **A planar filling inside a disk.** If the circle `Q` of the plane lies in a set `E'` with a
chart onto the closed disk, then every filling of `Q` lies in `E'`. -/
theorem IsPLBallFilling.subset_of_subset_chart {Q D E' : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 Q D) (Φ : PLHomeo E' (closedDisk 2)) (hQ : Q ⊆ E') : D ⊆ E' := by
  let e := planeEquiv.toHomeomorph
  have hE := Φ.isPLBallFilling_frontier
  obtain ⟨φ⟩ := hE.nonempty_plHomeo_diskBoundary
  obtain ⟨φQ⟩ := hD.nonempty_plHomeo_diskBoundary
  have hEc : IsClosed E' := hE.isCompact.isClosed
  intro z hzD
  by_contra hzE
  -- the component of the complement of the rim through `z` is unbounded and misses `E'`
  have hz1 : e z ∉ TauCeti.filledHull (e '' frontier E') := by
    rw [hE.filledHull_eq φ]
    exact fun ⟨w, hw, hwz⟩ => hzE (e.injective hwz ▸ hw)
  set Γ := connectedComponentIn (e '' frontier E')ᶜ (e z)
  have hΓp : IsPreconnected (e.symm '' Γ) :=
    isPreconnected_connectedComponentIn.image _ e.symm.continuous.continuousOn
  have hΓS : ∀ y ∈ e.symm '' Γ, y ∉ frontier E' := by
    rintro y ⟨w, hw, rfl⟩ hy
    exact connectedComponentIn_subset _ _ hw ⟨_, hy, e.apply_symm_apply w⟩
  have hzΓ : z ∈ e.symm '' Γ :=
    ⟨e z, mem_connectedComponentIn (fun ⟨w, hw, hwz⟩ => hzE (hEc.frontier_subset
      (e.injective hwz ▸ hw))), e.symm_apply_apply z⟩
  have hΓE : e.symm '' Γ ⊆ E'ᶜ := by
    rcases hE.subset_or_subset hΓp hΓS with h | h
    · exact absurd (interior_subset (h hzΓ)) hzE
    · exact h
  -- so it lies in the component of the complement of `Q` through `z`, which is bounded
  have hz2 : e z ∈ TauCeti.filledHull (e '' Q) := by
    rw [hD.filledHull_eq φQ]
    exact ⟨z, hzD, rfl⟩
  have hsub : Γ ⊆ connectedComponentIn (e '' Q)ᶜ (e z) := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ?_) fun w hw hwQ => ?_
    · exact fun ⟨w, hw, hwz⟩ => hzE (hEc.frontier_subset (e.injective hwz ▸ hw))
    · obtain ⟨q, hq, rfl⟩ := hwQ
      exact hΓE ⟨e q, hw, e.symm_apply_apply q⟩ (hQ hq)
  exact hz1 (TauCeti.mem_filledHull_iff.2 ((TauCeti.mem_filledHull_iff.1 hz2).subset hsub))

/-- A planar filling of a circle whose level copy lies in a level disk of `ℝ³` lies in that disk. -/
theorem prism_subset_of_subset_disk {E : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2)) {β : ℝ}
    (hE : ∀ x ∈ E, x 0 = β) {Q D : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 Q D)
    (hQ : FCT.Geometry.prism {β} Q ⊆ E) : FCT.Geometry.prism {β} D ⊆ E := by
  have hEq : E = FCT.Geometry.prism {β} (Fin.tail '' E) := eq_prism_singleton_image_tail hE
  let Φ : PLHomeo (Fin.tail '' E) (closedDisk 2) :=
    (PLHomeo.levelPrism β _).symm.trans ((PLHomeo.ofEq hEq.symm).trans Ψ)
  have hQ' : Q ⊆ Fin.tail '' E := fun z hz =>
    ⟨Fin.cons β z, hQ ⟨by simp, by simpa using hz⟩, Fin.tail_cons _ _⟩
  have hDE := hD.subset_of_subset_chart Φ hQ'
  intro y hy
  rw [hEq]
  exact ⟨hy.1, hDE hy.2⟩

/-! ### Cap families -/

/-- A **cap family** of `S` at the heights `H`: finitely many pairwise disjoint PL disks contained
in `S`, each in a level `{ℓ = h}` with `h ∈ H`. -/
structure IsCapFamily (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (S : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) : Prop where
  finite : 𝓔.Finite
  subset : ∀ E ∈ 𝓔, E ⊆ S
  level : ∀ E ∈ 𝓔, ∃ h ∈ H, E ⊆ {x | ℓ x = h}
  disk : ∀ E ∈ 𝓔, Nonempty (PLHomeo E (closedDisk 2))
  disjoint : 𝓔.PairwiseDisjoint id

namespace IsCapFamily

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

theorem isClosed (h : IsCapFamily ℓ H S 𝓔) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔) : IsClosed E := by
  obtain ⟨Ψ⟩ := h.disk E hE
  exact (Ψ.isCompact (isCompact_closedDisk 2)).isClosed

theorem isClosed_sUnion (h : IsCapFamily ℓ H S 𝓔) : IsClosed (⋃₀ 𝓔) := by
  rw [sUnion_eq_biUnion]
  exact h.finite.isClosed_biUnion fun E hE => h.isClosed hE

theorem apply_mem (h : IsCapFamily ℓ H S 𝓔) {x : Fin 3 → ℝ} (hx : x ∈ ⋃₀ 𝓔) : ℓ x ∈ H := by
  obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 hx
  obtain ⟨r, hr, hEr⟩ := h.level E hE
  rw [show ℓ x = r from hEr hxE]
  exact hr

/-- The empty cap family. -/
theorem empty (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (S : Set (Fin 3 → ℝ)) :
    IsCapFamily ℓ H S ∅ :=
  ⟨finite_empty, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
    fun _ h => absurd h (notMem_empty _), pairwiseDisjoint_empty⟩

end IsCapFamily

/-! ### Level polygons of a stack -/

section StackLevel

variable {n : ℕ} {p w : ℕ → Fin 2 → ℝ}

/-- The level polygon of a stack at the height `s`, placed in `ℝ³`. -/
def stackLevel (n : ℕ) (p w : ℕ → Fin 2 → ℝ) (s : ℝ) : Set (Fin 3 → ℝ) :=
  FCT.Geometry.prism {s} (polygonSet (stackPolygon n p w s))

theorem apply_zero_of_mem_stackLevel {s : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ stackLevel n p w s) :
    y 0 = s :=
  hy.1

theorem stackLevel_subset_stackSide {a b s : ℝ} (hs : s ∈ Icc a b) :
    stackLevel n p w s ⊆ stackSide n p w a b := fun y hy => by
  have h0 : y 0 = s := hy.1
  exact ⟨h0 ▸ hs, h0 ▸ hy.2⟩

theorem mem_stackLevel_of_mem_stackSide {a b : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ stackSide n p w a b) :
    y ∈ stackLevel n p w (y 0) :=
  ⟨rfl, hy.2⟩

theorem stackLevel_eq_image (s : ℝ) :
    stackLevel n p w s = (fun z : Fin 2 → ℝ => (Fin.cons s z : Fin 3 → ℝ)) ''
      polygonSet (stackPolygon n p w s) := by
  ext y
  constructor
  · rintro ⟨h0, hy⟩
    refine ⟨Fin.tail y, hy, ?_⟩
    rw [← mem_singleton_iff.1 h0]
    exact Fin.cons_self_tail y
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simp, by simpa using hz⟩

theorem isPreconnected_stackLevel (s : ℝ) : IsPreconnected (stackLevel n p w s) := by
  rw [stackLevel_eq_image]
  exact (isPreconnected_polygonSet _).image _ (by fun_prop : Continuous fun z : Fin 2 → ℝ =>
    (Fin.cons s z : Fin 3 → ℝ)).continuousOn

theorem stackLevel_nonempty (hn : n ≠ 0) (s : ℝ) : (stackLevel n p w s).Nonempty := by
  rw [stackLevel_eq_image]
  refine (polygonSet_nonempty ?_).image _
  simp [stackPolygon, hn]

/-- **Every point of a level polygon lies on a continuous curve through the level polygons.** -/
theorem exists_curve_stackLevel (hn : n ≠ 0) {s : ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ stackLevel n p w s) :
    ∃ γ : ℝ → Fin 3 → ℝ, Continuous γ ∧ γ s = y ∧ ∀ s', γ s' ∈ stackLevel n p w s' := by
  obtain ⟨h0, hy⟩ := hy
  have h0' : y 0 = s := h0
  subst h0'
  rw [stackPolygon, polygonSet_map_range _ hn] at hy
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
  rw [segment_eq_image] at hyi
  obtain ⟨θ, hθI, hθ⟩ := hyi
  refine ⟨fun s' => Fin.cons s' ((1 - θ) • stackVertex p w s' i +
    θ • stackVertex p w s' (cycSucc n i)), ?_, ?_, fun s' => ⟨by simp, ?_⟩⟩
  · simp only [stackVertex]
    fun_prop
  · simp only at hθ ⊢
    rw [hθ]
    exact Fin.cons_self_tail y
  · simp only [Fin.tail_cons]
    rw [stackPolygon, polygonSet_map_range _ hn]
    refine mem_iUnion₂.2 ⟨i, hi, ?_⟩
    rw [segment_eq_image]
    exact ⟨θ, hθI, rfl⟩

end StackLevel

/-! ### The vertex-free case in coordinates -/

section Coordinates

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- **The vertex-free base case, with the first coordinate as height.** Let `K` be a finite complex
with locally planar space and no vertex height in `(a, b)`, and let `S` be a PL sphere in the slab
`a < x₀ < b` with a cap family `𝓔` such that `S ⊆ K.space ∪ ⋃ 𝓔`. Then `S` bounds a PL ball: it
is one component of a vertex-free slab of `K` capped by two planar disks of `𝓔`. -/
theorem exists_isPLBallFilling_of_vertexFree_zero (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {a b : ℝ} (hv : ∀ v ∈ K.vertices, v 0 ∉ Ioo a b)
    {H : Finset ℝ} {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b) {𝓔 : Set (Set (Fin 3 → ℝ))}
    (h𝓔 : IsCapFamily heightZero H S 𝓔) (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hSp := φ.isPreconnected_of_diskBoundary_three
  have hSn := φ.nonempty_of_diskBoundary_three
  set Cl := ⋃₀ 𝓔 with hCl
  have hClc : IsClosed Cl := h𝓔.isClosed_sUnion
  have hClH : ∀ y ∈ Cl, y 0 ∈ H := fun y hy => h𝓔.apply_mem hy
  -- a point of `S` off the cap heights
  obtain ⟨x, hxS, hxH⟩ : ∃ x ∈ S, x 0 ∉ H := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy⟩ := hSn
    refine not_subset_level hSl hSc ⟨y, hy⟩ (y 0) fun z hz => ?_
    by_contra hne
    have hI : IsPreconnected ((fun x : Fin 3 → ℝ => x 0) '' S) :=
      hSp.image _ (continuous_apply 0).continuousOn
    have hfin : (H : Set ℝ).Finite := H.finite_toSet
    have hsub : ∀ c d, c ∈ (fun x : Fin 3 → ℝ => x 0) '' S → d ∈ (fun x : Fin 3 → ℝ => x 0) '' S →
        Icc c d ⊆ H := fun c d hc hd r hr => by
      obtain ⟨x', hx', hx'r⟩ := hI.Icc_subset hc hd hr
      rw [← hx'r]
      exact hcon x' hx'
    rcases lt_or_gt_of_ne (Ne.symm hne) with h | h
    · exact (Set.Icc_infinite h).mono (hsub _ _ (mem_image_of_mem _ hy) (mem_image_of_mem _ hz))
        hfin
    · exact (Set.Icc_infinite h).mono (hsub _ _ (mem_image_of_mem _ hz) (mem_image_of_mem _ hy))
        hfin
  have hxK : x ∈ K.space := (hcov hxS).resolve_right fun h => hxH (hClH x h)
  -- the extreme heights of `S` and a vertex-free slab around them
  obtain ⟨xm, hxmS, hxm⟩ := hSc.exists_isMinOn hSn (continuous_apply 0).continuousOn
  obtain ⟨xM, hxMS, hxM⟩ := hSc.exists_isMaxOn hSn (continuous_apply 0).continuousOn
  have hu : ∀ y ∈ S, xm 0 ≤ y 0 := fun y hy => hxm hy
  have ht : ∀ y ∈ S, y 0 ≤ xM 0 := fun y hy => hxM hy
  have hau := (hSab xm hxmS).1
  have htb := (hSab xM hxMS).2
  obtain ⟨u', hu'def⟩ : ∃ u' : ℝ, u' = (a + xm 0) / 2 := ⟨_, rfl⟩
  obtain ⟨t', ht'def⟩ : ∃ t' : ℝ, t' = (xM 0 + b) / 2 := ⟨_, rfl⟩
  have hau' : a < u' := by rw [hu'def]; linarith
  have hu'm : u' < xm 0 := by rw [hu'def]; linarith
  have hMt' : xM 0 < t' := by rw [ht'def]; linarith
  have ht'b : t' < b := by rw [ht'def]; linarith
  have hvf : ∀ v ∈ K.vertices, v 0 ∉ Icc u' t' := fun v hv' hvI =>
    hv v hv' ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
  have hxI : x 0 ∈ Icc u' t' := ⟨by linarith [hu x hxS], by linarith [ht x hxS]⟩
  obtain ⟨n, p, w, -, hsimple, hC⟩ :=
    exists_stack_of_slab hKf hKS hvf (by linarith [hu x hxS, ht x hxS]) hxK hxI
  have hn : n ≠ 0 := by
    have := (hsimple _ hxI).three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  set P := stackLevel n p w with hP
  have hPK : ∀ s ∈ Icc u' t', P s ⊆ K.space := fun s hs y hy => by
    have : y ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc u' t'}) x :=
      hC ▸ stackLevel_subset_stackSide hs hy
    exact (connectedComponentIn_subset _ _ this).1
  have hmemP : ∀ y ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc u' t'}) x, y ∈ P (y 0) :=
    fun y hy => mem_stackLevel_of_mem_stackSide (hC ▸ hy)
  -- invariance of domain at the points of `S` off the caps
  have hopen : ∀ y, y ∈ S → y ∉ Cl → ∃ O, IsOpen O ∧ y ∈ O ∧ K.space ∩ O ⊆ S :=
    fun y hy hyC => hSl.exists_isOpen_inter_subset hKS hClc.isOpen_compl
      (fun z hz => (hcov hz.1).resolve_right hz.2) ⟨hy, hyC⟩
  choose! O hO hyO hOS using hopen
  -- off the cap heights, a level polygon is inside `S` or disjoint from it
  have hdich : ∀ s ∈ Icc u' t', s ∉ H → (P s ∩ S).Nonempty → P s ⊆ S := by
    intro s hs hsH hne
    by_contra hns
    obtain ⟨z, hzP, hzS⟩ := not_subset.1 hns
    have hoff : ∀ y ∈ P s, y ∉ Cl := fun y hy hyC => hsH (apply_zero_of_mem_stackLevel hy ▸
      hClH y hyC)
    obtain ⟨q, hqP, hqU, hqS⟩ := isPreconnected_stackLevel s (⋃ y ∈ P s ∩ S, O y) Sᶜ
      (isOpen_biUnion fun y hy => hO y hy.2 (hoff y hy.1)) hSc.isClosed.isOpen_compl
      (fun y hy => by
        by_cases hyS : y ∈ S
        · exact Or.inl (mem_biUnion ⟨hy, hyS⟩ (hyO y hyS (hoff y hy)))
        · exact Or.inr hyS)
      (by
        obtain ⟨y, hyP, hyS⟩ := hne
        exact ⟨y, hyP, mem_biUnion ⟨hyP, hyS⟩ (hyO y hyS (hoff y hyP))⟩) ⟨z, hzP, hzS⟩
    obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 hqU
    exact hqS (hOS y hy.2 (hoff y hy.1) ⟨hPK s hs hqP, hqy⟩)
  -- the property spreads to nearby levels through a point off the caps
  have hprop : ∀ s ∈ Icc u' t', P s ⊆ S → ∀ y ∈ P s, y ∉ Cl →
      ∃ δ > 0, ∀ s' ∈ Icc u' t', |s' - s| < δ → P s' ⊆ S := by
    intro s hs hPS y hyP hyC
    have hyS := hPS hyP
    obtain ⟨γ, hγc, hγs, hγP⟩ := exists_curve_stackLevel hn hyP
    have hev : ∀ᶠ s' in 𝓝 s, γ s' ∈ O y :=
      hγc.continuousAt.preimage_mem_nhds (hγs ▸ (hO y hyS hyC).mem_nhds (hyO y hyS hyC))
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
    refine hdich s' hs' hs'H ⟨γ s', hγP s', ?_⟩
    refine hOS y hyS hyC ⟨hPK s' hs' (hγP s'), hball ?_⟩
    rw [Real.dist_eq]
    linarith [min_le_left δ₁ δ₂]
  -- levels in the closure of good levels are good
  have hclos : ∀ s (A : Set ℝ), s ∈ closure A → (∀ s'' ∈ A, P s'' ⊆ S) → P s ⊆ S := by
    intro s A hsA hA y hyP
    obtain ⟨γ, hγc, hγs, hγP⟩ := exists_curve_stackLevel hn hyP
    rw [← hγs]
    exact hSc.isClosed.closure_subset (map_mem_closure hγc hsA fun s'' hs'' => hA s'' hs'' (hγP s''))
  -- good levels are heights of `S`
  have hJ : ∀ s, P s ⊆ S → xm 0 ≤ s ∧ s ≤ xM 0 := fun s hPS => by
    obtain ⟨y, hy⟩ := stackLevel_nonempty hn (p := p) (w := w) s
    have h0 := apply_zero_of_mem_stackLevel hy
    exact ⟨h0 ▸ hu y (hPS hy), h0 ▸ ht y (hPS hy)⟩
  have hxP : x ∈ P (x 0) := hmemP x (mem_connectedComponentIn ⟨hxK, hxI⟩)
  have hx0 : P (x 0) ⊆ S := hdich _ hxI hxH ⟨x, hxP, hxS⟩
  have hxC : x ∉ Cl := fun h => hxH (hClH x h)
  obtain ⟨δ₀, hδ₀, hδ₀P⟩ := hprop (x 0) hxI hx0 x hxP hxC
  -- the upper end `β` of the good levels above `x₀`
  set Tp := {s | s ∈ Icc (x 0) t' ∧ ∀ s'' ∈ Icc (x 0) s, P s'' ⊆ S}
  have hTpn : x 0 ∈ Tp := ⟨⟨le_rfl, hxI.2⟩, fun s'' hs'' => le_antisymm hs''.2 hs''.1 ▸ hx0⟩
  have hTpb : BddAbove Tp := ⟨t', fun s hs => hs.1.2⟩
  set β := sSup Tp
  have hβt' : β ≤ t' := csSup_le ⟨_, hTpn⟩ fun s hs => hs.1.2
  have hbelow : ∀ s ∈ Ico (x 0) β, P s ⊆ S := fun s hs => by
    obtain ⟨s'', hs''T, hss⟩ := exists_lt_of_lt_csSup ⟨_, hTpn⟩ hs.2
    exact hs''T.2 s ⟨hs.1, hss.le⟩
  have hxt' : x 0 < t' := by linarith [ht x hxS]
  have hxltβ : x 0 < β := by
    have hs₁ : min (x 0 + δ₀ / 2) t' ∈ Tp := by
      refine ⟨⟨le_min (by linarith) hxt'.le, min_le_right _ _⟩, fun s'' hs'' => hδ₀P s''
        ⟨by linarith [hxI.1, hs''.1], hs''.2.trans (min_le_right _ _)⟩ ?_⟩
      rw [abs_lt]
      constructor <;> linarith [hs''.1, hs''.2, min_le_left (x 0 + δ₀ / 2) t']
    exact (lt_min (by linarith) hxt').trans_le (le_csSup hTpb hs₁)
  have hβS : P β ⊆ S := hclos β (Ico (x 0) β)
    ((closure_Ico hxltβ.ne).symm ▸ right_mem_Icc.2 hxltβ.le) hbelow
  have hβt : β < t' := by linarith [(hJ β hβS).2]
  have hβI : β ∈ Icc u' t' := ⟨by linarith [hxI.1], hβt.le⟩
  have hβC : P β ⊆ Cl := by
    intro y hyP
    by_contra hyC
    obtain ⟨δ, hδ, hδP⟩ := hprop β hβI hβS y hyP hyC
    have hs₂ : min (β + δ / 2) t' ∈ Tp := by
      refine ⟨⟨le_min (by linarith) (by linarith), min_le_right _ _⟩, fun s'' hs'' => ?_⟩
      rcases lt_or_ge s'' β with h | h
      · exact hbelow s'' ⟨hs''.1, h⟩
      · refine hδP s'' ⟨by linarith [hβI.1], hs''.2.trans (min_le_right _ _)⟩ ?_
        rw [abs_lt]
        constructor <;> linarith [hs''.2, min_le_left (β + δ / 2) t']
    have h1 := le_csSup hTpb hs₂
    have h2 : β < min (β + δ / 2) t' := lt_min (by linarith) hβt
    linarith
  -- the lower end `α`
  have hxu' : u' < x 0 := by linarith [hu x hxS]
  set Tm := {s | s ∈ Icc u' (x 0) ∧ ∀ s'' ∈ Icc s (x 0), P s'' ⊆ S}
  have hTmn : x 0 ∈ Tm := ⟨⟨hxI.1, le_rfl⟩, fun s'' hs'' => le_antisymm hs''.2 hs''.1 ▸ hx0⟩
  have hTmb : BddBelow Tm := ⟨u', fun s hs => hs.1.1⟩
  set α := sInf Tm
  have hu'α : u' ≤ α := le_csInf ⟨_, hTmn⟩ fun s hs => hs.1.1
  have habove : ∀ s ∈ Ioc α (x 0), P s ⊆ S := fun s hs => by
    obtain ⟨s'', hs''T, hss⟩ := exists_lt_of_csInf_lt ⟨_, hTmn⟩ hs.1
    exact hs''T.2 s ⟨hss.le, hs.2⟩
  have hαltx : α < x 0 := by
    have hs₁ : max (x 0 - δ₀ / 2) u' ∈ Tm := by
      refine ⟨⟨le_max_right _ _, max_le (by linarith) hxu'.le⟩, fun s'' hs'' => hδ₀P s''
        ⟨(le_max_right _ _).trans hs''.1, by linarith [hxI.2, hs''.2]⟩ ?_⟩
      rw [abs_lt]
      constructor <;> linarith [hs''.1, hs''.2, le_max_left (x 0 - δ₀ / 2) u']
    exact (csInf_le hTmb hs₁).trans_lt (max_lt (by linarith) hxu')
  have hαS : P α ⊆ S := hclos α (Ioc α (x 0))
    ((closure_Ioc hαltx.ne).symm ▸ left_mem_Icc.2 hαltx.le) habove
  have hαu : u' < α := by linarith [(hJ α hαS).1]
  have hαI : α ∈ Icc u' t' := ⟨hu'α, by linarith [hxI.2]⟩
  have hαC : P α ⊆ Cl := by
    intro y hyP
    by_contra hyC
    obtain ⟨δ, hδ, hδP⟩ := hprop α hαI hαS y hyP hyC
    have hs₂ : max (α - δ / 2) u' ∈ Tm := by
      refine ⟨⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩, fun s'' hs'' => ?_⟩
      rcases lt_or_ge α s'' with h | h
      · exact habove s'' ⟨h, hs''.2⟩
      · refine hδP s'' ⟨(le_max_right _ _).trans hs''.1, by linarith [hαI.2]⟩ ?_
        rw [abs_lt]
        constructor <;> linarith [hs''.1, le_max_left (α - δ / 2) u']
    have h1 := csInf_le hTmb hs₂
    have h2 : max (α - δ / 2) u' < α := max_lt (by linarith) hαu
    linarith
  -- every level of `[α, β]` is good
  have hall : ∀ s ∈ Icc α β, P s ⊆ S := by
    intro s hs
    rcases le_or_gt s (x 0) with h | h
    · rcases eq_or_lt_of_le hs.1 with h' | h'
      · exact h' ▸ hαS
      · exact habove s ⟨h', h⟩
    · rcases eq_or_lt_of_le hs.2 with h' | h'
      · exact h' ▸ hβS
      · exact hbelow s ⟨h.le, h'⟩
  -- the end polygons lie in single caps
  obtain ⟨Et, hEt, hPEt⟩ := IsPreconnected.exists_subset_of_subset_sUnion
    (isPreconnected_stackLevel (n := n) (p := p) (w := w) β) (stackLevel_nonempty hn β) h𝓔.finite (fun E hE => h𝓔.isClosed hE) h𝓔.disjoint hβC
  obtain ⟨Eb, hEb, hPEb⟩ := IsPreconnected.exists_subset_of_subset_sUnion
    (isPreconnected_stackLevel (n := n) (p := p) (w := w) α) (stackLevel_nonempty hn α) h𝓔.finite (fun E hE => h𝓔.isClosed hE) h𝓔.disjoint hαC
  have hlev : ∀ E ∈ 𝓔, ∀ s, P s ⊆ E → ∀ y ∈ E, y 0 = s := by
    intro E hE s hPE y hy
    obtain ⟨r, -, hEr⟩ := h𝓔.level E hE
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := p) (w := w) s
    have h1 : z 0 = r := hEr (hPE hz)
    have h2 : y 0 = r := hEr hy
    rw [h2, ← h1, apply_zero_of_mem_stackLevel hz]
  -- the component over `[α, β]`, capped, bounds a ball
  have hαβ : α < β := hαltx.trans hxltβ
  have hvαβ : ∀ v ∈ K.vertices, v 0 ∉ Icc α β := fun v hv' h =>
    hvf v hv' ⟨by linarith [h.1, hαI.1], by linarith [h.2, hβI.2]⟩
  have hxαβ : x 0 ∈ Icc α β := ⟨hαltx.le, hxltβ.le⟩
  obtain ⟨n', p', w', hC', hsimple', hfill⟩ := exists_isPLBallFilling_slab hKf hKS hvαβ hαβ hxK hxαβ
  set C' := connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc α β}) x
  have hC'sub : ∀ y ∈ C', y ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc u' t'}) x :=
    fun y hy => connectedComponentIn_mono x (fun z (hz : z ∈ K.space ∩ {y | y 0 ∈ Icc α β}) =>
      (⟨hz.1, ⟨by linarith [hz.2.1, hαI.1], by linarith [hz.2.2, hβI.2]⟩⟩ :
        z ∈ K.space ∩ {y | y 0 ∈ Icc u' t'})) hy
  have hC'S : C' ⊆ S := fun y hy =>
    hall (y 0) (connectedComponentIn_subset _ _ hy).2 (hmemP y (hC'sub y hy))
  have hend : ∀ s ∈ Icc α β, FCT.Geometry.prism {s} (polygonSet (stackPolygon n' p' w' s)) ⊆ P s := by
    intro s hs y hy
    rw [← stackSide_inter_level hs, ← hC'] at hy
    have h0 : y 0 = s := hy.2
    exact h0 ▸ hmemP y (hC'sub y hy.1)
  obtain ⟨Db, hDb⟩ := (hsimple' β ⟨hαβ.le, le_rfl⟩).exists_isPLBallFilling
  obtain ⟨Da, hDa⟩ := (hsimple' α ⟨le_rfl, hαβ.le⟩).exists_isPLBallFilling
  obtain ⟨B, hB⟩ := hfill Da Db hDa hDb
  obtain ⟨Ψt⟩ := h𝓔.disk Et hEt
  obtain ⟨Ψb⟩ := h𝓔.disk Eb hEb
  have htop : FCT.Geometry.prism {β} Db ⊆ Et := prism_subset_of_subset_disk Ψt
    (hlev Et hEt β hPEt) hDb ((hend β ⟨hαβ.le, le_rfl⟩).trans hPEt)
  have hbot : FCT.Geometry.prism {α} Da ⊆ Eb := prism_subset_of_subset_disk Ψb
    (hlev Eb hEb α hPEb) hDa ((hend α ⟨le_rfl, hαβ.le⟩).trans hPEb)
  -- the capped component lies in `S`, so it is `S`
  have hYS : FCT.Geometry.prism {α} Da ∪ C' ∪ FCT.Geometry.prism {β} Db ⊆ S :=
    union_subset (union_subset (hbot.trans (h𝓔.subset Eb hEb)) hC'S)
      (htop.trans (h𝓔.subset Et hEt))
  obtain ⟨ψ⟩ := hB.nonempty_plHomeo_diskBoundary
  have hYeq := (isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo).eq_of_subset hSl hYS
    (hB.frontier_eq ▸ isClosed_frontier) hSp
    ⟨x, Or.inl (Or.inr (mem_connectedComponentIn ⟨hxK, hxαβ⟩))⟩
  exact ⟨B, hYeq ▸ hB⟩

end Coordinates

/-! ### A general height -/

/-- **A linear change of coordinates making a nonzero linear form the first coordinate.** -/
theorem exists_continuousLinearEquiv_apply_zero {n : ℕ} (ℓ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (hℓ : ℓ ≠ 0) : ∃ A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ), ∀ x, A x 0 = ℓ x := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  set v := (ℓ v₀)⁻¹ • v₀
  have hv : ℓ v = 1 := by simp [v, hv₀]
  set f : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ℓ.toLinearMap
  have hsurj : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun t =>
    ⟨t • v, by simp [f, hv]⟩
  have hker : Module.finrank ℝ (LinearMap.ker f) = n := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
    omega
  set b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker f) hker
  set B := Module.Basis.mkFinCons v b (fun c x hx hcx => by
      have := congrArg ℓ hcx
      rw [map_add, map_smul, show ℓ x = 0 from hx, add_zero, map_zero, smul_eq_mul, hv,
        mul_one] at this
      exact this)
    (fun z => ⟨-(ℓ z), by
      show ℓ (z + -(ℓ z) • v) = 0
      rw [map_add, map_smul, smul_eq_mul, hv, mul_one, add_neg_cancel]⟩)
  have hB : ∀ y, ℓ y = B.repr y 0 := fun y => by
    conv_lhs => rw [← B.sum_repr y]
    rw [map_sum, Fin.sum_univ_succ]
    simp only [B, Module.Basis.coe_mkFinCons, Fin.cons_zero, Fin.cons_succ, map_smul, smul_eq_mul]
    have : ∀ i, ℓ (b i : Fin (n + 1) → ℝ) = 0 := fun i => (b i).2
    simp [this, hv]
  exact ⟨B.equivFun.toContinuousLinearEquiv, fun x => (hB x).symm⟩

/-- **The vertex-free base case with caps.** Let `K₀` triangulate a PL 2-sphere, `ℓ ≠ 0` a height
with no vertex height in `(a, b)`, and `S` a PL sphere in the open slab `a < ℓ < b` with a cap
family `𝓔` (finitely many disjoint planar PL disks of `S` at heights in `H`) such that
`S ⊆ K₀.space ∪ ⋃ 𝓔`. Then `S` bounds a PL ball. -/
theorem exists_isPLBallFilling_of_vertexFree {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {a b : ℝ} (hv : ∀ v ∈ K₀.vertices, ℓ v ∉ Ioo a b)
    {H : Finset ℝ} {S : Set (Fin 3 → ℝ)} (hS : Nonempty (PLHomeo S (diskBoundary 3)))
    (hSab : S ⊆ {x | a < ℓ x ∧ ℓ x < b}) {𝓔 : Set (Set (Fin 3 → ℝ))}
    (h𝓔 : IsCapFamily ℓ H S 𝓔) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ hℓ
  set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) := A.toContinuousAffineEquiv
  have he : ∀ x, e x 0 = ℓ x := fun x => hA x
  set K := K₀.map e e.injective.injOn fun _ _ => ⟨e.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hKs : K.space = e '' K₀.space := Geometry.SimplicialComplex.space_map
  have hKv : K.vertices = e '' K₀.vertices := Geometry.SimplicialComplex.vertices_map
  have hKS : IsLocallyPlanar K.space := by
    obtain ⟨ψ⟩ := (nonempty_plHomeo_image_iff e).2 hK₀
    rw [hKs]
    exact isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  obtain ⟨φ⟩ := (nonempty_plHomeo_image_iff e (S := S)).2 hS
  have hcap : IsCapFamily heightZero H (e '' S) ((fun E => e '' E) '' 𝓔) := by
    refine ⟨h𝓔.finite.image _, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨E, hE, rfl⟩
      exact image_mono (h𝓔.subset E hE)
    · rintro _ ⟨E, hE, rfl⟩
      obtain ⟨r, hr, hEr⟩ := h𝓔.level E hE
      refine ⟨r, hr, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ofPred_eq, heightZero_apply, he]
      exact hEr hy
    · rintro _ ⟨E, hE, rfl⟩
      obtain ⟨Ψ⟩ := h𝓔.disk E hE
      exact ⟨(PLHomeo.ofContinuousAffineEquiv e E).symm.trans Ψ⟩
    · rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩ hne
      have h12 : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
      exact (Set.disjoint_image_iff e.injective).2 (h𝓔.disjoint hE₁ hE₂ h12)
  have hcov' : e '' S ⊆ K.space ∪ ⋃₀ ((fun E => e '' E) '' 𝓔) := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hcov hy with h | h
    · exact Or.inl (hKs ▸ mem_image_of_mem e h)
    · obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 h
      exact Or.inr (mem_sUnion.2 ⟨e '' E, mem_image_of_mem _ hE, mem_image_of_mem e hyE⟩)
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_vertexFree_zero hKf hKS (a := a) (b := b)
    (by
      rw [hKv]
      rintro _ ⟨v, hv', rfl⟩
      rw [he]
      exact hv v hv')
    φ (by
      rintro _ ⟨y, hy, rfl⟩
      rw [he]
      exact hSab hy) hcap hcov'
  refine ⟨e.symm '' B, ?_⟩
  have := hB.image e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

end FCT.Geometry
