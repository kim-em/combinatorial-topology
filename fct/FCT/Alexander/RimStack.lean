module

public import FCT.Alexander.SaddlePiece

/-!
# The core of the saddle case: upper stacks of the vertex component and the rim-stack case

Part of the base case of the height induction of the native Alexander theorem (PLAN §5.2 W3,
step 10; Hatcher, *Notes on Basic 3-Manifold Topology*, proof of Theorem 1.1, the saddle
picture). The petal-free saddle case was reduced to its core (`ThinPieceCoreAt`,
`FCT.Alexander.SaddlePiece`): thin pieces lying in the component `N` of the vertex `p` in the slab
together with their caps. This file runs the tube argument inside `N` and reduces the core to one
named Prop, the case where the tube reaches the vertex level.

Work with the first coordinate as height, `p` the only vertex of `K` with height in `[a, b]`.

* **The upper stack through a point** (K1). For a point `x` of `|K|` above `p`, the component of
  `x` in a slab `[s₀, b]` over `p` is swept by a cross cycle `E` (`exists_stack_of_slab_of_edge`).
  Every crossing edge starts at `p` or below `a`, so `E` is a cross cycle over `[s, b]` for every
  `s` above `p` (`IsCrossCycle.of_apply_lt`): the stack extends down to the level of `p`. Either
  no edge of `E` starts at `p`, and then `E` is a cross cycle of the faces missing `p` over all of
  `[a, b]` (`IsCrossCycle.awayComplex`), a stack crossing the level of `p`; or some edge starts at
  `p`, and the polygon of the stack at the level of `p` passes through `p`.
* **The tube argument** (K2, `exists_isPLBallFilling_or_isRimStack_zero`): from a point of `S`
  above `p` off the cap heights, the good levels go up to a cap. In the first case they go down
  to a cap as well (`exists_isPLBallFilling_of_stack_zero`). In the second case they go down to a
  cap, or they fill all the levels down to `p`: then `S` contains the stack over `[p₀, β]`, capped
  at the top, whose bottom polygon runs through `p` (`IsRimStack`).
* **The reduction** (`RimStackFillingZero`, `exists_thinPieceCoreAt_of_rimStackFilling`): the
  core of the thin piece at every vertex follows from the rim-stack case, a statement in
  coordinates. The general height is transported to the first coordinate
  (`petalCount_image`, `levelCaps_image`), and a point below `p` is a point above `p` for `-ℓ`
  (`petalCount_neg`, `vertexComponent_neg`).

Main results:
* `IsRimStack`, **`exists_isPLBallFilling_or_isRimStack_zero`**;
* **`RimStackFillingZero`** (the rim-stack case, a named Prop; it is true:
  `rimStackFillingZero_of_ballFilling`) and **`exists_thinPieceCoreAt_of_rimStackFilling`**;
* **`AlexanderSaddleRimReduction`**, `alexanderSaddleCoreReduction_of_rimReduction`,
  **`ballFilling_three_of_saddleRimReduction`**, `alexanderSaddleRimReduction_iff`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

/-! ### Cross cycles over other slabs -/

section CrossCycle

variable {m : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ}
  {a b : ℝ} {n : ℕ} {E : ℕ → (Fin m → ℝ) × (Fin m → ℝ)}

/-- **A cross cycle crosses every slab its edges cross**: the adjacency of the edges does not
depend on the slab. -/
theorem IsCrossCycle.of_apply_lt (hE : IsCrossCycle K ℓ a b n E) {a' b' : ℝ}
    (h1 : ∀ i < n, ℓ (E i).1 < a') (h2 : ∀ i < n, b' < ℓ (E i).2) :
    IsCrossCycle K ℓ a' b' n E :=
  ⟨hE.three_le, fun i hi => ⟨(hE.isCrossEdge i hi).1, h1 i hi, h2 i hi⟩, hE.injOn, hE.adj⟩

/-- **A cross cycle whose edges miss `p` is a cross cycle of the faces missing `p`**: the triangle
of two adjacent crossing edges is spanned by their ends. -/
theorem IsCrossCycle.awayComplex (hE : IsCrossCycle K ℓ a b n E) (hab : a ≤ b) {p : Fin m → ℝ}
    (hp : ∀ i < n, (E i).1 ≠ p ∧ (E i).2 ≠ p) :
    IsCrossCycle (awayComplex K p) ℓ a b n E := by
  classical
  refine ⟨hE.three_le, fun i hi => ⟨⟨(hE.isCrossEdge i hi).1, ?_⟩,
    (hE.isCrossEdge i hi).2.1, (hE.isCrossEdge i hi).2.2⟩, hE.injOn, fun i hi => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => (hp i hi).1 h.symm, fun h => (hp i hi).2 h.symm⟩
  obtain ⟨hne, T, hT, h3, h1, h2, h1', h2'⟩ := hE.adj i hi
  refine ⟨hne, T, ⟨hT, fun hpT => ?_⟩, h3, h1, h2, h1', h2'⟩
  have hj := cycSucc_lt (n := n) (i := i) hE.ne_zero
  have hq := hE.isCrossEdge i hi
  have hq' := hE.isCrossEdge _ hj
  set q := E i
  set q' := E (cycSucc n i)
  have hq12 : q.1 ≠ q.2 := fun h => by
    have := hq.2.1; have := hq.2.2; rw [h] at *; linarith
  have hsub : ({q.1, q.2, p} : Finset (Fin m → ℝ)) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact hpT
  have hcard : ({q.1, q.2, p} : Finset (Fin m → ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (hp i hi).2]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hq12, (hp i hi).1⟩
  have hTe : ({q.1, q.2, p} : Finset (Fin m → ℝ)) = T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [h3, hcard])
  rw [← hTe] at h1' h2'
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
  have e1 : q'.1 = q.1 := by
    rcases h1' with h | h | h
    · exact h
    · have := hq'.2.1; have := hq.2.2; rw [h] at *; linarith
    · exact absurd h (hp _ hj).1
  have e2 : q'.2 = q.2 := by
    rcases h2' with h | h | h
    · have := hq'.2.2; have := hq.2.1; rw [h] at *; linarith
    · exact h
    · exact absurd h (hp _ hj).2
  exact hne (Prod.ext e1.symm e2.symm)

theorem space_awayComplex_subset {p : Fin m → ℝ} : (awayComplex K p).space ⊆ K.space := by
  intro x hx
  rw [Geometry.SimplicialComplex.mem_space_iff] at hx ⊢
  obtain ⟨σ, hσ, hxσ⟩ := hx
  exact ⟨σ, hσ.1, hxσ⟩

end CrossCycle

/-! ### The tube argument along a stack -/

/-- **A stack in `|K|` through a point of `S` off the cap heights gives a ball**, when the stack
spans the whole slab `[a, b]` containing `S`: the good levels through the point end in caps on
both sides, and the capped stack is `S`. -/
theorem exists_isPLBallFilling_of_stack_zero {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKS : IsLocallyPlanar K.space) {a b : ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b)
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) {n : ℕ} {q w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n q w)
    (hsimple : ∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n q w t))
    (hCK : stackSide n q w a b ⊆ K.space) {y : Fin 3 → ℝ} (hyS : y ∈ S)
    (hyP : y ∈ stackLevel n q w (y 0)) (hyH : y 0 ∉ H) (hyI : y 0 ∈ Icc a b) :
    ∃ B, IsPLBallFilling 3 S B := by
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hn : n ≠ 0 := by
    have := (hsimple _ hyI).three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  have hP := (IsLevelFamily.stackLevel (u := a) (t := b) (p := q) (w := w) hn).mono_set hCK
  obtain hall | ⟨β, hβ, hβS, hβC⟩ :=
    hP.exists_good_above hKS hSl hSc.isClosed h𝓔 hcov hyS hyP hyH hyI
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) b
    have hzS := hall b ⟨hyI.2, le_rfl⟩ hz
    have : z 0 = b := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).2]
  obtain hall | ⟨α, hα, hαS, hαC⟩ :=
    hP.exists_good_below hKS hSl hSc.isClosed h𝓔 hcov hyS hyP hyH hyI
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) a
    have hzS := hall a ⟨le_rfl, hyI.1⟩ hz
    have : z 0 = a := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).1]
  have hαβ : α < β := hα.2.trans hβ.1
  refine exists_isPLBallFilling_of_cappedStack φ h𝓔 hαβ
    (fun s hs => hsimple s ⟨hα.1.le.trans hs.1, hs.2.trans hβ.2.le⟩) hpl (fun z hz => ?_) hαC hβC
  have hzP : z ∈ stackLevel n q w (z 0) := mem_stackLevel_of_mem_stackSide hz
  rcases le_or_gt (z 0) (y 0) with h | h
  · exact hαS (z 0) ⟨hz.1.1, h⟩ hzP
  · exact hβS (z 0) ⟨h.le, hz.1.2⟩ hzP

/-! ### Rim stacks -/

/-- **A rim stack of `S` at `p`**: a cross cycle `E` of `K` over every slab `[s, b]` above the
level of `p`, with an edge starting at `p`, whose stack over `[p₀, β]` lies in `S` and whose top
polygon lies in the caps. Its bottom polygon, at the level of `p`, runs through `p`
(`IsRimStack.mem_stackLevel`); there the polygon need not be simple. -/
structure IsRimStack (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (b : ℝ)
    (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ))) (n : ℕ)
    (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (β : ℝ) : Prop where
  cycle : ∀ s ∈ Ioc (p 0) b, IsCrossCycle K heightZero s b n E
  rim : ∃ i < n, (E i).1 = p
  lt_top : p 0 < β
  top_lt : β < b
  side : stackSide n (crossStackBase E) (crossStackDir E) (p 0) β ⊆ S
  top : stackLevel n (crossStackBase E) (crossStackDir E) β ⊆ ⋃₀ 𝓔

/-- The bottom polygon of a rim stack passes through `p`. -/
theorem IsRimStack.mem_stackLevel {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {p : Fin 3 → ℝ} {b : ℝ} {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
    {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ} (h : IsRimStack K p b S 𝓔 n E β) :
    p ∈ stackLevel n (crossStackBase E) (crossStackDir E) (p 0) := by
  obtain ⟨i, hi, hip⟩ := h.rim
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hne : heightZero (E i).1 ≠ heightZero (E i).2 := by
    have := (hE.isCrossEdge i hi).2.1; have := (hE.isCrossEdge i hi).2.2
    intro h'; linarith [h.lt_top, h.top_lt]
  refine ⟨rfl, ?_⟩
  rw [stackPolygon_crossStack, polygonSet_map]
  refine ⟨p, mem_polygonSet_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, ?_⟩), rfl⟩
  have h0 : heightZero (E i).1 = p 0 := by rw [hip]; rfl
  rw [← h0, crossPoint_eq_crossBase_add, crossBase, sub_add_cancel, hip]

/-- **The tube argument inside the slab above the vertex** (K1 and the first half of K2). Let
`|K|` be locally planar, `p` the only vertex of `K` with height in `[a, b]`, and `S` a PL sphere in
the slab `a < x₀ < b` with a cap family `𝓔` and `S ⊆ |K| ∪ ⋃ 𝓔`. From a point `x ∈ S` above `p`
and off the cap heights, either `S` bounds a ball, or `S` contains a rim stack at `p`: the tube of
good levels through `x` fills every level down to the level of `p`, where its polygon runs
through `p`. -/
theorem exists_isPLBallFilling_or_isRimStack_zero {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} {a b : ℝ}
    (hpI : p 0 ∈ Icc a b) (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {H : Finset ℝ}
    {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b)
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxH : x 0 ∉ H)
    (hpx : p 0 < x 0) :
    (∃ B, IsPLBallFilling 3 S B) ∨ ∃ n E β, IsRimStack K p b S 𝓔 n E β := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hxC : x ∉ ⋃₀ 𝓔 := fun h => hxH (h𝓔.apply_mem h)
  have hxK : x ∈ K.space := (hcov hxS).resolve_right hxC
  have hxb : x 0 < b := (hSab x hxS).2
  have hab : a ≤ b := hpI.1.trans hpI.2
  have hedge : ∀ t, IsSurfaceEdgeAt K heightZero t :=
    fun _ => hKS.isSurfaceEdgeAt (by norm_num) hKf
  -- no vertex in the slabs above `p`
  have hvs : ∀ s, p 0 < s → ∀ v ∈ K.vertices, heightZero v ∉ Icc s b := by
    intro s hs v hvK hvI
    rw [heightZero_apply] at hvI
    by_cases hvp : v = p
    · rw [hvp] at hvI; linarith [hvI.1]
    · exact hv v hvK hvp ⟨by linarith [hvI.1, hpI.1], hvI.2⟩
  set s₀ := (p 0 + x 0) / 2 with hs₀def
  have hs₀ : p 0 < s₀ := by rw [hs₀def]; linarith
  have hs₀x : s₀ < x 0 := by rw [hs₀def]; linarith
  obtain ⟨n, E, hE, hc⟩ := connectedComponentIn_slab_eq_crossSide_of_edge (ℓ := heightZero) hKf
    (fun t _ => hedge t) (hvs s₀ hs₀) (by linarith) hxK
    (show heightZero x ∈ Icc s₀ b from ⟨hs₀x.le, hxb.le⟩)
  have hxE : x ∈ crossSide heightZero n E s₀ b := by
    rw [← hc]
    exact mem_connectedComponentIn ⟨hxK, ⟨hs₀x.le, hxb.le⟩⟩
  -- every crossing edge starts at `p` or below the slab
  have hlow : ∀ i < n, (E i).1 = p ∨ heightZero (E i).1 < a := by
    intro i hi
    by_cases hip : (E i).1 = p
    · exact Or.inl hip
    refine Or.inr ?_
    have hvK : (E i).1 ∈ K.vertices := K.down_closed (hE.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (by simp)
    have h1 := (hE.isCrossEdge i hi).2.1
    by_contra hge
    exact hv _ hvK hip ⟨le_of_not_gt hge, by rw [heightZero_apply] at h1; linarith⟩
  have hlt : ∀ s, p 0 < s → ∀ i < n, heightZero (E i).1 < s := by
    intro s hs i hi
    rcases hlow i hi with h | h
    · rw [h]; exact hs
    · linarith [hpI.1]
  have hcyc : ∀ s ∈ Ioc (p 0) b, IsCrossCycle K heightZero s b n E := fun s hs =>
    hE.of_apply_lt (hlt s hs.1) fun i hi => (hE.isCrossEdge i hi).2.2
  set q := crossStackBase E
  set w := crossStackDir E
  have hn : n ≠ 0 := hE.ne_zero
  have hpl : IsStackPlanar n q w := hE.isStackPlanar (by linarith)
  have hxP : x ∈ stackLevel n q w (x 0) := by
    rw [hE.crossSide_eq_stackSide (hvs s₀ hs₀)] at hxE
    exact mem_stackLevel_of_mem_stackSide hxE
  by_cases hA : ∀ i < n, (E i).1 ≠ p
  · -- no edge at `p`: the stack crosses the level of `p`
    have hall : ∀ i < n, heightZero (E i).1 < a := fun i hi => (hlow i hi).resolve_left (hA i hi)
    have hE' : IsCrossCycle (awayComplex K p) heightZero a b n E :=
      (hE.of_apply_lt hall fun i hi => (hE.isCrossEdge i hi).2.2).awayComplex hab fun i hi =>
        ⟨hA i hi, fun h => by
          have := (hE.isCrossEdge i hi).2.2
          rw [h, heightZero_apply] at this
          linarith [hpI.2]⟩
    have hva : ∀ v ∈ (awayComplex K p).vertices, heightZero v ∉ Icc a b := fun v hv' =>
      hv v (mem_vertices_of_mem_awayComplex hv').1 (mem_vertices_of_mem_awayComplex hv').2
    refine Or.inl (exists_isPLBallFilling_of_stack_zero hKS φ hSab h𝓔 hcov
      (hE'.isStackPlanar hab) (fun t ht => hE'.isSimplePolygon_stack hva ht) ?_ hxS hxP hxH
      ⟨by linarith [hpI.1], hxb.le⟩)
    rw [← hE'.crossSide_eq_stackSide hva]
    intro z hz
    exact space_awayComplex_subset ((hE'.polygonSet_subset hva hz.1 hz.2).1)
  push Not at hA
  have hsimp : ∀ t ∈ Ioc (p 0) b, IsSimplePolygon (stackPolygon n q w t) := fun t ht =>
    (hcyc t ht).isSimplePolygon_stack (hvs t ht.1) ⟨le_rfl, ht.2⟩
  have hside : ∀ s ∈ Ioc (p 0) b, stackSide n q w s b ⊆ K.space := by
    intro s hs
    rw [← (hcyc s hs).crossSide_eq_stackSide (hvs s hs.1)]
    intro z hz
    exact ((hcyc s hs).polygonSet_subset (hvs s hs.1) hz.1 hz.2).1
  have hP : ∀ s ∈ Ioc (p 0) b, IsLevelFamily K.space (stackLevel n q w) s b := fun s hs =>
    (IsLevelFamily.stackLevel hn).mono_set (hside s hs)
  obtain hall | ⟨β, hβ, hβS, hβC⟩ := (hP s₀ ⟨hs₀, by linarith⟩).exists_good_above hKS hSl
    hSc.isClosed h𝓔 hcov hxS hxP hxH ⟨hs₀x.le, hxb.le⟩
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) b
    have hzS := hall b ⟨hxb.le, le_rfl⟩ hz
    have : z 0 = b := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).2]
  by_cases hgood : ∀ s ∈ Ioc (p 0) (x 0), stackLevel n q w s ⊆ S
  · -- the tube reaches the level of `p`
    refine Or.inr ⟨n, E, β, hcyc, hA, by linarith [hβ.1], hβ.2, fun z hz => ?_, hβC⟩
    have hzP : z ∈ stackLevel n q w (z 0) := mem_stackLevel_of_mem_stackSide hz
    rcases eq_or_lt_of_le hz.1.1 with h | h
    · have hPb := IsLevelFamily.stackLevel (u := p 0) (t := b) (p := q) (w := w) hn
      refine hPb.subset_of_mem_closure hSc.isClosed (s := z 0) ⟨hz.1.1, by linarith [hz.1.2,
        hβ.2]⟩ (A := Ioc (p 0) (x 0)) (fun s hs => ⟨hs.1.le, hs.2.trans hxb.le⟩) ?_ hgood hzP
      rw [← h, closure_Ioc hpx.ne]
      exact left_mem_Icc.2 hpx.le
    rcases le_or_gt (z 0) (x 0) with h' | h'
    · exact hgood (z 0) ⟨h, h'⟩ hzP
    · exact hβS (z 0) ⟨h'.le, hz.1.2⟩ hzP
  · -- the tube ends in a cap above the level of `p`
    push Not at hgood
    obtain ⟨s, hs, hns⟩ := hgood
    obtain hall | ⟨α, hα, hαS, hαC⟩ := (hP s ⟨hs.1, hs.2.trans hxb.le⟩).exists_good_below hKS
      hSl hSc.isClosed h𝓔 hcov hxS hxP hxH ⟨hs.2, hxb.le⟩
    · exact absurd (hall s ⟨le_rfl, hs.2⟩) hns
    refine Or.inl (exists_isPLBallFilling_of_cappedStack φ h𝓔 (hα.2.trans hβ.1)
      (fun t ht => hsimp t ⟨by linarith [hα.1, ht.1, hs.1], by linarith [ht.2, hβ.2]⟩) hpl
      (fun z hz => ?_) hαC hβC)
    have hzP : z ∈ stackLevel n q w (z 0) := mem_stackLevel_of_mem_stackSide hz
    rcases le_or_gt (z 0) (x 0) with h | h
    · exact hαS (z 0) ⟨hz.1.1, h⟩ hzP
    · exact hβS (z 0) ⟨h.le, hz.1.2⟩ hzP

/-! ### Transport of the level data -/

section Transport

theorem componentsIn_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (A : Set X) : componentsIn (h '' A) = (h '' ·) '' componentsIn A := by
  ext C
  simp only [componentsIn, mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, h.image_connectedComponentIn hy⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨h y, ⟨y, hy, rfl⟩, (h.image_connectedComponentIn hy).symm⟩

variable (h : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) {ℓ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ}
  (hlev : ∀ y, ℓ' (h y) = ℓ' (h p) ↔ ℓ y = ℓ p)
include hlev

theorem vertexLevelRest_image (S A : Set (Fin 3 → ℝ)) :
    vertexLevelRest (h '' S) (h '' A) ℓ' (h p) = h '' vertexLevelRest S A ℓ p := by
  ext z
  obtain ⟨y, rfl⟩ := h.surjective z
  simp only [vertexLevelRest, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_insert_iff, h.injective.mem_set_image, hlev, h.injective.eq_iff]

/-- **The petal count is invariant under homeomorphisms preserving the level of `p`.** -/
theorem petalCount_image (S A : Set (Fin 3 → ℝ)) :
    petalCount (h '' S) (h '' A) ℓ' (h p) = petalCount S A ℓ p := by
  unfold petalCount
  rw [vertexLevelRest_image h hlev, componentsIn_image]
  have : {C ∈ (h '' ·) '' componentsIn (vertexLevelRest S A ℓ p) | h p ∈ closure C} =
      (h '' ·) '' {C ∈ componentsIn (vertexLevelRest S A ℓ p) | p ∈ closure C} := by
    ext C
    constructor
    · rintro ⟨⟨D, hD, rfl⟩, hpD⟩
      refine ⟨D, ⟨hD, ?_⟩, rfl⟩
      rwa [← h.image_closure, h.injective.mem_set_image] at hpD
    · rintro ⟨D, ⟨hD, hpD⟩, rfl⟩
      exact ⟨⟨D, hD, rfl⟩, by rw [← h.image_closure]; exact mem_image_of_mem h hpD⟩
  rw [this, ncard_image_of_injective _ (image_injective.2 h.injective)]

/-- The caps at the level of `p` under a homeomorphism preserving that level. -/
theorem levelCaps_image (𝓔 : Set (Set (Fin 3 → ℝ))) :
    levelCaps ((h '' ·) '' 𝓔) ℓ' (h p) = h '' levelCaps 𝓔 ℓ p := by
  unfold levelCaps
  rw [image_sUnion]
  congr 1
  ext E'
  constructor
  · rintro ⟨⟨E, hE, rfl⟩, hsub⟩
    exact ⟨E, ⟨hE, fun y hy => (hlev y).1 (hsub (mem_image_of_mem h hy))⟩, rfl⟩
  · rintro ⟨E, ⟨hE, hsub⟩, rfl⟩
    exact ⟨⟨E, hE, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact (hlev y).2 (hsub hy)⟩

end Transport

section Neg

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ}

theorem setOf_neg_apply_eq (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) :
    {x : Fin 3 → ℝ | (-ℓ) x = (-ℓ) p} = {x | ℓ x = ℓ p} := by
  have hneg : ∀ y, (-ℓ) y = -(ℓ y) := fun y => rfl
  ext x
  simp only [Set.mem_ofPred_eq, hneg, neg_inj]

theorem petalCount_neg (S A : Set (Fin 3 → ℝ)) : petalCount S A (-ℓ) p = petalCount S A ℓ p := by
  unfold petalCount vertexLevelRest
  rw [setOf_neg_apply_eq]

theorem levelCaps_neg (𝓔 : Set (Set (Fin 3 → ℝ))) : levelCaps 𝓔 (-ℓ) p = levelCaps 𝓔 ℓ p := by
  unfold levelCaps
  rw [setOf_neg_apply_eq]

theorem vertexComponent_neg (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (a b : ℝ) :
    vertexComponent K (-ℓ) p (-b) (-a) = vertexComponent K ℓ p a b := by
  unfold vertexComponent
  congr 2
  have hneg : ∀ y, (-ℓ) y = -(ℓ y) := fun y => rfl
  ext y
  simp only [Set.mem_ofPred_eq, mem_Icc, hneg]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Neg

/-! ### The reduction of the core to the rim-stack case -/

/-- **The rim-stack case** (the rest of K2 and K3 of the core of the saddle case), with the first
coordinate as height: a petal-free thin piece `S` in the component of `p` together with its caps
that contains a rim stack at `p` bounds a ball. The hypotheses are those of `ThinPieceCoreAt`
after the change of coordinates, with `p` the only vertex of height in `[a, b]`. The statement is
true (`rimStackFillingZero_of_ballFilling`). -/
def RimStackFillingZero : Prop :=
  ∀ (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (a b c d : ℝ) (H : Finset ℝ)
    (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ))) (n : ℕ)
    (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (β : ℝ),
    K.faces.Finite → Nonempty (PLHomeo K.space (diskBoundary 3)) → p ∈ K.vertices →
    (∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) → a < p 0 → p 0 < b →
    (∀ h ∈ H, h ≠ p 0 → ∀ v ∈ K.vertices, v 0 ≠ h) →
    c < p 0 → p 0 < d → (∀ h ∈ H, h ≠ p 0 → h ∉ Icc c d) →
    Nonempty (PLHomeo S (diskBoundary 3)) → (∀ x ∈ S, a < x 0 ∧ x 0 < b) →
    IsCapFamily heightZero H S 𝓔 → S ⊆ K.space ∪ ⋃₀ 𝓔 →
    petalCount S (levelCaps 𝓔 heightZero p) heightZero p = 0 →
    S ⊆ vertexComponent K heightZero p a b ∪ ⋃₀ 𝓔 →
    IsRimStack K p b S 𝓔 n E β → ∃ B, IsPLBallFilling 3 S B

theorem rimStackFillingZero_of_ballFilling (hB : BallFilling 3) : RimStackFillingZero :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ _ _ => hB hS

/-- **A core piece with a point above `p` off the cap heights bounds a ball**, given the
rim-stack case (general height `ℓ`, transported to the first coordinate). -/
theorem exists_isPLBallFilling_of_rimStackFilling_upper (hrim : RimStackFillingZero)
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {a b c d : ℝ} {H : Finset ℝ} (hap : a < ℓ p)
    (hpb : ℓ p < b) (hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Icc a b)
    (hheights : ∀ h ∈ H, h ≠ ℓ p → ∀ v ∈ K₀.vertices, ℓ v ≠ h) (hcp : c < ℓ p) (hpd : ℓ p < d)
    (hoff : ∀ h ∈ H, h ≠ ℓ p → h ∉ Icc c d) {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) (hSab : S ⊆ {x | a < ℓ x ∧ ℓ x < b})
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily ℓ H S 𝓔) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔)
    (hpet : petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0)
    (hN : S ⊆ vertexComponent K₀ ℓ p a b ∪ ⋃₀ 𝓔) {x : Fin 3 → ℝ} (hxS : x ∈ S)
    (hxH : ℓ x ∉ H) (hpx : ℓ p < ℓ x) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ hℓ
  set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) := A.toContinuousAffineEquiv
  have he : ∀ x, e x 0 = ℓ x := fun x => hA x
  set K := K₀.map e e.injective.injOn fun _ _ => ⟨e.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hKs : K.space = e '' K₀.space := Geometry.SimplicialComplex.space_map
  have hKv : K.vertices = e '' K₀.vertices := Geometry.SimplicialComplex.vertices_map
  have hK : Nonempty (PLHomeo K.space (diskBoundary 3)) := by
    rw [hKs]
    exact (nonempty_plHomeo_image_iff e).2 hK₀
  have hKS : IsLocallyPlanar K.space := by
    obtain ⟨ψ⟩ := hK
    exact isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  have hS' := (nonempty_plHomeo_image_iff e (S := S)).2 hS
  obtain ⟨φ⟩ := hS'
  set 𝓔' := (fun E => e '' E) '' 𝓔
  have hcap : IsCapFamily heightZero H (e '' S) 𝓔' := by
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
  have hcov' : e '' S ⊆ K.space ∪ ⋃₀ 𝓔' := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hcov hy with h | h
    · exact Or.inl (hKs ▸ mem_image_of_mem e h)
    · obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 h
      exact Or.inr (mem_sUnion.2 ⟨e '' E, mem_image_of_mem _ hE, mem_image_of_mem e hyE⟩)
  have hv' : ∀ v' ∈ K.vertices, v' ≠ e p → v' 0 ∉ Icc a b := by
    rw [hKv]
    rintro _ ⟨v, hv'', rfl⟩ hvp
    rw [he]
    exact hv v hv'' fun h => hvp (h ▸ rfl)
  have hpV : e p ∈ K.vertices := hKv ▸ mem_image_of_mem e hp
  have hpK : p ∈ K₀.space :=
    Geometry.SimplicialComplex.mem_space_iff.2 ⟨{p}, hp, by simp⟩
  have hSab' : ∀ y ∈ e '' S, a < y 0 ∧ y 0 < b := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [he]
    exact hSab hy
  have hheights' : ∀ h ∈ H, h ≠ e p 0 → ∀ v ∈ K.vertices, v 0 ≠ h := by
    rw [hKv, he]
    rintro h hh hhp _ ⟨v, hvK, rfl⟩
    rw [he]
    exact hheights h hh hhp v hvK
  have hlev : ∀ y, heightZero (e.toHomeomorph y) = heightZero (e.toHomeomorph p) ↔ ℓ y = ℓ p :=
    fun y => by
      change e y 0 = e p 0 ↔ _
      rw [he, he]
  have hpet' : petalCount (e '' S) (levelCaps 𝓔' heightZero (e p)) heightZero (e p) = 0 := by
    have h1 := levelCaps_image e.toHomeomorph hlev 𝓔
    have h2 := petalCount_image e.toHomeomorph hlev S (levelCaps 𝓔 ℓ p)
    change levelCaps 𝓔' heightZero (e p) = e '' levelCaps 𝓔 ℓ p at h1
    change petalCount (e '' S) (e '' levelCaps 𝓔 ℓ p) heightZero (e p) = _ at h2
    rw [h1, h2, hpet]
  have hN' : e '' S ⊆ vertexComponent K heightZero (e p) a b ∪ ⋃₀ 𝓔' := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hN hy with h | h
    · refine Or.inl ?_
      have hsub : e '' (K₀.space ∩ {y | ℓ y ∈ Icc a b}) ⊆
          K.space ∩ {y | heightZero y ∈ Icc a b} := by
        rintro _ ⟨z, ⟨hzK, hzI⟩, rfl⟩
        exact ⟨hKs ▸ mem_image_of_mem e hzK, by rw [mem_ofPred_eq, heightZero_apply, he]; exact hzI⟩
      have h1 := e.continuous.continuousOn.image_connectedComponentIn_subset
        (s := K₀.space ∩ {y | ℓ y ∈ Icc a b}) (⟨hpK, hap.le, hpb.le⟩ :
          p ∈ K₀.space ∩ {y | ℓ y ∈ Icc a b})
      exact (h1.trans (connectedComponentIn_mono _ hsub)) (mem_image_of_mem e h)
    · obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 h
      exact Or.inr (mem_sUnion.2 ⟨e '' E, mem_image_of_mem _ hE, mem_image_of_mem e hyE⟩)
  obtain ⟨B, hB⟩ : ∃ B, IsPLBallFilling 3 (e '' S) B := by
    rcases exists_isPLBallFilling_or_isRimStack_zero hKf hKS (p := e p) (a := a) (b := b)
      (by rw [he]; exact ⟨hap.le, hpb.le⟩) hv' φ hSab' hcap hcov' (mem_image_of_mem e hxS)
      (by rw [he]; exact hxH) (by rw [he, he]; exact hpx) with hB | ⟨n, E, β, hR⟩
    · exact hB
    · exact hrim K (e p) a b c d H (e '' S) 𝓔' n E β hKf hK hpV hv' (by rw [he]; exact hap)
        (by rw [he]; exact hpb) hheights' (by rw [he]; exact hcp) (by rw [he]; exact hpd)
        (by rw [he]; exact hoff) ⟨φ⟩ hSab' hcap hcov' hpet' hN' hR
  refine ⟨e.symm '' B, ?_⟩
  have := hB.image e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

/-- **The core of the thin piece from the rim-stack case**, at every vertex, with the radius half
the gaps from `ℓ p` to the other vertex heights. A core piece has a point off the cap heights and
off the level of `p`. Above `p`, the tube argument and the rim-stack case apply after the change
of coordinates (`exists_isPLBallFilling_of_rimStackFilling_upper`); below `p`, the same holds for
`-ℓ`. -/
theorem exists_thinPieceCoreAt_of_rimStackFilling (hrim : RimStackFillingZero)
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) :
    ∃ δ > 0, ThinPieceCoreAt K₀ ℓ p δ := by
  classical
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le
    ((finite_vertices_of_finite hK₀f).toFinset.filter fun v => v ≠ p)
    (fun v => |ℓ v - ℓ p| / 2) fun v hv => by
      have hv' := Finset.mem_filter.1 hv
      have hvK : v ∈ K₀.vertices := (Set.Finite.mem_toFinset _).1 hv'.1
      have : ℓ v ≠ ℓ p := fun h => hv'.2 (hinj hvK hp h)
      have := abs_pos.2 (sub_ne_zero.2 this)
      linarith
  refine ⟨η, hη, fun H a b c d S 𝓔 hI hpet _ hN => ?_⟩
  have hδa := hI.le_a
  have hδb := hI.b_le
  have hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Icc a b := by
    intro v hvK hvp hvI
    have h1 := hηle v (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hvK, hvp⟩)
    have h2 : 0 < |ℓ v - ℓ p| := abs_pos.2 (sub_ne_zero.2 fun h => hvp (hinj hvK hp h))
    have h3 : |ℓ v - ℓ p| ≤ η := by
      rw [abs_le]
      constructor <;> linarith [hvI.1, hvI.2]
    linarith
  -- a point of `S` off the cap heights and off the level of `p`
  obtain ⟨x, hxS, hxF⟩ : ∃ x ∈ S, ℓ x ∉ insert (ℓ p) H := by
    obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ hℓ
    set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) := A.toContinuousAffineEquiv
    have he : ∀ x, e x 0 = ℓ x := fun x => hA x
    obtain ⟨φ⟩ := (nonempty_plHomeo_image_iff e (S := S)).2 hI.sphere
    obtain ⟨_, ⟨x, hxS, rfl⟩, hx⟩ := exists_mem_apply_zero_notMem φ (insert (ℓ p) H)
    exact ⟨x, hxS, by rwa [he] at hx⟩
  rw [Finset.mem_insert, not_or] at hxF
  rcases lt_or_gt_of_ne hxF.1 with hlt | hgt
  · -- below `p`: the case above `p` for `-ℓ`
    have hneg : ∀ y, (-ℓ) y = -(ℓ y) := fun y => rfl
    refine exists_isPLBallFilling_of_rimStackFilling_upper hrim hK₀f hK₀ (neg_ne_zero.2 hℓ) hp
      (a := -b) (b := -a) (c := -d) (d := -c) (H := H.image Neg.neg)
      (by rw [hneg]; linarith [hI.lt_b]) (by rw [hneg]; linarith [hI.a_lt])
      (fun v hvK hvp hvI => hv v hvK hvp ⟨by rw [hneg] at hvI; linarith [hvI.2],
        by rw [hneg] at hvI; linarith [hvI.1]⟩)
      (fun h hh hhp v hvK => by
        obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.1 hh
        rw [hneg] at hhp ⊢
        exact fun e => hI.heights h₀ hh₀ (fun e' => hhp (by rw [e'])) v hvK (neg_inj.1 e))
      (by rw [hneg]; linarith [hI.lt_d]) (by rw [hneg]; linarith [hI.c_lt])
      (fun h hh hhp hhI => by
        obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.1 hh
        rw [hneg] at hhp
        exact hI.off h₀ hh₀ (fun e' => hhp (by rw [e'])) ⟨by linarith [hhI.2], by linarith [hhI.1]⟩)
      hI.sphere (fun y hy => ⟨by rw [hneg]; linarith [(hI.slab hy).2],
        by rw [hneg]; linarith [(hI.slab hy).1]⟩) hI.caps.neg hI.cover
      (by rw [levelCaps_neg, petalCount_neg]; exact hpet) (by rw [vertexComponent_neg]; exact hN)
      hxS (fun hx => by
        obtain ⟨h₀, hh₀, he⟩ := Finset.mem_image.1 hx
        rw [hneg, neg_inj] at he
        exact hxF.2 (he ▸ hh₀)) (by rw [hneg, hneg]; linarith)
  · exact exists_isPLBallFilling_of_rimStackFilling_upper hrim hK₀f hK₀ hℓ hp hI.a_lt hI.lt_b hv
      hI.heights hI.c_lt hI.lt_d hI.off hI.sphere hI.slab hI.caps hI.cover hpet hN hxS hxF.2 hgt

/-- **The rim reduction at the saddle vertices**: the rim-stack case, and at every vertex with a
neighbour below and a neighbour above the level-cap step for some radius. -/
def AlexanderSaddleRimReduction : Prop :=
  RimStackFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, ThinPieceLevelCapStepAt K₀ ℓ p δ

/-- The rim reduction gives the core reduction at the saddle vertices. -/
theorem alexanderSaddleCoreReduction_of_rimReduction (h : AlexanderSaddleRimReduction) :
    AlexanderSaddleCoreReduction := fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi =>
  ⟨exists_thinPieceCoreAt_of_rimStackFilling h.1 hKf hK₀ hℓ hinj hp,
    h.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi⟩

/-- **Alexander's theorem from the rim reduction.** -/
theorem ballFilling_three_of_saddleRimReduction (h : AlexanderSaddleRimReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleCoreReduction (alexanderSaddleCoreReduction_of_rimReduction h)

/-- The rim reduction is equivalent to Alexander's theorem. -/
theorem alexanderSaddleRimReduction_iff : AlexanderSaddleRimReduction ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_saddleRimReduction, fun hB => ⟨rimStackFillingZero_of_ballFilling hB,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi =>
      (alexanderSaddleCoreReduction_iff.2 hB K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi).2⟩⟩

end FCT.Geometry
