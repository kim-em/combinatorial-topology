module

public import FCT.Alexander.RimCap

/-!
# Petal-free relaxed thin pieces whose caps touch at the vertex

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10). The relaxed petal
induction (`FCT.Alexander.PetalRelax`) produces thin pieces whose caps at the level of the vertex
`p` may meet, in `p` (`IsPetalCapFamily`). The petal-free pieces among them with pairwise disjoint
caps are thin pieces of `FCT.Alexander.SaddlePiece`; this file treats the others
(`PetalThinTouchFreeAt`, `FCT.Alexander.SaddleRelax`), by the same route as the disjoint case
(`exists_thinPiecePetalFreeAt_of_core`, `exists_thinPieceCoreAt_of_rimStackFilling`).

* **Relaxed caps** (`IsPetalCapFamily.isClosed_sUnion`, `IsPetalCapFamily.apply_mem`,
  `IsPetalCapFamily.neg`, `IsPetalCapFamily.image`): closedness, heights and transport.
  A preconnected set missing `p` inside the caps lies in one cap
  (`IsPetalCapFamily.exists_subset_of_notMem`).
* **The tube argument for a closed set of caps** (`IsLevelFamily.exists_good_above_of_isClosed`,
  `IsLevelFamily.exists_good_below_of_isClosed`): the tube argument of
  `FCT.Alexander.ExtremalPiece` only uses that the caps form a closed set at the cap heights.
* **A capped stack with relaxed caps** (`exists_isPLBallFilling_of_cappedStack_of_petal`): if the
  end polygons miss `p`, each lies in one cap, and the two caps form a cap family.
* **Off the component of the vertex** (`exists_isPLBallFilling_of_notMem_vertexComponent_petal`):
  the relaxed form of `exists_isPLBallFilling_of_notMem_vertexComponent`. The stack through a point
  off `vertexComponent` misses `p`.
* **The tube dichotomy** (`exists_isPLBallFilling_or_isRimStack_petal_zero`): the relaxed form of
  `exists_isPLBallFilling_or_isRimStack_zero`. The stack either misses `p` or ends above `p`.
* **Touching caps** (`IsPetalCapFamily.exists_touch`): two distinct caps at the level of `p`
  meeting exactly in `p`, which lies on the rim of every chart of both
  (`mem_chartRim_of_inter_eq_singleton`). **No petal at all** (`petals_eq_empty_of_petalCap`): for
  relaxed caps, `petalCount = 0` empties the petal set (`finite_petals_of_inter_subset`).
* **The touching core** (`PetalThinTouchCoreAt`) and **`exists_petalThinTouchFreeAt_of_touchCore`**:
  touching caps contain `p`, so the piece meets the level of `p`, and pieces with a point off the
  caps and off `vertexComponent` bound balls.
* **The touching rim case** (`RimTouchFillingZero`, in coordinates, with a rim stack, an edge not
  at `p`, no petal and two caps touching at `p`; a rim stack with all edges at `p` is a cone,
  `IsRimStack.exists_isPLBallFilling_of_forall_of_petal`),
  **`exists_petalThinTouchCoreAt_of_rimTouchFilling`**,
  **`exists_petalThinTouchFreeAt_of_rimTouchFilling`**, and the reduction
  **`AlexanderSaddleRimTouchReduction`** (the rim-cap case, the touching rim case and the blocked
  pieces), with `ballFilling_three_of_saddleRimTouchReduction` and `_iff`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

/-! ### Relaxed cap families -/

/-- **A preconnected set inside a finite union of closed sets that pairwise do not meet on it**
lies in one of them. -/
theorem IsPreconnected.exists_subset_of_subset_sUnion_of_inter {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : IsPreconnected T) (hTn : T.Nonempty) {𝓔 : Set (Set X)} (hf : 𝓔.Finite)
    (hc : ∀ E ∈ 𝓔, IsClosed E) (hd : 𝓔.Pairwise fun E E' => ∀ y ∈ T, y ∈ E → y ∉ E')
    (hsub : T ⊆ ⋃₀ 𝓔) : ∃ E ∈ 𝓔, T ⊆ E := by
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
      obtain ⟨hyT, hy₀, hyV⟩ := hy
      obtain ⟨E, ⟨hE, hne⟩, hyE⟩ := mem_sUnion.1 hyV
      exact hd hE hE₀ hne y hyT hyE hy₀) with h | h
  · exact h
  · obtain ⟨E, ⟨hE, hne⟩, hxE⟩ := mem_sUnion.1 (h hx)
    exact absurd hxE₀ (hd hE hE₀ hne x hx hxE)

namespace IsPetalCapFamily

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {p : Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

theorem isClosed (h : IsPetalCapFamily ℓ H p S 𝓔) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔) :
    IsClosed E := by
  obtain ⟨Ψ⟩ := h.disk E hE
  exact (Ψ.isCompact (isCompact_closedDisk 2)).isClosed

theorem isClosed_sUnion (h : IsPetalCapFamily ℓ H p S 𝓔) : IsClosed (⋃₀ 𝓔) := by
  rw [sUnion_eq_biUnion]
  exact h.finite.isClosed_biUnion fun E hE => h.isClosed hE

theorem apply_mem (h : IsPetalCapFamily ℓ H p S 𝓔) {x : Fin 3 → ℝ} (hx : x ∈ ⋃₀ 𝓔) : ℓ x ∈ H := by
  obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 hx
  obtain ⟨r, hr, hEr⟩ := h.level E hE
  rw [show ℓ x = r from hEr hxE]
  exact hr

/-- Two distinct relaxed caps meet in at most `p`. -/
theorem inter_subset (h : IsPetalCapFamily ℓ H p S 𝓔) {E E' : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hE' : E' ∈ 𝓔) (hne : E ≠ E') : E ∩ E' ⊆ {p} := by
  rcases h.touch hE hE' hne with hd | ⟨-, -, h3⟩
  · rw [Set.disjoint_iff_inter_eq_empty.1 hd]
    exact empty_subset _
  · exact h3

/-- **A preconnected set missing `p` inside the relaxed caps lies in one cap.** -/
theorem exists_subset_of_notMem (h : IsPetalCapFamily ℓ H p S 𝓔) {T : Set (Fin 3 → ℝ)}
    (hT : IsPreconnected T) (hTn : T.Nonempty) (hpT : p ∉ T) (hsub : T ⊆ ⋃₀ 𝓔) :
    ∃ E ∈ 𝓔, T ⊆ E :=
  IsPreconnected.exists_subset_of_subset_sUnion_of_inter hT hTn h.finite (fun E hE => h.isClosed hE)
    (fun E hE E' hE' hne y hyT hyE hyE' => by
      have hyp : y = p := h.inter_subset hE hE' hne ⟨hyE, hyE'⟩
      exact hpT (hyp ▸ hyT)) hsub

/-- A relaxed cap family for `ℓ` is one for `-ℓ`, at the opposite heights. -/
theorem neg (h : IsPetalCapFamily ℓ H p S 𝓔) : IsPetalCapFamily (-ℓ) (H.image Neg.neg) p S 𝓔 := by
  classical
  refine ⟨h.finite, h.subset, fun E hE => ?_, h.disk, ?_⟩
  · obtain ⟨r, hr, hEr⟩ := h.level E hE
    refine ⟨-r, Finset.mem_image_of_mem _ hr, fun x hx => ?_⟩
    have hx' : ℓ x = r := hEr hx
    show (-ℓ) x = -r
    rw [← hx']
    rfl
  · rw [setOf_neg_apply_eq]
    exact h.touch

/-- **Transport of a relaxed cap family** by an affine equivalence `e` with `ℓ' ∘ e = ℓ`. -/
theorem image (h : IsPetalCapFamily ℓ H p S 𝓔) (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ))
    {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (he : ∀ x, ℓ' (e x) = ℓ x) :
    IsPetalCapFamily ℓ' H (e p) (e '' S) ((fun E => e '' E) '' 𝓔) := by
  have hlev : ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → e '' E ⊆ {x | ℓ' x = ℓ' (e p)} := by
    rintro E - hE _ ⟨y, hy, rfl⟩
    rw [mem_ofPred_eq, he, he]
    exact hE hy
  refine ⟨h.finite.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact image_mono (h.subset E hE)
  · rintro _ ⟨E, hE, rfl⟩
    obtain ⟨r, hr, hEr⟩ := h.level E hE
    refine ⟨r, hr, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ofPred_eq, he]
    exact hEr hy
  · rintro _ ⟨E, hE, rfl⟩
    obtain ⟨Ψ⟩ := h.disk E hE
    exact ⟨(PLHomeo.ofContinuousAffineEquiv e E).symm.trans Ψ⟩
  · rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩ hne
    have h12 : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
    rcases h.touch hE₁ hE₂ h12 with hd | ⟨h1, h2, h3⟩
    · exact Or.inl ((Set.disjoint_image_iff e.injective).2 hd)
    · refine Or.inr ⟨hlev E₁ hE₁ h1, hlev E₂ hE₂ h2, ?_⟩
      rw [← image_inter e.injective]
      rintro _ ⟨y, hy, rfl⟩
      rw [show y = p from h3 hy]
      rfl

/-- The image family is pairwise disjoint only if the family is. -/
theorem pairwiseDisjoint_of_image (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ))
    (hd : ((fun E => e '' E) '' 𝓔).PairwiseDisjoint id) : 𝓔.PairwiseDisjoint id := by
  intro E₁ hE₁ E₂ hE₂ hne
  have h12 : e '' E₁ ≠ e '' E₂ := fun h => hne (image_injective.2 e.injective h)
  exact (Set.disjoint_image_iff e.injective).1
    (hd (mem_image_of_mem _ hE₁) (mem_image_of_mem _ hE₂) h12)

end IsPetalCapFamily

/-! ### The tube argument for a closed set of caps -/

namespace IsLevelFamily

variable {T S : Set (Fin 3 → ℝ)} {P : ℝ → Set (Fin 3 → ℝ)} {u t : ℝ} {H : Finset ℝ}
  {C : Set (Fin 3 → ℝ)}

variable (hP : IsLevelFamily T P u t) (hT : IsLocallyPlanar T) (hSl : IsLocallyPlanar S)
  (hSc : IsClosed S) (hC : IsClosed C) (hCH : ∀ y ∈ C, heightZero y ∈ H) (hcov : S ⊆ T ∪ C)
include hP hT hSl hSc hC hCH hcov

/-- **Off the cap heights, a level set is inside `S` or disjoint from it** (as
`IsLevelFamily.subset_of_inter_nonempty`, for any closed set `C` of caps at the heights `H`). -/
theorem subset_of_inter_nonempty_of_isClosed {s : ℝ} (hs : s ∈ Icc u t) (hsH : s ∉ H)
    (hne : (P s ∩ S).Nonempty) : P s ⊆ S := by
  classical
  have hoff : ∀ y ∈ P s, y ∉ C := fun y hy hyC => hsH (hP.level s hs y hy ▸ hCH y hyC)
  have hopen : ∀ y, y ∈ S → y ∉ C → ∃ O, IsOpen O ∧ y ∈ O ∧ T ∩ O ⊆ S :=
    fun y hy hyC => hSl.exists_isOpen_inter_subset hT hC.isOpen_compl
      (fun z hz => (hcov hz.1).resolve_right hz.2) ⟨hy, hyC⟩
  choose! O hO hyO hOS using hopen
  by_contra hns
  obtain ⟨z, hzP, hzS⟩ := not_subset.1 hns
  obtain ⟨q, hqP, hqU, hqS⟩ := hP.isPreconnected s hs (⋃ y ∈ P s ∩ S, O y) Sᶜ
    (isOpen_biUnion fun y hy => hO y hy.2 (hoff y hy.1)) hSc.isOpen_compl
    (fun y hy => by
      by_cases hyS : y ∈ S
      · exact Or.inl (mem_biUnion ⟨hy, hyS⟩ (hyO y hyS (hoff y hy)))
      · exact Or.inr hyS)
    (by
      obtain ⟨y, hyP, hyS⟩ := hne
      exact ⟨y, hyP, mem_biUnion ⟨hyP, hyS⟩ (hyO y hyS (hoff y hyP))⟩) ⟨z, hzP, hzS⟩
  obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 hqU
  exact hqS (hOS y hy.2 (hoff y hy.1) ⟨hP.subset s hs hqP, hqy⟩)

/-- **The property spreads to nearby levels** through a point off the caps. -/
theorem eventually_subset_of_isClosed {s : ℝ} (hs : s ∈ Icc u t) (hPS : P s ⊆ S)
    {y : Fin 3 → ℝ} (hyP : y ∈ P s) (hyC : y ∉ C) :
    ∃ δ > 0, ∀ s' ∈ Icc u t, |s' - s| < δ → P s' ⊆ S := by
  classical
  have hyS := hPS hyP
  obtain ⟨O, hO, hyO, hOS⟩ := hSl.exists_isOpen_inter_subset hT hC.isOpen_compl
    (fun z hz => (hcov hz.1).resolve_right hz.2) ⟨hyS, hyC⟩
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
  refine hP.subset_of_inter_nonempty_of_isClosed hT hSl hSc hC hCH hcov hs' hs'H
    ⟨γ s', hγP s' hs', ?_⟩
  refine hOS ⟨hP.subset s' hs' (hγP s' hs'), hball ?_⟩
  rw [Real.dist_eq]
  linarith [min_le_left δ₁ δ₂]

/-- **The good levels above a point of `S` off the caps** (as `IsLevelFamily.exists_good_above`,
for any closed set `C` of caps at the heights `H`). -/
theorem exists_good_above_of_isClosed {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxP : x ∈ P (x 0))
    (hxH : x 0 ∉ H) (hx : x 0 ∈ Icc u t) :
    (∀ s ∈ Icc (x 0) t, P s ⊆ S) ∨
      ∃ β ∈ Ioo (x 0) t, (∀ s ∈ Icc (x 0) β, P s ⊆ S) ∧ P β ⊆ C := by
  have hsub : Icc (x 0) t ⊆ Icc u t := fun s hs => ⟨hx.1.trans hs.1, hs.2⟩
  have hx0 : P (x 0) ⊆ S :=
    hP.subset_of_inter_nonempty_of_isClosed hT hSl hSc hC hCH hcov hx hxH ⟨x, hxP, hxS⟩
  have hxC : x ∉ C := fun h => hxH (hCH x h)
  obtain h | ⟨β, hβ, hall, hc⟩ := exists_end_above_of_good (g := fun s => P s ⊆ S)
    (c := fun s => P s ⊆ C) hx.2 hx0
    (fun s hs hg hc => by
      obtain ⟨y, hyP, hyC⟩ := not_subset.1 hc
      obtain ⟨δ, hδ, hδP⟩ :=
        hP.eventually_subset_of_isClosed hT hSl hSc hC hCH hcov (hsub hs) hg hyP hyC
      exact ⟨δ, hδ, fun s' hs' hss => hδP s' (hsub hs') hss⟩)
    (fun s hs h => hP.subset_of_mem_closure hSc (A := Ico (x 0) s) (hsub ⟨hs.1.le, hs.2⟩)
      (fun s' hs' => hsub ⟨hs'.1, hs'.2.le.trans hs.2⟩)
      ((closure_Ico hs.1.ne).symm ▸ right_mem_Icc.2 hs.1.le) h)
  · exact Or.inl h
  · refine Or.inr ⟨β, ⟨lt_of_le_of_ne hβ.1 fun he => hxC (hc (he ▸ hxP)), hβ.2⟩, hall, hc⟩

/-- **The good levels below a point of `S` off the caps**, for a closed set of caps. -/
theorem exists_good_below_of_isClosed {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxP : x ∈ P (x 0))
    (hxH : x 0 ∉ H) (hx : x 0 ∈ Icc u t) :
    (∀ s ∈ Icc u (x 0), P s ⊆ S) ∨
      ∃ α ∈ Ioo u (x 0), (∀ s ∈ Icc α (x 0), P s ⊆ S) ∧ P α ⊆ C := by
  have hsub : Icc u (x 0) ⊆ Icc u t := fun s hs => ⟨hs.1, hs.2.trans hx.2⟩
  have hx0 : P (x 0) ⊆ S :=
    hP.subset_of_inter_nonempty_of_isClosed hT hSl hSc hC hCH hcov hx hxH ⟨x, hxP, hxS⟩
  have hxC : x ∉ C := fun h => hxH (hCH x h)
  obtain h | ⟨α, hα, hall, hc⟩ := exists_end_below_of_good (g := fun s => P s ⊆ S)
    (c := fun s => P s ⊆ C) hx.1 hx0
    (fun s hs hg hc => by
      obtain ⟨y, hyP, hyC⟩ := not_subset.1 hc
      obtain ⟨δ, hδ, hδP⟩ :=
        hP.eventually_subset_of_isClosed hT hSl hSc hC hCH hcov (hsub hs) hg hyP hyC
      exact ⟨δ, hδ, fun s' hs' hss => hδP s' (hsub hs') hss⟩)
    (fun s hs h => hP.subset_of_mem_closure hSc (A := Ioc s (x 0)) (hsub ⟨hs.1, hs.2.le⟩)
      (fun s' hs' => hsub ⟨hs.1.trans hs'.1.le, hs'.2⟩)
      ((closure_Ioc hs.2.ne).symm ▸ left_mem_Icc.2 hs.2.le) h)
  · exact Or.inl h
  · refine Or.inr ⟨α, ⟨hα.1, lt_of_le_of_ne hα.2 fun he => hxC (hc (he ▸ hxP))⟩, hall, hc⟩

end IsLevelFamily

/-! ### A capped stack with relaxed caps -/

section Capping

variable {S : Set (Fin 3 → ℝ)} {H : Finset ℝ} {p : Fin 3 → ℝ} {𝓔 : Set (Set (Fin 3 → ℝ))}

theorem notMem_stackLevel_of_ne {n : ℕ} {q w : ℕ → Fin 2 → ℝ} {s : ℝ} (hs : p 0 ≠ s) :
    p ∉ stackLevel n q w s := fun h => hs (apply_zero_of_mem_stackLevel h)

/-- **A capped stack inside `S` with relaxed caps.** As
`exists_isPLBallFilling_of_cappedStack`, for relaxed caps, when the two end polygons miss `p`:
each end polygon lies in one cap (`IsPetalCapFamily.exists_subset_of_notMem`), and these two caps,
at different heights, form a cap family. -/
theorem exists_isPLBallFilling_of_cappedStack_of_petal (φ : PLHomeo S (diskBoundary 3))
    (h𝓔 : IsPetalCapFamily heightZero H p S 𝓔) {n : ℕ} {q w : ℕ → Fin 2 → ℝ} {α β : ℝ}
    (hαβ : α < β) (hsimple : ∀ s ∈ Icc α β, IsSimplePolygon (stackPolygon n q w s))
    (hpl : IsStackPlanar n q w) (hside : stackSide n q w α β ⊆ S)
    (hα : stackLevel n q w α ⊆ ⋃₀ 𝓔) (hβ : stackLevel n q w β ⊆ ⋃₀ 𝓔)
    (hpα : p ∉ stackLevel n q w α) (hpβ : p ∉ stackLevel n q w β) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hn : n ≠ 0 := by
    have := (hsimple α ⟨le_rfl, hαβ.le⟩).three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  obtain ⟨Et, hEt, hPEt⟩ := h𝓔.exists_subset_of_notMem
    (isPreconnected_stackLevel (n := n) (p := q) (w := w) β) (stackLevel_nonempty hn β) hpβ hβ
  obtain ⟨Eb, hEb, hPEb⟩ := h𝓔.exists_subset_of_notMem
    (isPreconnected_stackLevel (n := n) (p := q) (w := w) α) (stackLevel_nonempty hn α) hpα hα
  have hlev : ∀ E ∈ 𝓔, ∀ s, stackLevel n q w s ⊆ E → ∀ y ∈ E, y 0 = s := by
    intro E hE s hPE y hy
    obtain ⟨r, -, hEr⟩ := h𝓔.level E hE
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) s
    have h1 : z 0 = r := hEr (hPE hz)
    have h2 : y 0 = r := hEr hy
    rw [h2, ← h1, apply_zero_of_mem_stackLevel hz]
  have hcap : IsCapFamily heightZero H S {Eb, Et} := by
    refine ⟨(finite_singleton Et).insert Eb, ?_, ?_, ?_, ?_⟩
    · rintro E (rfl | rfl)
      · exact h𝓔.subset _ hEb
      · exact h𝓔.subset _ hEt
    · rintro E (rfl | rfl)
      · exact h𝓔.level _ hEb
      · exact h𝓔.level _ hEt
    · rintro E (rfl | rfl)
      · exact h𝓔.disk _ hEb
      · exact h𝓔.disk _ hEt
    · have hd : Disjoint Eb Et := Set.disjoint_left.2 fun y hyb hyt => by
        have h1 := hlev Eb hEb α hPEb y hyb
        have h2 := hlev Et hEt β hPEt y hyt
        linarith
      rintro E (rfl | rfl) E' (rfl | rfl) hne
      · exact absurd rfl hne
      · exact hd
      · exact hd.symm
      · exact absurd rfl hne
  exact exists_isPLBallFilling_of_cappedStack φ hcap hαβ hsimple hpl hside
    (hPEb.trans (subset_sUnion_of_mem (mem_insert _ _)))
    (hPEt.trans (subset_sUnion_of_mem (mem_insert_of_mem _ rfl)))

end Capping


/-! ### Off the component of the vertex -/

/-- **Off the component of the vertex, with relaxed caps** (first coordinate as height): as
`exists_isPLBallFilling_of_notMem_vertexComponent_zero`. The stack through the point misses `p`,
so its end polygons lie in single caps. -/
theorem exists_isPLBallFilling_of_notMem_vertexComponent_petal_zero
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} {a b : ℝ} (hpK : p ∈ K.space)
    (hpI : p 0 ∈ Icc a b) (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {H : Finset ℝ}
    {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b)
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsPetalCapFamily heightZero H p S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxC : x ∉ ⋃₀ 𝓔)
    (hxN : x ∉ vertexComponent K heightZero p a b) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hxK : x ∈ K.space := (hcov hxS).resolve_right hxC
  have hxab := hSab x hxS
  have hxI : x 0 ∈ Icc a b := ⟨hxab.1.le, hxab.2.le⟩
  obtain ⟨n, q, w, hpl, hsimple, hC⟩ := exists_stack_of_slab_offComplex hKf
    (fun t _ => hKS.isSurfaceEdgeAt (by norm_num) hKf) hpK hpI hv hxK hxI hxN
  have hn : n ≠ 0 := by
    have := (hsimple _ hxI).three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  have hCK : stackSide n q w a b ⊆ K.space := by
    rw [← hC]
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  have hP := (IsLevelFamily.stackLevel (u := a) (t := b) (p := q) (w := w) hn).mono_set hCK
  have hxC' : x ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x :=
    mem_connectedComponentIn ⟨hxK, hxI⟩
  rw [hC] at hxC'
  have hxP : x ∈ stackLevel n q w (x 0) := mem_stackLevel_of_mem_stackSide hxC'
  have hCH : ∀ y ∈ ⋃₀ 𝓔, heightZero y ∈ H := fun y hy => h𝓔.apply_mem hy
  -- the stack misses `p`, since its side is the component of `x`, not that of `p`
  have hpC : p ∉ stackSide n q w a b := by
    intro hp
    rw [← hC] at hp
    have hxp : x ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) p := by
      rw [← connectedComponentIn_eq hp]
      exact mem_connectedComponentIn ⟨hxK, hxI⟩
    exact hxN hxp
  -- a nearby point of `S` on the stack, off the cap heights
  obtain ⟨O, hO, hxO, hOS⟩ := hSl.exists_isOpen_inter_subset hKS
    h𝓔.isClosed_sUnion.isOpen_compl (fun z hz => (hcov hz.1).resolve_right hz.2) ⟨hxS, hxC⟩
  obtain ⟨γ, hγc, hγs, hγP⟩ := hP.curve (x 0) hxI x hxP
  have hev : ∀ᶠ s' in 𝓝 (x 0), γ s' ∈ O :=
    hγc.continuousAt.preimage_mem_nhds (by rw [hγs]; exact hO.mem_nhds hxO)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨s', hs', hs'H⟩ := (Set.Ioo_infinite (show x 0 < min (x 0 + ε) b from
    lt_min (by linarith) hxab.2)).exists_notMem_finset H
  have hs'I : s' ∈ Icc a b := ⟨by linarith [hs'.1], hs'.2.le.trans (min_le_right _ _)⟩
  have hyP : γ s' ∈ stackLevel n q w s' := hγP s' hs'I
  have hyS : γ s' ∈ S := by
    refine hOS ⟨hP.subset s' hs'I hyP, hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs'.1, hs'.2, min_le_left (x 0 + ε) b]
  have hy0 : γ s' 0 = s' := apply_zero_of_mem_stackLevel hyP
  set y := γ s' with hydef
  have hyH : y 0 ∉ H := hy0 ▸ hs'H
  have hyI : y 0 ∈ Icc a b := hy0 ▸ hs'I
  have hyP' : y ∈ stackLevel n q w (y 0) := hy0 ▸ hyP
  obtain hall | ⟨β, hβ, hβS, hβC⟩ :=
    hP.exists_good_above_of_isClosed hKS hSl hSc.isClosed h𝓔.isClosed_sUnion hCH hcov hyS hyP'
      hyH hyI
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) b
    have hzS := hall b ⟨hyI.2, le_rfl⟩ hz
    have : z 0 = b := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).2]
  obtain hall | ⟨α, hα, hαS, hαC⟩ :=
    hP.exists_good_below_of_isClosed hKS hSl hSc.isClosed h𝓔.isClosed_sUnion hCH hcov hyS hyP'
      hyH hyI
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) a
    have hzS := hall a ⟨le_rfl, hyI.1⟩ hz
    have : z 0 = a := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).1]
  have hαβ : α < β := hα.2.trans hβ.1
  refine exists_isPLBallFilling_of_cappedStack_of_petal φ h𝓔 hαβ
    (fun s hs => hsimple s ⟨hα.1.le.trans hs.1, hs.2.trans hβ.2.le⟩) hpl (fun z hz => ?_) hαC hβC
    (fun h => hpC (stackLevel_subset_stackSide ⟨hα.1.le, hα.2.le.trans hyI.2⟩ h))
    (fun h => hpC (stackLevel_subset_stackSide ⟨hyI.1.trans hβ.1.le, hβ.2.le⟩ h))
  have hzP : z ∈ stackLevel n q w (z 0) := mem_stackLevel_of_mem_stackSide hz
  rcases le_or_gt (z 0) (y 0) with h | h
  · exact hαS (z 0) ⟨hz.1.1, h⟩ hzP
  · exact hβS (z 0) ⟨h.le, hz.1.2⟩ hzP

/-- **Off the component of the vertex, with relaxed caps** (general height): as
`exists_isPLBallFilling_of_notMem_vertexComponent`, for a relaxed cap family. -/
theorem exists_isPLBallFilling_of_notMem_vertexComponent_petal
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {a b : ℝ} (hpI : ℓ p ∈ Icc a b)
    (hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Icc a b) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) (hSab : S ⊆ {x | a < ℓ x ∧ ℓ x < b})
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsPetalCapFamily ℓ H p S 𝓔)
    (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔) {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxC : x ∉ ⋃₀ 𝓔)
    (hxN : x ∉ vertexComponent K₀ ℓ p a b) :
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
  have hcap : IsPetalCapFamily heightZero H (e p) (e '' S) ((fun E => e '' E) '' 𝓔) :=
    h𝓔.image e fun y => by rw [heightZero_apply, he]
  have hcov' : e '' S ⊆ K.space ∪ ⋃₀ ((fun E => e '' E) '' 𝓔) := by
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
  have hpK : p ∈ K₀.space :=
    Geometry.SimplicialComplex.mem_space_iff.2 ⟨{p}, hp, by simp⟩
  have hpK' : e p ∈ K.space := hKs ▸ mem_image_of_mem e hpK
  have hxC' : e x ∉ ⋃₀ ((fun E => e '' E) '' 𝓔) := by
    intro h
    obtain ⟨_, ⟨E, hE, rfl⟩, hxE⟩ := mem_sUnion.1 h
    obtain ⟨y, hyE, hyx⟩ := hxE
    exact hxC (mem_sUnion.2 ⟨E, hE, e.injective hyx ▸ hyE⟩)
  have hxN' : e x ∉ vertexComponent K heightZero (e p) a b := by
    intro h
    have hsub : e.symm '' (K.space ∩ {y | heightZero y ∈ Icc a b}) ⊆
        K₀.space ∩ {y | ℓ y ∈ Icc a b} := by
      rintro _ ⟨y, ⟨hyK, hyI⟩, rfl⟩
      rw [hKs] at hyK
      obtain ⟨z, hz, rfl⟩ := hyK
      rw [e.symm_apply_apply]
      refine ⟨hz, ?_⟩
      have : heightZero (e z) = ℓ z := by rw [heightZero_apply, he]
      rw [mem_ofPred_eq, ← this]
      exact hyI
    have h1 := e.symm.continuous.continuousOn.image_connectedComponentIn_subset
      (s := K.space ∩ {y | heightZero y ∈ Icc a b})
      (⟨hpK', by rw [mem_ofPred_eq, heightZero_apply, he]; exact hpI⟩ :
        e p ∈ K.space ∩ {y | heightZero y ∈ Icc a b})
    rw [e.symm_apply_apply] at h1
    have h2 := h1.trans (connectedComponentIn_mono p hsub) (mem_image_of_mem e.symm h)
    rw [e.symm_apply_apply] at h2
    exact hxN h2
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_notMem_vertexComponent_petal_zero hKf hKS hpK'
    (by rw [he]; exact hpI) hv' φ (by
      rintro _ ⟨y, hy, rfl⟩
      simp only [he]
      exact hSab hy) hcap hcov' (mem_image_of_mem e hxS) hxC' hxN'
  refine ⟨e.symm '' B, ?_⟩
  have := hB.image e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

/-! ### The tube dichotomy with relaxed caps -/

/-- **A stack across the slab with relaxed caps** (as `exists_isPLBallFilling_of_stack_zero`),
when the stack misses `p`. -/
theorem exists_isPLBallFilling_of_stack_petal_zero
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hKS : IsLocallyPlanar K.space) {a b : ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b)
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsPetalCapFamily heightZero H p S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) {n : ℕ} {q w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n q w)
    (hsimple : ∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n q w t))
    (hCK : stackSide n q w a b ⊆ K.space) (hpC : p ∉ stackSide n q w a b) {y : Fin 3 → ℝ}
    (hyS : y ∈ S) (hyP : y ∈ stackLevel n q w (y 0)) (hyH : y 0 ∉ H) (hyI : y 0 ∈ Icc a b) :
    ∃ B, IsPLBallFilling 3 S B := by
  have hCH : ∀ y ∈ ⋃₀ 𝓔, heightZero y ∈ H := fun y hy => h𝓔.apply_mem hy
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hn : n ≠ 0 := by
    have := (hsimple _ hyI).three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  have hP := (IsLevelFamily.stackLevel (u := a) (t := b) (p := q) (w := w) hn).mono_set hCK
  obtain hall | ⟨β, hβ, hβS, hβC⟩ :=
    hP.exists_good_above_of_isClosed hKS hSl hSc.isClosed h𝓔.isClosed_sUnion hCH hcov hyS hyP hyH
      hyI
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) b
    have hzS := hall b ⟨hyI.2, le_rfl⟩ hz
    have : z 0 = b := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).2]
  obtain hall | ⟨α, hα, hαS, hαC⟩ :=
    hP.exists_good_below_of_isClosed hKS hSl hSc.isClosed h𝓔.isClosed_sUnion hCH hcov hyS hyP hyH
      hyI
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) a
    have hzS := hall a ⟨le_rfl, hyI.1⟩ hz
    have : z 0 = a := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).1]
  have hαβ : α < β := hα.2.trans hβ.1
  refine exists_isPLBallFilling_of_cappedStack_of_petal φ h𝓔 hαβ
    (fun s hs => hsimple s ⟨hα.1.le.trans hs.1, hs.2.trans hβ.2.le⟩) hpl (fun z hz => ?_) hαC hβC
    (fun h => hpC (stackLevel_subset_stackSide ⟨hα.1.le, hα.2.le.trans hyI.2⟩ h))
    (fun h => hpC (stackLevel_subset_stackSide ⟨hyI.1.trans hβ.1.le, hβ.2.le⟩ h))
  have hzP : z ∈ stackLevel n q w (z 0) := mem_stackLevel_of_mem_stackSide hz
  rcases le_or_gt (z 0) (y 0) with h | h
  · exact hαS (z 0) ⟨hz.1.1, h⟩ hzP
  · exact hβS (z 0) ⟨h.le, hz.1.2⟩ hzP

/-- **The tube dichotomy with relaxed caps** (as `exists_isPLBallFilling_or_isRimStack_zero`).
From a point of `S` above the vertex `p` and off the cap heights, either `S` bounds a ball, or `S`
contains a rim stack at `p`. A stack with no edge at `p` misses `p` (its faces miss `p`), and a
capped stack above the level of `p` has its end polygons off that level. -/
theorem exists_isPLBallFilling_or_isRimStack_petal_zero
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices) {a b : ℝ}
    (hpI : p 0 ∈ Icc a b) (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {H : Finset ℝ}
    {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b)
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsPetalCapFamily heightZero H p S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxH : x 0 ∉ H)
    (hpx : p 0 < x 0) :
    (∃ B, IsPLBallFilling 3 S B) ∨ ∃ n E β, IsRimStack K p b S 𝓔 n E β := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hCH : ∀ y ∈ ⋃₀ 𝓔, heightZero y ∈ H := fun y hy => h𝓔.apply_mem hy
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
    have hpA : p ∉ (awayComplex K p).space := by
      rw [Geometry.SimplicialComplex.mem_space_iff]
      rintro ⟨σ, hσ, hpσ⟩
      exact notMem_convexHull_of_notMem hpK hσ.1 hσ.2 hpσ
    refine Or.inl (exists_isPLBallFilling_of_stack_petal_zero hKS φ hSab h𝓔 hcov
      (hE'.isStackPlanar hab) (fun t ht => hE'.isSimplePolygon_stack hva ht) ?_ ?_ hxS hxP hxH
      ⟨by linarith [hpI.1], hxb.le⟩)
    · rw [← hE'.crossSide_eq_stackSide hva]
      intro z hz
      exact space_awayComplex_subset ((hE'.polygonSet_subset hva hz.1 hz.2).1)
    · rw [← hE'.crossSide_eq_stackSide hva]
      intro hz
      exact hpA (hE'.polygonSet_subset hva hz.1 hz.2).1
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
  obtain hall | ⟨β, hβ, hβS, hβC⟩ := (hP s₀ ⟨hs₀, by linarith⟩).exists_good_above_of_isClosed hKS
    hSl hSc.isClosed h𝓔.isClosed_sUnion hCH hcov hxS hxP hxH ⟨hs₀x.le, hxb.le⟩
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
    obtain hall | ⟨α, hα, hαS, hαC⟩ :=
      (hP s ⟨hs.1, hs.2.trans hxb.le⟩).exists_good_below_of_isClosed hKS hSl hSc.isClosed
        h𝓔.isClosed_sUnion hCH hcov hxS hxP hxH ⟨hs.2, hxb.le⟩
    · exact absurd (hall s ⟨le_rfl, hs.2⟩) hns
    refine Or.inl (exists_isPLBallFilling_of_cappedStack_of_petal φ h𝓔 (hα.2.trans hβ.1)
      (fun t ht => hsimp t ⟨by linarith [hα.1, ht.1, hs.1], by linarith [ht.2, hβ.2]⟩) hpl
      (fun z hz => ?_) hαC hβC (notMem_stackLevel_of_ne (by linarith [hα.1, hs.1]))
      (notMem_stackLevel_of_ne (by linarith [hβ.1])))
    have hzP : z ∈ stackLevel n q w (z 0) := mem_stackLevel_of_mem_stackSide hz
    rcases le_or_gt (z 0) (x 0) with h | h
    · exact hαS (z 0) ⟨hz.1.1, h⟩ hzP
    · exact hβS (z 0) ⟨h.le, hz.1.2⟩ hzP


/-! ### The touching core -/

section TouchCore

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ δ' : ℝ}

/-- **Two caps touching at `p`.** A relaxed cap family whose caps are not pairwise disjoint has
two distinct caps at the level of `p` meeting exactly in `p`. -/
theorem IsPetalCapFamily.exists_touch {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsPetalCapFamily ℓ H p S 𝓔)
    (hnd : ¬ 𝓔.PairwiseDisjoint id) :
    ∃ E₁ ∈ 𝓔, ∃ E₂ ∈ 𝓔, E₁ ≠ E₂ ∧ E₁ ⊆ {x | ℓ x = ℓ p} ∧ E₂ ⊆ {x | ℓ x = ℓ p} ∧
      E₁ ∩ E₂ = {p} := by
  simp only [Set.PairwiseDisjoint, Set.Pairwise, not_forall] at hnd
  obtain ⟨E₁, hE₁, E₂, hE₂, hne, hnd⟩ := hnd
  rcases h𝓔.touch hE₁ hE₂ hne with hd | ⟨h1, h2, h3⟩
  · exact absurd hd hnd
  refine ⟨E₁, hE₁, E₂, hE₂, hne, h1, h2, subset_antisymm h3 ?_⟩
  obtain ⟨y, hy1, hy2⟩ := Set.not_disjoint_iff.1 hnd
  have hyp : y = p := h3 ⟨hy1, hy2⟩
  rw [singleton_subset_iff, ← hyp]
  exact ⟨hy1, hy2⟩

/-- A relaxed family whose caps touch has `p` on the sphere. -/
theorem IsPetalCapFamily.mem_of_not_pairwiseDisjoint {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsPetalCapFamily ℓ H p S 𝓔)
    (hnd : ¬ 𝓔.PairwiseDisjoint id) : p ∈ S := by
  obtain ⟨E₁, hE₁, E₂, _, _, _, _, h12⟩ := h𝓔.exists_touch hnd
  have hp : p ∈ E₁ ∩ E₂ := by rw [h12]; exact mem_singleton p
  exact h𝓔.subset E₁ hE₁ hp.1

/-- A point of a PL disk is in the closure of the rest of the disk. -/
theorem PLHomeo.mem_closure_sdiff_singleton_of_closedDisk {m : ℕ} {E : Set (Fin m → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) {q : Fin m → ℝ} (hq : q ∈ E) : q ∈ closure (E \ {q}) := by
  by_contra h
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 Ψ.isPreconnected_of_closedDisk {q}
      (closure (E \ {q})) isClosed_singleton isClosed_closure
      (fun y hy => by
        by_cases hyq : y = q
        · exact Or.inl hyq
        · exact Or.inr (subset_closure ⟨hy, hyq⟩))
      (eq_empty_of_forall_notMem fun y ⟨_, hy1, hy2⟩ => h ((mem_singleton_iff.1 hy1) ▸ hy2))
    with h1 | h1
  · have h0 : (0 : Fin 2 → ℝ) ∈ closedDisk 2 := Metric.mem_closedBall_self zero_le_one
    have hh : (fun _ => (1 / 2 : ℝ)) ∈ closedDisk 2 := by
      rw [closedDisk, Metric.mem_closedBall, dist_zero_right, pi_norm_const]
      norm_num
    have e1 : ((Ψ.homeo.symm ⟨0, h0⟩ : E) : Fin m → ℝ) = q := h1 (Ψ.homeo.symm ⟨0, h0⟩).2
    have e2 : ((Ψ.homeo.symm ⟨_, hh⟩ : E) : Fin m → ℝ) = q := h1 (Ψ.homeo.symm ⟨_, hh⟩).2
    have e3 : Ψ.homeo.symm ⟨0, h0⟩ = Ψ.homeo.symm ⟨_, hh⟩ := Subtype.ext (e1.trans e2.symm)
    have e4 := congrArg (fun z : closedDisk 2 => (z : Fin 2 → ℝ)) (Ψ.homeo.symm.injective e3)
    have e5 := congrFun e4 0
    simp only at e5
    norm_num at e5
  · exact h (h1 hq)

/-- **Two planar disks of the level of `p` meeting exactly in `p`** have `p` on the rim of every
chart. -/
theorem mem_chartRim_of_inter_eq_singleton (hℓ : ℓ ≠ 0) {E₁ E₂ : Set (Fin 3 → ℝ)}
    (hE₁ : E₁ ⊆ {x | ℓ x = ℓ p}) (hE₂ : E₂ ⊆ {x | ℓ x = ℓ p}) (h12 : E₁ ∩ E₂ = {p})
    (Ψ₂ : PLHomeo E₂ (closedDisk 2)) (Ψ : PLHomeo E₁ (closedDisk 2)) : p ∈ chartRim Ψ := by
  have hp : p ∈ E₁ ∩ E₂ := by rw [h12]; exact mem_singleton p
  have hI := chartInterior_inter_eq_empty_of_level hℓ Ψ hE₁ hE₂ h12.subset
    fun h => Ψ₂.mem_closure_sdiff_singleton_of_closedDisk h
  by_contra hr
  exact (eq_empty_iff_forall_notMem.1 hI) p ⟨⟨hp.1, fun hb => hr ⟨hp.1, hb⟩⟩, hp.2⟩

/-- A finite union of polyhedral sets is polyhedral. -/
theorem isPolyhedralSet_sUnion_of_finite {𝓕 : Set (Set (Fin 3 → ℝ))} (hf : 𝓕.Finite)
    (h : ∀ E ∈ 𝓕, IsPolyhedralSet E) : IsPolyhedralSet (⋃₀ 𝓕) := by
  induction 𝓕, hf using Set.Finite.induction_on with
  | empty => simpa using (isPolyhedralSet_empty : IsPolyhedralSet (∅ : Set (Fin 3 → ℝ)))
  | @insert E 𝓕 _ _ ih =>
    rw [sUnion_insert]
    exact (h E (mem_insert _ _)).union (ih fun E' hE' => h E' (mem_insert_of_mem _ hE'))

/-- **No petal at all for a petal-free piece with relaxed caps** (as
`petals_eq_empty_of_levelCap`, without a cap through `p`): the caps through `p` form a polyhedral
set (possibly empty), the other caps are closed and miss `p`, and `finite_petals_of_inter_subset`
makes the petal set finite, so `petalCount = 0` empties it. -/
theorem petals_eq_empty_of_petalCap {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hKS : IsLocallyPlanar K.space) (hpK : p ∈ K.vertices)
    (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hSl : IsLocallyPlanar S) (hSc : IsClosed S)
    (h𝓔 : IsPetalCapFamily ℓ H p S 𝓔) (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔)
    (hpet : petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0) :
    {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 ℓ p) ℓ p) | p ∈ closure C} = ∅ := by
  classical
  set E₀ := ⋃₀ {E | E ∈ 𝓔 ∧ p ∈ E} with hE₀
  set O := (⋃₀ {E | E ∈ 𝓔 ∧ p ∉ E})ᶜ with hO
  have hOo : IsOpen O := ((h𝓔.finite.subset fun E (hE : E ∈ {E | E ∈ 𝓔 ∧ p ∉ E}) =>
    hE.1).isClosed_sUnion fun E (hE : E ∈ {E | E ∈ 𝓔 ∧ p ∉ E}) => h𝓔.isClosed hE.1).isOpen_compl
  have hcap : ∀ x ∈ O, x ∈ ⋃₀ 𝓔 → x ∈ E₀ := fun x hxO hx => by
    obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 hx
    by_cases hpE : p ∈ E
    · exact mem_sUnion.2 ⟨E, ⟨hE, hpE⟩, hxE⟩
    · exact absurd (mem_sUnion.2 ⟨E, (⟨hE, hpE⟩ : E ∈ {E | E ∈ 𝓔 ∧ p ∉ E}), hxE⟩) hxO
  have hpO : p ∈ O := fun h => by
    obtain ⟨E, ⟨-, hpE⟩, hpE'⟩ := mem_sUnion.1 h
    exact hpE hpE'
  have hE₀p : IsPolyhedralSet E₀ := isPolyhedralSet_sUnion_of_finite
    (h𝓔.finite.subset fun E hE => hE.1) fun E hE => by
      obtain ⟨Ψ⟩ := h𝓔.disk E hE.1
      exact Ψ.isPolyhedralSet_of_closedDisk.1
  have hE₀A : E₀ ⊆ levelCaps 𝓔 ℓ p := by
    rintro x ⟨E, ⟨hE, hpE⟩, hxE⟩
    refine mem_sUnion.2 ⟨E, ⟨hE, fun y hy => ?_⟩, hxE⟩
    obtain ⟨r, -, hEr⟩ := h𝓔.level E hE
    have h1 : ℓ y = r := hEr hy
    have h2 : ℓ p = r := hEr hpE
    exact h1.trans h2.symm
  have hfin := finite_petals_of_inter_subset hKf hKS hpK hoff hSl hSc hE₀p hE₀A hOo hpO
    (fun x hx => (hcov hx.1).imp id (hcap x hx.2))
    (fun x hx => hcap x hx.2 (by
      obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 hx.1
      exact mem_sUnion.2 ⟨E', hE'.1, hxE'⟩))
  exact (ncard_eq_zero hfin).1 hpet

/-- **The touching core at `p`**: the petal-free relaxed thin pieces whose caps touch and which lie
in the component of `p` in the slab together with their caps. This is the analogue of
`ThinPieceCoreAt` for touching caps; such a piece always meets the level of `p` (it contains
`p`). -/
def PetalThinTouchCoreAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔, IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 → ¬ 𝓔.PairwiseDisjoint id →
    petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0 → S ⊆ vertexComponent K₀ ℓ p a b ∪ ⋃₀ 𝓔 →
    ∃ B, IsPLBallFilling 3 S B

theorem PetalThinTouchCoreAt.mono (hc : PetalThinTouchCoreAt K₀ ℓ p δ) (h : δ' ≤ δ) :
    PetalThinTouchCoreAt K₀ ℓ p δ' :=
  fun H a b c d S 𝓔 hI hnd hpet hN => hc H a b c d S 𝓔 (hI.mono h) hnd hpet hN

/-- **The petal-free relaxed thin pieces with touching caps from the touching core.** For a radius
below the core radius and below half the gaps from `ℓ p` to the other vertex heights, `p` is the
only vertex with height in the closed slab. A piece with a point off the caps and off the
component of `p` bounds a ball (`exists_isPLBallFilling_of_notMem_vertexComponent_petal`), and the
rest is the touching core. -/
theorem exists_petalThinTouchFreeAt_of_touchCore (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) (hp : p ∈ K₀.vertices)
    (hcore : ∃ δ > 0, PetalThinTouchCoreAt K₀ ℓ p δ) :
    ∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ := by
  classical
  obtain ⟨δ₀, hδ₀, hc⟩ := hcore
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le
    ((finite_vertices_of_finite hK₀f).toFinset.filter fun v => v ≠ p)
    (fun v => |ℓ v - ℓ p| / 2) fun v hv => by
      have hv' := Finset.mem_filter.1 hv
      have hvK : v ∈ K₀.vertices := (Set.Finite.mem_toFinset _).1 hv'.1
      have : ℓ v ≠ ℓ p := fun h => hv'.2 (hinj hvK hp h)
      have := abs_pos.2 (sub_ne_zero.2 this)
      linarith
  refine ⟨min δ₀ η, lt_min hδ₀ hη, fun H a b c d S 𝓔 hI hnd hpet => ?_⟩
  have hδa := hI.le_a
  have hδb := hI.b_le
  have hδη := min_le_right δ₀ η
  have hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Icc a b := by
    intro v hvK hvp hvI
    have h1 := hηle v (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hvK, hvp⟩)
    have h2 : 0 < |ℓ v - ℓ p| := abs_pos.2 (sub_ne_zero.2 fun h => hvp (hinj hvK hp h))
    have h3 : |ℓ v - ℓ p| ≤ min δ₀ η := by
      rw [abs_le]
      constructor <;> linarith [hvI.1, hvI.2]
    linarith
  by_cases hN : S ⊆ vertexComponent K₀ ℓ p a b ∪ ⋃₀ 𝓔
  · exact hc H a b c d S 𝓔 (hI.mono (min_le_left _ _)) hnd hpet hN
  obtain ⟨x, hxS, hx⟩ := not_subset.1 hN
  rw [mem_union, not_or] at hx
  exact exists_isPLBallFilling_of_notMem_vertexComponent_petal hK₀f hK₀ hℓ hp
    ⟨hI.a_lt.le, hI.lt_b.le⟩ hv hI.sphere hI.slab hI.caps hI.cover hxS hx.2 hx.1

end TouchCore

/-! ### The touching rim case -/

section TouchRim

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- **A rim stack with relaxed caps all of whose edges start at `p`** bounds a ball
(`IsRimStack.exists_isPLBallFilling_of_forall`): its top polygon lies above the level of `p`, so
in one cap, and that cap alone is a cap family. -/
theorem IsRimStack.exists_isPLBallFilling_of_forall_of_petal (h : IsRimStack K p b S 𝓔 n E β)
    {a : ℝ} (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) {H : Finset ℝ}
    (φ : PLHomeo S (diskBoundary 3)) (h𝓔 : IsPetalCapFamily heightZero H p S 𝓔)
    (hall : ∀ j < n, (E j).1 = p) : ∃ B, IsPLBallFilling 3 S B := by
  have hn : n ≠ 0 := (h.cycle β ⟨h.lt_top, h.top_lt.le⟩).ne_zero
  obtain ⟨Et, hEt, hPEt⟩ := h𝓔.exists_subset_of_notMem
    (isPreconnected_stackLevel (n := n) (p := crossStackBase E) (w := crossStackDir E) β)
    (stackLevel_nonempty hn β) (notMem_stackLevel_of_ne h.lt_top.ne) h.top
  have hR : IsRimStack K p b S {Et} n E β :=
    { h with top := hPEt.trans (subset_sUnion_of_mem (mem_singleton Et)) }
  have hcap : IsCapFamily heightZero H S {Et} :=
    ⟨finite_singleton Et, fun _ hE => (mem_singleton_iff.1 hE) ▸ h𝓔.subset Et hEt,
      fun _ hE => (mem_singleton_iff.1 hE) ▸ h𝓔.level Et hEt,
      fun _ hE => (mem_singleton_iff.1 hE) ▸ h𝓔.disk Et hEt, pairwiseDisjoint_singleton _ _⟩
  exact hR.exists_isPLBallFilling_of_forall hv hap φ hcap hall

end TouchRim

/-- **The touching rim case**, with the first coordinate as height: a petal-free relaxed thin
piece `S` in the component of `p` together with its caps, with no petal at all at `p`, two caps
`E₁ ≠ E₂` at the level of `p` meeting exactly in `p` (on the rim of every chart of each), and a rim
stack at `p` with an edge not starting at `p`, bounds a ball. This is the analogue of
`RimCapFillingZero` for touching caps: the hypotheses are those of `PetalThinTouchCoreAt` after
the change of coordinates, with `p` the only vertex of height in `[a, b]`. The statement is true
(`rimTouchFillingZero_of_ballFilling`). -/
def RimTouchFillingZero : Prop :=
  ∀ (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (a b c d : ℝ) (H : Finset ℝ)
    (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ))) (n : ℕ)
    (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (β : ℝ) (E₁ E₂ : Set (Fin 3 → ℝ)),
    K.faces.Finite → Nonempty (PLHomeo K.space (diskBoundary 3)) → p ∈ K.vertices →
    (∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) → a < p 0 → p 0 < b →
    (∀ h ∈ H, h ≠ p 0 → ∀ v ∈ K.vertices, v 0 ≠ h) →
    c < p 0 → p 0 < d → (∀ h ∈ H, h ≠ p 0 → h ∉ Icc c d) →
    Nonempty (PLHomeo S (diskBoundary 3)) → (∀ x ∈ S, a < x 0 ∧ x 0 < b) →
    IsPetalCapFamily heightZero H p S 𝓔 → S ⊆ K.space ∪ ⋃₀ 𝓔 →
    {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p) |
      p ∈ closure C} = ∅ →
    S ⊆ vertexComponent K heightZero p a b ∪ ⋃₀ 𝓔 →
    IsRimStack K p b S 𝓔 n E β → (∃ j < n, (E j).1 ≠ p) →
    E₁ ∈ 𝓔 → E₂ ∈ 𝓔 → E₁ ≠ E₂ → E₁ ⊆ {x | x 0 = p 0} → E₂ ⊆ {x | x 0 = p 0} → E₁ ∩ E₂ = {p} →
    (∀ Ψ : PLHomeo E₁ (closedDisk 2), p ∈ chartRim Ψ) →
    (∀ Ψ : PLHomeo E₂ (closedDisk 2), p ∈ chartRim Ψ) → ∃ B, IsPLBallFilling 3 S B

theorem rimTouchFillingZero_of_ballFilling (hB : BallFilling 3) : RimTouchFillingZero :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    hB hS
/-- **A touching core piece with a point above `p` off the cap heights bounds a ball**, given the
touching rim case (general height `ℓ`, transported to the first coordinate). As
`exists_isPLBallFilling_of_rimStackFilling_upper`, for relaxed caps that touch. -/
theorem exists_isPLBallFilling_of_rimTouchFilling_upper (hrim : RimTouchFillingZero)
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {a b c d : ℝ} {H : Finset ℝ} (hap : a < ℓ p)
    (hpb : ℓ p < b) (hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Icc a b)
    (hheights : ∀ h ∈ H, h ≠ ℓ p → ∀ v ∈ K₀.vertices, ℓ v ≠ h) (hcp : c < ℓ p) (hpd : ℓ p < d)
    (hoff : ∀ h ∈ H, h ≠ ℓ p → h ∉ Icc c d) {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) (hSab : S ⊆ {x | a < ℓ x ∧ ℓ x < b})
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsPetalCapFamily ℓ H p S 𝓔)
    (htouch : ¬ 𝓔.PairwiseDisjoint id) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔)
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
  have hcap : IsPetalCapFamily heightZero H (e p) (e '' S) 𝓔' :=
    h𝓔.image e fun y => by rw [heightZero_apply, he]
  have htouch' : ¬ 𝓔'.PairwiseDisjoint id := fun hd =>
    htouch (IsPetalCapFamily.pairwiseDisjoint_of_image e hd)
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
    rcases exists_isPLBallFilling_or_isRimStack_petal_zero hKf hKS hpV (a := a) (b := b)
      (by rw [he]; exact ⟨hap.le, hpb.le⟩) hv' φ hSab' hcap hcov' (mem_image_of_mem e hxS)
      (by rw [he]; exact hxH) (by rw [he, he]; exact hpx) with hB | ⟨n, E, β, hR⟩
    · exact hB
    by_cases hall : ∀ j < n, (E j).1 = e p
    · exact hR.exists_isPLBallFilling_of_forall_of_petal hv' (by rw [he]; exact hap) φ hcap hall
    push Not at hall
    obtain ⟨E₁, hE₁, E₂, hE₂, h12, hE₁l, hE₂l, hI⟩ := hcap.exists_touch htouch'
    have hoff' : ∀ v ∈ K.vertices, v ≠ e p → heightZero v ≠ heightZero (e p) :=
      fun v hvK hvp hvl => hv' v hvK hvp (by
        change v 0 = e p 0 at hvl
        rw [hvl, he]
        exact ⟨hap.le, hpb.le⟩)
    have hSl' : IsLocallyPlanar (e '' S) := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
    have hSc' : IsClosed (e '' S) := φ.isPolyhedralSet_of_diskBoundary.2.isClosed
    obtain ⟨Ψ₁⟩ := hcap.disk E₁ hE₁
    obtain ⟨Ψ₂⟩ := hcap.disk E₂ hE₂
    have hz : heightZero ≠ 0 := fun h => by
      have := congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] ℝ => f (Pi.single 0 1)) h
      simp [heightZero_apply] at this
    exact hrim K (e p) a b c d H (e '' S) 𝓔' n E β E₁ E₂ hKf hK hpV hv' (by rw [he]; exact hap)
      (by rw [he]; exact hpb) hheights' (by rw [he]; exact hcp) (by rw [he]; exact hpd)
      (by rw [he]; exact hoff) ⟨φ⟩ hSab' hcap hcov'
      (petals_eq_empty_of_petalCap hKf hKS hpV hoff' hSl' hSc' hcap hcov' hpet') hN' hR
      hall hE₁ hE₂ h12 hE₁l hE₂l hI (mem_chartRim_of_inter_eq_singleton hz hE₁l hE₂l hI Ψ₂)
      (mem_chartRim_of_inter_eq_singleton hz hE₂l hE₁l (by rw [inter_comm, hI]) Ψ₁)
  refine ⟨e.symm '' B, ?_⟩
  have := hB.image e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

/-- **The touching core from the touching rim case**, at every vertex, with the radius half the
gaps from `ℓ p` to the other vertex heights (as `exists_thinPieceCoreAt_of_rimStackFilling`). A
piece has a point off the cap heights and off the level of `p`. Above `p`, the relaxed tube
dichotomy and the touching rim case apply after the change of coordinates
(`exists_isPLBallFilling_of_rimTouchFilling_upper`); below `p`, the same holds for `-ℓ`. -/
theorem exists_petalThinTouchCoreAt_of_rimTouchFilling (hrim : RimTouchFillingZero)
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) :
    ∃ δ > 0, PetalThinTouchCoreAt K₀ ℓ p δ := by
  classical
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le
    ((finite_vertices_of_finite hK₀f).toFinset.filter fun v => v ≠ p)
    (fun v => |ℓ v - ℓ p| / 2) fun v hv => by
      have hv' := Finset.mem_filter.1 hv
      have hvK : v ∈ K₀.vertices := (Set.Finite.mem_toFinset _).1 hv'.1
      have : ℓ v ≠ ℓ p := fun h => hv'.2 (hinj hvK hp h)
      have := abs_pos.2 (sub_ne_zero.2 this)
      linarith
  refine ⟨η, hη, fun H a b c d S 𝓔 hI htouch hpet hN => ?_⟩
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
    refine exists_isPLBallFilling_of_rimTouchFilling_upper hrim hK₀f hK₀ (neg_ne_zero.2 hℓ) hp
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
        by rw [hneg]; linarith [(hI.slab hy).1]⟩) hI.caps.neg htouch hI.cover
      (by rw [levelCaps_neg, petalCount_neg]; exact hpet) (by rw [vertexComponent_neg]; exact hN)
      hxS (fun hx => by
        obtain ⟨h₀, hh₀, he⟩ := Finset.mem_image.1 hx
        rw [hneg, neg_inj] at he
        exact hxF.2 (he ▸ hh₀)) (by rw [hneg, hneg]; linarith)
  · exact exists_isPLBallFilling_of_rimTouchFilling_upper hrim hK₀f hK₀ hℓ hp hI.a_lt hI.lt_b hv
      hI.heights hI.c_lt hI.lt_d hI.off hI.sphere hI.slab hI.caps htouch hI.cover hpet hN hxS
      hxF.2 hgt

/-- **The petal-free relaxed thin pieces with touching caps from the touching rim case**, at every
vertex, for some radius. -/
theorem exists_petalThinTouchFreeAt_of_rimTouchFilling (hrim : RimTouchFillingZero)
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) :
    ∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ :=
  exists_petalThinTouchFreeAt_of_touchCore hK₀f hK₀ hℓ hinj hp
    (exists_petalThinTouchCoreAt_of_rimTouchFilling hrim hK₀f hK₀ hℓ hinj hp)

/-! ### The reduction -/

/-- **The rim-touch reduction**: the rim-cap case (`RimCapFillingZero`), the touching rim case
(`RimTouchFillingZero`), and at every saddle vertex the blocked relaxed thin pieces for some
radius. -/
def AlexanderSaddleRimTouchReduction : Prop :=
  RimCapFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) → ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ

/-- The rim-touch reduction gives the rim-cap reduction: the touching pieces come from the
touching rim case (`exists_petalThinTouchFreeAt_of_rimTouchFilling`). -/
theorem alexanderSaddleRimCapReduction_of_rimTouchReduction
    (h : AlexanderSaddleRimTouchReduction) : AlexanderSaddleRimCapReduction :=
  ⟨h.1, fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi =>
    ⟨exists_petalThinTouchFreeAt_of_rimTouchFilling h.2.1 hKf hK₀ hℓ hinj hp,
      h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi⟩⟩

/-- **Alexander's theorem from the rim-touch reduction.** -/
theorem ballFilling_three_of_saddleRimTouchReduction (h : AlexanderSaddleRimTouchReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleRimCapReduction (alexanderSaddleRimCapReduction_of_rimTouchReduction h)

/-- The rim-touch reduction is equivalent to Alexander's theorem. -/
theorem alexanderSaddleRimTouchReduction_iff : AlexanderSaddleRimTouchReduction ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_saddleRimTouchReduction, fun hB =>
    ⟨rimCapFillingZero_of_ballFilling hB, rimTouchFillingZero_of_ballFilling hB,
      fun _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ hI _ _ _ _ _ => hB hI.sphere⟩⟩⟩
end FCT.Geometry
