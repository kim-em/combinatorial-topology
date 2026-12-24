module

public import FCT.Alexander.Supply
public import FCT.Alexander.VertexCone

/-!
# The thin piece at a local extremum of the height

Part of the base case of the height induction of the native Alexander theorem (PLAN §5.2 W3,
step 10; Hatcher, *Notes on Basic 3-Manifold Topology*, Lemma 1.2, the local maximum and minimum
pictures). The one-vertex case was reduced to a thin piece around the vertex `p`
(`AlexanderThinPieceCase`, `FCT.Alexander.ThinPiece`). This file discharges it at the vertices
where the height has a **local extremum**, and reduces Alexander's theorem to the saddle vertices.

The vertex-free case (AX48, `exists_isPLBallFilling_of_vertexFree`) finds a long tube of `S` in a
slab of `K₀` and caps it by two planar disks. Here the slab contains the vertex `p`, which is a
local maximum, and the slab part of `|K₀|` splits into two closed disjoint pieces
(`space_inter_slab_eq_starAbove_union`): the star of `p` above the slab, a cone, and the slab
parts of the faces away from `p`. The tube argument only looks at the component of the slab it
starts in, so it runs with the level polygons of that component, and it is stated here for any
family of level sets with the properties it uses:

* **Good intervals of levels** (`IsLevelFamily`, `IsLevelFamily.exists_good_above`,
  `IsLevelFamily.exists_good_below`): a family of preconnected level sets `P s ⊆ T`, `s ∈ [u, t]`,
  swept by continuous curves. Starting at a level polygon through a point of `S` off the caps, the
  levels contained in `S` form an interval, and at an end inside `(u, t)` the level set lies in
  the caps. The real-variable part is `exists_end_above_of_good`.
* **Away from the vertex** (`awayComplex`, `exists_stack_of_slab_awayComplex`): the faces of `K`
  missing `p` form a subcomplex. It is not a surface (its boundary is the link of `p`), but it
  satisfies the edge condition `IsSurfaceEdgeAt` at the levels of the slab, which is all the slab
  decomposition of `FCT.Alexander.SlabStack` needs (`exists_stack_of_slab_of_edge`). So the
  components of the slab missing the star are stacks.
* **The star** (`starSlice_eq_image`): its level slices are homothetic images of one slice, so
  they form a level family up to the vertex level.
* **Capping**: two caps on a stack (`exists_isPLBallFilling_of_cappedStack`) or one cap on the
  cone at `p` (`exists_isPLBallFilling_of_cappedCone`, through `exists_isPLBallFilling_cone_of_max`)
  give a PL sphere inside `S`, hence equal to `S`.

Main results:
* **`exists_isPLBallFilling_of_localMax`** and **`exists_isPLBallFilling_of_localMin`**: the
  one-vertex case at a local extremum, for any cap heights (caps at the vertex level included);
* **`alexanderThinPieceAt_of_localMax`**, **`alexanderThinPieceAt_of_localMin`**: the thin-piece
  case at a local extremum, with the radius half the gap to the neighbour heights;
* **`AlexanderSaddlePieceCase`** (the thin-piece case at vertices with a neighbour above and a
  neighbour below) and **`alexanderThinPieceCase_of_saddlePieceCase`**,
  **`ballFilling_three_of_saddlePieceCase`**, `alexanderSaddlePieceCase_iff`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

/-! ### Intervals of good levels -/

section GoodInterval

/-- **The upper end of an interval of good levels.** Let `g` be a property of levels holding at
`x₀`, closed under limits from below, and spreading to nearby levels at every good level where `c`
fails. Then either every level of `[x₀, t]` is good, or the good levels above `x₀` form an
interval `[x₀, β]` with `β < t` and `c β`. -/
theorem exists_end_above_of_good {g c : ℝ → Prop} {x₀ t : ℝ} (hxt : x₀ ≤ t) (hx : g x₀)
    (hopen : ∀ s ∈ Icc x₀ t, g s → ¬ c s → ∃ δ > 0, ∀ s' ∈ Icc x₀ t, |s' - s| < δ → g s')
    (hclos : ∀ s ∈ Ioc x₀ t, (∀ s' ∈ Ico x₀ s, g s') → g s) :
    (∀ s ∈ Icc x₀ t, g s) ∨ ∃ β ∈ Ico x₀ t, (∀ s ∈ Icc x₀ β, g s) ∧ c β := by
  classical
  set T := {s | s ∈ Icc x₀ t ∧ ∀ s' ∈ Icc x₀ s, g s'} with hTdef
  have hT0 : x₀ ∈ T := ⟨⟨le_rfl, hxt⟩, fun s' hs' => le_antisymm hs'.2 hs'.1 ▸ hx⟩
  have hTb : BddAbove T := ⟨t, fun s hs => hs.1.2⟩
  obtain ⟨β, hβdef⟩ : ∃ β, β = sSup T := ⟨_, rfl⟩
  have hxβ : x₀ ≤ β := hβdef ▸ le_csSup hTb hT0
  have hβt : β ≤ t := hβdef ▸ csSup_le ⟨_, hT0⟩ fun s hs => hs.1.2
  have hbelow : ∀ s ∈ Ico x₀ β, g s := fun s hs => by
    obtain ⟨s'', hs''T, hss⟩ := exists_lt_of_lt_csSup ⟨_, hT0⟩ (hβdef ▸ hs.2)
    exact hs''T.2 s ⟨hs.1, hss.le⟩
  have hgβ : g β := by
    rcases eq_or_lt_of_le hxβ with h | h
    · exact h ▸ hx
    · exact hclos β ⟨h, hβt⟩ hbelow
  have hall : ∀ s ∈ Icc x₀ β, g s := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with h | h
    · exact h ▸ hgβ
    · exact hbelow s ⟨hs.1, h⟩
  rcases eq_or_lt_of_le hβt with hβ | hβ
  · exact Or.inl (hβ ▸ hall)
  by_cases hc : c β
  · exact Or.inr ⟨β, ⟨hxβ, hβ⟩, hall, hc⟩
  exfalso
  obtain ⟨δ, hδ, hδg⟩ := hopen β ⟨hxβ, hβt⟩ hgβ hc
  have hs₂ : min (β + δ / 2) t ∈ T := by
    refine ⟨⟨le_min (by linarith) (by linarith), min_le_right _ _⟩, fun s'' hs'' => ?_⟩
    rcases le_or_gt s'' β with h | h
    · exact hall s'' ⟨hs''.1, h⟩
    · refine hδg s'' ⟨hs''.1, hs''.2.trans (min_le_right _ _)⟩ ?_
      rw [abs_lt]
      constructor <;> linarith [hs''.2, min_le_left (β + δ / 2) t]
  have h1 := le_csSup hTb hs₂
  have h2 : β < min (β + δ / 2) t := lt_min (by linarith) hβ
  linarith

/-- **The lower end of an interval of good levels** (`exists_end_above_of_good` for `-s`). -/
theorem exists_end_below_of_good {g c : ℝ → Prop} {u x₀ : ℝ} (hux : u ≤ x₀) (hx : g x₀)
    (hopen : ∀ s ∈ Icc u x₀, g s → ¬ c s → ∃ δ > 0, ∀ s' ∈ Icc u x₀, |s' - s| < δ → g s')
    (hclos : ∀ s ∈ Ico u x₀, (∀ s' ∈ Ioc s x₀, g s') → g s) :
    (∀ s ∈ Icc u x₀, g s) ∨ ∃ α ∈ Ioc u x₀, (∀ s ∈ Icc α x₀, g s) ∧ c α := by
  obtain h | ⟨β, hβ, hall, hc⟩ := exists_end_above_of_good (g := fun s => g (-s))
    (c := fun s => c (-s)) (x₀ := -x₀) (t := -u) (by linarith) (by simpa using hx)
    (fun s hs hgs hcs => by
      obtain ⟨δ, hδ, hδg⟩ := hopen (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hgs hcs
      refine ⟨δ, hδ, fun s' hs' hss => hδg (-s') ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ ?_⟩
      rw [show -s' - -s = -(s' - s) by ring, abs_neg]
      exact hss)
    (fun s hs h => by
      refine hclos (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ fun s' hs' => ?_
      simpa using h (-s') ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
  · exact Or.inl fun s hs => by simpa using h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · refine Or.inr ⟨-β, ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, fun s hs => ?_, hc⟩
    simpa using hall (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

end GoodInterval

/-! ### Level families -/

/-- A **level family** of `T` over `[u, t]`: preconnected sets `P s ⊆ T` in the levels
`{x₀ = s}`, swept by continuous curves (every point of `P s` lies on a curve through all the `P s'`).
The level polygons of a stack (`stackLevel`) and the level slices of a cone are examples. -/
structure IsLevelFamily (T : Set (Fin 3 → ℝ)) (P : ℝ → Set (Fin 3 → ℝ)) (u t : ℝ) : Prop where
  subset : ∀ s ∈ Icc u t, P s ⊆ T
  level : ∀ s ∈ Icc u t, ∀ y ∈ P s, y 0 = s
  isPreconnected : ∀ s ∈ Icc u t, IsPreconnected (P s)
  curve : ∀ s ∈ Icc u t, ∀ y ∈ P s, ∃ γ : ℝ → Fin 3 → ℝ, Continuous γ ∧ γ s = y ∧
    ∀ s' ∈ Icc u t, γ s' ∈ P s'

namespace IsLevelFamily

variable {T S : Set (Fin 3 → ℝ)} {P : ℝ → Set (Fin 3 → ℝ)} {u t : ℝ} {H : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- The level polygons of a stack form a level family of its side. -/
theorem stackLevel {n : ℕ} {p w : ℕ → Fin 2 → ℝ} (hn : n ≠ 0) :
    IsLevelFamily (stackSide n p w u t) (stackLevel n p w) u t where
  subset _ hs := stackLevel_subset_stackSide hs
  level _ _ _ hy := apply_zero_of_mem_stackLevel hy
  isPreconnected s _ := isPreconnected_stackLevel s
  curve _ _ _ hy := by
    obtain ⟨γ, hγ, hγs, hγP⟩ := exists_curve_stackLevel hn hy
    exact ⟨γ, hγ, hγs, fun s' _ => hγP s'⟩

theorem mono_set {T' : Set (Fin 3 → ℝ)} (hP : IsLevelFamily T P u t) (hT : T ⊆ T') :
    IsLevelFamily T' P u t :=
  ⟨fun s hs => (hP.subset s hs).trans hT, hP.level, hP.isPreconnected, hP.curve⟩

variable (hP : IsLevelFamily T P u t) (hT : IsLocallyPlanar T) (hSl : IsLocallyPlanar S)
  (hSc : IsClosed S) (h𝓔 : IsCapFamily heightZero H S 𝓔) (hcov : S ⊆ T ∪ ⋃₀ 𝓔)
include hP hT hSl hSc h𝓔 hcov

/-- **Off the cap heights, a level set is inside `S` or disjoint from it** (invariance of domain
at the points of `S` off the caps). -/
theorem subset_of_inter_nonempty {s : ℝ} (hs : s ∈ Icc u t) (hsH : s ∉ H)
    (hne : (P s ∩ S).Nonempty) : P s ⊆ S := by
  classical
  have hoff : ∀ y ∈ P s, y ∉ ⋃₀ 𝓔 := fun y hy hyC => hsH (hP.level s hs y hy ▸ h𝓔.apply_mem hyC)
  have hopen : ∀ y, y ∈ S → y ∉ ⋃₀ 𝓔 → ∃ O, IsOpen O ∧ y ∈ O ∧ T ∩ O ⊆ S :=
    fun y hy hyC => hSl.exists_isOpen_inter_subset hT h𝓔.isClosed_sUnion.isOpen_compl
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
theorem eventually_subset {s : ℝ} (hs : s ∈ Icc u t) (hPS : P s ⊆ S) {y : Fin 3 → ℝ}
    (hyP : y ∈ P s) (hyC : y ∉ ⋃₀ 𝓔) :
    ∃ δ > 0, ∀ s' ∈ Icc u t, |s' - s| < δ → P s' ⊆ S := by
  classical
  have hyS := hPS hyP
  obtain ⟨O, hO, hyO, hOS⟩ := hSl.exists_isOpen_inter_subset hT h𝓔.isClosed_sUnion.isOpen_compl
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
  refine hP.subset_of_inter_nonempty hT hSl hSc h𝓔 hcov hs' hs'H ⟨γ s', hγP s' hs', ?_⟩
  refine hOS ⟨hP.subset s' hs' (hγP s' hs'), hball ?_⟩
  rw [Real.dist_eq]
  linarith [min_le_left δ₁ δ₂]

omit hT hSl h𝓔 hcov in
/-- **Levels in the closure of good levels are good.** -/
theorem subset_of_mem_closure {s : ℝ} (hs : s ∈ Icc u t) {A : Set ℝ} (hA : A ⊆ Icc u t)
    (hsA : s ∈ closure A) (hAS : ∀ s'' ∈ A, P s'' ⊆ S) : P s ⊆ S := by
  intro y hyP
  obtain ⟨γ, hγc, hγs, hγP⟩ := hP.curve s hs y hyP
  rw [← hγs]
  exact hSc.closure_subset (map_mem_closure hγc hsA fun s'' hs'' => hAS s'' hs'' (hγP s'' (hA hs'')))

/-- **The good levels above a point of `S` off the caps.** If `x ∈ S` lies in its level set
`P (x 0)` and off the cap heights, then either every level set of `[x 0, t]` lies in `S`, or those
of an interval `[x 0, β]` with `β < t` do and `P β` lies in the caps. -/
theorem exists_good_above {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxP : x ∈ P (x 0)) (hxH : x 0 ∉ H)
    (hx : x 0 ∈ Icc u t) :
    (∀ s ∈ Icc (x 0) t, P s ⊆ S) ∨
      ∃ β ∈ Ioo (x 0) t, (∀ s ∈ Icc (x 0) β, P s ⊆ S) ∧ P β ⊆ ⋃₀ 𝓔 := by
  have hsub : Icc (x 0) t ⊆ Icc u t := fun s hs => ⟨hx.1.trans hs.1, hs.2⟩
  have hx0 : P (x 0) ⊆ S := hP.subset_of_inter_nonempty hT hSl hSc h𝓔 hcov hx hxH ⟨x, hxP, hxS⟩
  have hxC : x ∉ ⋃₀ 𝓔 := fun h => hxH (h𝓔.apply_mem h)
  obtain h | ⟨β, hβ, hall, hc⟩ := exists_end_above_of_good (g := fun s => P s ⊆ S)
    (c := fun s => P s ⊆ ⋃₀ 𝓔) hx.2 hx0
    (fun s hs hg hc => by
      obtain ⟨y, hyP, hyC⟩ := not_subset.1 hc
      obtain ⟨δ, hδ, hδP⟩ := hP.eventually_subset hT hSl hSc h𝓔 hcov (hsub hs) hg hyP hyC
      exact ⟨δ, hδ, fun s' hs' hss => hδP s' (hsub hs') hss⟩)
    (fun s hs h => hP.subset_of_mem_closure hSc (A := Ico (x 0) s) (hsub ⟨hs.1.le, hs.2⟩)
      (fun s' hs' => hsub ⟨hs'.1, hs'.2.le.trans hs.2⟩)
      ((closure_Ico hs.1.ne).symm ▸ right_mem_Icc.2 hs.1.le) h)
  · exact Or.inl h
  · refine Or.inr ⟨β, ⟨lt_of_le_of_ne hβ.1 fun he => hxC (hc (he ▸ hxP)), hβ.2⟩, hall, hc⟩

/-- **The good levels below a point of `S` off the caps.** -/
theorem exists_good_below {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxP : x ∈ P (x 0)) (hxH : x 0 ∉ H)
    (hx : x 0 ∈ Icc u t) :
    (∀ s ∈ Icc u (x 0), P s ⊆ S) ∨
      ∃ α ∈ Ioo u (x 0), (∀ s ∈ Icc α (x 0), P s ⊆ S) ∧ P α ⊆ ⋃₀ 𝓔 := by
  have hsub : Icc u (x 0) ⊆ Icc u t := fun s hs => ⟨hs.1, hs.2.trans hx.2⟩
  have hx0 : P (x 0) ⊆ S := hP.subset_of_inter_nonempty hT hSl hSc h𝓔 hcov hx hxH ⟨x, hxP, hxS⟩
  have hxC : x ∉ ⋃₀ 𝓔 := fun h => hxH (h𝓔.apply_mem h)
  obtain h | ⟨α, hα, hall, hc⟩ := exists_end_below_of_good (g := fun s => P s ⊆ S)
    (c := fun s => P s ⊆ ⋃₀ 𝓔) hx.1 hx0
    (fun s hs hg hc => by
      obtain ⟨y, hyP, hyC⟩ := not_subset.1 hc
      obtain ⟨δ, hδ, hδP⟩ := hP.eventually_subset hT hSl hSc h𝓔 hcov (hsub hs) hg hyP hyC
      exact ⟨δ, hδ, fun s' hs' hss => hδP s' (hsub hs') hss⟩)
    (fun s hs h => hP.subset_of_mem_closure hSc (A := Ioc s (x 0)) (hsub ⟨hs.1, hs.2.le⟩)
      (fun s' hs' => hsub ⟨hs.1.trans hs'.1.le, hs'.2⟩)
      ((closure_Ioc hs.2.ne).symm ▸ left_mem_Icc.2 hs.2.le) h)
  · exact Or.inl h
  · refine Or.inr ⟨α, ⟨hα.1, lt_of_le_of_ne hα.2 fun he => hxC (hc (he ▸ hxP))⟩, hall, hc⟩

end IsLevelFamily

/-! ### Capping a stack or a cone -/

section Capping

variable {S : Set (Fin 3 → ℝ)} {H : Finset ℝ} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **A capped stack inside `S` is `S`.** If the side of a planar stack over `[α, β]` (simple at
every level) lies in the PL sphere `S` and its two end polygons lie in caps of `S`, then the stack
capped by the planar fillings of its end polygons (which lie in those caps) is all of `S`, and it
bounds a ball. -/
theorem exists_isPLBallFilling_of_cappedStack (φ : PLHomeo S (diskBoundary 3))
    (h𝓔 : IsCapFamily heightZero H S 𝓔) {n : ℕ} {p w : ℕ → Fin 2 → ℝ} {α β : ℝ} (hαβ : α < β)
    (hsimple : ∀ s ∈ Icc α β, IsSimplePolygon (stackPolygon n p w s)) (hpl : IsStackPlanar n p w)
    (hside : stackSide n p w α β ⊆ S) (hα : stackLevel n p w α ⊆ ⋃₀ 𝓔)
    (hβ : stackLevel n p w β ⊆ ⋃₀ 𝓔) : ∃ B, IsPLBallFilling 3 S B := by
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSp := φ.isPreconnected_of_diskBoundary_three
  have hn : n ≠ 0 := by
    have := (hsimple α ⟨le_rfl, hαβ.le⟩).three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  obtain ⟨Et, hEt, hPEt⟩ := IsPreconnected.exists_subset_of_subset_sUnion
    (isPreconnected_stackLevel (n := n) (p := p) (w := w) β) (stackLevel_nonempty hn β)
    h𝓔.finite (fun E hE => h𝓔.isClosed hE) h𝓔.disjoint hβ
  obtain ⟨Eb, hEb, hPEb⟩ := IsPreconnected.exists_subset_of_subset_sUnion
    (isPreconnected_stackLevel (n := n) (p := p) (w := w) α) (stackLevel_nonempty hn α)
    h𝓔.finite (fun E hE => h𝓔.isClosed hE) h𝓔.disjoint hα
  have hlev : ∀ E ∈ 𝓔, ∀ s, stackLevel n p w s ⊆ E → ∀ y ∈ E, y 0 = s := by
    intro E hE s hPE y hy
    obtain ⟨r, -, hEr⟩ := h𝓔.level E hE
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := p) (w := w) s
    have h1 : z 0 = r := hEr (hPE hz)
    have h2 : y 0 = r := hEr hy
    rw [h2, ← h1, apply_zero_of_mem_stackLevel hz]
  obtain ⟨Db, hDb⟩ := (hsimple β ⟨hαβ.le, le_rfl⟩).exists_isPLBallFilling
  obtain ⟨Da, hDa⟩ := (hsimple α ⟨le_rfl, hαβ.le⟩).exists_isPLBallFilling
  obtain ⟨B, hB⟩ := exists_stack_filling hαβ hsimple hpl hDa hDb
  obtain ⟨Ψt⟩ := h𝓔.disk Et hEt
  obtain ⟨Ψb⟩ := h𝓔.disk Eb hEb
  have htop : FCT.Geometry.prism {β} Db ⊆ Et :=
    prism_subset_of_subset_disk Ψt (hlev Et hEt β hPEt) hDb hPEt
  have hbot : FCT.Geometry.prism {α} Da ⊆ Eb :=
    prism_subset_of_subset_disk Ψb (hlev Eb hEb α hPEb) hDa hPEb
  have hYS : stackSphere n p w α β Da Db ⊆ S :=
    union_subset (union_subset (hbot.trans (h𝓔.subset Eb hEb)) hside)
      (htop.trans (h𝓔.subset Et hEt))
  obtain ⟨ψ⟩ := hB.nonempty_plHomeo_diskBoundary
  obtain ⟨y, hy⟩ := stackLevel_nonempty hn (p := p) (w := w) α
  have hYeq := (isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo).eq_of_subset hSl hYS
    (hB.frontier_eq ▸ isClosed_frontier) hSp
    ⟨y, Or.inl (Or.inr (stackLevel_subset_stackSide ⟨le_rfl, hαβ.le⟩ hy))⟩
  exact ⟨B, hYeq ▸ hB⟩

/-- **A capped cone inside `S` is `S`.** Let `p` be a vertex of `K` whose neighbours all lie below
the level `α < p 0`, with no vertex at the level `α`. If the star of `p` above `α` lies in the PL
sphere `S` and its level-`α` slice (a simple polygon) lies in the caps of `S`, then the cone capped
by the planar filling of the slice (inside the cap) is all of `S`, and it bounds the cone over the
filling. -/
theorem exists_isPLBallFilling_of_cappedCone {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hp : p ∈ K.vertices)
    {α : ℝ} (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → heightZero v < α)
    (hα : α < heightZero p) (hoff : ∀ v ∈ K.vertices, heightZero v ≠ α)
    (φ : PLHomeo S (diskBoundary 3)) (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hcone : starAbove K heightZero p α ⊆ S) (hcap : starSlice K heightZero p α ⊆ ⋃₀ 𝓔) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSp := φ.isPreconnected_of_diskBoundary_three
  obtain ⟨l, hl, hlev, -, hfill⟩ :=
    exists_isPLBallFilling_cone_of_max hKf hKS hp hlow hα le_rfl hoff
  have hcomp := connectedComponentIn_slab_eq_starAbove hlow hα hKf hp (le_refl (heightZero p))
  rw [hcomp] at hlev hfill
  have hlS : polygonSet l = starSlice K heightZero p α := hlev
  have hl0 : ∀ y ∈ polygonSet l, y 0 = α := fun y hy => (hlS ▸ hy : y ∈ starSlice _ _ _ _).2
  have hne : (polygonSet l).Nonempty := polygonSet_nonempty fun h => by
    have := hl.three_le_length
    simp [h] at this
  obtain ⟨E, hE, hlE⟩ := IsPreconnected.exists_subset_of_subset_sUnion
    (isPreconnected_polygonSet l) hne h𝓔.finite (fun E hE => h𝓔.isClosed hE) h𝓔.disjoint
    (hlS ▸ hcap)
  obtain ⟨r, -, hEr⟩ := h𝓔.level E hE
  have hE0 : ∀ y ∈ E, y 0 = α := by
    obtain ⟨y₀, hy₀⟩ := hne
    have h1 : y₀ 0 = r := hEr (hlE hy₀)
    intro y hy
    have h2 : y 0 = r := hEr hy
    rw [h2, ← h1, hl0 y₀ hy₀]
  -- the planar filling of the slice polygon lies in the cap
  have hinj : InjOn tailAffine₃ (polygonSet l) := fun x hx y hy h =>
    eq_of_tail_eq (hl0 x hx) (hl0 y hy) h
  obtain ⟨D₂, hD₂⟩ := (hl.map_of_injOn tailAffine₃ hinj).exists_isPLBallFilling
  have hprism : FCT.Geometry.prism {α} (polygonSet (l.map tailAffine₃)) = polygonSet l := by
    rw [polygonSet_map]
    exact (eq_prism_singleton_image_tail hl0).symm
  obtain ⟨Ψ⟩ := h𝓔.disk E hE
  have hDE : FCT.Geometry.prism {α} D₂ ⊆ E :=
    prism_subset_of_subset_disk Ψ hE0 hD₂ (hprism ▸ hlE)
  have hQD := hD₂.subset
  obtain ⟨-, Φ, hΦ⟩ := hD₂
  have hrim := chartRim_levelPrism α Φ hΦ hQD
  have hB := hfill (FCT.Geometry.prism {α} D₂) (fun x hx => mem_singleton_iff.1 hx.1)
    ((PLHomeo.levelPrism α D₂).trans Φ) (hrim.trans hprism)
  have hYS : FCT.Geometry.prism {α} D₂ ∪ starAbove K heightZero p α ⊆ S :=
    union_subset (hDE.trans (h𝓔.subset E hE)) hcone
  obtain ⟨ψ⟩ := hB.nonempty_plHomeo_diskBoundary
  have hYeq := (isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo).eq_of_subset hSl hYS
    (hB.frontier_eq ▸ isClosed_frontier) hSp ⟨p, Or.inr (mem_starAbove_self hp hα.le)⟩
  exact ⟨_, hYeq ▸ hB⟩

end Capping

/-! ### The faces away from a vertex -/

section Away

variable {m : ℕ}

/-- In the union of two disjoint closed sets, the component of a point of the second one is its
component in the second one. -/
theorem connectedComponentIn_union_eq_right {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {x : X} (hx : x ∈ B) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn B x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_right)
  have hsub : connectedComponentIn (A ∪ B) x ⊆ B := by
    refine subset_left_of_isPreconnected hB hA isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (union_comm A B).le) ?_
      (mem_connectedComponentIn (Or.inr hx)) hx
    rw [hAB.symm.inter_eq, inter_empty]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (Or.inr hx)) hsub

/-- The subcomplex of the faces of `K` missing `p`. -/
def awayComplex (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (p : Fin m → ℝ) :
    Geometry.SimplicialComplex ℝ (Fin m → ℝ) where
  faces := {s | s ∈ K.faces ∧ p ∉ s}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hp⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun u hus hu =>
      ⟨K.down_closed hs hus hu, fun h => hp (hus h)⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {p : Fin m → ℝ}

theorem mem_awayComplex_faces {s : Finset (Fin m → ℝ)} :
    s ∈ (awayComplex K p).faces ↔ s ∈ K.faces ∧ p ∉ s :=
  Iff.rfl

theorem finite_awayComplex_faces (hKf : K.faces.Finite) : (awayComplex K p).faces.Finite :=
  hKf.subset fun _ hs => hs.1

theorem mem_vertices_of_mem_awayComplex {v : Fin m → ℝ} (hv : v ∈ (awayComplex K p).vertices) :
    v ∈ K.vertices ∧ v ≠ p :=
  ⟨hv.1, fun h => hv.2 (h ▸ Finset.mem_singleton_self v)⟩

/-- The slab part of the faces away from `p` is the slab part of `|awayComplex K p|`. -/
theorem slabAway_eq_space_awayComplex_inter (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (c d : ℝ) :
    slabAway K ℓ p c d = (awayComplex K p).space ∩ {y | ℓ y ∈ Icc c d} := by
  ext x
  rw [mem_slabAway_iff, mem_inter_iff, Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨σ, hσ, hp, hx, hxcd⟩
    exact ⟨⟨σ, ⟨hσ, hp⟩, hx⟩, hxcd⟩
  · rintro ⟨⟨σ, ⟨hσ, hp⟩, hx⟩, hxcd⟩
    exact ⟨σ, hσ, hp, hx, hxcd⟩

/-- **The faces away from a local maximum satisfy the edge condition above its neighbours.** If
`|K|` is locally planar and every neighbour of `p` lies below `c ≤ r`, an edge missing `p` and
crossing the level `r` is not in the link of `p`, so its two triangles miss `p`. -/
theorem isSurfaceEdgeAt_awayComplex (hm : 1 < m) (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {c r : ℝ}
    (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < c) (hcr : c ≤ r) :
    IsSurfaceEdgeAt (awayComplex K p) ℓ r := by
  rintro a b hab ⟨he, hpe⟩ hcross
  obtain ⟨c', d', hca, hcb, hda, hdb, hcd, hc, hd, hall⟩ := hS.edge_faces hm hKf hab he
  have hpa : a ≠ p := fun h => hpe (h ▸ Finset.mem_insert_self a {b})
  have hpb : b ≠ p := fun h => hpe (h ▸ by simp)
  -- a triangle at `p` on the edge would put both ends below the level
  have hnot : ∀ w, ({a, b, w} : Finset (Fin m → ℝ)) ∈ K.faces → p ∉ ({a, b, w} : Finset _) := by
    intro w hw hpw
    have h1 := hlow _ hw hpw a (by simp) hpa
    have h2 := hlow _ hw hpw b (by simp) hpb
    nlinarith
  refine ⟨c', d', hca, hcb, hda, hdb, hcd, ⟨hc, hnot c' hc⟩, ⟨hd, hnot d' hd⟩, fun s hs hes => ?_⟩
  exact hall s hs.1 hes

/-- **The components of a slab missing the star of a local maximum are stacks.** Let `|K|` be
locally planar, every neighbour of the vertex `p` below the level `a < p 0 ≤ b`, and no other
vertex at a height in `[a, b]`. Then the component of every point of the slab parts of the faces
away from `p` in `|K| ∩ {a ≤ x₀ ≤ b}` is the side of a planar stack, simple at every level. -/
theorem exists_stack_of_slab_awayComplex {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {p : Fin 3 → ℝ} (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space) {a b : ℝ}
    (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → heightZero v < a)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hpa : a < heightZero p)
    (hpb : heightZero p ≤ b) {x : Fin 3 → ℝ} (hx : x ∈ slabAway K heightZero p a b) :
    ∃ n q w, IsStackPlanar n q w ∧ (∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n q w t)) ∧
      connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x = stackSide n q w a b := by
  have hsplit := space_inter_slab_eq_starAbove_union hlow hpa hpb
  have hcomp : connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x =
      connectedComponentIn ((awayComplex K p).space ∩ {y | y 0 ∈ Icc a b}) x := by
    have h1 : K.space ∩ {y | y 0 ∈ Icc a b} = starAbove K heightZero p a ∪
        slabAway K heightZero p a b := hsplit
    rw [h1, connectedComponentIn_union_eq_right (isClosed_starAbove hKf) (isClosed_slabAway hKf)
      (disjoint_starAbove_slabAway hlow) hx, slabAway_eq_space_awayComplex_inter]
    rfl
  have hx' : x ∈ (awayComplex K p).space ∩ {y | y 0 ∈ Icc a b} :=
    slabAway_eq_space_awayComplex_inter (K := K) heightZero a b ▸ hx
  rw [hcomp]
  exact exists_stack_of_slab_of_edge (finite_awayComplex_faces hKf)
    (fun t ht => isSurfaceEdgeAt_awayComplex (by norm_num) hKf hS hlow ht.1)
    (fun v hv' => hv v (mem_vertices_of_mem_awayComplex hv').1 (mem_vertices_of_mem_awayComplex hv').2)
    (hpa.le.trans hpb) hx'.1 hx'.2

end Away

/-! ### The slices of the star of a local maximum -/

section StarSlices

variable {m : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ}
  {p : Fin m → ℝ} {u : ℝ}

/-- **The slices of the star are homothetic.** If every neighbour of `p` lies below `u < ℓ p`, the
slice of the star of `p` at a level `s ∈ [u, ℓ p]` is the image of its slice at `u` under the
homothety from `p` of ratio `(ℓ p - s) / (ℓ p - u)`. -/
theorem starSlice_eq_image (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < u)
    (hu : u < ℓ p) (hX : (starSlice K ℓ p u).Nonempty) {s : ℝ} (hs : s ∈ Icc u (ℓ p)) :
    starSlice K ℓ p s =
      (fun z => p + ((ℓ p - s) / (ℓ p - u)) • (z - p)) '' starSlice K ℓ p u := by
  have hpos : 0 < ℓ p - u := by linarith
  ext y
  constructor
  · rintro ⟨hyA, hys⟩
    have hys' : ℓ y = s := hys
    obtain ⟨σ, hσ, hpσ, hyσ, -⟩ := mem_starAbove_iff.1 hyA
    by_cases hyp : y = p
    · obtain ⟨z, hz⟩ := hX
      have hsp : s = ℓ p := by rw [← hys', hyp]
      refine ⟨z, hz, ?_⟩
      simp only [hsp, sub_self, zero_div, zero_smul, add_zero, hyp]
    · obtain ⟨z, hzσ, hzu, θ, hθ, rfl⟩ :=
        exists_of_mem_starAbove hlow hu hσ hpσ hyσ (hs.1.trans hys'.ge) hyp
      refine ⟨z, ⟨mem_starAbove_iff.2 ⟨σ, hσ, hpσ, hzσ, hzu.ge⟩, hzu⟩, ?_⟩
      have hℓ : (1 - θ) * ℓ p + θ * ℓ z = s := by
        rw [← hys']
        simp only [map_add, map_smul, smul_eq_mul]
      have hθe : (ℓ p - s) / (ℓ p - u) = θ := by
        rw [div_eq_iff hpos.ne', ← hℓ, hzu]
        ring
      simp only [hθe]
      module
  · rintro ⟨z, ⟨hzA, hzu⟩, rfl⟩
    have hzu' : ℓ z = u := hzu
    obtain ⟨σ, hσ, hpσ, hzσ, -⟩ := mem_starAbove_iff.1 hzA
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (ℓ p - s) / (ℓ p - u) := ⟨_, rfl⟩
    have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg (by linarith [hs.2]) hpos.le
    have hθ1 : θ ≤ 1 := hθ ▸ (div_le_one₀ hpos).2 (by linarith [hs.1])
    have hθe : θ * (ℓ p - u) = ℓ p - s := by rw [hθ]; field_simp
    rw [← hθ]
    have hval : ℓ (p + θ • (z - p)) = s := by
      simp only [map_add, map_smul, map_sub, smul_eq_mul, hzu']
      linarith
    have hmem : p + θ • (z - p) ∈ convexHull ℝ (σ : Set (Fin m → ℝ)) := by
      refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hpσ) hzσ
        ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
      module
    exact ⟨mem_starAbove_iff.2 ⟨σ, hσ, hpσ, hmem, hval.ge⟩, hval⟩

/-- A point of the star above `u` lies in the slice of the star at its own height. -/
theorem mem_starSlice_apply {y : Fin m → ℝ} (hy : y ∈ starAbove K ℓ p u) :
    y ∈ starSlice K ℓ p (ℓ y) := by
  obtain ⟨σ, hσ, hpσ, hyσ, -⟩ := mem_starAbove_iff.1 hy
  exact ⟨mem_starAbove_iff.2 ⟨σ, hσ, hpσ, hyσ, le_rfl⟩, rfl⟩

end StarSlices

/-- **The slices of the star of a local maximum form a level family** over `[u, p 0]`. -/
theorem isLevelFamily_starSlice {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hp : p ∈ K.vertices)
    {u : ℝ} (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → heightZero v < u)
    (hu : u < heightZero p) :
    IsLevelFamily K.space (starSlice K heightZero p) u (p 0) := by
  obtain ⟨hXc, hX⟩ := isPreconnected_starSlice hlow hu hKf hS hp
  have himg := fun s (hs : s ∈ Icc u (p 0)) => starSlice_eq_image hlow hu hX hs
  have hpos : 0 < p 0 - u := by
    have : heightZero p = p 0 := rfl
    linarith
  refine ⟨fun s _ y hy => starAbove_subset_space hy.1, fun s _ y hy => hy.2, fun s hs => ?_,
    fun s hs y hy => ?_⟩
  · rw [himg s hs]
    exact hXc.image _ (Continuous.continuousOn (by fun_prop))
  · rw [himg s hs] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨fun s' => p + ((heightZero p - s') / (heightZero p - u)) • (z - p),
      by fun_prop, rfl, fun s' hs' => ?_⟩
    rw [himg s' hs']
    exact ⟨z, hz, rfl⟩

/-! ### The one-vertex case at a local maximum, in coordinates -/

/-- A PL sphere of `ℝ³` has points off any finitely many levels `{x₀ = h}`. -/
theorem exists_mem_apply_zero_notMem {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    (F : Finset ℝ) : ∃ x ∈ S, x 0 ∉ F := by
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hSp := φ.isPreconnected_of_diskBoundary_three
  have hSn := φ.nonempty_of_diskBoundary_three
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ := hSn
  refine not_subset_level hSl hSc ⟨y, hy⟩ (y 0) fun z hz => ?_
  by_contra hne
  have hI : IsPreconnected ((fun x : Fin 3 → ℝ => x 0) '' S) :=
    hSp.image _ (continuous_apply 0).continuousOn
  have hsub : ∀ c d, c ∈ (fun x : Fin 3 → ℝ => x 0) '' S → d ∈ (fun x : Fin 3 → ℝ => x 0) '' S →
      Icc c d ⊆ F := fun c d hc hd r hr => by
    obtain ⟨x', hx', hx'r⟩ := hI.Icc_subset hc hd hr
    rw [← hx'r]
    exact hcon x' hx'
  rcases lt_or_gt_of_ne (Ne.symm hne) with h | h
  · exact (Set.Icc_infinite h).mono (hsub _ _ (mem_image_of_mem _ hy) (mem_image_of_mem _ hz))
      F.finite_toSet
  · exact (Set.Icc_infinite h).mono (hsub _ _ (mem_image_of_mem _ hz) (mem_image_of_mem _ hy))
      F.finite_toSet

/-- **The one-vertex case at a local maximum, with the first coordinate as height.** Let `K` be a
finite complex with locally planar space, `p` a vertex all of whose neighbours lie below `a`, with
`a < p 0 < b` and no other vertex height in `(a, b)`, and let `S` be a PL sphere in the slab
`a < x₀ < b` with a cap family `𝓔` (at any heights) such that `S ⊆ |K| ∪ ⋃ 𝓔`. Then `S` bounds a
PL ball. A point of `S` off the caps lies either in the star of `p`, whose slices form a level
family up to `p`, or in a component of the slab missing the star, which is a stack; the good levels
through it end in caps, or (in the star) reach `p`, and the capped stack or cone is `S`. -/
theorem exists_isPLBallFilling_of_localMax_zero {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hp : p ∈ K.vertices)
    {a b : ℝ} (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → heightZero v < a)
    (hpab : p 0 ∈ Ioo a b) (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Ioo a b) {H : Finset ℝ}
    {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b)
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hSn := φ.nonempty_of_diskBoundary_three
  have hp0 : heightZero p = p 0 := rfl
  -- the extreme heights of `S`
  obtain ⟨xm, hxmS, hxm⟩ := hSc.exists_isMinOn hSn (continuous_apply 0).continuousOn
  obtain ⟨xM, hxMS, hxM⟩ := hSc.exists_isMaxOn hSn (continuous_apply 0).continuousOn
  have hu : ∀ y ∈ S, xm 0 ≤ y 0 := fun y hy => hxm hy
  have ht : ∀ y ∈ S, y 0 ≤ xM 0 := fun y hy => hxM hy
  -- if `S` misses the level of `p`, the vertex-free case applies
  by_cases hlo : p 0 < xm 0
  · refine exists_isPLBallFilling_of_vertexFree_zero hKf hKS (a := p 0) (b := b)
      (fun v hv' hva => ?_) φ (fun x hx => ⟨hlo.trans_le (hu x hx), (hSab x hx).2⟩) h𝓔 hcov
    by_cases hvp : v = p
    · rw [hvp] at hva
      exact lt_irrefl _ hva.1
    · exact hv v hv' hvp ⟨hpab.1.trans hva.1, hva.2⟩
  by_cases hhi : xM 0 < p 0
  · refine exists_isPLBallFilling_of_vertexFree_zero hKf hKS (a := a) (b := p 0)
      (fun v hv' hva => ?_) φ (fun x hx => ⟨(hSab x hx).1, (ht x hx).trans_lt hhi⟩) h𝓔 hcov
    by_cases hvp : v = p
    · rw [hvp] at hva
      exact lt_irrefl _ hva.2
    · exact hv v hv' hvp ⟨hva.1, hva.2.trans hpab.2⟩
  push Not at hlo hhi
  have hau := (hSab xm hxmS).1
  have htb := (hSab xM hxMS).2
  obtain ⟨u', hu'def⟩ : ∃ u' : ℝ, u' = (a + xm 0) / 2 := ⟨_, rfl⟩
  obtain ⟨t', ht'def⟩ : ∃ t' : ℝ, t' = (xM 0 + b) / 2 := ⟨_, rfl⟩
  have hau' : a < u' := by rw [hu'def]; linarith
  have hu'm : u' < xm 0 := by rw [hu'def]; linarith
  have hMt' : xM 0 < t' := by rw [ht'def]; linarith
  have ht'b : t' < b := by rw [ht'def]; linarith
  have hlow' : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → heightZero v < u' :=
    fun σ hσ hpσ v hv' hvp => (hlow σ hσ hpσ v hv' hvp).trans hau'
  have hu'p : u' < heightZero p := by rw [hp0]; linarith
  have hpt' : heightZero p ≤ t' := by rw [hp0]; linarith
  -- a point of `S` off the caps and off the level of `p`
  obtain ⟨x, hxS, hxF⟩ := exists_mem_apply_zero_notMem φ (insert (p 0) H)
  have hxH : x 0 ∉ H := fun h => hxF (Finset.mem_insert_of_mem h)
  have hxp0 : x 0 ≠ p 0 := fun h => hxF (h ▸ Finset.mem_insert_self _ _)
  have hxC : x ∉ ⋃₀ 𝓔 := fun h => hxH (h𝓔.apply_mem h)
  have hxK : x ∈ K.space := (hcov hxS).resolve_right hxC
  have hxI : x 0 ∈ Icc u' t' := ⟨by linarith [hu x hxS], by linarith [ht x hxS]⟩
  have hsplit := space_inter_slab_eq_starAbove_union hlow' hu'p hpt'
  have hxs : x ∈ starAbove K heightZero p u' ∪ slabAway K heightZero p u' t' :=
    hsplit ▸ (⟨hxK, hxI⟩ : x ∈ K.space ∩ {y | heightZero y ∈ Icc u' t'})
  rcases hxs with hxA | hxA
  · -- `x` lies in the star of `p`: the slices of the star form a level family up to `p`
    have hxle : x 0 ≤ p 0 := by
      obtain ⟨σ, hσ, hpσ, hxσ, -⟩ := mem_starAbove_iff.1 hxA
      exact apply_le_of_mem_convexHull hlow' hu'p hσ hpσ hxσ
    have hxlt : x 0 < p 0 := lt_of_le_of_ne hxle hxp0
    have hP := isLevelFamily_starSlice hKf hKS hp hlow' hu'p
    have hxP : x ∈ starSlice K heightZero p (x 0) := mem_starSlice_apply hxA
    have hxI' : x 0 ∈ Icc u' (p 0) := ⟨hxI.1, hxle⟩
    have hgood : ∀ y ∈ starAbove K heightZero p u', ∀ α β, (∀ s ∈ Icc α β,
        starSlice K heightZero p s ⊆ S) → y 0 ∈ Icc α β → y ∈ S := fun y hy α β h hyαβ =>
      h (y 0) hyαβ (mem_starSlice_apply hy)
    -- below `x`, the good levels end in a cap
    obtain hall | ⟨α, hα, hαS, hαC⟩ :=
      hP.exists_good_below hKS hSl hSc.isClosed h𝓔 hcov hxS hxP hxH hxI'
    · exfalso
      obtain ⟨y, hy⟩ := (isPreconnected_starSlice hlow' hu'p hKf hKS hp).2
      have hyS := hall u' ⟨le_rfl, hxI.1⟩ hy
      have : y 0 = u' := hy.2
      linarith [hu y hyS]
    have hlowα : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → heightZero v < α :=
      fun σ hσ hpσ v hv' hvp => (hlow' σ hσ hpσ v hv' hvp).trans hα.1
    rcases hP.exists_good_above hKS hSl hSc.isClosed h𝓔 hcov hxS hxP hxH hxI' with
      hall | ⟨β, hβ, hβS, hβC⟩
    · -- the good levels reach `p`: the star above `α`, capped, is `S`
      refine exists_isPLBallFilling_of_cappedCone hKf hKS hp hlowα (by rw [hp0]; linarith [hα.2])
        (fun v hv' he => ?_) φ h𝓔 (fun y hy => ?_) hαC
      · by_cases hvp : v = p
        · rw [hvp, hp0] at he
          linarith [hα.2]
        · have hv0 : v 0 = α := he
          exact hv v hv' hvp ⟨by linarith [hα.1], by linarith [hα.2, hxI.2]⟩
      · obtain ⟨σ, hσ, hpσ, hyσ, hαy⟩ := mem_starAbove_iff.1 hy
        have hyle : y 0 ≤ p 0 := apply_le_of_mem_convexHull hlow' hu'p hσ hpσ hyσ
        have hyA : y ∈ starAbove K heightZero p u' :=
          mem_starAbove_iff.2 ⟨σ, hσ, hpσ, hyσ, hα.1.le.trans hαy⟩
        have hαy' : α ≤ y 0 := hαy
        rcases le_or_gt (y 0) (x 0) with h | h
        · exact hgood y hyA α (x 0) hαS ⟨hαy', h⟩
        · exact hgood y hyA (x 0) (p 0) hall ⟨h.le, hyle⟩
    · -- the good levels end in a cap below `p`: the slab `[α, β]` is vertex-free there
      have hαβ : α < β := hα.2.trans hβ.1
      have hvαβ : ∀ v ∈ K.vertices, v 0 ∉ Icc α β := fun v hv' hvI => by
        by_cases hvp : v = p
        · rw [hvp] at hvI
          linarith [hvI.2, hβ.2]
        · exact hv v hv' hvp ⟨by linarith [hvI.1, hα.1], by linarith [hvI.2, hβ.2]⟩
      have hxαβ : x 0 ∈ Icc α β := ⟨hα.2.le, hβ.1.le⟩
      obtain ⟨n, q, w, hpl, hsimple, hC⟩ := exists_stack_of_slab hKf hKS hvαβ hαβ.le hxK hxαβ
      -- the component of `x` stays in the star
      have hCA : connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc α β}) x ⊆
          starAbove K heightZero p u' := by
        refine subset_left_of_isPreconnected (isClosed_starAbove hKf)
          (isClosed_slabAway (ℓ := heightZero) (p := p) (c := u') (d := t') hKf)
          isPreconnected_connectedComponentIn ?_ ?_
          (mem_connectedComponentIn ⟨hxK, hxαβ⟩) hxA
        · intro y hy
          obtain ⟨hyK, hyI⟩ := connectedComponentIn_subset _ _ hy
          have h1 : α ≤ y 0 := hyI.1
          have h2 : y 0 ≤ β := hyI.2
          have h3 : p 0 ≤ t' := hpt'
          have : y ∈ K.space ∩ {y | heightZero y ∈ Icc u' t'} :=
            ⟨hyK, ⟨show u' ≤ y 0 by linarith [hα.1], show y 0 ≤ t' by linarith [hβ.2]⟩⟩
          rwa [hsplit] at this
        · rw [(disjoint_starAbove_slabAway hlow').inter_eq, inter_empty]
      have hCS : ∀ y ∈ stackSide n q w α β, y ∈ S := by
        intro y hy
        have hyC : y ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc α β}) x := hC ▸ hy
        have hyI := (connectedComponentIn_subset _ _ hyC).2
        rcases le_or_gt (y 0) (x 0) with h | h
        · exact hgood y (hCA hyC) α (x 0) hαS ⟨hyI.1, h⟩
        · exact hgood y (hCA hyC) (x 0) β hβS ⟨h.le, hyI.2⟩
      have hend : ∀ s ∈ Icc α β, stackLevel n q w s ⊆ starSlice K heightZero p s := by
        intro s hs y hy
        have hyC : y ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc α β}) x :=
          hC ▸ stackLevel_subset_stackSide hs hy
        have h0 : y 0 = s := apply_zero_of_mem_stackLevel hy
        have := mem_starSlice_apply (hCA hyC)
        rwa [heightZero_apply, h0] at this
      exact exists_isPLBallFilling_of_cappedStack φ h𝓔 hαβ hsimple hpl hCS
        ((hend α ⟨le_rfl, hαβ.le⟩).trans hαC) ((hend β ⟨hαβ.le, le_rfl⟩).trans hβC)
  · -- `x` lies away from the star: its component is a stack
    obtain ⟨n, q, w, hpl, hsimple, hC⟩ := exists_stack_of_slab_awayComplex hKf hKS hlow'
      (fun v hv' hvp hvI => hv v hv' hvp ⟨by linarith [hvI.1], by linarith [hvI.2]⟩) hu'p hpt' hxA
    have hn : n ≠ 0 := by
      have := (hsimple _ hxI).three_le_length
      simp only [stackPolygon, List.length_map, List.length_range] at this
      omega
    have hCK : stackSide n q w u' t' ⊆ K.space := by
      rw [← hC]
      exact (connectedComponentIn_subset _ _).trans inter_subset_left
    have hP := (IsLevelFamily.stackLevel (u := u') (t := t') (p := q) (w := w) hn).mono_set hCK
    have hxC' : x ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc u' t'}) x :=
      mem_connectedComponentIn ⟨hxK, hxI⟩
    rw [hC] at hxC'
    have hxP : x ∈ stackLevel n q w (x 0) := mem_stackLevel_of_mem_stackSide hxC'
    obtain hall | ⟨β, hβ, hβS, hβC⟩ :=
      hP.exists_good_above hKS hSl hSc.isClosed h𝓔 hcov hxS hxP hxH hxI
    · exfalso
      obtain ⟨y, hy⟩ := stackLevel_nonempty hn (p := q) (w := w) t'
      have hyS := hall t' ⟨hxI.2, le_rfl⟩ hy
      have : y 0 = t' := apply_zero_of_mem_stackLevel hy
      linarith [ht y hyS]
    obtain hall | ⟨α, hα, hαS, hαC⟩ :=
      hP.exists_good_below hKS hSl hSc.isClosed h𝓔 hcov hxS hxP hxH hxI
    · exfalso
      obtain ⟨y, hy⟩ := stackLevel_nonempty hn (p := q) (w := w) u'
      have hyS := hall u' ⟨le_rfl, hxI.1⟩ hy
      have : y 0 = u' := apply_zero_of_mem_stackLevel hy
      linarith [hu y hyS]
    have hαβ : α < β := hα.2.trans hβ.1
    refine exists_isPLBallFilling_of_cappedStack φ h𝓔 hαβ
      (fun s hs => hsimple s ⟨hα.1.le.trans hs.1, hs.2.trans hβ.2.le⟩) hpl (fun y hy => ?_) hαC hβC
    have hyP : y ∈ stackLevel n q w (y 0) := mem_stackLevel_of_mem_stackSide hy
    rcases le_or_gt (y 0) (x 0) with h | h
    · exact hαS (y 0) ⟨hy.1.1, h⟩ hyP
    · exact hβS (y 0) ⟨h.le, hy.1.2⟩ hyP

/-! ### A general height -/

/-- **The one-vertex case at a local maximum.** Let `K₀` triangulate a PL 2-sphere, `ℓ ≠ 0` a
height and `p` a vertex all of whose neighbours lie below `a`, with `a < ℓ p < b` and no other
vertex height in `(a, b)`. Every PL sphere `S` in the slab `a < ℓ < b` with a cap family `𝓔` at
any heights `H` such that `S ⊆ K₀.space ∪ ⋃ 𝓔` bounds a PL ball. -/
theorem exists_isPLBallFilling_of_localMax {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {a b : ℝ}
    (hlow : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < a) (hpab : ℓ p ∈ Ioo a b)
    (hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Ioo a b) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) (hSab : S ⊆ {x | a < ℓ x ∧ ℓ x < b})
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily ℓ H S 𝓔) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔) :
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
  have hlow' : ∀ σ' ∈ K.faces, e p ∈ σ' → ∀ v' ∈ σ', v' ≠ e p → heightZero v' < a := by
    intro σ' hσ' hpσ' v' hv' hvp
    obtain ⟨σ, hσ, hσe⟩ := Geometry.SimplicialComplex.mem_map_faces.1 hσ'
    have hv'' : v' ∈ e '' (σ : Set (Fin 3 → ℝ)) := by rw [hσe]; exact hv'
    have hp'' : e p ∈ e '' (σ : Set (Fin 3 → ℝ)) := by rw [hσe]; exact hpσ'
    obtain ⟨v, hvσ, rfl⟩ := hv''
    obtain ⟨w, hwσ, hwe⟩ := hp''
    have hw : w = p := e.injective hwe
    rw [heightZero_apply, he]
    exact hlow σ hσ (hw ▸ hwσ) v hvσ fun h => hvp (h ▸ rfl)
  have hv' : ∀ v' ∈ K.vertices, v' ≠ e p → v' 0 ∉ Ioo a b := by
    rw [hKv]
    rintro _ ⟨v, hv'', rfl⟩ hvp
    rw [he]
    exact hv v hv'' fun h => hvp (h ▸ rfl)
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_localMax_zero hKf hKS (hKv ▸ mem_image_of_mem e hp)
    hlow' (by rw [he]; exact hpab) hv' φ (by
      rintro _ ⟨y, hy, rfl⟩
      rw [he]
      exact hSab hy) hcap hcov'
  refine ⟨e.symm '' B, ?_⟩
  have := hB.image e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

/-- A cap family for `ℓ` is a cap family for `-ℓ`, at the opposite heights. -/
theorem IsCapFamily.neg {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily ℓ H S 𝓔) :
    IsCapFamily (-ℓ) (H.image Neg.neg) S 𝓔 := by
  classical
  refine ⟨h𝓔.finite, h𝓔.subset, fun E hE => ?_, h𝓔.disk, h𝓔.disjoint⟩
  obtain ⟨h, hh, hEh⟩ := h𝓔.level E hE
  refine ⟨-h, Finset.mem_image_of_mem _ hh, fun x hx => ?_⟩
  have hx' : ℓ x = h := hEh hx
  show (-ℓ) x = -h
  rw [← hx']
  rfl

/-- **The one-vertex case at a local minimum** (the maximum case for `-ℓ`). -/
theorem exists_isPLBallFilling_of_localMin {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {a b : ℝ}
    (hhigh : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → b < ℓ v) (hpab : ℓ p ∈ Ioo a b)
    (hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Ioo a b) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) (hSab : S ⊆ {x | a < ℓ x ∧ ℓ x < b})
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily ℓ H S 𝓔) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔) :
    ∃ B, IsPLBallFilling 3 S B := by
  have hneg : ∀ y, (-ℓ) y = -(ℓ y) := fun y => rfl
  refine exists_isPLBallFilling_of_localMax hK₀f hK₀ (neg_ne_zero.2 hℓ) hp (a := -b) (b := -a)
    (fun σ hσ hpσ v hv' hvp => by rw [hneg]; linarith [hhigh σ hσ hpσ v hv' hvp])
    ⟨by rw [hneg]; linarith [hpab.2], by rw [hneg]; linarith [hpab.1]⟩
    (fun v hv' hvp hva => hv v hv' hvp ⟨by rw [hneg] at hva; linarith [hva.2],
      by rw [hneg] at hva; linarith [hva.1]⟩) hS
    (fun x hx => ⟨by rw [hneg]; linarith [(hSab hx).2], by rw [hneg]; linarith [(hSab hx).1]⟩)
    h𝓔.neg hcov

/-! ### The thin-piece case at local extrema -/

/-- **The thin-piece case at a local maximum**, with the radius half the gap from `ℓ p` to the
heights of the lower vertices. -/
theorem alexanderThinPieceAt_of_localMax {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices)
    (hmax : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < ℓ p) :
    ∃ δ > 0, AlexanderThinPieceAt K₀ ℓ p δ := by
  classical
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_le
    ((finite_vertices_of_finite hK₀f).toFinset.filter fun v => ℓ v < ℓ p)
    (fun v => (ℓ p - ℓ v) / 2) fun v hv => by
      have := (Finset.mem_filter.1 hv).2
      linarith
  refine ⟨δ, hδ, fun H _ a b c d hδa hδb hap hpb hsing _ _ _ S hS hSab 𝓔 h𝓔 hcov => ?_⟩
  refine exists_isPLBallFilling_of_localMax hK₀f hK₀ hℓ hp (fun σ hσ hpσ v hv hvp => ?_)
    ⟨hap, hpb⟩ (fun v hv hvp hva => hvp (hsing v hv hva)) hS hSab h𝓔 hcov
  have hvK : v ∈ K₀.vertices := K₀.down_closed hσ (Finset.singleton_subset_iff.2 hv) (by simp)
  have hlt := hmax σ hσ hpσ v hv hvp
  have := hδle v (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hvK, hlt⟩)
  linarith

/-- **The thin-piece case at a local minimum**, with the radius half the gap from `ℓ p` to the
heights of the upper vertices. -/
theorem alexanderThinPieceAt_of_localMin {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices)
    (hmin : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ p < ℓ v) :
    ∃ δ > 0, AlexanderThinPieceAt K₀ ℓ p δ := by
  classical
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_le
    ((finite_vertices_of_finite hK₀f).toFinset.filter fun v => ℓ p < ℓ v)
    (fun v => (ℓ v - ℓ p) / 2) fun v hv => by
      have := (Finset.mem_filter.1 hv).2
      linarith
  refine ⟨δ, hδ, fun H _ a b c d hδa hδb hap hpb hsing _ _ _ S hS hSab 𝓔 h𝓔 hcov => ?_⟩
  refine exists_isPLBallFilling_of_localMin hK₀f hK₀ hℓ hp (fun σ hσ hpσ v hv hvp => ?_)
    ⟨hap, hpb⟩ (fun v hv hvp hva => hvp (hsing v hv hva)) hS hSab h𝓔 hcov
  have hvK : v ∈ K₀.vertices := K₀.down_closed hσ (Finset.singleton_subset_iff.2 hv) (by simp)
  have hlt := hmin σ hσ hpσ v hv hvp
  have := hδle v (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hvK, hlt⟩)
  linarith

/-! ### The reduction to saddle vertices -/

/-- **The saddle-piece case**: the thin-piece case `AlexanderThinPieceAt` at the vertices `p` of
`K₀` with a neighbour below and a neighbour above (a common face with a lower and one with a higher
vertex). Together with the local extrema (`alexanderThinPieceAt_of_localMax`,
`alexanderThinPieceAt_of_localMin`) it gives `AlexanderThinPieceCase`
(`alexanderThinPieceCase_of_saddlePieceCase`). The statement is true
(`alexanderSaddlePieceCase_iff`). -/
def AlexanderSaddlePieceCase : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
      (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) → ∃ δ > 0, AlexanderThinPieceAt K₀ ℓ p δ

/-- **The thin-piece case reduces to saddle vertices**: at a vertex where the height has a local
maximum or minimum the thin piece bounds a ball unconditionally. -/
theorem alexanderThinPieceCase_of_saddlePieceCase (h : AlexanderSaddlePieceCase) :
    AlexanderThinPieceCase := by
  intro K₀ hK₀f hK₀ ℓ hℓ hinj p hp
  by_cases hmax : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < ℓ p
  · exact alexanderThinPieceAt_of_localMax hK₀f hK₀ hℓ hp hmax
  by_cases hmin : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ p < ℓ v
  · exact alexanderThinPieceAt_of_localMin hK₀f hK₀ hℓ hp hmin
  push Not at hmax hmin
  obtain ⟨σ, hσ, hpσ, v, hv, hvp, hle⟩ := hmax
  obtain ⟨τ, hτ, hpτ, w, hw, hwp, hle'⟩ := hmin
  have hvK : v ∈ K₀.vertices := K₀.down_closed hσ (Finset.singleton_subset_iff.2 hv) (by simp)
  have hwK : w ∈ K₀.vertices := K₀.down_closed hτ (Finset.singleton_subset_iff.2 hw) (by simp)
  have hv' : ℓ p < ℓ v := lt_of_le_of_ne hle fun he => hvp (hinj hvK hp he.symm)
  have hw' : ℓ w < ℓ p := lt_of_le_of_ne hle' fun he => hwp (hinj hwK hp he)
  exact h K₀ hK₀f hK₀ ℓ hℓ hinj p hp ⟨τ, hτ, hpτ, w, hw, hw'⟩ ⟨σ, hσ, hpσ, v, hv, hv'⟩

/-- **Alexander's theorem from the saddle-piece case.** -/
theorem ballFilling_three_of_saddlePieceCase (h : AlexanderSaddlePieceCase) : BallFilling 3 :=
  ballFilling_three_of_thinPieceCase (alexanderThinPieceCase_of_saddlePieceCase h)

/-- The native PL Schoenflies theorem (chamber form) from the saddle-piece case. -/
theorem plSchoenfliesChamber_of_saddlePieceCase (h : AlexanderSaddlePieceCase) :
    PLSchoenfliesChamber :=
  plSchoenfliesChamber_of_ballFilling (ballFilling_three_of_saddlePieceCase h)

/-- The saddle-piece case is equivalent to Alexander's theorem. -/
theorem alexanderSaddlePieceCase_iff : AlexanderSaddlePieceCase ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_saddlePieceCase, fun h K₀ hK₀f hK₀ ℓ hℓ hinj p hp _ _ =>
    alexanderThinPieceCase_iff.2 h K₀ hK₀f hK₀ ℓ hℓ hinj p hp⟩

end FCT.Geometry
