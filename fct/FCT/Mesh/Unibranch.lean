module

public import FCT.Mesh.Cells

/-!
# Singular limits over unibranch bases

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Def 4.19 and Def 4.30, Def 4.42
(regular cell stratifications), Prop 4.43; `docs/ReferenceResults.md` row DD14.

A stratification is **unibranch** (`FCT.Mesh.IsUnibranch`) when it satisfies three conditions:
* its strata are preconnected;
* each stratum is locally connected at its closure points: every closure point has arbitrarily
  small neighbourhoods that meet the stratum in a preconnected set;
* it is boundary-constructible: a stratum that meets the closure of another lies in that closure.

Stratifications by regular cells are unibranch (`IsRegularCellStrat.isUnibranch`).  So are their
constructible substratifications, the regular cell stratifications of DD Def 4.42
(`IsConstructibleSub.isUnibranch`, `IsCellular.isUnibranch`).

**`MeshFamily.IsBundle.hasSingularLimits_of_isUnibranch`**: every 1-mesh bundle over a unibranch
base has singular limits.  So over such bases the results that assume singular limits hold
unconditionally:
* the compactification is a closed 1-mesh bundle (`IsBundle.compact_of_isUnibranch`);
* pullbacks are 1-mesh bundles (`IsBundle.pullback_of_isUnibranch`);
* over regular-cell bases every total stratum is a regular cell
  (`IsBundle.isRegularCell_of_isRegularCellStrat`).

## Proof

Fix a cut sheet over a stratum `r`, and a point `b` of the closure of `r`.

1. Every cluster value of the cut at `b` is the cut of the unique lift over `σ b` or an open end
   of the fibre (`IsBundle.clusters`).
2. Suppose the cut had two cluster values.  Local connectedness would give the cut on small
   connected pieces of `r`, so every value between the two would also be a cluster value.  That
   contradicts step 1, so the cut has a limit at `b` (`IsBundle.exists_tendsto`).
3. So the cut extends continuously over the closure of `r`.  On a stratum `a` in that closure,
   the set where the extension equals the lifted cut is clopen.  It is nonempty once it holds at
   one point, and `a` is connected, so then it holds on all of `a`.
4. Following a chain of formal entrance paths from the sheet to its lift, every sheet reached lies
   on the graph of the extension.  So the lift is where the limit lands.

`Tests.not_isUnibranch_circ`: the circle base of `Tests.circ` is not unibranch.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace FCT.Mesh

/-! ### Unibranch, regular-cell and regular cell stratifications -/

section Base

universe u v w x

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- A **unibranch** stratification. -/
structure IsUnibranch (τ : X → I) : Prop where
  isPreconnected : ∀ r, IsPreconnected (τ ⁻¹' {r})
  exists_nhds : ∀ r, ∀ b ∈ closure (τ ⁻¹' {r}), ∀ U ∈ 𝓝 b, ∃ O ∈ 𝓝 b,
    O ∩ τ ⁻¹' {r} ⊆ U ∧ IsPreconnected (O ∩ τ ⁻¹' {r})
  frontier : ∀ r s, ClosureMeets τ r s → τ ⁻¹' {s} ⊆ closure (τ ⁻¹' {r})

/-- A **regular-cell stratification**: every stratum is a regular cell, and the closure of a
stratum is a union of strata (DD's regular cell complexes, stratified by their cells). -/
structure IsRegularCellStrat (τ : X → I) : Prop where
  isRegularCell : ∀ r, (τ ⁻¹' {r}).Nonempty → IsRegularCell (τ ⁻¹' {r})
  frontier : ∀ r s, ClosureMeets τ r s → τ ⁻¹' {s} ⊆ closure (τ ⁻¹' {r})

open Classical in
/-- Extension of a map on the closed ball by a constant. -/
def ballMap {m : ℕ} (f : closedBall (0 : 𝔼 m) 1 → X) (d : X) (z : 𝔼 m) : X :=
  if h : z ∈ closedBall (0 : 𝔼 m) 1 then f ⟨z, h⟩ else d

omit [TopologicalSpace X] in
lemma ballMap_of_mem {m : ℕ} (f : closedBall (0 : 𝔼 m) 1 → X) (d : X) {z : 𝔼 m}
    (h : z ∈ closedBall (0 : 𝔼 m) 1) : ballMap f d z = f ⟨z, h⟩ := by
  simp only [ballMap, h, ↓reduceDIte]

lemma continuousOn_ballMap {m : ℕ} {f : closedBall (0 : 𝔼 m) 1 → X} (hf : Continuous f) (d : X) :
    ContinuousOn (ballMap f d) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hf using 1
  funext z
  exact ballMap_of_mem f d z.2

/-- A regular cell is connected. -/
lemma IsRegularCell.isPreconnected {A : Set X} (hA : IsRegularCell A) : IsPreconnected A := by
  obtain ⟨m, f, hf, -, hrange, hball⟩ := hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact isPreconnected_empty
  have heq : A = ballMap f a '' ball 0 1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ : y ∈ range f := hrange ▸ subset_closure hy
      exact ⟨x, (hball x).1 hy, ballMap_of_mem f a x.2⟩
    · rintro ⟨z, hz, rfl⟩
      rw [ballMap_of_mem f a (ball_subset_closedBall hz)]
      exact (hball _).2 hz
  rw [heq]
  exact (convex_ball _ _).isPreconnected.image _
    ((continuousOn_ballMap hf a).mono ball_subset_closedBall)

/-- A regular cell is locally connected at its closure points. -/
lemma IsRegularCell.exists_nhds [T2Space X] {A : Set X} (hA : IsRegularCell A) {b : X}
    (hb : b ∈ closure A) {U : Set X} (hU : U ∈ 𝓝 b) :
    ∃ O ∈ 𝓝 b, O ∩ A ⊆ U ∧ IsPreconnected (O ∩ A) := by
  obtain ⟨m, f, hf, hinj, hrange, hball⟩ := hA
  have : CompactSpace (closedBall (0 : 𝔼 m) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hind : IsInducing f := (hf.isClosedEmbedding hinj).isInducing
  obtain ⟨x₀, rfl⟩ : b ∈ range f := hrange ▸ hb
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt.preimage_mem_nhds hU)
  obtain ⟨t, ht, hts⟩ := hind.isOpen_iff.1 (isOpen_ball (x := x₀) (ε := ε))
  have hmem : ∀ x, f x ∈ t ↔ x ∈ ball x₀ ε := fun x ↦ by
    rw [← hts]; rfl
  have hx₀ : f x₀ ∈ t := (hmem x₀).2 (mem_ball_self hε)
  have heq : t ∩ A = ballMap f (f x₀) '' (ball (x₀ : 𝔼 m) ε ∩ ball 0 1) := by
    ext y
    constructor
    · rintro ⟨hyt, hyA⟩
      obtain ⟨x, rfl⟩ : y ∈ range f := hrange ▸ subset_closure hyA
      exact ⟨x, ⟨(hmem x).1 hyt, (hball x).1 hyA⟩, ballMap_of_mem f _ x.2⟩
    · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      have hzc : z ∈ closedBall (0 : 𝔼 m) 1 := ball_subset_closedBall hz₂
      rw [ballMap_of_mem f _ hzc]
      exact ⟨(hmem _).2 hz₁, (hball _).2 hz₂⟩
  refine ⟨t, ht.mem_nhds hx₀, ?_, ?_⟩
  · rintro y ⟨hyt, hyA⟩
    obtain ⟨x, rfl⟩ : y ∈ range f := hrange ▸ subset_closure hyA
    exact hsub ((hmem x).1 hyt)
  · rw [heq]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _
      ((continuousOn_ballMap hf _).mono fun z hz ↦ ball_subset_closedBall hz.2)

/-- **Regular-cell stratifications are unibranch.** -/
theorem IsRegularCellStrat.isUnibranch [T2Space X] {τ : X → I} (hτ : IsRegularCellStrat τ) :
    IsUnibranch τ where
  isPreconnected r := by
    rcases (τ ⁻¹' {r}).eq_empty_or_nonempty with h | h
    · rw [h]; exact isPreconnected_empty
    · exact (hτ.isRegularCell r h).isPreconnected
  exists_nhds r b hb U hU := by
    have hne : (τ ⁻¹' {r}).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at hb
      exact hb
    exact (hτ.isRegularCell r hne).exists_nhds hb hU
  frontier := hτ.frontier

variable {Y : Type w} [TopologicalSpace Y] {J : Type x}

/-- A **constructible substratification** `(X, σ) → (Y, τ)` along `ι` (DD App. B): `ι` is an
inducing map, and every stratum of `σ` maps onto a stratum of `τ`. -/
structure IsConstructibleSub (σ : X → I) (τ : Y → J) (ι : X → Y) : Prop where
  isInducing : IsInducing ι
  exists_eq : ∀ r, (σ ⁻¹' {r}).Nonempty → ∃ j, ι '' (σ ⁻¹' {r}) = τ ⁻¹' {j}

/-- **Constructible substratifications of unibranch stratifications are unibranch.** -/
theorem IsConstructibleSub.isUnibranch {σ : X → I} {τ : Y → J} {ι : X → Y}
    (h : IsConstructibleSub σ τ ι) (hτ : IsUnibranch τ) : IsUnibranch σ := by
  have hne : ∀ {r} {b : X}, b ∈ closure (σ ⁻¹' {r}) → (σ ⁻¹' {r}).Nonempty := by
    intro r b hb
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    rw [h', closure_empty] at hb
    exact hb
  have hcl : ∀ {r j}, ι '' (σ ⁻¹' {r}) = τ ⁻¹' {j} → ∀ {b : X}, b ∈ closure (σ ⁻¹' {r}) →
      ι b ∈ closure (τ ⁻¹' {j}) := by
    intro r j he b hb
    rw [← he]
    exact map_mem_closure h.isInducing.continuous hb fun x hx ↦ mem_image_of_mem ι hx
  refine ⟨fun r ↦ ?_, fun r b hb U hU ↦ ?_, fun r s hrs ↦ ?_⟩
  · rcases (σ ⁻¹' {r}).eq_empty_or_nonempty with he | he
    · rw [he]; exact isPreconnected_empty
    · obtain ⟨j, hj⟩ := h.exists_eq r he
      rw [← h.isInducing.isPreconnected_image, hj]
      exact hτ.isPreconnected j
  · obtain ⟨j, hj⟩ := h.exists_eq r (hne hb)
    rw [h.isInducing.nhds_eq_comap, mem_comap] at hU
    obtain ⟨U', hU', hU'U⟩ := hU
    obtain ⟨O', hO', hO'U, hO'c⟩ := hτ.exists_nhds j (ι b) (hcl hj hb) U' hU'
    refine ⟨ι ⁻¹' O', h.isInducing.continuous.continuousAt.preimage_mem_nhds hO', ?_, ?_⟩
    · rintro x ⟨hx₁, hx₂⟩
      refine hU'U (hO'U ⟨hx₁, ?_⟩)
      rw [← hj]; exact mem_image_of_mem ι hx₂
    · rw [← h.isInducing.isPreconnected_image, inter_comm, image_inter_preimage, hj, inter_comm]
      exact hO'c
  · obtain ⟨b, hb, hbs⟩ := hrs
    obtain ⟨j, hj⟩ := h.exists_eq r (hne hb)
    obtain ⟨k, hk⟩ := h.exists_eq s ⟨b, hbs⟩
    have hb' : τ (ι b) = k := by
      have : ι b ∈ τ ⁻¹' {k} := hk ▸ mem_image_of_mem ι hbs
      exact this
    have hfr := hτ.frontier j k ⟨ι b, hcl hj hb, hb'⟩
    intro y hy
    rw [h.isInducing.closure_eq_preimage_closure_image, hj]
    exact hfr (hk ▸ mem_image_of_mem ι hy)

/-- A **regular cell stratification** (DD Def 4.42): a constructible substratification of a
regular-cell stratification of a Hausdorff space. -/
def IsCellular (σ : X → I) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (J : Type u) (τ : Y → J) (ι : X → Y),
    IsRegularCellStrat τ ∧ IsConstructibleSub σ τ ι

/-- **Regular cell stratifications are unibranch.** -/
theorem IsCellular.isUnibranch {σ : X → I} (h : IsCellular σ) : IsUnibranch σ := by
  obtain ⟨Y, _, _, J, τ, ι, hτ, hι⟩ := h
  exact hι.isUnibranch hτ.isUnibranch

end Base

/-! ### Singular limits -/

/-- A point of the closure of the graph of a function continuous on a closed set lies on the
graph. -/
lemma eq_of_mem_closure_graph {B : Type*} [TopologicalSpace B] {L : B → ℝ} {D : Set B}
    (hD : IsClosed D) (hL : ContinuousOn L D) {b : B} {y : ℝ}
    (h : (b, y) ∈ closure ((fun x ↦ (x, L x)) '' D)) : b ∈ D ∧ y = L b := by
  set Γ := (fun x ↦ (x, L x)) '' D
  have hbD : b ∈ D := by
    have := map_mem_closure continuous_fst h (t := D) (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    rwa [hD.closure_eq] at this
  refine ⟨hbD, ?_⟩
  have : NeBot (𝓝[Γ] (b, y)) := mem_closure_iff_nhdsWithin_neBot.1 h
  have hΓ : ∀ᶠ q in 𝓝[Γ] (b, y), q ∈ Γ := self_mem_nhdsWithin
  have h1 : Tendsto Prod.snd (𝓝[Γ] (b, y)) (𝓝 y) :=
    (continuous_snd.tendsto (b, y)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto Prod.fst (𝓝[Γ] (b, y)) (𝓝[D] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (b, y)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hΓ] with q hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact hx
  have h3 : Tendsto Prod.snd (𝓝[Γ] (b, y)) (𝓝 (L b)) := by
    refine ((hL b hbD).tendsto.comp h2).congr' ?_
    filter_upwards [hΓ] with q hq
    obtain ⟨x, hx, rfl⟩ := hq
    rfl
  exact tendsto_nhds_unique h1 h3

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

namespace MeshFamily

variable {F : MeshFamily σ}

/-- **Cluster values of a cut sheet.**  At a point `b` of the closure of `r`, the cut sheet
`(r, 2 i + 1)` has a unique lift `(σ b, 2 j + 1)`, and every point `(b, y)` of the closure of the
sheet lies between the bounds and is that cut if it lies in the fibre. -/
lemma IsBundle.clusters (hF : F.IsBundle) {r : S} {i : ℕ} (hi : i < F.ncut r) {b : B}
    (hb : b ∈ closure (σ ⁻¹' {r})) :
    ∃ j < F.ncut (σ b),
      (∀ v : S × ℕ, v.1 = σ b → Entr F.tot (r, 2 * i + 1) v → v = (σ b, 2 * j + 1)) ∧
      Entr F.tot (r, 2 * i + 1) (σ b, 2 * j + 1) ∧
      ∀ y, (b, y) ∈ closure ((fun x ↦ (x, F.cut r i x)) '' (σ ⁻¹' {r})) →
        (F.lo b ≤ y ∧ y ≤ F.hi b) ∧ (y ∈ F.supp b → y = F.cut (σ b) j b) := by
  obtain ⟨b₀, hb₀⟩ : (σ ⁻¹' {r}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hb
    exact hb
  have hr : σ b₀ = r := hb₀
  set p₀ : F.total := ⟨(b₀, F.cut (σ b₀) i b₀), F.cut_mem b₀ (hr ▸ hi)⟩
  have hp₀ : F.tot p₀ = (r, 2 * i + 1) := F.tot_eq_sing_iff.2 ⟨hr, hi, by simp [p₀, hr]⟩
  obtain ⟨u, ⟨hu, hentr, j, hj, hju⟩, huniq⟩ := hF.constructible r (σ b)
    (Relation.ReflTransGen.single ⟨b, hb, rfl⟩) p₀ hr (by rw [hp₀]; exact ⟨i, hi, rfl⟩)
  have hu' : u = (σ b, 2 * j + 1) := Prod.ext hu hju
  rw [hp₀, hu'] at hentr
  rw [hp₀] at huniq
  refine ⟨j, hu ▸ hj, fun v hv hv' ↦ (huniq v hv hv').trans hu', hentr, fun y hy ↦ ?_⟩
  have hbetween : F.lo b ≤ y ∧ y ≤ F.hi b := by
    have : (b, y) ∈ {q : B × ℝ | F.lo q.1 ≤ q.2 ∧ q.2 ≤ F.hi q.1} := by
      refine closure_minimal ?_ ((isClosed_le (hF.continuous_lo.comp continuous_fst)
        continuous_snd).inter (isClosed_le continuous_snd
          (hF.continuous_hi.comp continuous_fst))) hy
      rintro _ ⟨x, hx, rfl⟩
      have hx' : σ x = r := hx
      have hm := F.cut_mem x (hx' ▸ hi)
      rw [hx'] at hm
      exact ⟨F.lo_le_of_mem (b := x) (hx' ▸ hm), F.le_hi_of_mem (b := x) (hx' ▸ hm)⟩
    exact this
  refine ⟨hbetween, fun hys ↦ ?_⟩
  set q : F.total := ⟨(b, y), hys⟩
  have hmeet : ClosureMeets F.tot (r, 2 * i + 1) (F.tot q) := by
    refine closureMeets_of_mem_closure ?_
    rw [closure_subtype, F.image_sheet hi]
    exact hy
  have := (huniq _ rfl (Relation.ReflTransGen.single hmeet)).trans hu'
  exact (F.tot_eq_sing_iff.1 this).2.2

/-- **Cuts converge over unibranch bases.** -/
lemma IsBundle.exists_tendsto (hF : F.IsBundle) (hU : IsUnibranch σ) {r : S} {i : ℕ}
    (hi : i < F.ncut r) {b : B} (hb : b ∈ closure (σ ⁻¹' {r})) :
    ∃ y, Tendsto (F.cut r i) (𝓝[σ ⁻¹' {r}] b) (𝓝 y) := by
  obtain ⟨j, -, -, -, hcl⟩ := hF.clusters hi hb
  set A := σ ⁻¹' {r}
  set c := F.cut r i
  set P : Finset ℝ := {F.cut (σ b) j b, F.lo b, F.hi b}
  have hclu : ∀ y, MapClusterPt y (𝓝[A] b) c → y ∈ P := by
    intro y hy
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hcl y (mem_closure_graph_of_mapClusterPt hy)
    by_cases hs : y ∈ F.supp b
    · simp [P, h₃ hs]
    · by_contra hne
      simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact hs (mem_supp_iff'.2 ⟨⟨h₁, h₂⟩, fun h ↦ absurd h hne.2.1, fun h ↦ absurd h hne.2.2⟩)
  have : NeBot (𝓝[A] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  have hlo := hF.continuous_lo.continuousAt (x := b)
  have hhi := hF.continuous_hi.continuousAt (x := b)
  have hK : ∀ᶠ x in 𝓝[A] b, c x ∈ Icc (F.lo b - 1) (F.hi b + 1) := by
    have h₁ : ∀ᶠ x in 𝓝 b, F.lo b - 1 < F.lo x := hlo.eventually (Ioi_mem_nhds (by linarith))
    have h₂ : ∀ᶠ x in 𝓝 b, F.hi x < F.hi b + 1 := hhi.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds h₂, self_mem_nhdsWithin] with x h₁ h₂
      (hx : σ x = r)
    have hm := F.cut_mem x (hx ▸ hi)
    rw [hx] at hm
    exact ⟨by linarith [F.lo_le_of_mem (b := x) (y := F.cut r i x) (hx ▸ hm)],
      by linarith [F.le_hi_of_mem (b := x) (y := F.cut r i x) (hx ▸ hm)]⟩
  -- two cluster values would force every value in between to be one
  have key : ∀ y₁ y₂, y₁ < y₂ → MapClusterPt y₁ (𝓝[A] b) c → MapClusterPt y₂ (𝓝[A] b) c →
      False := by
    intro y₁ y₂ h hy₁ hy₂
    obtain ⟨z, hz, hzP⟩ := (Ioo_infinite h).exists_notMem_finset P
    refine hzP (hclu z ?_)
    rw [mapClusterPt_iff_frequently]
    intro V hV
    rw [Filter.frequently_iff]
    intro W hW
    obtain ⟨u, hu, hbu, huW⟩ := mem_nhdsWithin.1 hW
    obtain ⟨O, hO, hOu, hOc⟩ := hU.exists_nhds r b hb u (hu.mem_nhds hbu)
    have hOA : A ∩ O ∈ 𝓝[A] b := inter_mem_nhdsWithin A hO
    obtain ⟨x₁, ⟨hx₁A, hx₁O⟩, hx₁⟩ := Filter.frequently_iff.1
      (mapClusterPt_iff_frequently.1 hy₁ (Iio z) (Iio_mem_nhds hz.1)) hOA
    obtain ⟨x₂, ⟨hx₂A, hx₂O⟩, hx₂⟩ := Filter.frequently_iff.1
      (mapClusterPt_iff_frequently.1 hy₂ (Ioi z) (Ioi_mem_nhds hz.2)) hOA
    have himg := hOc.image c ((F.continuousOn_cut r i hi).mono inter_subset_right)
    obtain ⟨x, hx, hxz⟩ := himg.Icc_subset (mem_image_of_mem c ⟨hx₁O, hx₁A⟩)
      (mem_image_of_mem c ⟨hx₂O, hx₂A⟩) ⟨(show c x₁ < z from hx₁).le, (show z < c x₂ from hx₂).le⟩
    refine ⟨x, huW ⟨hOu hx, hx.2⟩, ?_⟩
    rw [hxz]; exact mem_of_mem_nhds hV
  obtain ⟨y₀, -, hy₀⟩ := isCompact_Icc.exists_mapClusterPt (tendsto_principal.2 hK)
  refine ⟨y₀, isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hK fun y _ hy ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  exacts [key y y₀ h hy hy₀, key y₀ y h hy₀ hy]

/-- **Every 1-mesh bundle over a unibranch base has singular limits.** -/
theorem IsBundle.hasSingularLimits_of_isUnibranch (hF : F.IsBundle) (hU : IsUnibranch σ) :
    F.HasSingularLimits := by
  intro r i hi b hb
  set A := σ ⁻¹' {r}
  have hlim : ∀ x ∈ closure A, ∃ y, Tendsto (F.cut r i) (𝓝[A] x) (𝓝 y) :=
    fun x hx ↦ hF.exists_tendsto hU hi hx
  set L := F.extendCut r i
  have hLc : ContinuousOn L (closure A) := continuousOn_extendFrom subset_rfl hlim
  have hLt : ∀ x ∈ closure A, Tendsto (F.cut r i) (𝓝[A] x) (𝓝 (L x)) := by
    intro x hx
    obtain ⟨y, hy⟩ := hlim x hx
    have : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hLy : L x = y := hy.limUnder_eq
    rw [hLy]; exact hy
  have hmemcl : ∀ x ∈ closure A, (x, L x) ∈ closure ((fun x ↦ (x, F.cut r i x)) '' A) := by
    intro x hx
    have : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
    refine mem_closure_of_tendsto ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (hLt x hx)) ?_
    filter_upwards [self_mem_nhdsWithin] with x' hx'
    exact mem_image_of_mem _ hx'
  -- landing at one point of a stratum gives landing on the whole stratum
  have hland : ∀ a j, j < F.ncut a →
      (∀ v : S × ℕ, v.1 = a → Entr F.tot (r, 2 * i + 1) v → v = (a, 2 * j + 1)) →
      ∀ x₀, σ x₀ = a → x₀ ∈ closure A → L x₀ = F.cut a j x₀ →
      ∀ x, σ x = a → x ∈ closure A ∧ L x = F.cut a j x := by
    intro a j hj huniq x₀ hx₀ hx₀A hLx₀
    have hsub : σ ⁻¹' {a} ⊆ closure A := hU.frontier r a ⟨x₀, hx₀A, hx₀⟩
    -- the three possible values
    have hcls : ∀ x, σ x = a → L x = F.cut a j x ∨ (L x = F.lo x ∧ ¬ F.loClosed a) ∨
        (L x = F.hi x ∧ ¬ F.hiClosed a) := by
      intro x hx
      obtain ⟨j', -, huniq', -, hcl⟩ := hF.clusters hi (hsub hx)
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hcl (L x) (hmemcl x (hsub hx))
      by_cases hs : L x ∈ F.supp x
      · left
        set q : F.total := ⟨(x, L x), hs⟩
        have hmeet : ClosureMeets F.tot (r, 2 * i + 1) (F.tot q) := by
          refine closureMeets_of_mem_closure ?_
          rw [closure_subtype, F.image_sheet hi]
          exact hmemcl x (hsub hx)
        have := huniq (F.tot q) hx (Relation.ReflTransGen.single hmeet)
        exact (F.tot_eq_sing_iff.1 this).2.2
      · right
        have hs' : ¬ ((F.lo x ≤ L x ∧ L x ≤ F.hi x) ∧ (L x = F.lo x → F.loClosed a) ∧
            (L x = F.hi x → F.hiClosed a)) := by
          rw [← hx]; exact fun h ↦ hs (mem_supp_iff'.2 h)
        by_cases hlo : L x = F.lo x
        · refine Or.inl ⟨hlo, fun hc ↦ hs' ⟨⟨h₁, h₂⟩, fun _ ↦ hc, fun hhi ↦ ?_⟩⟩
          have := (F.closed_of_eq x (hlo.symm.trans hhi)).2
          rwa [hx] at this
        · refine Or.inr ⟨?_, fun hc ↦ hs' ⟨⟨h₁, h₂⟩, fun h ↦ absurd h hlo, fun _ ↦ hc⟩⟩
          by_contra hhi
          exact hs' ⟨⟨h₁, h₂⟩, fun h ↦ absurd h hlo, fun h ↦ absurd h hhi⟩
    -- the landing set is clopen in the connected stratum
    have hpre : PreconnectedSpace (σ ⁻¹' {a}) :=
      isPreconnected_iff_preconnectedSpace.1 (hU.isPreconnected a)
    have hLa : Continuous fun x : σ ⁻¹' {a} ↦ L x :=
      (hLc.mono hsub).comp_continuous continuous_subtypeVal fun x ↦ x.2
    have hca : Continuous fun x : σ ⁻¹' {a} ↦ F.cut a j x :=
      (F.continuousOn_cut a j hj).comp_continuous continuous_subtypeVal fun x ↦ x.2
    have hloa : Continuous fun x : σ ⁻¹' {a} ↦ F.lo x := hF.continuous_lo.comp continuous_subtypeVal
    have hhia : Continuous fun x : σ ⁻¹' {a} ↦ F.hi x := hF.continuous_hi.comp continuous_subtypeVal
    set G : Set (σ ⁻¹' {a}) := {x | L x = F.cut a j x}
    have hG : IsClosed G := isClosed_eq hLa hca
    have hGc : Gᶜ = ({x : σ ⁻¹' {a} | L x = F.lo x} ∩ {_x : σ ⁻¹' {a} | ¬ F.loClosed a}) ∪
        ({x : σ ⁻¹' {a} | L x = F.hi x} ∩ {_x : σ ⁻¹' {a} | ¬ F.hiClosed a}) := by
      refine Set.ext fun x ↦ ?_
      have hx : σ x = a := x.2
      have hm := F.cut_mem (x : B) (i := j) (by rw [hx]; exact hj)
      rw [hx] at hm
      constructor
      · intro hne
        rcases hcls x hx with h | h | h
        · exact absurd h hne
        · exact Or.inl h
        · exact Or.inr h
      · rintro (⟨h, hc⟩ | ⟨h, hc⟩) (he : L x = F.cut a j x)
        · rcases hm.1 with h' | ⟨h', -⟩
          · rw [← he, ← h] at h'; exact lt_irrefl _ h'
          · exact hc h'
        · rcases hm.2 with h' | ⟨h', -⟩
          · rw [← he, ← h] at h'; exact lt_irrefl _ h'
          · exact hc h'
    have hGo : IsOpen G := by
      rw [← compl_compl G, isOpen_compl_iff, hGc]
      exact ((isClosed_eq hLa hloa).inter isClosed_const).union
        ((isClosed_eq hLa hhia).inter isClosed_const)
    have hx₀G : (⟨x₀, hx₀⟩ : σ ⁻¹' {a}) ∈ G := hLx₀
    rcases isClopen_iff.1 ⟨hG, hGo⟩ with h | h
    · rw [h] at hx₀G; exact absurd hx₀G (notMem_empty _)
    · intro x hx
      have : (⟨x, hx⟩ : σ ⁻¹' {a}) ∈ G := h ▸ mem_univ _
      exact ⟨hsub hx, this⟩
  -- along a chain of formal entrance paths, every sheet lies on the graph of the extension
  have hQ : ∀ w, Entr F.tot (r, 2 * i + 1) w → ∃ j < F.ncut w.1, w = (w.1, 2 * j + 1) ∧
      ∀ x, σ x = w.1 → x ∈ closure A ∧ L x = F.cut w.1 j x := by
    intro w hw
    induction hw with
    | refl =>
      exact ⟨i, hi, rfl, fun x hx ↦ ⟨subset_closure hx, extendCut_eq_cut_of_continuousOn hi hx⟩⟩
    | @tail w v hw hwv ih =>
      obtain ⟨j, hj, hwj, hwL⟩ := ih
      obtain ⟨q, hq, rfl⟩ := hwv
      have hmeet : ClosureMeets F.tot w (F.tot q) := ⟨q, hq, rfl⟩
      rw [hwj, closure_subtype, F.image_sheet hj] at hq
      have hsub : (fun x ↦ (x, F.cut w.1 j x)) '' (σ ⁻¹' {w.1}) ⊆
          (fun x ↦ (x, L x)) '' closure A := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨h₁, h₂⟩ := hwL x hx
        exact ⟨x, h₁, Prod.ext rfl h₂⟩
      obtain ⟨hqA, hqL⟩ := eq_of_mem_closure_graph isClosed_closure hLc (closure_mono hsub hq)
      obtain ⟨j', hj', huniq', -, -⟩ := hF.clusters hi hqA
      have htq : F.tot q = (σ q.1.1, 2 * j' + 1) := huniq' _ rfl (hw.tail hmeet)
      have hy : q.1.2 = F.cut (σ q.1.1) j' q.1.1 := (F.tot_eq_sing_iff.1 htq).2.2
      exact ⟨j', hj', htq, hland (σ q.1.1) j' hj' huniq' q.1.1 rfl hqA (hqL.symm.trans hy)⟩
  obtain ⟨j, hj, -, hentr, -⟩ := hF.clusters hi hb
  obtain ⟨j₂, -, hj₂, hL₂⟩ := hQ _ hentr
  have hjj : j₂ = j := by
    have := congrArg Prod.snd hj₂
    simp only at this
    omega
  subst hjj
  refine ⟨j₂, hj, ?_⟩
  rw [← (hL₂ b rfl).2]
  exact hLt b hb

/-! ### Consequences over unibranch bases -/

/-- **Compactification over unibranch bases** (DD Constr 4.36): unconditional. -/
theorem IsBundle.compact_of_isUnibranch (hF : F.IsBundle) (hU : IsUnibranch σ) :
    F.compact.IsClosedBundle :=
  (hF.compact (hF.hasSingularLimits_of_isUnibranch hU)).1

/-- **Pullbacks over unibranch bases** (DD Constr 4.39): unconditional. -/
theorem IsBundle.pullback_of_isUnibranch {B' : Type*} [TopologicalSpace B'] {S' : Type*}
    {σ' : B' → S'} (hF : F.IsBundle) (hU : IsUnibranch σ) {G : B' → B} (hG : Continuous G)
    {g : S' → S} (hσ : ∀ b', σ (G b') = g (σ' b')) : (F.pullback hG hσ).IsBundle :=
  (hF.pullback F hG hσ (hF.hasSingularLimits_of_isUnibranch hU)).1

/-- **Cellularity lifts over regular-cell bases** (DD Prop 4.43 for regular-cell bases):
every stratum of a 1-mesh bundle over a regular-cell stratification is a regular cell, and a
stratum of the compactification. -/
theorem IsBundle.isRegularCell_of_isRegularCellStrat [T2Space B] (hF : F.IsBundle)
    (hB : IsRegularCellStrat σ) {t : S × ℕ} (ht : (F.tot ⁻¹' {t}).Nonempty) :
    IsRegularCell (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t})) :=
  hF.isRegularCell (hF.hasSingularLimits_of_isUnibranch hB.isUnibranch) hB.isRegularCell ht

end MeshFamily

namespace Tests

/-- The circle stratified by a point and an arc is not unibranch: the arc approaches the point
from two sides. -/
theorem not_isUnibranch_circ : ¬ IsUnibranch (fun x : UnitAddCircle ↦ x = 0) := fun h ↦
  not_hasSingularLimits_circ (isBundle_circ.hasSingularLimits_of_isUnibranch h)

end Tests


end FCT.Mesh
