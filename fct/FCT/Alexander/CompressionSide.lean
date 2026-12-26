module

public import FCT.Alexander.DiskCancel
public import FCT.Alexander.SliceStability

/-!
# The side analysis of a compression

The inductive step of the height induction of the native Alexander theorem (PLAN §5.2 W3,
step 10; Hatcher, *Notes on Basic 3-Manifold Topology*, proof of Theorem 1.1). A PL sphere
`S ⊆ ℝ³` is cut along a planar PL disk `E ⊆ {ℓ = r}` with `E ∩ S = ∂E = C` into PL disks
`D₁ ∪ D₂ = S`, `D₁ ∩ D₂ = C` (`exists_compression_disks`). Suppose that the compressed spheres
`D₁ ∪ E`, `D₂ ∪ E` bound PL balls `B₁`, `B₂`. Then `S` bounds a PL ball:

* **union case**: `B₁ ∩ B₂ = E` and `B₁ ∪ B₂` fills `S` (`IsPLBallFilling.union`);
* **nested case**: `B₂ ⊆ B₁` (or symmetrically) and `closure (B₁ \ B₂)` fills `S` (the cancellation
  lemma `isPLBallFilling_of_attached`, PL Hatcher Lemma 1.3).

The cases are decided by connectedness only (no Jordan–Brouwer theorem is needed): the open disks
`Dᵢ \ C` and the interiors of the balls are connected and miss the other sphere, so each lies inside
or outside the other ball; the remaining configuration (each open disk inside the other ball) is
impossible because the complement of the planar disk `E` is connected. Near an interior point of
`E` both spheres are the plane, and each ball lies on exactly one side of it (`local_sides`).

Main results:
* `IsPLBallFilling.subset_or_subset`, `IsPLBallFilling.isPreconnected_interior`,
  `IsPLBallFilling.subset_closure_interior`, `nonempty_sdiff_chartRim`;
* `exists_ball_inter_level_subset` (the open part of a planar disk is open in its plane),
  `isPreconnected_compl_of_subset_level`;
* `IsCompression`, `IsCompression.cases`, `IsCompression.isPLBallFilling_union`,
  `IsCompression.isPLBallFilling_nested`, **`IsCompression.exists_isPLBallFilling`**;
* **`exists_compression_step`**: the compression of a triangulated PL sphere at a non-vertex level
  (with the measure decrease of `exists_compression_decrease`), together with the recombination.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Interiors of charts and fillings -/

section Chart

variable {m k : ℕ} {X : Set (Fin m → ℝ)}

/-- The points of `X` that a chart onto the cube sends off the cube boundary. -/
def chartInterior (Φ : PLHomeo X (closedDisk k)) : Set (Fin m → ℝ) :=
  {x | ∃ h : x ∈ X, (Φ.homeo ⟨x, h⟩ : Fin k → ℝ) ∉ diskBoundary k}

theorem val_image_notMem_diskBoundary (k : ℕ) :
    Subtype.val '' {z : closedDisk k | (z : Fin k → ℝ) ∉ diskBoundary k} = ball 0 1 := by
  ext y
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
    closedDisk, diskBoundary, mem_closedBall, mem_sphere, mem_ball]
  exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2, fun h => ⟨h.le, h.ne⟩⟩

theorem chartInterior_eq_image (Φ : PLHomeo X (closedDisk k)) :
    chartInterior Φ = Subtype.val '' (Φ.homeo ⁻¹' {z | (z : Fin k → ℝ) ∉ diskBoundary k}) := by
  ext x
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩
  · rintro ⟨⟨y, hy⟩, hyI, rfl⟩
    exact ⟨hy, hyI⟩

theorem isPreconnected_chartInterior (Φ : PLHomeo X (closedDisk k)) :
    IsPreconnected (chartInterior Φ) := by
  have hT : IsPreconnected {z : closedDisk k | (z : Fin k → ℝ) ∉ diskBoundary k} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, val_image_notMem_diskBoundary]
    exact (convex_ball 0 1).isPreconnected
  rw [chartInterior_eq_image, ← Φ.homeo.image_symm]
  exact (hT.image _ Φ.homeo.symm.continuous.continuousOn).image _
    continuous_subtypeVal.continuousOn

theorem chartInterior_nonempty (Φ : PLHomeo X (closedDisk k)) : (chartInterior Φ).Nonempty := by
  refine ⟨(Φ.homeo.symm ⟨0, mem_closedBall_self zero_le_one⟩ : X), Subtype.coe_prop _, ?_⟩
  rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
  simp [diskBoundary]

theorem subset_closure_chartInterior (Φ : PLHomeo X (closedDisk k)) :
    X ⊆ closure (chartInterior Φ) := by
  intro x hx
  have hdense : Dense {z : closedDisk k | (z : Fin k → ℝ) ∉ diskBoundary k} := by
    rw [Subtype.dense_iff, val_image_notMem_diskBoundary, closure_ball 0 one_ne_zero]
    exact Subset.rfl
  have hmem : (⟨x, hx⟩ : X) ∈
      closure (Φ.homeo ⁻¹' {z : closedDisk k | (z : Fin k → ℝ) ∉ diskBoundary k}) := by
    rw [(hdense.preimage Φ.homeo.isOpenMap).closure_eq]
    exact mem_univ _
  rw [chartInterior_eq_image]
  exact image_closure_subset_closure_image continuous_subtypeVal ⟨_, hmem, rfl⟩

end Chart

section Filling

variable {n : ℕ} {S B : Set (Fin n → ℝ)}

theorem IsPLBallFilling.isClosed (h : IsPLBallFilling n S B) : IsClosed B :=
  h.isCompact.isClosed

/-- The interior of a filling is the filling minus the sphere. -/
theorem IsPLBallFilling.interior_eq (h : IsPLBallFilling n S B) : interior B = B \ S := by
  rw [← self_sdiff_frontier, h.frontier_eq]

theorem IsPLBallFilling.chartInterior_eq (h : IsPLBallFilling n S B) {Φ : PLHomeo B (closedDisk n)}
    (hΦ : ∀ x : B, (Φ.homeo x : Fin n → ℝ) ∈ diskBoundary n ↔ (x : Fin n → ℝ) ∈ S) :
    chartInterior Φ = interior B := by
  rw [h.interior_eq]
  ext x
  constructor
  · rintro ⟨hx, hxS⟩
    exact ⟨hx, fun h' => hxS ((hΦ ⟨x, hx⟩).2 h')⟩
  · rintro ⟨hx, hxS⟩
    exact ⟨hx, fun h' => hxS ((hΦ ⟨x, hx⟩).1 h')⟩

theorem IsPLBallFilling.isPreconnected_interior (h : IsPLBallFilling n S B) :
    IsPreconnected (interior B) := by
  obtain ⟨-, Φ, hΦ⟩ := id h
  rw [← h.chartInterior_eq hΦ]
  exact isPreconnected_chartInterior Φ

theorem IsPLBallFilling.subset_closure_interior (h : IsPLBallFilling n S B) :
    B ⊆ closure (interior B) := by
  obtain ⟨-, Φ, hΦ⟩ := id h
  rw [← h.chartInterior_eq hΦ]
  exact subset_closure_chartInterior Φ

theorem IsPLBallFilling.subset_closure_compl (h : IsPLBallFilling n S B) : S ⊆ closure Bᶜ := by
  rw [← h.frontier_eq, frontier_eq_closure_inter_closure]
  exact inter_subset_right

theorem IsPLBallFilling.notMem_interior (h : IsPLBallFilling n S B) {x : Fin n → ℝ} (hx : x ∈ S) :
    x ∉ interior B := by
  rw [h.interior_eq]
  exact fun h' => h'.2 hx

/-- **A connected set missing the sphere lies inside or outside the ball.** -/
theorem IsPLBallFilling.subset_or_subset (h : IsPLBallFilling n S B) {T : Set (Fin n → ℝ)}
    (hT : IsPreconnected T) (hTS : ∀ x ∈ T, x ∉ S) : T ⊆ interior B ∨ T ⊆ Bᶜ := by
  refine hT.subset_or_subset isOpen_interior h.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) fun x hx => ?_
  by_cases hxB : x ∈ B
  · left
    rw [h.interior_eq]
    exact ⟨hxB, hTS x hx⟩
  · exact Or.inr hxB

/-- An open set meeting the closure of the interior meets the interior. -/
theorem IsPLBallFilling.exists_mem_interior (h : IsPLBallFilling n S B) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {x : Fin n → ℝ} (hxU : x ∈ U) (hxB : x ∈ B) : (U ∩ interior B).Nonempty :=
  mem_closure_iff.1 (h.subset_closure_interior hxB) U hU hxU

theorem IsPLBallFilling.exists_mem_compl (h : IsPLBallFilling n S B) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {x : Fin n → ℝ} (hxU : x ∈ U) (hxS : x ∈ S) : (U ∩ Bᶜ).Nonempty :=
  mem_closure_iff.1 (h.subset_closure_compl hxS) U hU hxU

end Filling

/-! ### Open parts of disks in `ℝ³` -/

theorem nonempty_sdiff_chartRim {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)) :
    (D \ chartRim d).Nonempty := by
  obtain ⟨x, hx, hr⟩ := chartInterior_nonempty d
  exact ⟨x, hx, fun ⟨_, h'⟩ => hr h'⟩

/-! ### Planar disks in `ℝ³` -/

section Level

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {r : ℝ}

/-- **The open part of a planar disk is open in its plane** (invariance of domain in a planar
chart): near a point of `E` off the rim of its chart, the plane lies in `E`. -/
theorem exists_ball_inter_level_subset (hℓ : ℓ ≠ 0) {E : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) (hE : E ⊆ {x | ℓ x = r}) {x : Fin 3 → ℝ} (hx : x ∈ E)
    (hxr : x ∉ chartRim Ψ) : ∃ ε > 0, ball x ε ∩ {y | ℓ y = r} ⊆ E := by
  obtain ⟨P⟩ := exists_plHomeo_level hℓ r
  let Q : PLHomeo (P.imageSet E) (closedDisk 2) := (P.restrictImage hE).symm.trans Ψ
  have hQx : Q.homeo ((P.restrictImage hE).homeo ⟨x, hx⟩) = Ψ.homeo ⟨x, hx⟩ := by
    change Ψ.homeo ((P.restrictImage hE).homeo.symm ((P.restrictImage hE).homeo ⟨x, hx⟩)) = _
    rw [Homeomorph.symm_apply_apply]
  have hint : (Ψ.homeo ⟨x, hx⟩ : Fin 2 → ℝ) ∈ interior (closedDisk 2) := by
    rw [← self_sdiff_frontier, frontier_closedDisk]
    exact ⟨(Ψ.homeo ⟨x, hx⟩).2, fun h => hxr ⟨hx, h⟩⟩
  have hx' : (P.homeo ⟨x, hE hx⟩ : Fin 2 → ℝ) ∈ interior (P.imageSet E) := by
    rw [← hQx] at hint
    exact (Q.coe_apply_mem_interior_iff ((P.restrictImage hE).homeo ⟨x, hx⟩)).1 hint
  have hV : IsOpen ((fun y : {y : Fin 3 → ℝ | ℓ y = r} => (P.homeo y : Fin 2 → ℝ)) ⁻¹'
      interior (P.imageSet E)) :=
    isOpen_interior.preimage (continuous_subtypeVal.comp P.homeo.continuous)
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 hV
  have hxO : x ∈ O := by
    have : (⟨x, hE hx⟩ : {y : Fin 3 → ℝ | ℓ y = r}) ∈ Subtype.val ⁻¹' O := by
      rw [hOV]
      exact hx'
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hxO
  refine ⟨ε, hε, fun y ⟨hy, hyl⟩ => ?_⟩
  have hyV : (⟨y, hyl⟩ : {y : Fin 3 → ℝ | ℓ y = r}) ∈ Subtype.val ⁻¹' O := hball hy
  rw [hOV] at hyV
  exact (P.mem_imageSet E ⟨y, hyl⟩).1 (interior_subset hyV)

/-- Every ball meets both open sides of a level through its centre. -/
theorem exists_mem_ball_lt_and_gt (hℓ : ℓ ≠ 0) (y : Fin 3 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ a ∈ ball y ε, ℓ y < ℓ a) ∧ ∃ b ∈ ball y ε, ℓ b < ℓ y := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  set w := (ℓ v)⁻¹ • v
  have hw : ℓ w = 1 := by simp [w, hv]
  have hmem : ∀ s : ℝ, |s| ≤ ε / (2 * (‖w‖ + 1)) → y + s • w ∈ ball y ε := by
    intro s hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |s| * ‖w‖ ≤ ε / (2 * (‖w‖ + 1)) * ‖w‖ := by gcongr
    have h2 : ε / (2 * (‖w‖ + 1)) * ‖w‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    linarith
  have ht : 0 < ε / (2 * (‖w‖ + 1)) := by positivity
  refine ⟨⟨_, hmem _ (abs_of_pos ht).le, ?_⟩, ⟨_, hmem (-(ε / (2 * (‖w‖ + 1)))) ?_, ?_⟩⟩
  · rw [map_add, map_smul, hw, smul_eq_mul, mul_one]
    linarith
  · rw [abs_neg, abs_of_pos ht]
  · rw [map_add, map_smul, hw, smul_eq_mul, mul_one]
    linarith

/-- **The complement of a compact planar set in `ℝ³` is connected.** -/
theorem isPreconnected_compl_of_subset_level (hℓ : ℓ ≠ 0) {E : Set (Fin 3 → ℝ)}
    (hEc : IsCompact E) (hE : E ⊆ {x | ℓ x = r}) : IsPreconnected Eᶜ := by
  have hHp : IsPreconnected {y : Fin 3 → ℝ | r < ℓ y} :=
    (convex_halfSpace_gt (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear r).isPreconnected
  have hHm : IsPreconnected {y : Fin 3 → ℝ | ℓ y < r} :=
    (convex_halfSpace_lt (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear r).isPreconnected
  have hHpE : {y : Fin 3 → ℝ | r < ℓ y} ⊆ Eᶜ := fun y hy hyE => (ne_of_gt hy) (hE hyE)
  have hHmE : {y : Fin 3 → ℝ | ℓ y < r} ⊆ Eᶜ := fun y hy hyE => (ne_of_lt hy) (hE hyE)
  -- a point of the level off `E`
  obtain ⟨q, hq, hqE⟩ : ∃ q, ℓ q = r ∧ q ∉ E := by
    by_contra h
    push Not at h
    obtain ⟨P⟩ := exists_plHomeo_level hℓ r
    have hc : IsCompact {x : Fin 3 → ℝ | ℓ x = r} :=
      hEc.of_isClosed_subset (isClosed_eq ℓ.continuous continuous_const) fun x hx => h x hx
    exact noncompact_univ (Fin 2 → ℝ) (P.symm.isCompact hc)
  have hlocal : ∀ y, ℓ y = r → y ∉ E → ∃ ε > 0, ball y ε ⊆ Eᶜ ∧
      (∃ a ∈ ball y ε, r < ℓ a) ∧ ∃ b ∈ ball y ε, ℓ b < r := by
    intro y hy hyE
    obtain ⟨ε, hε, hεE⟩ := Metric.isOpen_iff.1 hEc.isClosed.isOpen_compl y hyE
    obtain ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩ := exists_mem_ball_lt_and_gt hℓ y hε
    exact ⟨ε, hε, hεE, ⟨a, ha, hy ▸ hla⟩, ⟨b, hb, hy ▸ hlb⟩⟩
  obtain ⟨ε₀, -, hq₀, ⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩ := hlocal q hq hqE
  refine isPreconnected_of_forall a fun y hy => ?_
  rcases lt_trichotomy (ℓ y) r with hlt | heq | hgt
  · have h1 : IsPreconnected (ball q ε₀ ∪ {y : Fin 3 → ℝ | ℓ y < r}) :=
      (convex_ball q ε₀).isPreconnected.union b hb hlb hHm
    refine ⟨{y : Fin 3 → ℝ | r < ℓ y} ∪ (ball q ε₀ ∪ {y : Fin 3 → ℝ | ℓ y < r}),
      union_subset hHpE (union_subset hq₀ hHmE), Or.inl hla, Or.inr (Or.inr hlt), ?_⟩
    exact hHp.union a hla (Or.inl ha) h1
  · obtain ⟨ε, hε, hεE, ⟨c, hc, hlc⟩, -⟩ := hlocal y heq hy
    exact ⟨{y : Fin 3 → ℝ | r < ℓ y} ∪ ball y ε, union_subset hHpE hεE, Or.inl hla,
      Or.inr (mem_ball_self hε), hHp.union c hlc hc (convex_ball y ε).isPreconnected⟩
  · exact ⟨{y : Fin 3 → ℝ | r < ℓ y}, hHpE, hla, hgt, hHp⟩

end Level

/-- **Local sides.** Near a point `x` of a sphere `S'` bounding `B`, if a neighbourhood `U` of `x`
is covered by `S'` and two connected sets `U⁺`, `U⁻` missing `S'`, then `B` contains one of them
in its interior and misses the other. -/
theorem IsPLBallFilling.local_sides {S' B U Up Um : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (h : IsPLBallFilling 3 S' B) (hU : IsOpen U) (hxU : x ∈ U) (hxS : x ∈ S')
    (hUS : U ⊆ Up ∪ Um ∪ S') (hp : IsPreconnected Up) (hm : IsPreconnected Um)
    (hpS : ∀ y ∈ Up, y ∉ S') (hmS : ∀ y ∈ Um, y ∉ S') :
    (Up ⊆ interior B ∧ Um ⊆ Bᶜ) ∨ (Um ⊆ interior B ∧ Up ⊆ Bᶜ) := by
  obtain ⟨z, hzU, hzB⟩ := h.exists_mem_interior hU hxU (h.subset hxS)
  obtain ⟨w, hwU, hwB⟩ := h.exists_mem_compl hU hxU hxS
  have hzS : z ∉ S' := fun hz => h.notMem_interior hz hzB
  have hwS : w ∉ S' := fun hw => hwB (h.subset hw)
  rcases h.subset_or_subset hp hpS with hp' | hp' <;>
    rcases h.subset_or_subset hm hmS with hm' | hm'
  · exfalso
    rcases hUS hwU with (hw | hw) | hw
    · exact hwB (interior_subset (hp' hw))
    · exact hwB (interior_subset (hm' hw))
    · exact hwS hw
  · exact Or.inl ⟨hp', hm'⟩
  · exact Or.inr ⟨hm', hp'⟩
  · exfalso
    rcases hUS hzU with (hz | hz) | hz
    · exact hp' hz (interior_subset hzB)
    · exact hm' hz (interior_subset hzB)
    · exact hzS hz

/-! ### Compressions -/

/-- **A compression of `S` along a planar disk.** `E ⊆ {ℓ = r}` is a PL disk meeting `S` exactly in
the rim `C` of its chart `Ψ`, and `S = D₁ ∪ D₂` with `D₁ ∩ D₂ = C` for PL disks `D₁`, `D₂` whose
charts have rim `C`. These are the conclusions of `exists_compression_disks`. -/
structure IsCompression (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (r : ℝ) (S E D₁ D₂ : Set (Fin 3 → ℝ))
    (Ψ : PLHomeo E (closedDisk 2)) (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) : Prop where
  ne_zero : ℓ ≠ 0
  level : E ⊆ {x | ℓ x = r}
  inter_eq : E ∩ S = chartRim Ψ
  rim₁ : chartRim d₁ = chartRim Ψ
  rim₂ : chartRim d₂ = chartRim Ψ
  union_eq : D₁ ∪ D₂ = S
  disks_inter : D₁ ∩ D₂ = chartRim Ψ

namespace IsCompression

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {r : ℝ} {S E D₁ D₂ B₁ B₂ : Set (Fin 3 → ℝ)}
  {Ψ : PLHomeo E (closedDisk 2)} {d₁ : PLHomeo D₁ (closedDisk 2)} {d₂ : PLHomeo D₂ (closedDisk 2)}

theorem symm (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) : IsCompression ℓ r S E D₂ D₁ Ψ d₂ d₁ :=
  ⟨h.ne_zero, h.level, h.inter_eq, h.rim₂, h.rim₁, by rw [union_comm, h.union_eq],
    by rw [inter_comm, h.disks_inter]⟩

theorem rim_subset_disk (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) : chartRim Ψ ⊆ E :=
  h.inter_eq ▸ inter_subset_left

theorem rim_subset_sphere (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) : chartRim Ψ ⊆ S :=
  h.inter_eq ▸ inter_subset_right

theorem subset₁ (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) : D₁ ⊆ S :=
  h.union_eq ▸ subset_union_left

theorem subset₂ (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) : D₂ ⊆ S :=
  h.union_eq ▸ subset_union_right

theorem rim_subset₂ (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) : chartRim Ψ ⊆ D₂ :=
  h.rim₂ ▸ chartRim_subset d₂

theorem mem_rim (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) {x : Fin 3 → ℝ} (hxE : x ∈ E)
    (hxS : x ∈ S) : x ∈ chartRim Ψ :=
  h.inter_eq ▸ ⟨hxE, hxS⟩

/-- The open disk `D₁ \ C` misses the other sphere `D₂ ∪ E`. -/
theorem notMem₁ (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) {x : Fin 3 → ℝ} (hx : x ∈ D₁)
    (hxC : x ∉ chartRim Ψ) : x ∉ D₂ ∪ E := by
  rintro (hx2 | hxE)
  · exact hxC (h.disks_inter ▸ ⟨hx, hx2⟩)
  · exact hxC (h.mem_rim hxE (h.subset₁ hx))

theorem isPreconnected₁ (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) :
    IsPreconnected (D₁ \ chartRim Ψ) :=
  h.rim₁ ▸ isPreconnected_sdiff_chartRim d₁

theorem rim_subset_closure₁ (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) :
    chartRim Ψ ⊆ closure (D₁ \ chartRim Ψ) := by
  have := chartRim_subset_closure d₁
  rwa [h.rim₁] at this

/-- Gluing the compressed spheres back along `E` and removing its open part gives `S`. -/
theorem sphere_eq (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) :
    ((D₁ ∪ E) ∪ (D₂ ∪ E)) \ (E \ chartRim Ψ) = S := by
  ext x
  constructor
  · rintro ⟨hx, hxn⟩
    have hE : x ∈ E → x ∈ S := fun hxE => h.rim_subset_sphere (of_not_not fun hc => hxn ⟨hxE, hc⟩)
    rcases hx with (h1 | h1) | (h2 | h2)
    · exact h.subset₁ h1
    · exact hE h1
    · exact h.subset₂ h2
    · exact hE h2
  · intro hx
    refine ⟨?_, fun ⟨hxE, hxC⟩ => hxC (h.mem_rim hxE hx)⟩
    rw [← h.union_eq] at hx
    rcases hx with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)

/-! #### The union case -/

/-- If the interior of `B₂` misses `B₁`, the balls meet exactly in `E`. -/
theorem inter_eq_of_disjoint (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂)
    (h₁ : IsPLBallFilling 3 (D₁ ∪ E) B₁) (h₂ : IsPLBallFilling 3 (D₂ ∪ E) B₂)
    (hdis : ∀ x ∈ interior B₂, x ∉ B₁) : B₁ ∩ B₂ = E := by
  refine Subset.antisymm ?_ fun x hx => ⟨h₁.subset (Or.inr hx), h₂.subset (Or.inr hx)⟩
  rintro x ⟨hx1, hx2⟩
  have hxS₂ : x ∈ D₂ ∪ E := by
    by_contra hc
    exact hdis x (h₂.interior_eq ▸ ⟨hx2, hc⟩) hx1
  rcases hxS₂ with hxD | hxE
  · by_contra hxE
    have hxC : x ∉ chartRim Ψ := fun hc => hxE (h.rim_subset_disk hc)
    have hxi : x ∈ interior B₁ := h₁.interior_eq ▸ ⟨hx1, h.symm.notMem₁ hxD hxC⟩
    obtain ⟨z, hz1, hz2⟩ := h₂.exists_mem_interior isOpen_interior hxi hx2
    exact hdis z hz2 (interior_subset hz1)
  · exact hxE

/-- **The union case**: if the balls meet exactly in `E`, their union fills `S`. -/
theorem isPLBallFilling_union (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂)
    (h₁ : IsPLBallFilling 3 (D₁ ∪ E) B₁) (h₂ : IsPLBallFilling 3 (D₂ ∪ E) B₂)
    (hB : B₁ ∩ B₂ = E) : IsPLBallFilling 3 S (B₁ ∪ B₂) := by
  have := h₁.union h₂ Ψ subset_union_right subset_union_right hB
  rwa [h.sphere_eq] at this

/-! #### The nested case -/

/-- **The open part of `E` misses `closure (B₁ \ B₂)` when `B₂` is nested in `B₁`.** Near a point
of `E` off its rim, both spheres are the plane, both balls lie on the same side, and the other side
is outside `B₁`. -/
theorem notMem_closure_sdiff (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂) (hSc : IsClosed S)
    (h₁ : IsPLBallFilling 3 (D₁ ∪ E) B₁) (h₂ : IsPLBallFilling 3 (D₂ ∪ E) B₂)
    (hin : interior B₂ ⊆ interior B₁) {x : Fin 3 → ℝ} (hxE : x ∈ E) (hxC : x ∉ chartRim Ψ) :
    x ∉ closure (B₁ \ B₂) := by
  have hxS : x ∉ S := fun hs => hxC (h.mem_rim hxE hs)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl x hxS
  obtain ⟨ε₂, hε₂, hb₂⟩ := exists_ball_inter_level_subset h.ne_zero Ψ h.level hxE hxC
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hUS : ∀ y ∈ ball x (min ε₁ ε₂), y ∉ S := fun y hy =>
    hb₁ (ball_subset_ball (min_le_left _ _) hy)
  have hUE : ∀ y ∈ ball x (min ε₁ ε₂), ℓ y = r → y ∈ E := fun y hy hyl =>
    hb₂ ⟨ball_subset_ball (min_le_right _ _) hy, hyl⟩
  have hxr : ℓ x = r := h.level hxE
  have hp : IsPreconnected (ball x (min ε₁ ε₂) ∩ {y | r < ℓ y}) :=
    ((convex_ball x _).inter (convex_halfSpace_gt (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear r)).isPreconnected
  have hm : IsPreconnected (ball x (min ε₁ ε₂) ∩ {y | ℓ y < r}) :=
    ((convex_ball x _).inter (convex_halfSpace_lt (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear r)).isPreconnected
  obtain ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩ := exists_mem_ball_lt_and_gt h.ne_zero x hε
  rw [hxr] at hla hlb
  have hside : ∀ {D B : Set (Fin 3 → ℝ)}, D ⊆ S → IsPLBallFilling 3 (D ∪ E) B →
      (ball x (min ε₁ ε₂) ∩ {y | r < ℓ y} ⊆ interior B ∧ ball x (min ε₁ ε₂) ∩ {y | ℓ y < r} ⊆ Bᶜ) ∨
      (ball x (min ε₁ ε₂) ∩ {y | ℓ y < r} ⊆ interior B ∧ ball x (min ε₁ ε₂) ∩ {y | r < ℓ y} ⊆ Bᶜ) := by
    intro D B hDS hB
    have hoff : ∀ y ∈ ball x (min ε₁ ε₂), ℓ y ≠ r → y ∉ D ∪ E := fun y hy hyl hyD =>
      hyD.elim (fun hd => hUS y hy (hDS hd)) fun he => hyl (h.level he)
    refine hB.local_sides isOpen_ball (mem_ball_self hε) (Or.inr hxE) (fun y hy => ?_) hp hm
      (fun y hy => hoff y hy.1 (ne_of_gt hy.2)) (fun y hy => hoff y hy.1 (ne_of_lt hy.2))
    rcases lt_trichotomy (ℓ y) r with hl | hl | hl
    · exact Or.inl (Or.inr ⟨hy, hl⟩)
    · exact Or.inr (Or.inr (hUE y hy hl))
    · exact Or.inl (Or.inl ⟨hy, hl⟩)
  have hU : ball x (min ε₁ ε₂) ⊆ B₂ ∪ B₁ᶜ := by
    rcases hside h.subset₂ h₂ with ⟨hp2, -⟩ | ⟨hm2, -⟩ <;>
      rcases hside h.subset₁ h₁ with ⟨-, hm1⟩ | ⟨-, hp1⟩
    · intro y hy
      rcases lt_trichotomy (ℓ y) r with hl | hl | hl
      · exact Or.inr (hm1 ⟨hy, hl⟩)
      · exact Or.inl (h₂.subset (Or.inr (hUE y hy hl)))
      · exact Or.inl (interior_subset (hp2 ⟨hy, hl⟩))
    · exact absurd (interior_subset (hin (hp2 ⟨ha, hla⟩))) (hp1 ⟨ha, hla⟩)
    · exact absurd (interior_subset (hin (hm2 ⟨hb, hlb⟩))) (hm1 ⟨hb, hlb⟩)
    · intro y hy
      rcases lt_trichotomy (ℓ y) r with hl | hl | hl
      · exact Or.inl (interior_subset (hm2 ⟨hy, hl⟩))
      · exact Or.inl (h₂.subset (Or.inr (hUE y hy hl)))
      · exact Or.inr (hp1 ⟨hy, hl⟩)
  intro hcl
  obtain ⟨y, hyU, hy1, hy2⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hε)
  rcases hU hyU with hy | hy
  · exact hy2 hy
  · exact hy hy1

/-- **The nested case**: if `B₂` lies in `B₁` (interiors nested) and the open disk `D₁ \ C` misses
`B₂`, then `closure (B₁ \ B₂)` fills `S`, by cancelling the ball `B₂` attached along `D₂`
(`isPLBallFilling_of_attached`). -/
theorem isPLBallFilling_nested (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂)
    (φ : PLHomeo S (diskBoundary 3)) (h₁ : IsPLBallFilling 3 (D₁ ∪ E) B₁)
    (h₂ : IsPLBallFilling 3 (D₂ ∪ E) B₂) (hin : interior B₂ ⊆ interior B₁)
    (hD₁ : ∀ x ∈ D₁, x ∉ chartRim Ψ → x ∉ B₂) : IsPLBallFilling 3 S (closure (B₁ \ B₂)) := by
  obtain ⟨hSp, hSc⟩ := φ.isPolyhedralSet_of_diskBoundary
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hB₁c := h₁.isClosed
  have hB₂c := h₂.isClosed
  have hB₂₁ : B₂ ⊆ B₁ := h₂.subset_closure_interior.trans
    ((closure_mono hin).trans (closure_minimal interior_subset hB₁c))
  have hD₂i : ∀ x ∈ D₂, x ∉ chartRim Ψ → x ∈ interior B₁ := fun x hx hxC =>
    h₁.interior_eq ▸ ⟨hB₂₁ (h₂.subset (Or.inl hx)), h.symm.notMem₁ hx hxC⟩
  have hEM : ∀ x ∈ E, x ∉ chartRim Ψ → x ∉ closure (B₁ \ B₂) := fun x hxE hxC =>
    h.notMem_closure_sdiff hSc.isClosed h₁ h₂ hin hxE hxC
  have hMB₁ : closure (B₁ \ B₂) ⊆ B₁ := closure_minimal sdiff_subset hB₁c
  have hMi₂ : ∀ x ∈ interior B₂, x ∉ closure (B₁ \ B₂) := fun x hx hxM => by
    obtain ⟨y, hy, -, hy2⟩ := mem_closure_iff.1 hxM _ isOpen_interior hx
    exact hy2 (interior_subset hy)
  have hVo : IsOpen (interior B₁ ∩ B₂ᶜ) := isOpen_interior.inter hB₂c.isOpen_compl
  have hVM₀ : interior B₁ ∩ B₂ᶜ ⊆ B₁ \ B₂ := fun y hy => ⟨interior_subset hy.1, hy.2⟩
  have hVM : interior B₁ ∩ B₂ᶜ ⊆ interior (closure (B₁ \ B₂)) :=
    interior_maximal (hVM₀.trans subset_closure) hVo
  have hD₂V : D₂ ⊆ closure (interior B₁ ∩ B₂ᶜ) := by
    have hint : D₂ \ chartRim Ψ ⊆ closure (interior B₁ ∩ B₂ᶜ) := by
      rintro x ⟨hx, hxC⟩
      exact isOpen_interior.inter_closure ⟨hD₂i x hx hxC, h₂.subset_closure_compl (Or.inl hx)⟩
    intro x hx
    by_cases hxC : x ∈ chartRim Ψ
    · exact closure_minimal hint isClosed_closure (h.symm.rim_subset_closure₁ hxC)
    · exact hint ⟨hx, hxC⟩
  have hMi : ∀ x ∈ D₂, x ∈ closure (interior (closure (B₁ \ B₂))) := fun x hx =>
    closure_mono hVM (hD₂V hx)
  have hS₂ : ∀ x ∈ closure (B₁ \ B₂), x ∈ B₂ → x ∈ D₂ ∪ E := fun x hxM hx2 => by
    by_contra hc
    exact hMi₂ x (h₂.interior_eq ▸ ⟨hx2, hc⟩) hxM
  have hMW : closure (B₁ \ B₂) ∩ B₂ ⊆ D₂ := by
    rintro x ⟨hxM, hx2⟩
    rcases hS₂ x hxM hx2 with hD | hE
    · exact hD
    · by_cases hxC : x ∈ chartRim Ψ
      · exact h.rim_subset₂ hxC
      · exact absurd hxM (hEM x hE hxC)
  have hfr : frontier (closure (B₁ \ B₂)) = S := by
    apply Subset.antisymm
    · intro x hx
      have hxM : x ∈ closure (B₁ \ B₂) := isClosed_closure.frontier_subset hx
      have hxE : x ∈ E → x ∈ S := fun hE =>
        of_not_not fun hc => hEM x hE (fun hC => hc (h.rim_subset_sphere hC)) hxM
      by_cases hx1 : x ∈ interior B₁
      · by_cases hx2 : x ∈ B₂
        · rcases hS₂ x hxM hx2 with hD | hE
          · exact h.subset₂ hD
          · exact hxE hE
        · exact absurd (hVM ⟨hx1, hx2⟩) hx.2
      · have : x ∈ D₁ ∪ E := by
          by_contra hc
          exact hx1 (h₁.interior_eq ▸ ⟨hMB₁ hxM, hc⟩)
        rcases this with hD | hE
        · exact h.subset₁ hD
        · exact hxE hE
    · have hD₂f : D₂ \ chartRim Ψ ⊆ frontier (closure (B₁ \ B₂)) := by
        rintro x ⟨hx, hxC⟩
        refine ⟨subset_closure (closure_mono hVM₀ (hD₂V hx)), fun hxi => ?_⟩
        obtain ⟨y, hy, hyi⟩ := h₂.exists_mem_interior isOpen_interior hxi (h₂.subset (Or.inl hx))
        exact hMi₂ y hyi (interior_subset hy)
      have hD₁f : D₁ \ chartRim Ψ ⊆ frontier (closure (B₁ \ B₂)) := by
        rintro x ⟨hx, hxC⟩
        refine ⟨subset_closure (subset_closure ⟨h₁.subset (Or.inl hx), hD₁ x hx hxC⟩),
          fun hxi => ?_⟩
        obtain ⟨y, hy, hyc⟩ := h₁.exists_mem_compl isOpen_interior hxi (Or.inl hx)
        exact hyc (hMB₁ (interior_subset hy))
      intro x hx
      by_cases hxC : x ∈ chartRim Ψ
      · exact closure_minimal hD₁f isClosed_frontier (h.rim_subset_closure₁ hxC)
      · rw [← h.union_eq] at hx
        rcases hx with h1 | h2
        · exact hD₁f ⟨h1, hxC⟩
        · exact hD₂f ⟨h2, hxC⟩
  have hMB : closure (B₁ \ B₂) ∪ B₂ = B₁ := by
    refine Subset.antisymm (union_subset hMB₁ hB₂₁) fun x hx => ?_
    by_cases hx2 : x ∈ B₂
    · exact Or.inr hx2
    · exact Or.inl (subset_closure ⟨hx, hx2⟩)
  have hMp : IsPolyhedralSet (closure (B₁ \ B₂)) :=
    IsPolyhedralSet.closure_sdiff h₁.isPolyhedralSet h₂.isPolyhedralSet
  have hB : Nonempty (PLHomeo (closure (B₁ \ B₂) ∪ B₂) (closedDisk 3)) := by
    rw [hMB]
    exact ⟨h₁.2.choose⟩
  exact isPLBallFilling_of_attached hMp hfr hSl hSp hSc d₂ h.subset₂ hMi hB h₂
    subset_union_left hMW

/-! #### Deciding the case -/

/-- **Each open disk inside the other ball is impossible.** Otherwise the outside of `B₁ ∪ B₂`
would be closed in the complement of `E`, which is connected. -/
theorem false_of_subset_interior (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂)
    (h₁ : IsPLBallFilling 3 (D₁ ∪ E) B₁) (h₂ : IsPLBallFilling 3 (D₂ ∪ E) B₂)
    (hin₁ : D₁ \ chartRim Ψ ⊆ interior B₂) (hin₂ : D₂ \ chartRim Ψ ⊆ interior B₁) : False := by
  have hconn := isPreconnected_compl_of_subset_level h.ne_zero
    (Ψ.isCompact (isCompact_closedDisk 2)) h.level
  have hXE : (B₁ ∪ B₂)ᶜ ⊆ Eᶜ := fun x hx hxE => hx (Or.inl (h₁.subset (Or.inr hxE)))
  have hnot : ∀ {B : Set (Fin 3 → ℝ)}, B ⊆ B₁ ∪ B₂ → ∀ y ∈ closure (B₁ ∪ B₂)ᶜ, y ∉ interior B :=
    fun hB y hy hi => by
      obtain ⟨z, hz, hzX⟩ := mem_closure_iff.1 hy _ isOpen_interior hi
      exact hzX (hB (interior_subset hz))
  have hcl : ∀ y ∈ closure (B₁ ∪ B₂)ᶜ, y ∉ E → y ∈ (B₁ ∪ B₂)ᶜ := by
    intro y hy hyE hyB
    have hy1 := hnot subset_union_left y hy
    have hy2 := hnot subset_union_right y hy
    rcases hyB with hyb | hyb
    · have : y ∈ D₁ ∪ E := by
        by_contra hc
        exact hy1 (h₁.interior_eq ▸ ⟨hyb, hc⟩)
      rcases this with hD | hE
      · exact hy2 (hin₁ ⟨hD, fun hC => hyE (h.rim_subset_disk hC)⟩)
      · exact hyE hE
    · have : y ∈ D₂ ∪ E := by
        by_contra hc
        exact hy2 (h₂.interior_eq ▸ ⟨hyb, hc⟩)
      rcases this with hD | hE
      · exact hy1 (hin₂ ⟨hD, fun hC => hyE (h.rim_subset_disk hC)⟩)
      · exact hyE hE
  rcases hconn.subset_or_subset (h₁.isClosed.union h₂.isClosed).isOpen_compl
      isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure)
      (fun y hy => by
        by_cases hyc : y ∈ closure (B₁ ∪ B₂)ᶜ
        · exact Or.inl (hcl y hyc hy)
        · exact Or.inr hyc) with hA | hA
  · obtain ⟨z, hz⟩ := h₁.interior_nonempty
    exact hA (fun hzE => h₁.notMem_interior (Or.inr hzE) hz) (Or.inl (interior_subset hz))
  · obtain ⟨z, hz⟩ : (B₁ ∪ B₂)ᶜ.Nonempty := nonempty_compl.2 fun hu =>
      noncompact_univ (Fin 3 → ℝ) (hu ▸ h₁.isCompact.union h₂.isCompact)
    exact hA (hXE hz) (subset_closure hz)

/-- One side of the dichotomy: if the open disk `D₁ \ C` misses `B₂`, then either `B₂` is nested
in `B₁` or the balls meet exactly in `E`. -/
theorem cases_of_subset_compl (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂)
    (h₁ : IsPLBallFilling 3 (D₁ ∪ E) B₁) (h₂ : IsPLBallFilling 3 (D₂ ∪ E) B₂)
    (hout : D₁ \ chartRim Ψ ⊆ B₂ᶜ) :
    (interior B₂ ⊆ interior B₁ ∧ ∀ x ∈ D₁, x ∉ chartRim Ψ → x ∉ B₂) ∨ B₁ ∩ B₂ = E := by
  have hD : ∀ x ∈ D₁, x ∉ chartRim Ψ → x ∉ B₂ := fun x hx hxC => hout ⟨hx, hxC⟩
  have hoff : ∀ x ∈ interior B₂, x ∉ D₁ ∪ E := by
    rintro x hx (hx1 | hxE)
    · by_cases hxC : x ∈ chartRim Ψ
      · exact h₂.notMem_interior (Or.inr (h.rim_subset_disk hxC)) hx
      · exact hD x hx1 hxC (interior_subset hx)
    · exact h₂.notMem_interior (Or.inr hxE) hx
  rcases h₁.subset_or_subset h₂.isPreconnected_interior hoff with hin | hout'
  · exact Or.inl ⟨hin, hD⟩
  · exact Or.inr (h.inter_eq_of_disjoint h₁ h₂ fun x hx => hout' hx)

/-- **The side analysis.** For balls `B₁`, `B₂` bounded by the compressed spheres, either `B₂` is
nested in `B₁` (and `D₁ \ C` misses `B₂`), or `B₁` is nested in `B₂` (and `D₂ \ C` misses `B₁`),
or the balls meet exactly in `E`. -/
theorem cases (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂)
    (h₁ : IsPLBallFilling 3 (D₁ ∪ E) B₁) (h₂ : IsPLBallFilling 3 (D₂ ∪ E) B₂) :
    (interior B₂ ⊆ interior B₁ ∧ ∀ x ∈ D₁, x ∉ chartRim Ψ → x ∉ B₂) ∨
      (interior B₁ ⊆ interior B₂ ∧ ∀ x ∈ D₂, x ∉ chartRim Ψ → x ∉ B₁) ∨ B₁ ∩ B₂ = E := by
  rcases h₂.subset_or_subset h.isPreconnected₁ (fun x hx => h.notMem₁ hx.1 hx.2) with
    hin₁ | hout₁
  · rcases h₁.subset_or_subset h.symm.isPreconnected₁ (fun x hx => h.symm.notMem₁ hx.1 hx.2) with
      hin₂ | hout₂
    · exact (h.false_of_subset_interior h₁ h₂ hin₁ hin₂).elim
    · rcases h.symm.cases_of_subset_compl h₂ h₁ hout₂ with hA | hA
      · exact Or.inr (Or.inl hA)
      · exact Or.inr (Or.inr (by rw [inter_comm]; exact hA))
  · rcases h.cases_of_subset_compl h₁ h₂ hout₁ with hA | hA
    · exact Or.inl hA
    · exact Or.inr (Or.inr hA)

/-- **The compression step.** If both compressed spheres `D₁ ∪ E`, `D₂ ∪ E` bound PL balls, so
does the PL sphere `S`. -/
theorem exists_isPLBallFilling (h : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂)
    (φ : PLHomeo S (diskBoundary 3)) (h₁ : ∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁)
    (h₂ : ∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) : ∃ B, IsPLBallFilling 3 S B := by
  obtain ⟨B₁, h₁⟩ := h₁
  obtain ⟨B₂, h₂⟩ := h₂
  rcases h.cases h₁ h₂ with ⟨hin, hD⟩ | ⟨hin, hD⟩ | hB
  · exact ⟨_, h.isPLBallFilling_nested φ h₁ h₂ hin hD⟩
  · exact ⟨_, h.symm.isPLBallFilling_nested φ h₂ h₁ hin hD⟩
  · exact ⟨_, h.isPLBallFilling_union h₁ h₂ hB⟩

end IsCompression

/-- **The inductive step of the height induction.** Let `K` triangulate a PL sphere, `R` a finite
set of levels with no vertex, and `r₀ ∈ R` a level meeting `K.space`. Then `K.space` has a
compression along a planar disk `E` at `r₀` into PL spheres `D₁ ∪ E`, `D₂ ∪ E` whose measures are
smaller (in the sense of `exists_compression_decrease`), and `K.space` bounds a PL ball as soon as
both of them do. -/
theorem exists_compression_step {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (Rh : PLHomeo K.space (diskBoundary 3)) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) {R : Finset ℝ} (hoff : ∀ r ∈ R, ∀ v ∈ K.vertices, ℓ v ≠ r) {r₀ : ℝ}
    (hr₀ : r₀ ∈ R) (hne : (K.space ∩ {x | ℓ x = r₀}).Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ))
      (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
      IsCompression ℓ r₀ K.space E D₁ D₂ Ψ d₁ d₂ ∧
        Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
          Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) ∧
            (∀ η > 0, ∀ H : Finset ℝ,
              (∃ f : ℝ → ℝ, (∀ r ∈ R, |f r - r| < η ∧ f r ∉ H) ∧
                levelMeasure (D₁ ∪ E) ℓ (R.image f) + 1 ≤ levelMeasure K.space ℓ R) ∧
              ∃ f : ℝ → ℝ, (∀ r ∈ R, |f r - r| < η ∧ f r ∉ H) ∧
                levelMeasure (D₂ ∪ E) ℓ (R.image f) + 1 ≤ levelMeasure K.space ℓ R) ∧
              ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
                ∃ B, IsPLBallFilling 3 K.space B) := by
  obtain ⟨E, Ψ, D₁, D₂, d₁, d₂, hE, hEK, hd₁, hd₂, hU, hI, hS₁, hS₂, hμ⟩ :=
    exists_compression_decrease hKf Rh hℓ hoff hr₀ hne
  have hc : IsCompression ℓ r₀ K.space E D₁ D₂ Ψ d₁ d₂ := ⟨hℓ, hE, hEK, hd₁, hd₂, hU, hI⟩
  exact ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, hS₁, hS₂, hμ, hc.exists_isPLBallFilling Rh⟩

end FCT.Geometry
