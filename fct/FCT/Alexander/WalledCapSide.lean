module

public import FCT.Alexander.WalledHoleMerge

/-!
# One-sided caps, hole compressions with meeting caps, and the cases at an innermost disk

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the inner
induction of the blocked walled pieces (`FCT.Alexander.WalledBlocked`,
`FCT.Alexander.WalledHoleMerge`; W3 brief §46c, §47c).

* **An isolated cap is one-sided** (`exists_side_of_inter_level_subset`,
  `IsWalledLevelData.exists_side_of_isolated`). If a PL disk `E` of a PL sphere `X` lies in a
  level and the rest of that slice of `X` lies in a closed set missing `E`, then `X` leaves `E` on
  one side. The complement of `E` in `X` is a PL disk with the same rim; a thin collar of that rim
  (the preimage of the annulus `1 - ε < ‖u‖ < 1`, preconnected by `isPreconnected_annulus_two`)
  misses the level, so it lies on one side. Hence flat move data only need the complex `K` of the
  entry (`walledFlatMoveData_of_isolated`, `WalledIsolatedCapData`).
* **Caps meeting off the hole lie on one side** (`exists_walled_holeMerge_step_of_meet`). The two
  sides of a hole compression meet only in the rim of the hole, so two caps with a common point off
  the hole lie on the same side, and the merge contact of the hole with the second cap is not
  needed (`WalledHoleMeetData`). With point contacts the caps along a hole rim can lie on opposite
  sides (W3 brief §47c, finding 2), so both forms are kept (`WalledHoleStepData`).
* **The cases at an innermost disk** (W3 brief §46c, finding 2): an isolated cap, an arc merge or a
  hole inside an innermost disk `D₀`, away from its rim `C₀`, give the steps, since every other
  curve misses `D₀` (`WalledInnermostCaseData.steps`). With region data this is
  `WalledInnermostStepAt`, which gives `WalledCurveStepAt`; for pieces without curves,
  `WalledNoCurveCaseAt` gives the general steps `WalledNoCurveLexStepAt`. The induction of
  `FCT.Alexander.WalledHoleMerge` runs with these
  (`exists_isPLBallFilling_of_walled_noCurve_lexSteps`, `walledBlockedAt_of_lex_steps`,
  `walledBlockedAt_of_innermost_steps`). A blocked innermost disk contains a cap
  (`IsWalledLevelData.exists_cap_of_innermost`).

What the entry still supplies: the region decompositions (case (a)), the complexes `K` of the flat
moves (case (b)), and the planar facts of case (d) (a hole disk of a cluster with two caps in
contact), together with the choice among the cases.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Filter Topology Metric

namespace FCT.Geometry

/-! ### Isolated caps are one-sided -/

section Side

/-- The open sup-norm annulus `1 - ε < ‖u‖ < 1` of the plane is preconnected. -/
theorem isPreconnected_annulus_two {ε : ℝ} (hε₁ : ε ≤ 1) :
    IsPreconnected {u : Fin 2 → ℝ | 1 - ε < ‖u‖ ∧ ‖u‖ < 1} := by
  have hS : IsPreconnected (sphere (0 : Fin 2 → ℝ) 1) :=
    isPreconnected_sphere (by rw [rank_fin_fun]; norm_num) 0 1
  have h := (hS.prod (isPreconnected_Ioo (a := 1 - ε) (b := 1))).image
    (fun q : (Fin 2 → ℝ) × ℝ => q.2 • q.1) (by fun_prop : Continuous _).continuousOn
  convert h using 1
  ext u
  constructor
  · rintro ⟨h1, h2⟩
    have hu : 0 < ‖u‖ := by linarith
    refine ⟨(‖u‖⁻¹ • u, ‖u‖), ⟨?_, h1, h2⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu.ne']
    · simp only
      rw [smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
  · rintro ⟨⟨v, t⟩, ⟨hv, ht1, ht2⟩, rfl⟩
    have ht : 0 < t := by linarith
    simp only [mem_ofPred_eq, norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one,
      Real.norm_of_nonneg ht.le]
    exact ⟨ht1, ht2⟩

/-- **A cap that is alone in its level is one-sided.** Let `E` be a PL disk of a PL sphere `X`,
in a level `{ℓ = r}`, such that the rest of the slice of `X` lies in a closed set `F` missing `E`.
Then `X` leaves `E` on one side: for `ℓ' = ℓ` or `ℓ' = -ℓ`, near every point of `E` the points of
`X` off `E` lie strictly above `E` in `ℓ'`. Proof: the complement of `E` in `X` is a PL disk with
the same rim (`PLHomeo.exists_complement_disk`); a thin collar of its rim (the preimage of an open
annulus `1 - ε < ‖u‖ < 1` of its chart) misses `F` and the level, and is preconnected, so it lies
on one side of the level. -/
theorem exists_side_of_inter_level_subset {X E F : Set (Fin 3 → ℝ)}
    (φ : PLHomeo X (diskBoundary 3)) (e : PLHomeo E (closedDisk 2)) (hEX : E ⊆ X)
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {r : ℝ} (hEl : E ⊆ {x | ℓ x = r}) (hF : IsClosed F)
    (hEF : Disjoint E F) (hXF : X ∩ {x | ℓ x = r} ⊆ E ∪ F) :
    ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
      ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x := by
  classical
  obtain ⟨D, d, hrim, hED, hEDi⟩ := φ.exists_complement_disk e hEX
  have hDX : D ⊆ X := hED ▸ subset_union_right
  have hDc : IsClosed D := (d.isCompact (isCompact_closedDisk 2)).isClosed
  -- the chart images of the points of `F` stay off the rim
  set g : D → Fin 2 → ℝ := fun x => (d.homeo x : Fin 2 → ℝ) with hg
  have hgc : Continuous g := continuous_subtypeVal.comp d.homeo.continuous
  have hgrim : ∀ x : D, ‖g x‖ = 1 → (x : Fin 3 → ℝ) ∈ E := fun x hx => by
    have : (x : Fin 3 → ℝ) ∈ chartRim d := ⟨x.2, mem_sphere_zero_iff_norm.2 hx⟩
    rw [hrim] at this
    exact chartRim_subset e this
  have hgle : ∀ x : D, ‖g x‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 (d.homeo x).2
  obtain ⟨ε, hε, hε₁, hεF⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ x : D, (x : Fin 3 → ℝ) ∈ F → ‖g x‖ ≤ 1 - ε := by
    have hK : IsCompact (g '' {x : D | (x : Fin 3 → ℝ) ∈ F}) := by
      have : CompactSpace D := isCompact_iff_compactSpace.1 (d.isCompact (isCompact_closedDisk 2))
      exact ((hF.preimage continuous_subtypeVal).isCompact).image hgc
    rcases (g '' {x : D | (x : Fin 3 → ℝ) ∈ F}).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, le_rfl, fun x hx => ?_⟩
      exact ((eq_empty_iff_forall_notMem.1 h) (g x) ⟨x, hx, rfl⟩).elim
    · obtain ⟨u, ⟨x₀, hx₀, rfl⟩, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
      have hlt : ‖g x₀‖ < 1 := lt_of_le_of_ne (hgle x₀) fun h1 =>
        Set.disjoint_left.1 hEF (hgrim x₀ h1) hx₀
      refine ⟨(1 - ‖g x₀‖) / 2, by linarith, by linarith [norm_nonneg (g x₀)], fun x hx => ?_⟩
      have := hmax ⟨x, hx, rfl⟩
      simp only [mem_ofPred_eq] at this
      linarith
  -- the collar of the rim
  set A : Set (closedDisk 2) := {z | 1 - ε < ‖(z : Fin 2 → ℝ)‖ ∧ ‖(z : Fin 2 → ℝ)‖ < 1} with hA
  set P : Set (Fin 3 → ℝ) := Subtype.val '' (d.homeo.symm '' A) with hP
  have hAc : IsPreconnected A := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_annulus_two hε₁ using 1
    ext u
    refine ⟨?_, fun hu => ⟨⟨u, mem_closedBall_zero_iff.2 hu.2.le⟩, hu, rfl⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact hz
  have hPc : IsPreconnected P :=
    (hAc.image _ d.homeo.symm.continuous.continuousOn).image _ continuous_subtypeVal.continuousOn
  have hPl : P ⊆ {x | ℓ x < r} ∪ {x | r < ℓ x} := by
    rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    have hgz : g (d.homeo.symm z) = z := by simp [hg]
    rcases lt_trichotomy (ℓ (d.homeo.symm z : Fin 3 → ℝ)) r with h | h | h
    · exact Or.inl h
    · exfalso
      rcases hXF ⟨hDX (d.homeo.symm z).2, h⟩ with h' | h'
      · have : ((d.homeo.symm z : D) : Fin 3 → ℝ) ∈ chartRim e := hEDi ▸ ⟨h', (d.homeo.symm z).2⟩
        rw [← hrim] at this
        obtain ⟨hm, hb⟩ := this
        have : ‖g (d.homeo.symm z)‖ = 1 := mem_sphere_zero_iff_norm.1 hb
        rw [hgz] at this
        exact hz.2.ne this
      · have := hεF _ h'
        rw [hgz] at this
        linarith [hz.1]
    · exact Or.inr h
  -- the side
  have hside : ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧ ∀ y ∈ E, ∀ x ∈ P, ℓ' y < ℓ' x := by
    rcases hPc.subset_or_subset (isOpen_lt ℓ.continuous continuous_const)
      (isOpen_lt continuous_const ℓ.continuous)
      (Set.disjoint_left.2 fun x h1 h2 => lt_asymm (Set.mem_ofPred_eq.mp h1)
        (Set.mem_ofPred_eq.mp h2)) hPl with h | h
    · refine ⟨-ℓ, Or.inr rfl, fun y hy x hx => ?_⟩
      have h1 : ℓ x < r := Set.mem_ofPred_eq.mp (h hx)
      have h2 : ℓ y = r := Set.mem_ofPred_eq.mp (hEl hy)
      change -(ℓ y) < -(ℓ x)
      linarith
    · refine ⟨ℓ, Or.inl rfl, fun y hy x hx => ?_⟩
      have h1 : r < ℓ x := Set.mem_ofPred_eq.mp (h hx)
      have h2 : ℓ y = r := Set.mem_ofPred_eq.mp (hEl hy)
      linarith
  obtain ⟨ℓ', hℓ', hP'⟩ := hside
  refine ⟨ℓ', hℓ', fun y hy => ?_⟩
  -- near `y`, the points of `X` off `E` lie in the collar
  suffices h : ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → x ∈ P from h.mono fun x hx hxX hxE =>
    hP' y hy x (hx hxX hxE)
  have hXE : ∀ x ∈ X, x ∉ E → x ∈ D := fun x hx hxE => by
    rw [← hED] at hx
    exact hx.resolve_left hxE
  by_cases hyD : y ∈ D
  · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
      (isOpen_lt continuous_const (continuous_norm.comp hgc) :
        IsOpen {x : D | 1 - ε < ‖g x‖})
    have hyO : y ∈ O := by
      have : (⟨y, hyD⟩ : D) ∈ Subtype.val ⁻¹' O := by
        rw [hOe]
        have hy1 : ‖g ⟨y, hyD⟩‖ = 1 := by
          have : y ∈ chartRim d := by
            rw [hrim]
            exact hEDi ▸ ⟨hy, hyD⟩
          obtain ⟨hm, hb⟩ := this
          exact mem_sphere_zero_iff_norm.1 hb
        show 1 - ε < ‖g ⟨y, hyD⟩‖
        rw [hy1]
        linarith
      exact this
    filter_upwards [hO.mem_nhds hyO] with x hxO hxX hxE
    have hxD := hXE x hxX hxE
    have h1 : 1 - ε < ‖g ⟨x, hxD⟩‖ := by
      have : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' O := hxO
      rw [hOe] at this
      exact this
    have h2 : ‖g ⟨x, hxD⟩‖ < 1 := lt_of_le_of_ne (hgle _) fun h => hxE (hgrim _ h)
    exact ⟨_, ⟨d.homeo ⟨x, hxD⟩, ⟨h1, h2⟩, d.homeo.symm_apply_apply _⟩, rfl⟩
  · filter_upwards [hDc.isOpen_compl.mem_nhds hyD] with x hxD hxX hxE
    exact (hxD (hXE x hxX hxE)).elim

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}

/-- **An isolated cap is one-sided.** In a walled piece with walled level data, a cap at a level
`r ∈ R` that misses the other caps at `r` and the curves is left by `X` on one side
(`exists_side_of_inter_level_subset`, with `F` the other caps at `r` and the curves). -/
theorem IsWalledLevelData.exists_side_of_isolated
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔) {r : ℝ} (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r})
    (hiso : ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E')
    (hisoN : ∀ C ∈ N, Disjoint C E) :
    ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
      ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x := by
  obtain ⟨φ⟩ := hI.sphere
  obtain ⟨e⟩ := hI.caps.disk E hE
  have hcl : ∀ E' ∈ 𝓔, IsClosed E' := fun E' hE' => by
    obtain ⟨e'⟩ := hI.caps.disk E' hE'
    exact (e'.isCompact (isCompact_closedDisk 2)).isClosed
  refine exists_side_of_inter_level_subset φ e (hI.caps.subset E hE) hEl
    (F := ⋃₀ {E' | E' ∈ 𝓔 ∧ E' ⊆ {x | ℓ x = r} ∧ E' ≠ E} ∪ ⋃₀ (N : Set (Set (Fin 3 → ℝ))))
    ?_ ?_ ?_
  · refine ((hI.caps.finite.subset fun E' (h : E' ∈ {E' | E' ∈ 𝓔 ∧ _}) => h.1).isClosed_sUnion
      fun E' h => hcl E' h.1).union (N.finite_toSet.isClosed_sUnion fun C hC => ?_)
    obtain ⟨c⟩ := hN.circle C hC
    exact (c.isCompact (isCompact_sphere 0 1)).isClosed
  · refine Set.disjoint_union_right.2 ⟨Set.disjoint_sUnion_right.2 fun E' h =>
      hiso E' h.1 h.2.2 h.2.1, Set.disjoint_sUnion_right.2 fun C hC => (hisoN C hC).symm⟩
  · intro x hx
    rcases hN.slice r hr hx with h | h
    · obtain ⟨E', ⟨hE', hE'l⟩, hxE'⟩ := mem_sUnion.1 h
      by_cases h' : E' = E
      · exact Or.inl (h' ▸ hxE')
      · exact Or.inr (Or.inl ⟨E', ⟨hE', hE'l, h'⟩, hxE'⟩)
    · exact Or.inr (Or.inr h)

/-- **Flat move data of an isolated cap.** An isolated cap at a level of `R` is one-sided
(`IsWalledLevelData.exists_side_of_isolated`), so with a complex `K` as in
`exists_walled_flatMove_of_side` it gives flat move data; only `K` is left to the entry. -/
theorem walledFlatMoveData_of_isolated (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔) {r : ℝ} (hr : r ∈ R)
    (hEl : E ⊆ {x | ℓ x = r}) (hiso : ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E')
    (hisoN : ∀ C ∈ N, Disjoint C E) {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hXK : X ⊆ K.space ∪ ⋃₀ 𝓔) {η : ℝ} (hη : 0 < η)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x) :
    WalledFlatMoveData ℓ R X 𝓔 := by
  obtain ⟨ℓ', hℓ', hside⟩ := hN.exists_side_of_isolated hI hE hr hEl hiso hisoN
  exact ⟨E, hE, r, hr, hEl, ℓ', hℓ', hside, K, hKf, hXK, η, hη, hKv, hKl⟩

end Side

/-! ### Hole compressions with caps meeting off the hole -/

section Meet

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

open Classical in
/-- **A hole compression followed by merges, for caps meeting off the hole.** As
`exists_walled_holeMerge_step`, with the merge contact of `D` and `E₁` replaced by a point of
`E₀ ∩ E₁` off `D`. The two caps then lie on the same side of the compression, since the sides meet
only in the rim of `D`; so `D` is merged with `E₀`, and `D ∪ E₀` with `E₁`, in one piece, and the
contact of `D` with `E₁` is never used. Caps along the hole rim need not lie on one side in general
(W3 brief §47c, finding 2: two caps touching in the two ends of their arcs on the rim can lie on
opposite sides); without point contacts, two caps consecutive along the rim meet in an arc leaving
the rim, which is the point asked for here. -/
theorem exists_walled_holeMerge_step_of_meet (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {r : ℝ} (hr : r ∈ R) {D : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r}) (hCX : chartRim Ψ ⊆ X)
    (hcap : ∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ)
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ')
    (hND : ∀ C ∈ N, Disjoint C D) {E₀ E₁ : Set (Fin 3 → ℝ)} (hE₀ : E₀ ∈ 𝓔) (hE₁ : E₁ ∈ 𝓔)
    (hne : E₀ ≠ E₁) (hl : E₀ ∪ E₁ ⊆ {x | ℓ x = r}) (h₀ : IsMergeContact D E₀)
    (hmeet : ∃ z ∈ E₀ ∩ E₁, z ∉ D) (h₀₁ : IsMergeContact (D ∪ E₀) E₁)
    (hN₀₁ : ∀ C ∈ N, Disjoint C ((D ∪ E₀) ∩ E₁)) :
    ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
      (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
      N₁ ⊆ N ∧ (levelsCaps 𝓔₁ ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
      N₂ ⊆ N ∧ (levelsCaps 𝓔₂ ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
        ∃ B, IsPLBallFilling 3 X B) := by
  classical
  set C := chartRim Ψ with hCdef
  have hCD : C ⊆ D := chartRim_subset Ψ
  have hE₀l : E₀ ⊆ {x | ℓ x = r} := subset_union_left.trans hl
  have hE₁l : E₁ ⊆ {x | ℓ x = r} := subset_union_right.trans hl
  -- `D` lies in no cap
  have hDsub : ∀ E ∈ 𝓔, ¬ D ⊆ E := fun E hE hDE => by
    obtain ⟨z, hz⟩ := chartInterior_nonempty Ψ
    have h0 := chartInterior_inter_eq_empty_of_subset_chartRim Ψ (C := D)
      (fun u hu => hcap E hE ⟨hu.1, hDE hu.2⟩)
    exact (eq_empty_iff_forall_notMem.1 h0) z ⟨hz, hz.1⟩
  have hDne : ∀ E ∈ 𝓔, D ≠ E := fun E hE h => hDsub E hE h.le
  have hD₀₁ : D ∪ E₀ ≠ E₁ := fun h => hDsub E₁ hE₁ (h ▸ subset_union_left)
  -- `D` meets `X` in its rim
  have hDX : D ∩ X = C := by
    refine Subset.antisymm (fun z ⟨hzD, hzX⟩ => ?_) fun z hz => ⟨hCD hz, hCX hz⟩
    rcases hN.slice r hr ⟨hzX, hD hzD⟩ with h | h
    · obtain ⟨E, ⟨hE, -⟩, hzE⟩ := mem_sUnion.1 h
      exact hcap E hE ⟨hzD, hzE⟩
    · obtain ⟨C', hC', hzC'⟩ := mem_sUnion.1 h
      exact (Set.disjoint_left.1 (hND C' hC') hzC' hzD).elim
  -- the rim of `D` as an additional curve
  have hCN : C ∉ N := fun h => by
    obtain ⟨z, hz⟩ := chartRim_nonempty Ψ
    exact Set.disjoint_left.1 (hND C h) hz (hCD hz)
  have hN' : IsWalledLevelData X 𝓔 ℓ R (insert C N) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r' hr' => (hN.slice r' hr').trans
      (union_subset_union_right _ (sUnion_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))))⟩
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact ⟨Ψ.rimChart⟩
      · exact hN.circle C' h
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact ⟨r, hr, hCD.trans hD⟩
      · exact hN.level C' h
    · rw [Finset.coe_insert]
      exact hN.pairwiseDisjoint.insert fun C' hC' _ =>
        ⟨(hND C' hC').symm.mono_left hCD, (hND C' hC').mono_right hCD⟩
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact hCX
      · exact hN.subset C' h
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact hrim
      · exact hN.rim C' h
  obtain ⟨D₁, D₂, hU, hII, hI₁, hN₁, hI₂, hN₂, hglue⟩ :=
    exists_walled_free_step_filter hℓ hI hN' (Finset.mem_insert_self _ _) hr Ψ hD rfl hDX
  rw [Finset.erase_insert hCN] at hN₁ hN₂
  -- both sides are closed
  have hclosed : ∀ (Dⱼ : Set (Fin 3 → ℝ)), Dⱼ ⊆ X → C ⊆ Dⱼ →
      Nonempty (PLHomeo (Dⱼ ∪ D) (diskBoundary 3)) → IsClosed Dⱼ := fun Dⱼ hDX' hCj ⟨φ⟩ => by
    obtain ⟨φX⟩ := hI.sphere
    have e₁ := (φ.isCompact (isCompact_sphere 0 1)).isClosed
    have e₂ := (φX.isCompact (isCompact_sphere 0 1)).isClosed
    have he : Dⱼ = (Dⱼ ∪ D) ∩ X := by
      refine Subset.antisymm (fun z hz => ⟨Or.inl hz, hDX' hz⟩) ?_
      rintro z ⟨hz | hz, hzX⟩
      · exact hz
      · exact hCj (hDX ▸ (⟨hz, hzX⟩ : z ∈ D ∩ X))
    rw [he]
    exact e₁.inter e₂
  have hc₁ := hclosed D₁ (hU ▸ subset_union_left) (hII ▸ inter_subset_left) hI₁.sphere
  have hc₂ := hclosed D₂ (hU ▸ subset_union_right) (hII ▸ inter_subset_right) hI₂.sphere
  -- every cap lies on one side
  have hcapside : ∀ E ∈ 𝓔, E ⊆ D₁ ∨ E ⊆ D₂ := fun E hE => by
    obtain ⟨Ψ'⟩ := hI.caps.disk E hE
    have hEX := hI.caps.subset E hE
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_chartInterior Ψ')
      D₁ D₂ hc₁ hc₂ (hU.symm ▸ fun z hz => hEX hz.1)
      (hII.symm ▸ chartInterior_inter_eq_empty_of_subset_chartRim Ψ' (hrim E hE Ψ')) with h | h
    · exact Or.inl ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₁))
    · exact Or.inr ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₂))
  -- the caps at the levels of `R` on the two sides
  set L := levelsCaps 𝓔 ℓ R with hLdef
  have hLf : L.Finite := hI.caps.finite.subset fun _ h => h.1
  have hsum : (capsOn L D₁).ncard + (capsOn L D₂).ncard ≤ L.ncard :=
    ncard_capsOn_add_ncard_capsOn_le hLf hII (fun E hE => hI.caps.disk E hE.1)
      fun E hE => hrim E hE.1
  have hcf : ∀ Dⱼ : Set (Fin 3 → ℝ), (capsOn L Dⱼ).Finite :=
    fun Dⱼ => hLf.subset fun E (h : E ∈ capsOn L Dⱼ) => h.1
  have hbound : ∀ Dⱼ : Set (Fin 3 → ℝ),
      (levelsCaps (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ Dⱼ}) ℓ R).ncard ≤ (capsOn L Dⱼ).ncard + 1 := by
    intro Dⱼ
    have hsub : levelsCaps (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ Dⱼ}) ℓ R ⊆ insert D (capsOn L Dⱼ) := by
      rintro E ⟨hE | hE, r', hr', hEr⟩
      · exact Or.inl hE
      · exact Or.inr ⟨⟨hE.1, r', hr', hEr⟩, hE.2⟩
    exact (ncard_le_ncard hsub ((hcf Dⱼ).insert _)).trans (ncard_insert_le _ _)
  have hL₀ : E₀ ∈ L := ⟨hE₀, r, hr, hE₀l⟩
  have hL₁ : E₁ ∈ L := ⟨hE₁, r, hr, hE₁l⟩
  have hpos₂ : ∀ Dⱼ : Set (Fin 3 → ℝ), E₀ ⊆ Dⱼ → E₁ ⊆ Dⱼ → 2 ≤ (capsOn L Dⱼ).ncard :=
    fun Dⱼ h0 h1 => (ncard_pair hne).symm.le.trans (ncard_le_ncard
      (insert_subset ⟨hL₀, h0⟩ (singleton_subset_iff.2 ⟨hL₁, h1⟩)) (hcf Dⱼ))
  -- two merges on a side
  have red2 : ∀ (Y : Set (Fin 3 → ℝ)) (𝓕 : Set (Set (Fin 3 → ℝ))) (M : Finset (Set (Fin 3 → ℝ))),
      𝓕 ⊆ 𝓔 → IsWalledPieceInput K₀ ℓ p δ H a b U W R Y (insert D 𝓕) →
      IsWalledLevelData Y (insert D 𝓕) ℓ R M → M ⊆ N → E₀ ∈ 𝓕 → E₁ ∈ 𝓕 →
      ∃ 𝓔', IsWalledPieceInput K₀ ℓ p δ H a b U W R Y 𝓔' ∧ IsWalledLevelData Y 𝓔' ℓ R M ∧
        (levelsCaps 𝓔' ℓ R).ncard + 1 < (levelsCaps (insert D 𝓕) ℓ R).ncard := by
    intro Y 𝓕 M h𝓕 hIY hNY hMN h0 h1
    have hm : IsCapMerge ℓ H Y (insert D 𝓕) D E₀ :=
      h₀.isCapMerge hIY.caps (mem_insert _ _) (mem_insert_of_mem _ h0) (hDne E₀ hE₀)
    have hNm := hm.isWalledLevelData hℓ hNY fun C' hC' =>
      (hND C' (hMN hC')).mono_right inter_subset_left
    have hE₁m : E₁ ∈ mergeCaps (insert D 𝓕) D E₀ := by
      refine Or.inr ⟨mem_insert_of_mem _ h1, ?_⟩
      rintro (h | h)
      · exact hDne E₁ hE₁ h.symm
      · exact hne h.symm
    have hm' : IsCapMerge ℓ H Y (mergeCaps (insert D 𝓕) D E₀) (D ∪ E₀) E₁ :=
      h₀₁.isCapMerge (hm.isWalledCapFamily hℓ) (mem_insert _ _) hE₁m hD₀₁
    have hlt₁ := ncard_levelsCaps_mergeCaps_lt hIY.caps.finite hm.mem_left hm.mem_right hm.ne hr
      (union_subset hD hE₀l)
    have hlt₂ := ncard_levelsCaps_mergeCaps_lt (hm.isWalledCapFamily hℓ).finite hm'.mem_left
      hm'.mem_right hm'.ne hr (union_subset (union_subset hD hE₀l) hE₁l)
    exact ⟨_, (hIY.merge hℓ hm).merge hℓ hm', hm'.isWalledLevelData hℓ hNm fun C' hC' =>
      hN₀₁ C' (hMN hC'), by omega⟩
  have hF₁ : {E' | E' ∈ 𝓔 ∧ E' ⊆ D₁} ⊆ 𝓔 := sep_subset _ _
  have hF₂ : {E' | E' ∈ 𝓔 ∧ E' ⊆ D₂} ⊆ 𝓔 := sep_subset _ _
  have hM₁ : N.filter (fun C => C ⊆ D₁) ⊆ N := Finset.filter_subset _ _
  have hM₂ : N.filter (fun C => C ⊆ D₂) ⊆ N := Finset.filter_subset _ _
  have hb₁ := hbound D₁
  have hb₂ := hbound D₂
  -- the conclusion from reduced families on both sides
  have fin : ∀ 𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₁ ∪ D) 𝓔₁ →
      IsWalledLevelData (D₁ ∪ D) 𝓔₁ ℓ R (N.filter fun C => C ⊆ D₁) →
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₂ ∪ D) 𝓔₂ →
      IsWalledLevelData (D₂ ∪ D) 𝓔₂ ℓ R (N.filter fun C => C ⊆ D₂) →
      (levelsCaps 𝓔₁ ℓ R).ncard < L.ncard → (levelsCaps 𝓔₂ ℓ R).ncard < L.ncard →
      ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
        (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
        IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
        N₁ ⊆ N ∧ (levelsCaps 𝓔₁ ℓ R).ncard < L.ncard ∧
        IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
        N₂ ⊆ N ∧ (levelsCaps 𝓔₂ ℓ R).ncard < L.ncard ∧
        ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
          ∃ B, IsPLBallFilling 3 X B) :=
    fun 𝓔₁ 𝓔₂ hI₁' hN₁' hI₂' hN₂' hlt₁ hlt₂ =>
      ⟨_, _, 𝓔₁, 𝓔₂, _, _, hI₁', hN₁', hM₁, hlt₁, hI₂', hN₂', hM₂, hlt₂, hglue⟩
  rcases hcapside E₀ hE₀ with h0 | h0 <;> rcases hcapside E₁ hE₁ with h1 | h1
  · -- both on the first side
    obtain ⟨𝓔₁, hI₁', hN₁', hlt₁⟩ := red2 _ _ _ hF₁ hI₁ hN₁ hM₁ ⟨hE₀, h0⟩ ⟨hE₁, h1⟩
    have := hpos₂ D₁ h0 h1
    exact fin 𝓔₁ _ hI₁' hN₁' hI₂ hN₂ (by omega) (by omega)
  · -- `E₀` on the first side, `E₁` on the second: they meet off `D`
    obtain ⟨z, ⟨hz0, hz1⟩, hzD⟩ := hmeet
    exact (hzD (hCD (hII ▸ (⟨h0 hz0, h1 hz1⟩ : z ∈ D₁ ∩ D₂)))).elim
  · -- `E₀` on the second side, `E₁` on the first: likewise
    obtain ⟨z, ⟨hz0, hz1⟩, hzD⟩ := hmeet
    exact (hzD (hCD (hII ▸ (⟨h1 hz1, h0 hz0⟩ : z ∈ D₁ ∩ D₂)))).elim
  · -- both on the second side
    obtain ⟨𝓔₂, hI₂', hN₂', hlt₂⟩ := red2 _ _ _ hF₂ hI₂ hN₂ hM₂ ⟨hE₀, h0⟩ ⟨hE₁, h1⟩
    have := hpos₂ D₂ h0 h1
    exact fin _ 𝓔₂ hI₁ hN₁ hI₂' hN₂' (by omega) (by omega)

/-- **Hole meet data.** As `WalledHoleMergeData`, with the merge contact of `D` and `E₁` replaced by
a point of `E₀ ∩ E₁` off `D` (`exists_walled_holeMerge_step_of_meet`). -/
def WalledHoleMeetData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  ∃ r ∈ R, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ {x | ℓ x = r} ∧
    chartRim Ψ ⊆ X ∧ (∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ) ∧
    (∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ') ∧
    (∀ C ∈ N, Disjoint C D) ∧
    ∃ E₀ ∈ 𝓔, ∃ E₁ ∈ 𝓔, E₀ ≠ E₁ ∧ E₀ ∪ E₁ ⊆ {x | ℓ x = r} ∧ IsMergeContact D E₀ ∧
      (∃ z ∈ E₀ ∩ E₁, z ∉ D) ∧ IsMergeContact (D ∪ E₀) E₁ ∧ ∀ C ∈ N, Disjoint C ((D ∪ E₀) ∩ E₁)

/-- **Hole step data**: hole merge data or hole meet data. -/
def WalledHoleStepData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  WalledHoleMergeData ℓ R X 𝓔 N ∨ WalledHoleMeetData ℓ R X 𝓔 N

variable {N : Finset (Set (Fin 3 → ℝ))}

/-- **Hole meet data give a lexicographic reduction** (`exists_walled_holeMerge_step_of_meet`). -/
theorem WalledHoleMeetData.walledLexReduction (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (h : WalledHoleMeetData ℓ R X 𝓔 N) : WalledLexReduction K₀ ℓ p δ a b U W R X 𝓔 N := by
  intro ih
  obtain ⟨r, hr, D, Ψ, hD, hCX, hcap, hrim, hND, E₀, hE₀, E₁, hE₁, hne, hl, h₀, hmeet, h₀₁,
    hN₀₁⟩ := h
  obtain ⟨X₁, X₂, 𝓔₁, 𝓔₂, N₁, N₂, hI₁, hN₁, hs₁, hlt₁, hI₂, hN₂, hs₂, hlt₂, hglue⟩ :=
    exists_walled_holeMerge_step_of_meet hℓ hI hN hr Ψ hD hCX hcap hrim hND hE₀ hE₁ hne hl h₀
      hmeet h₀₁ hN₀₁
  have lex : ∀ N' : Finset (Set (Fin 3 → ℝ)), N' ⊆ N → ∀ 𝓔' : Set (Set (Fin 3 → ℝ)),
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard →
      N'.card < N.card ∨
        (N'.card = N.card ∧ (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard) :=
    fun N' hs 𝓔' hlt => by
      rcases (Finset.card_le_card hs).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hlt⟩
  exact hglue (ih _ _ _ _ hI₁ hN₁ (lex N₁ hs₁ 𝓔₁ hlt₁)) (ih _ _ _ _ hI₂ hN₂ (lex N₂ hs₂ 𝓔₂ hlt₂))

/-- Hole step data give a lexicographic reduction. -/
theorem WalledHoleStepData.walledLexReduction (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (h : WalledHoleStepData ℓ R X 𝓔 N) : WalledLexReduction K₀ ℓ p δ a b U W R X 𝓔 N :=
  h.elim (fun h => h.walledLexReduction hℓ hI hN) fun h => h.walledLexReduction hℓ hI hN

end Meet


/-! ### The inner induction with general reductions for pieces without curves -/

section Lex

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **The steps for pieces without curves, with general reductions.** As `WalledNoCurveStepAt`,
with hole merge data replaced by any lexicographic reduction (for pieces without curves: to pieces
without curves and fewer caps at the levels of `R`). -/
def WalledNoCurveLexStepAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    (∃ r ∈ R, ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 ∅ ∨
      WalledLexReduction K₀ ℓ p δ a b U W R X 𝓔 ∅

/-- The steps for pieces without curves give the general ones
(`WalledHoleMergeData.walledLexReduction`). -/
theorem WalledNoCurveStepAt.walledNoCurveLexStepAt (hℓ : ℓ ≠ 0)
    (h : WalledNoCurveStepAt K₀ ℓ p δ U W R) : WalledNoCurveLexStepAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI hN hc => (h H a b X 𝓔 hI hN hc).imp_right
    (Or.imp_right fun h => h.walledLexReduction hℓ hI hN)

/-- **The inner induction for walled pieces without curves, with general reductions.** As
`exists_isPLBallFilling_of_walled_noCurve_steps`, from `WalledNoCurveLexStepAt`. -/
theorem exists_isPLBallFilling_of_walled_noCurve_lexSteps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hnc : WalledNoCurveLexStepAt K₀ ℓ p δ U W R) (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R)
    {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅) :
    ∃ B, IsPLBallFilling 3 X B := by
  suffices key : ∀ m, ∀ H' X' 𝓔', (levelsCaps 𝓔' ℓ R).ncard = m →
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R ∅ →
      ∃ B, IsPLBallFilling 3 X' B from key _ H X 𝓔 rfl hI hN
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro H' X' 𝓔' hm hI' hN'
  have ihl : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      N''.card < (∅ : Finset (Set (Fin 3 → ℝ))).card ∨
        (N''.card = (∅ : Finset (Set (Fin 3 → ℝ))).card ∧
          (levelsCaps 𝓔'' ℓ R).ncard < (levelsCaps 𝓔' ℓ R).ncard) →
      ∃ B', IsPLBallFilling 3 X'' B' := by
    rintro H'' X'' 𝓔'' N'' hI'' hN'' (h | ⟨h, hlt⟩)
    · simp at h
    · rw [Finset.card_empty, Finset.card_eq_zero] at h
      subst h
      exact ihm _ (hm ▸ hlt) H'' X'' 𝓔'' rfl hI'' hN''
  by_cases hc : ∀ r ∈ R, IsPreconnected (X' \ ⋃₀ {E | E ∈ 𝓔' ∧ E ⊆ {x | ℓ x = r}})
  · exact hbase H' a b X' 𝓔' hI' hN' hc (hN'.localize hc)
  push Not at hc
  rcases hnc H' a b X' 𝓔' hI' hN' hc with hmove | hmerge | hhm
  · -- the flat move of a one-sided cap
    obtain ⟨E, hE, r, hr, hEl, ℓ', hℓ', hside, K, hKf, hXK, η, hη, hKv, hKl⟩ := hmove
    obtain ⟨r', X'', 𝓔'', N'', -, -, -, -, hI'', hN'', hsub, hlt, hglue⟩ :=
      exists_walled_flatMove_of_side hℓ hK₀f hI' hN' hE hr hEl hℓ' hside hKf hXK hη hKv hKl
    rw [Finset.subset_empty] at hsub
    subst hsub
    exact hglue (ihl _ _ _ _ hI'' hN'' (Or.inr ⟨rfl, hlt⟩))
  · -- merging two caps along an arc
    obtain ⟨E₁, E₂, r, hr, hl, hmg, hd⟩ := hmerge
    exact ihl _ _ _ _ (hI'.merge hℓ hmg) (hmg.isWalledLevelData hℓ hN' hd)
      (Or.inr ⟨rfl, ncard_levelsCaps_mergeCaps_lt hI'.caps.finite hmg.mem_left hmg.mem_right
        hmg.ne hr hl⟩)
  · -- a reduction to pieces with fewer caps at the levels of `R`
    exact hhm ihl

/-- **`WalledBlockedAt` with general reductions for pieces without curves.** As
`walledBlockedAt_of_holeMerge_steps`, from `WalledNoCurveLexStepAt`. -/
theorem walledBlockedAt_of_lex_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hstep : WalledCurveStepAt K₀ ℓ p δ U W R) (hnc : WalledNoCurveLexStepAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) : WalledBlockedAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 N hI hN _ ih
  rcases N.eq_empty_or_nonempty with rfl | hNne
  · exact exists_isPLBallFilling_of_walled_noCurve_lexSteps hℓ hK₀f hnc hbase hI hN
  suffices key : ∀ m, ∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))), N'.card = N.card →
      (levelsCaps 𝓔' ℓ R).ncard = m → IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' →
      IsWalledLevelData X' 𝓔' ℓ R N' → ∃ B, IsPLBallFilling 3 X' B from
    key _ H X 𝓔 N rfl rfl hI hN
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro H' X' 𝓔' N' hcard hm hI' hN'
  have ihc : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      N''.card < N'.card → ∃ B', IsPLBallFilling 3 X'' B' :=
    fun H'' X'' 𝓔'' N'' hI'' hN'' hlt => ih H'' X'' 𝓔'' N'' hI'' hN'' (hcard ▸ hlt)
  have ihl : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      N''.card < N'.card ∨
        (N''.card = N'.card ∧ (levelsCaps 𝓔'' ℓ R).ncard < (levelsCaps 𝓔' ℓ R).ncard) →
      ∃ B', IsPLBallFilling 3 X'' B' := by
    rintro H'' X'' 𝓔'' N'' hI'' hN'' (hlt | ⟨heq, hlt⟩)
    · exact ihc H'' X'' 𝓔'' N'' hI'' hN'' hlt
    · exact ihm _ (hm ▸ hlt) H'' X'' 𝓔'' N'' (heq.trans hcard) rfl hI'' hN''
  by_cases hfree : ∃ C ∈ N', ∃ r ∈ R, ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} ∧ chartRim Ψ = C ∧ E ∩ X' = C
  · obtain ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩ := hfree
    obtain ⟨X₁, X₂, 𝓔₁, 𝓔₂, N₁, N₂, hI₁, hN₁, hI₂, hN₂, hlt₁, hlt₂, hglue⟩ :=
      exists_walled_free_step hℓ hI' hN' hC hr Ψ hE hrim hEX
    exact hglue (ihc _ _ _ _ hI₁ hN₁ hlt₁) (ihc _ _ _ _ hI₂ hN₂ hlt₂)
  have hN'ne : N'.Nonempty := Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 hNne)
  have hblk : ∀ C ∈ N', ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X' ≠ C :=
    fun C hC r hr E Ψ hE hrim hEX => hfree ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩
  rcases hstep H' a b X' 𝓔' N' hI' hN' hN'ne hblk with hreg | hmove | hmerge | hlex
  · -- rerouting around the regions of an innermost disk
    obtain ⟨C₀, hC₀, r, hr, D, ΨD, hD, hrimD, hinn, hND, 𝓡, h𝓡f, h𝓡U, h𝓡d, h𝓡rim, h𝓡pw,
      hcap, hfd⟩ := hreg
    exact exists_isPLBallFilling_of_innermost_regions hℓ hI' hN' hC₀ hr ΨD hD hrimD hinn hND
      h𝓡f h𝓡U h𝓡d h𝓡rim h𝓡pw hcap hfd ihc
  · -- the flat move of a one-sided cap
    obtain ⟨E, hE, r, hr, hEl, ℓ', hℓ', hside, K, hKf, hXK, η, hη, hKv, hKl⟩ := hmove
    obtain ⟨r', X'', 𝓔'', N'', -, -, -, -, hI'', hN'', hsub, hlt, hglue⟩ :=
      exists_walled_flatMove_of_side hℓ hK₀f hI' hN' hE hr hEl hℓ' hside hKf hXK hη hKv hKl
    refine hglue (ihl _ _ _ _ hI'' hN'' ?_)
    rcases (Finset.card_le_card hsub).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hlt⟩
  · -- merging two caps along an arc
    obtain ⟨E₁, E₂, r, hr, hl, hmg, hd⟩ := hmerge
    exact ihl _ _ _ _ (hI'.merge hℓ hmg) (hmg.isWalledLevelData hℓ hN' hd)
      (Or.inr ⟨rfl, ncard_levelsCaps_mergeCaps_lt hI'.caps.finite hmg.mem_left hmg.mem_right
        hmg.ne hr hl⟩)
  · exact hlex ihl

end Lex


/-! ### The case analysis at an innermost disk -/

section Innermost

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}

/-- **Isolated cap data**: a cap at a level `r ∈ R` missing the other caps at `r` and the curves,
with a complex `K` as in `exists_walled_flatMove_of_side`. Unlike `WalledFlatMoveData`, the side is
not asked for: it follows (`IsWalledLevelData.exists_side_of_isolated`). -/
def WalledIsolatedCapData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  ∃ E ∈ 𝓔, ∃ r ∈ R, E ⊆ {x | ℓ x = r} ∧
    (∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') ∧ (∀ C ∈ N, Disjoint C E) ∧
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧ X ⊆ K.space ∪ ⋃₀ 𝓔 ∧
      ∃ η : ℝ, 0 < η ∧ (∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E) ∧
        ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x

/-- Isolated cap data give flat move data (`walledFlatMoveData_of_isolated`). -/
theorem WalledIsolatedCapData.walledFlatMoveData
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (h : WalledIsolatedCapData ℓ R X 𝓔 N) : WalledFlatMoveData ℓ R X 𝓔 := by
  obtain ⟨E, hE, r, hr, hEl, hiso, hisoN, K, hKf, hXK, η, hη, hKv, hKl⟩ := h
  exact walledFlatMoveData_of_isolated hI hN hE hr hEl hiso hisoN hKf hXK hη hKv hKl

/-- **A blocked innermost disk contains a cap.** Let `D₀` be a planar disk at a level `r` with rim
a curve `C₀` of the level data, whose points in `X` off `C₀` lie in caps at `r` inside `D₀`. If
`D₀` meets `X` in more than `C₀` (the curve is blocked), some cap at `r` lies in `D₀`. -/
theorem IsWalledLevelData.exists_cap_of_innermost (hN : IsWalledLevelData X 𝓔 ℓ R N)
    {C₀ : Set (Fin 3 → ℝ)} (hC₀ : C₀ ∈ N) {r : ℝ} {D₀ : Set (Fin 3 → ℝ)}
    (Ψ₀ : PLHomeo D₀ (closedDisk 2)) (hrim : chartRim Ψ₀ = C₀)
    (hinn : ∀ x ∈ D₀ ∩ X, x ∉ C₀ → ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ x ∈ E ∧ E ⊆ D₀)
    (hblk : D₀ ∩ X ≠ C₀) : ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ E ⊆ D₀ := by
  have hC₀D : C₀ ⊆ D₀ ∩ X := fun z hz =>
    ⟨chartRim_subset Ψ₀ (hrim ▸ hz), hN.subset C₀ hC₀ hz⟩
  obtain ⟨x, hx, hxC⟩ : ∃ x ∈ D₀ ∩ X, x ∉ C₀ := by
    by_contra hcon
    push Not at hcon
    exact hblk (Subset.antisymm hcon hC₀D)
  obtain ⟨E, hE, hEl, -, hED⟩ := hinn x hx hxC
  exact ⟨E, hE, hEl, hED⟩

/-- **The cases inside an innermost disk** (W3 brief §46c, finding 2, cases (b)–(d)). A curve
`C₀ ∈ N` at a level `r ∈ R` bounds a planar disk `D₀` that the other curves miss, and inside `D₀`,
away from `C₀`, there is
* (b) an isolated cap, missing `C₀` and the other caps at `r`, with a complex for its flat move;
* (c) two caps merging along an arc that misses `C₀`; or
* (d) a hole disk of a cluster of caps, missing `C₀`, with two caps `E₀`, `E₁` for the merges
  (`E₁` in `D₀`), the second contact being a merge contact or a point of `E₀ ∩ E₁` off the hole. -/
def WalledInnermostCaseData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  ∃ C₀ ∈ N, ∃ r ∈ R, ∃ (D₀ : Set (Fin 3 → ℝ)) (Ψ₀ : PLHomeo D₀ (closedDisk 2)),
    D₀ ⊆ {x | ℓ x = r} ∧ chartRim Ψ₀ = C₀ ∧ (∀ C ∈ N, C ≠ C₀ → Disjoint C D₀) ∧
    ((∃ E ∈ 𝓔, E ⊆ D₀ ∧ Disjoint C₀ E ∧
        (∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') ∧
        ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧ X ⊆ K.space ∪ ⋃₀ 𝓔 ∧
          ∃ η : ℝ, 0 < η ∧ (∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E) ∧
            ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x) ∨
      (∃ E₁ E₂ : Set (Fin 3 → ℝ), E₁ ∪ E₂ ⊆ D₀ ∧ IsCapMerge ℓ H X 𝓔 E₁ E₂ ∧
        Disjoint C₀ (E₁ ∩ E₂)) ∨
      ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ D₀ ∧ Disjoint C₀ D ∧
        chartRim Ψ ⊆ X ∧ (∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ) ∧
        (∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ') ∧
        ∃ E₀ ∈ 𝓔, ∃ E₁ ∈ 𝓔, E₀ ≠ E₁ ∧ E₀ ∪ E₁ ⊆ {x | ℓ x = r} ∧ E₁ ⊆ D₀ ∧
          IsMergeContact D E₀ ∧ (IsMergeContact D E₁ ∨ ∃ z ∈ E₀ ∩ E₁, z ∉ D) ∧
          IsMergeContact (D ∪ E₀) E₁ ∧ Disjoint C₀ ((D ∪ E₀) ∩ E₁))

/-- **The cases inside an innermost disk give the steps**: (b) flat move data (the side comes
from `IsWalledLevelData.exists_side_of_isolated`), (c) merge data, (d) hole merge or hole meet data,
hence a lexicographic reduction. The only point is that every curve misses the sets involved: `C₀`
by hypothesis, the other curves because they miss `D₀`. -/
theorem WalledInnermostCaseData.steps (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (h : WalledInnermostCaseData ℓ H R X 𝓔 N) :
    WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 N ∨
      WalledLexReduction K₀ ℓ p δ a b U W R X 𝓔 N := by
  obtain ⟨C₀, -, r, hr, D₀, Ψ₀, hD₀, -, hND, hcase⟩ := h
  have hmiss : ∀ T ⊆ D₀, Disjoint C₀ T → ∀ C ∈ N, Disjoint C T := fun T hT h₀ C hC => by
    by_cases hC₀ : C = C₀
    · exact hC₀ ▸ h₀
    · exact (hND C hC hC₀).mono_right hT
  rcases hcase with ⟨E, hE, hED, hC₀E, hiso, K, hKf, hXK, η, hη, hKv, hKl⟩ |
    ⟨E₁, E₂, hED, hm, hC₀m⟩ |
    ⟨D, Ψ, hDD, hC₀D, hCX, hcap, hrim, E₀, hE₀, E₁, hE₁, hne, hl, hE₁D, h₀, h₁, h₀₁, hC₀₁⟩
  · exact Or.inl (walledFlatMoveData_of_isolated hI hN hE hr (hED.trans hD₀) hiso
      (hmiss E hED hC₀E) hKf hXK hη hKv hKl)
  · exact Or.inr (Or.inl ⟨E₁, E₂, r, hr, hED.trans hD₀, hm,
      hmiss _ (inter_subset_left.trans (subset_union_left.trans hED)) hC₀m⟩)
  · have hND' := hmiss D hDD hC₀D
    have hN₀₁ := hmiss _ (inter_subset_right.trans hE₁D) hC₀₁
    refine Or.inr (Or.inr ?_)
    rcases h₁ with h₁ | hmeet
    · exact WalledHoleMergeData.walledLexReduction hℓ hI hN ⟨r, hr, D, Ψ, hDD.trans hD₀, hCX,
        hcap, hrim, hND', E₀, hE₀, E₁, hE₁, hne, hl, h₀, h₁, h₀₁, hN₀₁⟩
    · exact WalledHoleMeetData.walledLexReduction hℓ hI hN ⟨r, hr, D, Ψ, hDD.trans hD₀, hCX,
        hcap, hrim, hND', E₀, hE₀, E₁, hE₁, hne, hl, h₀, hmeet, h₀₁, hN₀₁⟩

/-- **The steps for blocked walled pieces with curves, by the case analysis at an innermost disk**
(from the entry). Every blocked walled piece with curves has region data of an innermost curve
(case (a)) or one of the cases (b)–(d) inside an innermost disk. -/
def WalledInnermostStepAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → N.Nonempty →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    WalledRegionData ℓ R X 𝓔 N ∨ WalledInnermostCaseData ℓ H R X 𝓔 N

/-- The case analysis at innermost disks gives the steps of `WalledCurveStepAt`. -/
theorem WalledInnermostStepAt.walledCurveStepAt (hℓ : ℓ ≠ 0)
    (h : WalledInnermostStepAt K₀ ℓ p δ U W R) : WalledCurveStepAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 N hI hN hne hblk =>
    (h H a b X 𝓔 N hI hN hne hblk).imp_right fun h => h.steps hℓ hI hN

/-- **The cases for pieces without curves** (from the entry): every walled piece with level data
`∅` that some level of `R` disconnects off its caps has an isolated cap with a complex for its flat
move, merge data, or hole step data. -/
def WalledNoCurveCaseAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    (∃ r ∈ R, ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    WalledIsolatedCapData ℓ R X 𝓔 ∅ ∨ WalledMergeData ℓ H R X 𝓔 ∅ ∨ WalledHoleStepData ℓ R X 𝓔 ∅

/-- The cases for pieces without curves give the general steps. -/
theorem WalledNoCurveCaseAt.walledNoCurveLexStepAt (hℓ : ℓ ≠ 0)
    (h : WalledNoCurveCaseAt K₀ ℓ p δ U W R) : WalledNoCurveLexStepAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI hN hc => (h H a b X 𝓔 hI hN hc).imp (fun h => h.walledFlatMoveData hI hN)
    (Or.imp_right fun h => h.walledLexReduction hℓ hI hN)

/-- **`WalledBlockedAt` from the case analyses** (`walledBlockedAt_of_lex_steps`). -/
theorem walledBlockedAt_of_innermost_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hstep : WalledInnermostStepAt K₀ ℓ p δ U W R) (hnc : WalledNoCurveCaseAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) : WalledBlockedAt K₀ ℓ p δ U W R :=
  walledBlockedAt_of_lex_steps hℓ hK₀f (hstep.walledCurveStepAt hℓ)
    (hnc.walledNoCurveLexStepAt hℓ) hbase

/-- **Every walled piece bounds a ball, given the case analyses** and the localized base pieces
(`walledBlockedAt_of_innermost_steps` and `exists_isPLBallFilling_of_walled`). -/
theorem exists_isPLBallFilling_of_walled_innermost_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hstep : WalledInnermostStepAt K₀ ℓ p δ U W R) (hnc : WalledNoCurveCaseAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N) :
    ∃ B, IsPLBallFilling 3 X B :=
  exists_isPLBallFilling_of_walled hℓ (walledBlockedAt_of_innermost_steps hℓ hK₀f hstep hnc
    hbase) hI hN

end Innermost

end FCT.Geometry
