module

public import FCT.Alexander.WalledMergeChain
public import FCT.Alexander.BoxTop
public import FCT.Alexander.SphereCut

/-!
# Localizing walled pieces without curves between two levels

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the base
pieces of the walled induction of the nested petals (`FCT.Alexander.PetalWalled`, W3 brief §44c,
finding 2). A walled piece without curves meets each level `r ∈ R` only in its caps at `r`. If the
complement of those caps in the piece is connected, the piece lies on one side of the level, so a
piece for which this holds at every level of `R` lies between two consecutive levels of `R` (or
beyond all of them). This is the input the closed-slab theorems need
(`IsWalledPieceInput.exists_isPLBallFilling_of_transverse`).

* **Janiszewski with base points** (`mem_connectedComponentIn_compl_union`): Tau Ceti's
  `TauCeti.janiszewski` moved to `Fin 2 → ℝ` by `planeEquiv`.
* **A compact set inside the open square** (`isPreconnected_ball_sdiff`): if a compact `S` lies in
  the open unit square and does not separate the plane, then it does not separate the open square.
  Two points of the square and `S` lie inside a smaller square, whose boundary `T` does not
  separate them; Janiszewski for `S` and `T` gives a connected set off `S ∪ T` through both, and it
  stays inside `T`.
* **Disjoint compact sets** (`isPreconnected_compl_sUnion`): finitely many pairwise disjoint
  compact sets, none separating the plane, do not separate it together.
* **Planar disks read in a chart** (`PLHomeo.isPLBallFilling_imageSet`): a PL disk inside the
  domain of a planar chart is carried onto a planar filling of the image of its rim.
* **The complement of a disk of a PL sphere** (`PLHomeo.exists_complement_disk`): it is a PL disk
  with the same rim (the cube boundary case `exists_complement_disk`, transported).
* **The sphere form of Janiszewski's theorem** (`PLHomeo.isPreconnected_sdiff_sUnion`): a PL
  2-sphere minus finitely many pairwise disjoint PL disks is preconnected. The complement of one
  disk is a disk; its chart carries the other disks into the open square, where the planar
  statements apply.
* **Localization** (`IsWalledLevelData.subset_or_subset_of_isPreconnected`,
  `IsWalledLevelData.subset_or_subset_of_pairwiseDisjoint`, `IsWalledLevelData.localize`): a walled
  piece without curves lies on one side of every level `r ∈ R` at which the piece minus its caps is
  preconnected (in particular, at which its caps are pairwise disjoint); if this holds at every
  level of `R`, the piece lies below all levels, above all levels, or between two levels `r₁, r₂`
  of `R` with no level of `R` strictly between them.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Metric

namespace FCT.Geometry

/-! ### Planar complements -/

section Planar

/-- **Janiszewski's theorem with base points, in `ℝ²`.** If two compact sets have preconnected
intersection and neither separates `a` from `b`, their union does not separate them. -/
theorem mem_connectedComponentIn_compl_union {S T : Set (Fin 2 → ℝ)} (hS : IsCompact S)
    (hT : IsCompact T) (hST : IsPreconnected (S ∩ T)) {a b : Fin 2 → ℝ} (ha : a ∉ S ∪ T)
    (hSab : b ∈ connectedComponentIn Sᶜ a) (hTab : b ∈ connectedComponentIn Tᶜ a) :
    b ∈ connectedComponentIn (S ∪ T)ᶜ a := by
  let e := planeEquiv.toHomeomorph
  have key : ∀ V : Set (Fin 2 → ℝ), a ∉ V →
      (b ∈ connectedComponentIn Vᶜ a ↔ e b ∈ connectedComponentIn (e '' V)ᶜ (e a)) := by
    intro V haV
    rw [← e.image_compl, ← e.image_connectedComponentIn (show a ∈ Vᶜ from haV),
      e.injective.mem_set_image]
  rw [key _ ha]
  rw [key _ fun h => ha (Or.inl h)] at hSab
  rw [key _ fun h => ha (Or.inr h)] at hTab
  rw [image_union]
  have hS' := hS.image e.continuous
  have hT' := hT.image e.continuous
  refine janiszewski hS'.isClosed hT'.isClosed hS'.isBounded hT'.isBounded ?_ hSab hTab
  rw [← image_inter e.injective]
  exact hST.image _ e.continuous.continuousOn

/-- **A compact set inside the open unit square that does not separate the plane does not
separate the open square.** -/
theorem isPreconnected_ball_sdiff {S : Set (Fin 2 → ℝ)} (hS : IsCompact S)
    (hSc : IsPreconnected Sᶜ) (hSU : S ⊆ ball 0 1) :
    IsPreconnected (ball (0 : Fin 2 → ℝ) 1 \ S) := by
  -- a bound `m < 1` for the norms on `S`
  obtain ⟨m, hm1, hSm⟩ : ∃ m < (1 : ℝ), ∀ x ∈ S, ‖x‖ ≤ m := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, zero_lt_one, fun x hx => hx.elim⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x₀‖, mem_ball_zero_iff.1 (hSU hx₀), fun x hx => hmax hx⟩
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have ha1 := mem_ball_zero_iff.1 ha.1
  have hb1 := mem_ball_zero_iff.1 hb.1
  set ρ : ℝ := (max (max ‖a‖ ‖b‖) m + 1) / 2 with hρ
  have h1 := le_max_left (max ‖a‖ ‖b‖) m
  have h2 := le_max_right (max ‖a‖ ‖b‖) m
  have h3 := le_max_left ‖a‖ ‖b‖
  have h4 := le_max_right ‖a‖ ‖b‖
  have hmax1 : max (max ‖a‖ ‖b‖) m < 1 := max_lt (max_lt ha1 hb1) hm1
  have haρ : ‖a‖ < ρ := by rw [hρ]; linarith
  have hbρ : ‖b‖ < ρ := by rw [hρ]; linarith
  have hmρ : m < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  set T : Set (Fin 2 → ℝ) := sphere 0 ρ with hT
  have hST : S ∩ T = ∅ := eq_empty_of_forall_notMem fun x ⟨hxS, hxT⟩ => by
    have := mem_sphere_zero_iff_norm.1 hxT
    linarith [hSm x hxS]
  have hballT : ball (0 : Fin 2 → ℝ) ρ ⊆ Tᶜ := fun x hx hxT => by
    have := mem_sphere_zero_iff_norm.1 hxT
    have := mem_ball_zero_iff.1 hx
    linarith
  have haST : a ∉ S ∪ T := by
    rintro (h | h)
    · exact ha.2 h
    · exact hballT (mem_ball_zero_iff.2 haρ) h
  have hab := mem_connectedComponentIn_compl_union hS (isCompact_sphere 0 ρ)
    (hST ▸ isPreconnected_empty) haST
    (hSc.subset_connectedComponentIn (show a ∈ Sᶜ from ha.2) subset_rfl hb.2)
    ((convex_ball (0 : Fin 2 → ℝ) ρ).isPreconnected.subset_connectedComponentIn
      (mem_ball_zero_iff.2 haρ) hballT (mem_ball_zero_iff.2 hbρ))
  set C := connectedComponentIn (S ∪ T)ᶜ a
  have haC : a ∈ C := mem_connectedComponentIn (show a ∈ (S ∪ T)ᶜ from haST)
  have hCsub : C ⊆ (S ∪ T)ᶜ := connectedComponentIn_subset _ _
  have hCρ : C ⊆ ball 0 ρ := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (v := {x : Fin 2 → ℝ | ρ < ‖x‖}) isOpen_ball
      (isOpen_lt continuous_const continuous_norm) ?_ (fun x hx => ?_) ⟨a, haC,
        mem_ball_zero_iff.2 haρ⟩
    · refine Set.disjoint_left.2 fun x hx hx' => ?_
      have := mem_ball_zero_iff.1 hx
      have : ρ < ‖x‖ := hx'
      linarith
    · have hxT : x ∉ T := fun h => hCsub hx (Or.inr h)
      rcases lt_or_gt_of_ne (fun h : ‖x‖ = ρ => hxT (mem_sphere_zero_iff_norm.2 h)) with h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact Or.inr h
  refine ⟨C, fun x hx => ⟨?_, fun h => hCsub hx (Or.inl h)⟩, haC, hab,
    isPreconnected_connectedComponentIn⟩
  have := mem_ball_zero_iff.1 (hCρ hx)
  exact mem_ball_zero_iff.2 (by linarith)

/-- **Finitely many pairwise disjoint compact sets of the plane, none separating it, do not
separate it together.** -/
theorem isPreconnected_compl_sUnion {𝓕 : Set (Set (Fin 2 → ℝ))} (hf : 𝓕.Finite)
    (hc : ∀ F ∈ 𝓕, IsCompact F) (hcc : ∀ F ∈ 𝓕, IsPreconnected Fᶜ)
    (hd : 𝓕.PairwiseDisjoint id) : IsPreconnected (⋃₀ 𝓕)ᶜ := by
  induction 𝓕, hf using Set.Finite.induction_on with
  | empty => simpa using isPreconnected_univ
  | @insert F 𝓕 hF h𝓕 ih =>
    rw [sUnion_insert]
    have hc' : ∀ G ∈ 𝓕, IsCompact G := fun G hG => hc G (mem_insert_of_mem _ hG)
    refine isPreconnected_compl_union (hc F (mem_insert _ _)) (h𝓕.isCompact_sUnion hc') ?_
      (hcc F (mem_insert _ _))
      (ih hc' (fun G hG => hcc G (mem_insert_of_mem _ hG)) (hd.subset (subset_insert _ _)))
    have h0 : F ∩ ⋃₀ 𝓕 = ∅ := eq_empty_of_forall_notMem fun x ⟨hxF, hx⟩ => by
      obtain ⟨G, hG, hxG⟩ := mem_sUnion.1 hx
      have hne : F ≠ G := fun h => hF (h ▸ hG)
      exact Set.disjoint_left.1 (hd (mem_insert _ _) (mem_insert_of_mem _ hG) hne) hxF hxG
    rw [h0]
    exact isPreconnected_empty

end Planar

/-! ### Disks of PL spheres -/

section Sphere

/-- **A PL disk inside the domain of a planar chart** is carried onto a planar filling of the
image of its rim. -/
theorem PLHomeo.isPLBallFilling_imageSet {Y : Set (Fin 3 → ℝ)} {Z : Set (Fin 2 → ℝ)}
    (P : PLHomeo Y Z) {E : Set (Fin 3 → ℝ)} (hE : E ⊆ Y) (Ψ : PLHomeo E (closedDisk 2)) :
    IsPLBallFilling 2 (P.imageSet (chartRim Ψ)) (P.imageSet E) := by
  refine isPLBallFilling_iff.2 ⟨P.imageSet_mono (chartRim_subset _), P.transport hE Ψ, fun y => ?_⟩
  obtain ⟨y, hyT, hyD⟩ := y
  rw [PLHomeo.transport_apply]
  exact ⟨fun hy => ⟨hyT, hyD, hy⟩, fun ⟨_, _, hy⟩ => hy⟩

/-- **The complement of a PL disk of a PL sphere is a PL disk with the same rim.** -/
theorem PLHomeo.exists_complement_disk {X E : Set (Fin 3 → ℝ)} (R : PLHomeo X (diskBoundary 3))
    (e : PLHomeo E (closedDisk 2)) (hE : E ⊆ X) :
    ∃ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)),
      chartRim d = chartRim e ∧ E ∪ D = X ∧ E ∩ D = chartRim e := by
  obtain ⟨D', d', h₁, h₂, h₃⟩ :=
    FCT.Geometry.exists_complement_disk (R.transport hE e) (R.imageSet_subset E)
  have hD' : D' ⊆ diskBoundary 3 := h₂ ▸ subset_union_right
  have hrim : R.symm.imageSet (chartRim (R.transport hE e)) = chartRim e := by
    rw [chartRim_transport, R.symm_imageSet_imageSet ((chartRim_subset e).trans hE)]
  have hEE : R.symm.imageSet (R.imageSet E) = E := R.symm_imageSet_imageSet hE
  refine ⟨_, R.symm.transport hD' d', ?_, ?_, ?_⟩
  · rw [chartRim_transport, h₁, hrim]
  · rw [← hEE, ← PLHomeo.imageSet_union, h₂, R.symm.imageSet_self]
  · calc E ∩ R.symm.imageSet D' = R.symm.imageSet (R.imageSet E) ∩ R.symm.imageSet D' := by
          rw [hEE]
      _ = chartRim e := by rw [← PLHomeo.imageSet_inter, h₃, hrim]

theorem mem_ball_of_mem_closedDisk_of_notMem {y : Fin 2 → ℝ} (hy : y ∈ closedDisk 2)
    (hb : y ∉ diskBoundary 2) : y ∈ ball (0 : Fin 2 → ℝ) 1 := by
  have h1 := mem_closedBall_zero_iff.1 hy
  exact mem_ball_zero_iff.2 (lt_of_le_of_ne h1 fun h => hb (mem_sphere_zero_iff_norm.2 h))

/-- **The sphere form of Janiszewski's theorem**: a PL 2-sphere minus finitely many pairwise
disjoint PL disks is preconnected. -/
theorem PLHomeo.isPreconnected_sdiff_sUnion {X : Set (Fin 3 → ℝ)} (R : PLHomeo X (diskBoundary 3))
    {𝓕 : Set (Set (Fin 3 → ℝ))} (hf : 𝓕.Finite) (hsub : ∀ E ∈ 𝓕, E ⊆ X)
    (hdisk : ∀ E ∈ 𝓕, Nonempty (PLHomeo E (closedDisk 2))) (hd : 𝓕.PairwiseDisjoint id) :
    IsPreconnected (X \ ⋃₀ 𝓕) := by
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨E₀, hE₀⟩
  · simpa using R.isPreconnected_of_diskBoundary_three
  obtain ⟨e₀⟩ := hdisk E₀ hE₀
  obtain ⟨D, d, hrim, hU, hI⟩ := R.exists_complement_disk e₀ (hsub E₀ hE₀)
  -- the other disks lie in `D`, off its rim
  have hoff : ∀ E ∈ 𝓕, E ≠ E₀ → ∀ x ∈ E, x ∈ D ∧ x ∉ E₀ := fun E hE hne x hx => by
    have hx0 : x ∉ E₀ := fun h => Set.disjoint_left.1 (hd hE hE₀ hne) hx h
    have hxX := hsub E hE hx
    rw [← hU] at hxX
    exact ⟨hxX.resolve_left hx0, hx0⟩
  have hrimE₀ : chartRim d ⊆ E₀ := hrim ▸ chartRim_subset e₀
  set 𝓖 := 𝓕 \ {E₀}
  set 𝓕' : Set (Set (Fin 2 → ℝ)) := (fun E => d.imageSet E) '' 𝓖
  have hmem𝓖 : ∀ E ∈ 𝓖, E ∈ 𝓕 ∧ E ≠ E₀ := fun E hE => ⟨hE.1, hE.2⟩
  have hfill : ∀ E ∈ 𝓖, ∃ C, IsPLBallFilling 2 C (d.imageSet E) := fun E hE => by
    obtain ⟨hE𝓕, hne⟩ := hmem𝓖 E hE
    obtain ⟨Ψ⟩ := hdisk E hE𝓕
    exact ⟨_, d.isPLBallFilling_imageSet (fun x hx => (hoff E hE𝓕 hne x hx).1) Ψ⟩
  have hball : ∀ E ∈ 𝓖, d.imageSet E ⊆ ball 0 1 := fun E hE y ⟨hy, hyE⟩ => by
    obtain ⟨hE𝓕, hne⟩ := hmem𝓖 E hE
    refine mem_ball_of_mem_closedDisk_of_notMem hy fun hb => ?_
    have hr : ((d.homeo.symm ⟨y, hy⟩ : D) : Fin 3 → ℝ) ∈ chartRim d := by
      rw [mem_chartRim_iff, Homeomorph.apply_symm_apply]
      exact hb
    exact (hoff E hE𝓕 hne _ hyE).2 (hrimE₀ hr)
  have hc' : ∀ F ∈ 𝓕', IsCompact F := by
    rintro F ⟨E, hE, rfl⟩
    obtain ⟨C, hC⟩ := hfill E hE
    exact hC.isCompact
  have hS : IsCompact (⋃₀ 𝓕') := (hf.sdiff.image _).isCompact_sUnion hc'
  have hSc : IsPreconnected (⋃₀ 𝓕')ᶜ := by
    refine isPreconnected_compl_sUnion (hf.sdiff.image _) hc' ?_ ?_
    · rintro F ⟨E, hE, rfl⟩
      obtain ⟨C, hC⟩ := hfill E hE
      exact hC.isPreconnected_compl
    · rintro F ⟨E, hE, rfl⟩ F' ⟨E', hE', rfl⟩ hne
      have hEE' : E ≠ E' := fun h => hne (h ▸ rfl)
      refine Set.disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨_, h₁⟩ := hy
      obtain ⟨_, h₂⟩ := hy'
      exact Set.disjoint_left.1 (hd (hmem𝓖 E hE).1 (hmem𝓖 E' hE').1 hEE') h₁ h₂
  have hSU : ⋃₀ 𝓕' ⊆ ball 0 1 := by
    rintro y ⟨F, ⟨E, hE, rfl⟩, hy⟩
    exact hball E hE hy
  have hA := isPreconnected_ball_sdiff hS hSc hSU
  have hAsub : ball (0 : Fin 2 → ℝ) 1 \ ⋃₀ 𝓕' ⊆ closedDisk 2 :=
    sdiff_subset.trans ball_subset_closedBall
  have hpre := (d.symm.restrictImage hAsub).isPreconnected_of_isPreconnected hA
  -- the complement is the preimage of the open square minus the other disks
  convert hpre using 1
  ext x
  constructor
  · rintro ⟨hxX, hx⟩
    have hx0 : x ∉ E₀ := fun h => hx ⟨E₀, hE₀, h⟩
    rw [← hU] at hxX
    have hxD := hxX.resolve_left hx0
    refine ⟨hxD, ?_, ?_⟩
    · refine mem_ball_of_mem_closedDisk_of_notMem (d.homeo ⟨x, hxD⟩).2 fun hb => hx0 (hrimE₀ ?_)
      exact (mem_chartRim_iff d ⟨x, hxD⟩).2 hb
    · rintro ⟨F, ⟨E, hE, rfl⟩, hy⟩
      exact hx ⟨E, (hmem𝓖 E hE).1, (d.mem_imageSet E ⟨x, hxD⟩).1 hy⟩
  · rintro ⟨hxD, hy, hyS⟩
    have hy' : (d.homeo ⟨x, hxD⟩ : Fin 2 → ℝ) ∈ ball (0 : Fin 2 → ℝ) 1 := hy
    have hnb : (d.homeo ⟨x, hxD⟩ : Fin 2 → ℝ) ∉ diskBoundary 2 := fun hb => by
      have := mem_sphere_zero_iff_norm.1 hb
      have := mem_ball_zero_iff.1 hy'
      linarith
    refine ⟨hU ▸ Or.inr hxD, ?_⟩
    rintro ⟨E, hE, hxE⟩
    by_cases hEE : E = E₀
    · subst hEE
      have hxr : x ∈ chartRim e₀ := hI ▸ ⟨hxE, hxD⟩
      rw [← hrim] at hxr
      exact hnb ((mem_chartRim_iff d ⟨x, hxD⟩).1 hxr)
    · exact hyS ⟨_, ⟨E, ⟨hE, hEE⟩, rfl⟩, (d.mem_imageSet E ⟨x, hxD⟩).2 hxE⟩

end Sphere

/-! ### Localization of walled pieces without curves -/

section Localize

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
  {R : Finset ℝ}

/-- **A walled piece without curves lies on one side of a level of `R` at which the piece minus
its caps is preconnected**: the rest of the piece misses the level. -/
theorem IsWalledLevelData.subset_or_subset_of_isPreconnected (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    {r : ℝ} (hr : r ∈ R) (hc : IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) :
    X ⊆ {x | ℓ x ≤ r} ∨ X ⊆ {x | r ≤ ℓ x} := by
  set A := ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}
  have hA : ∀ x ∈ A, ℓ x = r := fun x ⟨E, ⟨_, hE⟩, hx⟩ => hE hx
  have hlev : ∀ x ∈ X, ℓ x = r → x ∈ A := fun x hx h => by
    rcases hN.slice r hr ⟨hx, h⟩ with h' | h'
    · exact h'
    · simp at h'
  have hsplit : X \ A ⊆ {x | ℓ x < r} ∪ {x | r < ℓ x} := fun x ⟨hx, hxA⟩ =>
    (lt_or_gt_of_ne fun h => hxA (hlev x hx h)).imp id id
  have hlt : IsOpen {x : Fin 3 → ℝ | ℓ x < r} := isOpen_lt ℓ.continuous continuous_const
  have hgt : IsOpen {x : Fin 3 → ℝ | r < ℓ x} := isOpen_lt continuous_const ℓ.continuous
  have hdisj : Disjoint {x : Fin 3 → ℝ | ℓ x < r} {x | r < ℓ x} :=
    Set.disjoint_left.2 fun x (h₁ : ℓ x < r) (h₂ : r < ℓ x) => (h₁.trans h₂).false
  by_cases hne : ((X \ A) ∩ {x | ℓ x < r}).Nonempty
  · have hsub := hc.subset_left_of_subset_union hlt hgt hdisj hsplit hne
    refine Or.inl fun x hx => ?_
    by_cases hxA : x ∈ A
    · exact (hA x hxA).le
    · exact (Set.mem_ofPred_eq.mp (hsub ⟨hx, hxA⟩)).le
  · refine Or.inr fun x hx => ?_
    by_cases hxA : x ∈ A
    · exact (hA x hxA).ge
    · exact not_lt.1 fun h => hne ⟨x, ⟨hx, hxA⟩, Set.mem_ofPred_eq.mpr h⟩

/-- **A walled piece without curves lies on one side of every level of `R` at which its caps are
pairwise disjoint** (the sphere form of Janiszewski's theorem). -/
theorem IsWalledLevelData.subset_or_subset_of_pairwiseDisjoint (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    (hX : Nonempty (PLHomeo X (diskBoundary 3))) {H : Finset ℝ}
    (hcaps : IsWalledCapFamily ℓ H X 𝓔) {r : ℝ} (hr : r ∈ R)
    (hd : {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}.PairwiseDisjoint id) :
    X ⊆ {x | ℓ x ≤ r} ∨ X ⊆ {x | r ≤ ℓ x} := by
  obtain ⟨φ⟩ := hX
  exact hN.subset_or_subset_of_isPreconnected hr (φ.isPreconnected_sdiff_sUnion
    (hcaps.finite.subset fun _ h => h.1) (fun E hE => hcaps.subset E hE.1)
    (fun E hE => hcaps.disk E hE.1) hd)

/-- **Localization between consecutive levels.** A set lying on one side of every level of a
finite set `R` lies below all of them, above all of them, or between two levels `r₁`, `r₂` of `R`
with every level of `R` at most `r₁` or at least `r₂`. -/
theorem localize_of_forall_subset_or_subset {Y : Set (Fin 3 → ℝ)}
    (h : ∀ r ∈ R, Y ⊆ {x | ℓ x ≤ r} ∨ Y ⊆ {x | r ≤ ℓ x}) :
    (∀ r ∈ R, Y ⊆ {x | ℓ x ≤ r}) ∨ (∀ r ∈ R, Y ⊆ {x | r ≤ ℓ x}) ∨
      ∃ r₁ ∈ R, ∃ r₂ ∈ R, Y ⊆ {x | r₁ ≤ ℓ x ∧ ℓ x ≤ r₂} ∧ ∀ r ∈ R, r ≤ r₁ ∨ r₂ ≤ r := by
  classical
  set L := R.filter fun r => Y ⊆ {x | r ≤ ℓ x}
  set G := R.filter fun r => Y ⊆ {x | ℓ x ≤ r}
  rcases L.eq_empty_or_nonempty with hL | hL
  · refine Or.inl fun r hr => (h r hr).resolve_right fun h' => ?_
    have : r ∈ L := Finset.mem_filter.2 ⟨hr, h'⟩
    rw [hL] at this
    exact Finset.notMem_empty r this
  rcases G.eq_empty_or_nonempty with hG | hG
  · refine Or.inr (Or.inl fun r hr => (h r hr).resolve_left fun h' => ?_)
    have : r ∈ G := Finset.mem_filter.2 ⟨hr, h'⟩
    rw [hG] at this
    exact Finset.notMem_empty r this
  have h₁ := Finset.mem_filter.1 (L.max'_mem hL)
  have h₂ := Finset.mem_filter.1 (G.min'_mem hG)
  refine Or.inr (Or.inr ⟨L.max' hL, h₁.1, G.min' hG, h₂.1, fun x hx => ⟨h₁.2 hx, h₂.2 hx⟩,
    fun r hr => ?_⟩)
  rcases h r hr with h' | h'
  · exact Or.inr (G.min'_le r (Finset.mem_filter.2 ⟨hr, h'⟩))
  · exact Or.inl (L.le_max' r (Finset.mem_filter.2 ⟨hr, h'⟩))

/-- **Localization of walled pieces without curves.** If at every level `r ∈ R` the piece minus
its caps at `r` is preconnected, the piece lies below all levels of `R`, above all of them, or
between two levels `r₁`, `r₂` of `R` with no level of `R` strictly between them. -/
theorem IsWalledLevelData.localize (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    (hc : ∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) :
    (∀ r ∈ R, X ⊆ {x | ℓ x ≤ r}) ∨ (∀ r ∈ R, X ⊆ {x | r ≤ ℓ x}) ∨
      ∃ r₁ ∈ R, ∃ r₂ ∈ R, X ⊆ {x | r₁ ≤ ℓ x ∧ ℓ x ≤ r₂} ∧ ∀ r ∈ R, r ≤ r₁ ∨ r₂ ≤ r :=
  localize_of_forall_subset_or_subset fun r hr =>
    hN.subset_or_subset_of_isPreconnected hr (hc r hr)

end Localize

end FCT.Geometry
