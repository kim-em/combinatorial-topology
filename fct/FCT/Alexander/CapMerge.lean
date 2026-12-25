module

public import FCT.Alexander.PetalWalled

/-!
# Merging two planar disks along a common rim arc

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (`FCT.Alexander.PetalWalled`, W3 brief §42c, item 3 (α)). The
base pieces of the walled induction meet the end levels of their slab in caps that touch along
arcs of their rims (mixed caps and compression disks). The closed-slab base case needs pairwise
disjoint caps, so touching caps are merged first. This file proves the planar merge lemma and
the merge of two caps of a walled piece.

* **The flip of the cube** (`PLHomeo.firstFlip`): `(t, y) ↦ (-t, y)`, exchanging the faces
  `{1} × closedDisk n` and `{-1} × closedDisk n`.
* **Sides of the square** (`prism_one_closedDisk_one`, `prism_one_diskBoundary_one`): the right
  side `{1} × [-1, 1]` is `squareLoop '' [0, 2]`, and its two ends are `(1, 1)` and `(1, -1)`.
* **The planar merge lemma** (`IsPLBallFilling.union_of_arc`): two planar PL disks meeting exactly
  in an arc of both rims (compact, preconnected, with two points, not a whole rim) have a PL disk
  as their union. Its rim is the union of the rims with the arc removed, except for the two ends
  of the arc. The proof marks the arc on a side of both squares
  (`PLHomeo.exists_isPLBallFilling_of_arc`), identifies the marked disks with the given ones by
  planar uniqueness (`IsPLBallFilling.eq_of_frontier_eq`), flips the second chart and glues along
  the side (`PLHomeo.isPLBallFilling_union_of_face` in dimension 2). No PL hypothesis on the arc is
  needed, and the new rim is a PL circle because the glued set is a disk.
* **Merging caps in a level** (`exists_merge_of_level`): the same for planar disks of a level
  `{ℓ = r}` of `ℝ³`, read in a bi-PL chart of the level onto the plane. The rim of every chart of
  the union is the union of the rims minus the open arc.
* **The open arc is inside** (`notMem_of_merge`): a planar disk of the same level that meets each
  of the two disks only in rim points misses the open arc, because near a point of the open arc
  the level lies in the union.
* **Merging two caps of a walled family** (`IsWalledCapFamily.merge`), of walled level data whose
  curves miss the common arc (`IsWalledLevelData.merge`), and of a walled piece
  (`IsWalledPieceInput.merge`). The cover and the slices stay the same, and the number of caps
  drops (`ncard_mergeCaps_lt`). The hypotheses of a merge are
  collected in `IsCapMerge`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### The flip of the cube -/

section Flip

variable {n : ℕ}

theorem mapsTo_firstAffine_neg_one_closedDisk :
    MapsTo (firstAffine (n := n) (-1) 0) (closedDisk (n + 1)) (closedDisk (n + 1)) := by
  intro x hx
  rw [closedDisk_succ_eq_prism] at hx ⊢
  rw [mem_prism, firstAffine_apply_zero, tail_firstAffine]
  exact ⟨⟨by linarith [hx.1.1, hx.1.2], by linarith [hx.1.1, hx.1.2]⟩, hx.2⟩

/-- **The flip of the cube** `(t, y) ↦ (-t, y)`, exchanging the faces `{±1} × closedDisk n`. -/
noncomputable def PLHomeo.firstFlip (n : ℕ) : PLHomeo (closedDisk (n + 1)) (closedDisk (n + 1)) :=
  PLHomeo.ofIsPLOn (firstAffine (-1) 0) (firstAffine (-1) 0)
    (TauCeti.isPLOn_continuousAffineMap _ _) (TauCeti.isPLOn_continuousAffineMap _ _)
    mapsTo_firstAffine_neg_one_closedDisk mapsTo_firstAffine_neg_one_closedDisk
    (fun x _ => firstAffine_firstAffine (by norm_num) (by norm_num) x)
    (fun x _ => firstAffine_firstAffine (by norm_num) (by norm_num) x)

theorem PLHomeo.firstFlip_apply (x : closedDisk (n + 1)) :
    ((PLHomeo.firstFlip n).homeo x : Fin (n + 1) → ℝ) = firstAffine (-1) 0 x := rfl

/-- The flip carries the face `{-1} × Z` exactly onto `{1} × Z`. -/
theorem firstAffine_neg_one_mem_prism_iff {Z : Set (Fin n → ℝ)} (x : Fin (n + 1) → ℝ) :
    firstAffine (-1) 0 x ∈ FCT.Geometry.prism {-1} Z ↔ x ∈ FCT.Geometry.prism {1} Z := by
  have h := firstAffine_mem_prism_singleton_iff (c := -1) (d := 0) (t := 1) (by norm_num)
    (Z := Z) x
  rwa [show (-1 : ℝ) * 1 + 0 = -1 by norm_num] at h

end Flip

/-! ### The right side of the square -/

theorem norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  have hv : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hv, pi_norm_const, Real.norm_eq_abs]

/-- The right side of the square is `{1} × [-1, 1] = squareLoop '' [0, 2]`. -/
theorem prism_one_closedDisk_one :
    FCT.Geometry.prism {1} (closedDisk 1) = squareLoop '' Icc 0 2 := by
  rw [image_squareLoop_Icc_zero_two]
  ext x
  simp only [mem_prism, mem_singleton_iff, closedDisk, mem_closedBall_zero_iff, norm_fin_one,
    mem_ofPred_eq]
  rfl

/-- The two ends of the right side of the square. -/
theorem prism_one_diskBoundary_one :
    FCT.Geometry.prism {1} (diskBoundary 1) = {![1, 1], ![1, -1]} := by
  ext x
  simp only [mem_prism, mem_singleton_iff, diskBoundary, mem_sphere_zero_iff_norm, norm_fin_one,
    mem_insert_iff]
  change x 0 = 1 ∧ |x 1| = 1 ↔ _
  constructor
  · rintro ⟨h0, h1⟩
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h
    · left
      ext i
      fin_cases i <;> simp [h0, h]
    · right
      ext i
      fin_cases i <;> simp [h0, h]
  · rintro (rfl | rfl) <;> simp

theorem prism_one_diskBoundary_one_subset :
    FCT.Geometry.prism {1} (diskBoundary 1) ⊆ FCT.Geometry.prism {1} (closedDisk 1) :=
  fun _ hx => ⟨hx.1, sphere_subset_closedBall hx.2⟩

/-! ### The planar merge lemma -/

/-- **The planar merge lemma.** Let `B₁`, `B₂` fill the PL circles `S₁`, `S₂ ⊆ ℝ²` and meet
exactly in `γ`, a compact preconnected subset of both circles with two points and equal to
neither. Then `γ` has two ends `x ≠ y` such that `B₁ ∪ B₂` fills `(S₁ ∪ S₂) \ (γ \ {x, y})`. -/
theorem IsPLBallFilling.union_of_arc {S₁ S₂ B₁ B₂ γ : Set (Fin 2 → ℝ)}
    (h₁ : IsPLBallFilling 2 S₁ B₁) (h₂ : IsPLBallFilling 2 S₂ B₂) (hγ₁ : γ ⊆ S₁) (hγ₂ : γ ⊆ S₂)
    (hc : IsCompact γ) (hp : IsPreconnected γ) (hn : γ.Nontrivial) (hne₁ : γ ≠ S₁)
    (hne₂ : γ ≠ S₂) (hB : B₁ ∩ B₂ = γ) :
    ∃ x ∈ γ, ∃ y ∈ γ, x ≠ y ∧ IsPLBallFilling 2 ((S₁ ∪ S₂) \ (γ \ {x, y})) (B₁ ∪ B₂) := by
  obtain ⟨φ₁⟩ := h₁.nonempty_plHomeo_diskBoundary
  obtain ⟨φ₂⟩ := h₂.nonempty_plHomeo_diskBoundary
  obtain ⟨B₁', hfr₁, Φ₁, -, hΦ₁⟩ := φ₁.exists_isPLBallFilling_of_arc hγ₁ hc hp hn hne₁
  obtain ⟨B₂', hfr₂, Φ₂, -, hΦ₂⟩ := φ₂.exists_isPLBallFilling_of_arc hγ₂ hc hp hn hne₂
  obtain rfl : B₁ = B₁' := Eq.symm <|
    h₁.eq_of_frontier_eq φ₁ (Φ₁.isCompact (isCompact_closedDisk 2)) Φ₁.interior_nonempty hfr₁
  obtain rfl : B₂ = B₂' := Eq.symm <|
    h₂.eq_of_frontier_eq φ₂ (Φ₂.isCompact (isCompact_closedDisk 2)) Φ₂.interior_nonempty hfr₂
  -- the two corners of the right side
  have hcorner : ∀ s : ℝ, |s| = 1 → (![1, s] : Fin 2 → ℝ) ∈ closedDisk 2 := fun s hs => by
    rw [closedDisk_succ_eq_prism]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [closedDisk, mem_closedBall_zero_iff, norm_fin_one]
    change |s| ≤ 1
    exact hs.le
  set cp : closedDisk 2 := ⟨![1, 1], hcorner 1 (by norm_num)⟩ with hcp
  set cm : closedDisk 2 := ⟨![1, -1], hcorner (-1) (by norm_num)⟩ with hcm
  set x : Fin 2 → ℝ := (Φ₁.homeo.symm cp).1 with hx
  set y : Fin 2 → ℝ := (Φ₁.homeo.symm cm).1 with hy
  have hside : ∀ c : closedDisk 2, (c : Fin 2 → ℝ) ∈ FCT.Geometry.prism {1} (diskBoundary 1) →
      (Φ₁.homeo.symm c : Fin 2 → ℝ) ∈ γ := fun c hc' => by
    refine (hΦ₁ _).1 ?_
    rw [Homeomorph.apply_symm_apply, ← prism_one_closedDisk_one]
    exact prism_one_diskBoundary_one_subset hc'
  have hxγ : x ∈ γ := hside cp (by rw [prism_one_diskBoundary_one]; exact Or.inl rfl)
  have hyγ : y ∈ γ := hside cm (by rw [prism_one_diskBoundary_one]; exact Or.inr rfl)
  have hxy : x ≠ y := fun h => by
    have h' := congrArg Subtype.val (Φ₁.homeo.symm.injective (Subtype.ext h))
    have := congrFun h' 1
    simp [hcp, hcm] at this
    norm_num at this
  refine ⟨x, hxγ, y, hyγ, hxy, ?_⟩
  have hD₁ : ∀ z : B₁, (Φ₁.homeo z : Fin 2 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 1) ↔
      (z : Fin 2 → ℝ) ∈ γ := fun z => by
    rw [prism_one_closedDisk_one]
    exact hΦ₁ z
  have hD₂ : ∀ z : B₂, ((Φ₂.trans (PLHomeo.firstFlip 1)).homeo z : Fin 2 → ℝ) ∈
      FCT.Geometry.prism {-1} (closedDisk 1) ↔ (z : Fin 2 → ℝ) ∈ γ := fun z => by
    change firstAffine (-1) 0 (Φ₂.homeo z : Fin 2 → ℝ) ∈ _ ↔ _
    rw [firstAffine_neg_one_mem_prism_iff, prism_one_closedDisk_one]
    exact hΦ₂ z
  have hE : ∀ z : B₁, (Φ₁.homeo z : Fin 2 → ℝ) ∈ FCT.Geometry.prism {1} (diskBoundary 1) ↔
      (z : Fin 2 → ℝ) ∈ ({x, y} : Set (Fin 2 → ℝ)) := fun z => by
    rw [prism_one_diskBoundary_one, mem_insert_iff, mem_singleton_iff, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro (h | h)
      · have : Φ₁.homeo z = cp := Subtype.ext h
        left
        rw [hx, ← this, Homeomorph.symm_apply_apply]
      · have : Φ₁.homeo z = cm := Subtype.ext h
        right
        rw [hy, ← this, Homeomorph.symm_apply_apply]
    · rintro (h | h)
      · have : z = Φ₁.homeo.symm cp := Subtype.ext h
        left
        rw [this, Homeomorph.apply_symm_apply]
      · have : z = Φ₁.homeo.symm cm := Subtype.ext h
        right
        rw [this, Homeomorph.apply_symm_apply]
  have := PLHomeo.isPLBallFilling_union_of_face (n := 1) Φ₁ (Φ₂.trans (PLHomeo.firstFlip 1)) hD₁
    hD₂ hE hB
  rwa [h₁.frontier_eq, h₂.frontier_eq] at this

/-! ### Merging planar disks in a level -/

section Level

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {r : ℝ}

/-- **A planar disk of a level, read in a chart of the level**, fills the image of its rim. -/
theorem PLHomeo.isPLBallFilling_imageSet_level
    (P : PLHomeo {x : Fin 3 → ℝ | ℓ x = r} (univ : Set (Fin 2 → ℝ))) {E : Set (Fin 3 → ℝ)}
    (hE : E ⊆ {x | ℓ x = r}) (Ψ : PLHomeo E (closedDisk 2)) :
    IsPLBallFilling 2 (P.imageSet (chartRim Ψ)) (P.imageSet E) := by
  refine isPLBallFilling_iff.2 ⟨P.imageSet_mono (chartRim_subset _), P.transport hE Ψ, fun y => ?_⟩
  obtain ⟨y, hyT, hyD⟩ := y
  rw [PLHomeo.transport_apply]
  exact ⟨fun hy => ⟨hyT, hyD, hy⟩, fun ⟨_, _, hy⟩ => hy⟩

/-- A set bi-PL homeomorphic to a preconnected set is preconnected. -/
theorem PLHomeo.isPreconnected_of_isPreconnected {m k : ℕ} {X : Set (Fin m → ℝ)}
    {Y : Set (Fin k → ℝ)} (χ : PLHomeo X Y) (hX : IsPreconnected X) : IsPreconnected Y := by
  have := isPreconnected_iff_preconnectedSpace.1 hX
  have h := isPreconnected_range (continuous_subtypeVal.comp χ.homeo.continuous)
  rwa [range_comp, χ.homeo.surjective.range_eq, image_univ, Subtype.range_coe] at h

/-- **Merging two planar disks of a level along a common rim arc.** Let `E₁`, `E₂` be planar PL
disks of the level `{ℓ = r}` meeting exactly in `γ`, a compact preconnected subset of both rims
with two points and equal to neither rim. Then `γ` has two ends `x ≠ y`, and `E₁ ∪ E₂` is a planar
PL disk; the rim of each of its charts is `(chartRim Ψ₁ ∪ chartRim Ψ₂) \ (γ \ {x, y})`. -/
theorem exists_merge_of_level (hℓ : ℓ ≠ 0) {E₁ E₂ γ : Set (Fin 3 → ℝ)}
    (hE₁ : E₁ ⊆ {x | ℓ x = r}) (hE₂ : E₂ ⊆ {x | ℓ x = r}) (Ψ₁ : PLHomeo E₁ (closedDisk 2))
    (Ψ₂ : PLHomeo E₂ (closedDisk 2)) (hγ₁ : γ ⊆ chartRim Ψ₁) (hγ₂ : γ ⊆ chartRim Ψ₂)
    (hc : IsCompact γ) (hp : IsPreconnected γ) (hn : γ.Nontrivial) (hne₁ : γ ≠ chartRim Ψ₁)
    (hne₂ : γ ≠ chartRim Ψ₂) (hE : E₁ ∩ E₂ = γ) :
    ∃ x ∈ γ, ∃ y ∈ γ, x ≠ y ∧ Nonempty (PLHomeo (E₁ ∪ E₂) (closedDisk 2)) ∧
      ∀ Ψ : PLHomeo (E₁ ∪ E₂) (closedDisk 2),
        chartRim Ψ = (chartRim Ψ₁ ∪ chartRim Ψ₂) \ (γ \ {x, y}) := by
  obtain ⟨P⟩ := exists_plHomeo_level hℓ r
  set L := {x : Fin 3 → ℝ | ℓ x = r} with hL
  have hγL : γ ⊆ L := hγ₁.trans ((chartRim_subset Ψ₁).trans hE₁)
  have hR₁L : chartRim Ψ₁ ⊆ L := (chartRim_subset Ψ₁).trans hE₁
  have hR₂L : chartRim Ψ₂ ⊆ L := (chartRim_subset Ψ₂).trans hE₂
  have hEL : E₁ ∪ E₂ ⊆ L := union_subset hE₁ hE₂
  -- points of the level and their images
  have hmem : ∀ {A : Set (Fin 3 → ℝ)} {z : Fin 3 → ℝ} (hz : z ∈ L),
      (P.homeo ⟨z, hz⟩ : Fin 2 → ℝ) ∈ P.imageSet A ↔ z ∈ A := fun hz =>
    P.mem_imageSet _ ⟨_, hz⟩
  have hinj : ∀ {A A' : Set (Fin 3 → ℝ)}, A ⊆ L → A' ⊆ L → P.imageSet A = P.imageSet A' →
      A = A' := fun hA hA' h => by
    rw [← P.symm_imageSet_imageSet hA, h, P.symm_imageSet_imageSet hA']
  -- the planar picture
  have hf₁ := P.isPLBallFilling_imageSet_level hE₁ Ψ₁
  have hf₂ := P.isPLBallFilling_imageSet_level hE₂ Ψ₂
  have hc' : IsCompact (P.imageSet γ) := (P.restrictImage hγL).symm.isCompact hc
  have hp' : IsPreconnected (P.imageSet γ) :=
    (P.restrictImage hγL).isPreconnected_of_isPreconnected hp
  have hn' : (P.imageSet γ).Nontrivial := by
    obtain ⟨u, hu, v, hv, huv⟩ := hn
    refine ⟨_, (hmem (hγL hu)).2 hu, _, (hmem (hγL hv)).2 hv, fun h => huv ?_⟩
    have := P.homeo.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  obtain ⟨a, ha, b, hb, hab, hF⟩ := hf₁.union_of_arc hf₂ (P.imageSet_mono hγ₁)
    (P.imageSet_mono hγ₂) hc' hp' hn' (fun h => hne₁ (hinj hγL hR₁L h))
    (fun h => hne₂ (hinj hγL hR₂L h)) (by rw [← P.imageSet_inter, hE])
  obtain ⟨_, hxγ⟩ := ha
  obtain ⟨_, hyγ⟩ := hb
  set x : Fin 3 → ℝ := ((P.homeo.symm ⟨a, mem_univ a⟩ : L) : Fin 3 → ℝ) with hx
  set y : Fin 3 → ℝ := ((P.homeo.symm ⟨b, mem_univ b⟩ : L) : Fin 3 → ℝ) with hy
  replace hxγ : x ∈ γ := hxγ
  replace hyγ : y ∈ γ := hyγ
  have hpt : ∀ {z : Fin 3 → ℝ} (hz : z ∈ L) (c : Fin 2 → ℝ),
      (P.homeo ⟨z, hz⟩ : Fin 2 → ℝ) = c ↔ z = ((P.homeo.symm ⟨c, mem_univ c⟩ : L) : Fin 3 → ℝ) := by
    intro z hz c
    constructor
    · intro h
      have h' : P.homeo ⟨z, hz⟩ = ⟨c, mem_univ c⟩ := Subtype.ext h
      rw [← h', Homeomorph.symm_apply_apply]
    · intro h
      have : (⟨z, hz⟩ : L) = P.homeo.symm ⟨c, mem_univ c⟩ := Subtype.ext h
      rw [this, Homeomorph.apply_symm_apply]
  -- the rim set
  set Rim := (chartRim Ψ₁ ∪ chartRim Ψ₂) \ (γ \ {x, y}) with hRim
  have hRimE : Rim ⊆ E₁ ∪ E₂ := fun z hz => by
    rcases hz.1 with h | h
    · exact Or.inl (chartRim_subset Ψ₁ h)
    · exact Or.inr (chartRim_subset Ψ₂ h)
  have hiff : ∀ {z : Fin 3 → ℝ} (hz : z ∈ L), (P.homeo ⟨z, hz⟩ : Fin 2 → ℝ) ∈
      (P.imageSet (chartRim Ψ₁) ∪ P.imageSet (chartRim Ψ₂)) \ (P.imageSet γ \ {a, b}) ↔
      z ∈ Rim := by
    intro z hz
    simp only [Set.mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff, hmem hz, hpt hz, hRim]
    exact Iff.rfl
  obtain ⟨-, Φ, hΦ⟩ := hF
  set Φ' : PLHomeo (P.imageSet (E₁ ∪ E₂)) (closedDisk 2) :=
    (PLHomeo.ofEq (P.imageSet_union E₁ E₂)).trans Φ with hΦ'
  set Ψ₀ : PLHomeo (E₁ ∪ E₂) (closedDisk 2) := (P.restrictImage hEL).trans Φ' with hΨ₀
  have hrim₀ : chartRim Ψ₀ = Rim := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      have h := (hΦ ⟨_, (PLHomeo.ofEq (P.imageSet_union E₁ E₂)).homeo
        ((P.restrictImage hEL).homeo ⟨z, hz⟩) |>.2⟩).1 hzb
      exact (hiff (hEL hz)).1 h
    · intro hz
      refine ⟨hRimE hz, (hΦ _).2 ?_⟩
      exact (hiff (hEL (hRimE hz))).2 hz
  refine ⟨x, hxγ, y, hyγ, fun h => hab ?_, ⟨Ψ₀⟩, fun Ψ => ?_⟩
  · have hxa : (P.homeo ⟨x, hγL hxγ⟩ : Fin 2 → ℝ) = a := by
      rw [show (⟨x, hγL hxγ⟩ : L) = P.homeo.symm ⟨a, mem_univ a⟩ from Subtype.ext rfl,
        Homeomorph.apply_symm_apply]
    have hyb : (P.homeo ⟨y, hγL hyγ⟩ : Fin 2 → ℝ) = b := by
      rw [show (⟨y, hγL hyγ⟩ : L) = P.homeo.symm ⟨b, mem_univ b⟩ from Subtype.ext rfl,
        Homeomorph.apply_symm_apply]
    rw [← hxa, ← hyb]
    congr 2
    exact Subtype.ext h
  · rw [chartRim_eq_of_level hℓ hEL Ψ Ψ₀, hrim₀]

/-- **The open arc lies inside the merged disk.** Let `M` be a planar disk of the level `{ℓ = r}`
and `z ∈ M` off its rim. A planar disk `E'` of a level that meets `M` only in rim points of `E'`
does not contain `z`: near `z` the level lies in `M`, and `z` is a limit of open points of `E'`. -/
theorem notMem_of_merge (hℓ : ℓ ≠ 0) {M E' : Set (Fin 3 → ℝ)} (hM : M ⊆ {x | ℓ x = r})
    (Ψ : PLHomeo M (closedDisk 2)) {r' : ℝ} (hE' : E' ⊆ {x | ℓ x = r'})
    (Ψ' : PLHomeo E' (closedDisk 2)) (hME : M ∩ E' ⊆ chartRim Ψ') {z : Fin 3 → ℝ} (hzM : z ∈ M)
    (hzR : z ∉ chartRim Ψ) : z ∉ E' := by
  intro hzE
  obtain ⟨ε, hε, hball⟩ := exists_ball_inter_level_subset hℓ Ψ hM hzM hzR
  have hrr : r' = r := (hE' hzE).symm.trans (hM hzM)
  obtain ⟨w, hwI, hwz⟩ := Metric.mem_closure_iff.1 (subset_closure_chartInterior Ψ' hzE) ε hε
  have hwE : w ∈ E' := hwI.1
  have hwM : w ∈ M := hball ⟨by rw [mem_ball, dist_comm]; exact hwz, by
    change ℓ w = r
    rw [← hrr]
    exact hE' hwE⟩
  have := chartInterior_inter_eq_empty_of_subset_chartRim Ψ' (C := M)
    (fun u hu => hME ⟨hu.1, hu.2⟩)
  exact (eq_empty_iff_forall_notMem.1 this) w ⟨hwI, hwM⟩

end Level

/-! ### Merging two caps of a walled piece -/

section Walled

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {E₁ E₂ : Set (Fin 3 → ℝ)}

/-- The family with the caps `E₁`, `E₂` replaced by their union. -/
def mergeCaps (𝓔 : Set (Set (Fin 3 → ℝ))) (E₁ E₂ : Set (Fin 3 → ℝ)) : Set (Set (Fin 3 → ℝ)) :=
  insert (E₁ ∪ E₂) (𝓔 \ {E₁, E₂})

theorem sUnion_mergeCaps (h₁ : E₁ ∈ 𝓔) (h₂ : E₂ ∈ 𝓔) : ⋃₀ mergeCaps 𝓔 E₁ E₂ = ⋃₀ 𝓔 := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨E, hE, hz⟩
    rcases hE with rfl | ⟨hE, -⟩
    · rcases hz with hz | hz
      · exact ⟨E₁, h₁, hz⟩
      · exact ⟨E₂, h₂, hz⟩
    · exact ⟨E, hE, hz⟩
  · rintro z ⟨E, hE, hz⟩
    by_cases hE' : E ∈ ({E₁, E₂} : Set (Set (Fin 3 → ℝ)))
    · rcases hE' with rfl | rfl
      · exact ⟨_, mem_insert _ _, Or.inl hz⟩
      · exact ⟨_, mem_insert _ _, Or.inr hz⟩
    · exact ⟨E, Or.inr ⟨hE, hE'⟩, hz⟩

/-- **Merging drops the number of caps.** -/
theorem ncard_mergeCaps_lt (hf : 𝓔.Finite) (h₁ : E₁ ∈ 𝓔) (h₂ : E₂ ∈ 𝓔) (hne : E₁ ≠ E₂) :
    (mergeCaps 𝓔 E₁ E₂).ncard < 𝓔.ncard := by
  have hpair : ({E₁, E₂} : Set (Set (Fin 3 → ℝ))) ⊆ 𝓔 := insert_subset h₁ (singleton_subset_iff.2 h₂)
  have hd : (𝓔 \ {E₁, E₂}).ncard + 2 = 𝓔.ncard := by
    rw [← ncard_pair hne, ncard_sdiff_add_ncard_of_subset hpair hf]
  have := ncard_insert_le (E₁ ∪ E₂) (𝓔 \ {E₁, E₂})
  unfold mergeCaps
  omega

/-- The hypotheses of a cap merge: two distinct caps of a walled family in one level whose common
part is a compact preconnected set with two points, a proper part of both rims. -/
structure IsCapMerge (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (S : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (E₁ E₂ : Set (Fin 3 → ℝ)) : Prop where
  family : IsWalledCapFamily ℓ H S 𝓔
  mem_left : E₁ ∈ 𝓔
  mem_right : E₂ ∈ 𝓔
  ne : E₁ ≠ E₂
  preconnected : IsPreconnected (E₁ ∩ E₂)
  nontrivial : (E₁ ∩ E₂).Nontrivial
  ne_left : ∀ Ψ₁ : PLHomeo E₁ (closedDisk 2), E₁ ∩ E₂ ≠ chartRim Ψ₁
  ne_right : ∀ Ψ₂ : PLHomeo E₂ (closedDisk 2), E₁ ∩ E₂ ≠ chartRim Ψ₂

namespace IsCapMerge

variable (hℓ : ℓ ≠ 0) (hm : IsCapMerge ℓ H S 𝓔 E₁ E₂)
include hℓ hm

/-- **The merged cap.** It lies in the level of both caps, and it is a planar PL disk whose rims
are the two rims minus the open common arc. -/
theorem exists_merged :
    ∃ r ∈ H, E₁ ∪ E₂ ⊆ {x | ℓ x = r} ∧ ∃ x ∈ E₁ ∩ E₂, ∃ y ∈ E₁ ∩ E₂, x ≠ y ∧
      Nonempty (PLHomeo (E₁ ∪ E₂) (closedDisk 2)) ∧
      ∀ (Ψ₁ : PLHomeo E₁ (closedDisk 2)) (Ψ₂ : PLHomeo E₂ (closedDisk 2))
        (Ψ : PLHomeo (E₁ ∪ E₂) (closedDisk 2)),
        chartRim Ψ = (chartRim Ψ₁ ∪ chartRim Ψ₂) \ ((E₁ ∩ E₂) \ {x, y}) := by
  obtain ⟨r, hr, hE₁⟩ := hm.family.level E₁ hm.mem_left
  obtain ⟨r₂, -, hE₂⟩ := hm.family.level E₂ hm.mem_right
  obtain ⟨u, hu⟩ := hm.nontrivial.nonempty
  have hrr : r₂ = r := (hE₂ hu.2).symm.trans (hE₁ hu.1)
  rw [hrr] at hE₂
  obtain ⟨Ψ₁⟩ := hm.family.disk E₁ hm.mem_left
  obtain ⟨Ψ₂⟩ := hm.family.disk E₂ hm.mem_right
  have ht := hm.family.touch hm.mem_left hm.mem_right hm.ne Ψ₁ Ψ₂
  have hc : IsCompact (E₁ ∩ E₂) :=
    (Ψ₁.isCompact (isCompact_closedDisk 2)).inter (Ψ₂.isCompact (isCompact_closedDisk 2))
  obtain ⟨x, hx, y, hy, hxy, hΨ, hrim⟩ := exists_merge_of_level hℓ hE₁ hE₂ Ψ₁ Ψ₂
    (fun z hz => (ht hz).1) (fun z hz => (ht hz).2) hc hm.preconnected hm.nontrivial
    (hm.ne_left Ψ₁) (hm.ne_right Ψ₂) rfl
  refine ⟨r, hr, union_subset hE₁ hE₂, x, hx, y, hy, hxy, hΨ, fun Ψ₁' Ψ₂' Ψ => ?_⟩
  rw [hrim Ψ, chartRim_eq_of_level hℓ hE₁ Ψ₁ Ψ₁', chartRim_eq_of_level hℓ hE₂ Ψ₂ Ψ₂']

/-- **The rim of the merged cap**: a point of the rims of the two caps off their common part lies
in the rim of the merged cap. -/
theorem mem_chartRim_of_notMem (Ψ : PLHomeo (E₁ ∪ E₂) (closedDisk 2)) {z : Fin 3 → ℝ}
    (hzr : ∀ (Ψ₁ : PLHomeo E₁ (closedDisk 2)) (Ψ₂ : PLHomeo E₂ (closedDisk 2)),
      z ∈ chartRim Ψ₁ ∪ chartRim Ψ₂) (hzγ : z ∉ E₁ ∩ E₂) : z ∈ chartRim Ψ := by
  obtain ⟨-, -, -, x, -, y, -, -, -, hrim⟩ := hm.exists_merged hℓ
  obtain ⟨Ψ₁⟩ := hm.family.disk E₁ hm.mem_left
  obtain ⟨Ψ₂⟩ := hm.family.disk E₂ hm.mem_right
  rw [hrim Ψ₁ Ψ₂ Ψ]
  exact ⟨hzr Ψ₁ Ψ₂, fun h => hzγ h.1⟩

/-- **Merging two caps of a walled family** gives a walled family. Another cap meets the merged
cap only in its rim: it meets each of the two caps in rim points, so it misses the open common arc
(`notMem_of_merge`). -/
theorem isWalledCapFamily : IsWalledCapFamily ℓ H S (mergeCaps 𝓔 E₁ E₂) := by
  have h := hm.family
  obtain ⟨r, hr, hEl, x, hx, y, hy, hxy, ⟨Ψ₀⟩, hrim⟩ := hm.exists_merged hℓ
  -- another cap meets the merged cap only in rims
  have key : ∀ E' ∈ 𝓔 \ {E₁, E₂}, ∀ (Ψ : PLHomeo (E₁ ∪ E₂) (closedDisk 2))
      (Ψ' : PLHomeo E' (closedDisk 2)), (E₁ ∪ E₂) ∩ E' ⊆ chartRim Ψ ∩ chartRim Ψ' := by
    rintro E' ⟨hE', hE'n⟩ Ψ Ψ' z ⟨hzM, hzE'⟩
    have hne₁ : E₁ ≠ E' := fun h' => hE'n (Or.inl h'.symm)
    have hne₂ : E₂ ≠ E' := fun h' => hE'n (Or.inr h'.symm)
    obtain ⟨Ψ₁⟩ := h.disk E₁ hm.mem_left
    obtain ⟨Ψ₂⟩ := h.disk E₂ hm.mem_right
    have hME : (E₁ ∪ E₂) ∩ E' ⊆ chartRim Ψ' := by
      rintro u ⟨hu | hu, hu'⟩
      · exact (h.touch hm.mem_left hE' hne₁ Ψ₁ Ψ' ⟨hu, hu'⟩).2
      · exact (h.touch hm.mem_right hE' hne₂ Ψ₂ Ψ' ⟨hu, hu'⟩).2
    refine ⟨?_, hME ⟨hzM, hzE'⟩⟩
    obtain ⟨r', -, hE'l⟩ := h.level E' hE'
    by_contra hzR
    exact notMem_of_merge hℓ hEl Ψ hE'l Ψ' hME hzM hzR hzE'
  refine ⟨(h.finite.sdiff).insert _, ?_, ?_, ?_, ?_⟩
  · rintro E (rfl | ⟨hE, -⟩)
    · exact union_subset (h.subset E₁ hm.mem_left) (h.subset E₂ hm.mem_right)
    · exact h.subset E hE
  · rintro E (rfl | ⟨hE, -⟩)
    · exact ⟨r, hr, hEl⟩
    · exact h.level E hE
  · rintro E (rfl | ⟨hE, -⟩)
    · exact ⟨Ψ₀⟩
    · exact h.disk E hE
  · refine (h.touch.mono sdiff_subset).insert fun E' hE' _ => ⟨key E' hE', fun Ψ' Ψ => ?_⟩
    rw [inter_comm, inter_comm (chartRim Ψ')]
    exact key E' hE' Ψ Ψ'

/-- **Merging two caps keeps walled level data** whose curves miss the common part. -/
theorem isWalledLevelData {X : Set (Fin 3 → ℝ)} {R : Finset ℝ} {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) (hd : ∀ C ∈ N, Disjoint C (E₁ ∩ E₂)) :
    IsWalledLevelData X (mergeCaps 𝓔 E₁ E₂) ℓ R N := by
  obtain ⟨r, -, hEl, -⟩ := hm.exists_merged hℓ
  refine ⟨hN.circle, hN.level, hN.pairwiseDisjoint, hN.subset, ?_, fun r' hr' => ?_⟩
  · rintro C hC E (rfl | ⟨hE, -⟩) Ψ
    · rintro z ⟨hzC, hzM⟩
      refine hm.mem_chartRim_of_notMem hℓ Ψ (fun Ψ₁ Ψ₂ => ?_)
        fun h' => Set.disjoint_left.1 (hd C hC) hzC h'
      rcases hzM with hz | hz
      · exact Or.inl (hN.rim C hC E₁ hm.mem_left Ψ₁ ⟨hzC, hz⟩)
      · exact Or.inr (hN.rim C hC E₂ hm.mem_right Ψ₂ ⟨hzC, hz⟩)
    · exact hN.rim C hC E hE Ψ
  · refine (hN.slice r' hr').trans (union_subset_union_left _ ?_)
    rintro z ⟨E, ⟨hE, hEr⟩, hz⟩
    by_cases hE' : E ∈ ({E₁, E₂} : Set (Set (Fin 3 → ℝ)))
    · refine ⟨E₁ ∪ E₂, ⟨mem_insert _ _, ?_⟩, ?_⟩
      · obtain ⟨u, hu⟩ := hm.nontrivial.nonempty
        have hrr : r = r' := by
          rcases hE' with rfl | rfl
          · exact (hEl (Or.inl hu.1)).symm.trans (hEr hu.1)
          · exact (hEl (Or.inr hu.2)).symm.trans (hEr hu.2)
        rw [← hrr]
        exact hEl
      · rcases hE' with rfl | rfl
        · exact Or.inl hz
        · exact Or.inr hz
    · exact ⟨E, ⟨Or.inr ⟨hE, hE'⟩, hEr⟩, hz⟩

end IsCapMerge

/-- **Merging two caps of a walled piece.** The merged family covers the same set, so the piece
stays a walled piece. -/
theorem IsWalledPieceInput.merge {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    {δ a b : ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ} (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hm : IsCapMerge ℓ H X 𝓔 E₁ E₂) :
    IsWalledPieceInput K₀ ℓ p δ H a b U W R X (mergeCaps 𝓔 E₁ E₂) :=
  { hI with
    caps := hm.isWalledCapFamily hℓ
    cover := by
      rw [sUnion_mergeCaps hm.mem_left hm.mem_right]
      exact hI.cover }

end Walled

end FCT.Geometry
