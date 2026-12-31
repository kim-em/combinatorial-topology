module

public import FCT.Alexander.WalledLocalize
public import FCT.Alexander.WalledFlatMove
public import FCT.Alexander.Triangulation
public import FCT.Alexander.CapBase
public import FCT.Alexander.CapCollarDisk

/-!
# The hole measure of walled pieces without curves, and their inner induction

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the base
pieces of the walled induction of the nested petals (`FCT.Alexander.PetalWalled`, W3 brief §44c,
findings 1–3). A walled piece without curves meets the levels of `R` only in caps. Where the caps
of a level touch along several arcs, their union has holes, the piece can pass through a hole, and
it is not localized between two levels. A hole compression (`exists_walled_hole_step`) cuts the
piece along the hole disk; this file supplies a measure that drops on both sides, and runs the
induction.

* **Preconnected covers** (`HasPreconnectedCover Y n`): `Y` is the union of at most `n` nonempty
  preconnected sets. A compact polyhedral set minus a polyhedral set has one
  (`exists_hasPreconnectedCover_sdiff`): triangulate, cut along the convex pieces of the removed
  set (Tau Ceti `exists_isSubdivision_convexHull_subset_of_inter_nonempty`), and keep the open
  simplices that miss it. So every walled piece has one for the complement of its caps at the
  levels of `R` (`IsWalledPieceInput.exists_hasPreconnectedCover`).
* **The hole measure drops on both sides** (`exists_walled_hole_step_cover`): in a hole
  compression, every cap and every set of the cover lies on one side of the hole circle, the
  complement of the caps in each new piece is the part of the old complement on its side, and
  neither side is empty (a PL sphere does not lie in finitely many levels,
  `PLHomeo.not_subset_biUnion_level`). So a cover by `n` sets splits into covers by `n₁, n₂ ≥ 1`
  sets with `n₁ + n₂ ≤ n`. Simple counts of caps fail here (W3 brief §44c, finding 3): the piece
  on the near side gains the hole disk as a cap.
* **The inner induction for pieces without curves** (`exists_isPLBallFilling_of_walled_noCurves`):
  strong induction on the size of a preconnected cover. If at some level of `R` the piece minus its
  caps there is not preconnected, a hole disk (`WalledHoleDisks`) gives a hole compression;
  otherwise the piece is localized (`IsWalledLevelData.localize`) and is a base piece
  (`WalledSlabBaseAt`). The two named Props are what the induction still needs:
  * `WalledHoleDisks ℓ R` (planar topology, independent of the entry): a level of `R` at which the
    caps disconnect the piece carries a hole disk, a planar PL disk with rim in the piece, meeting
    the caps only in its rim, whose rim meets each cap only in the rim of that cap;
  * `WalledSlabBaseAt K₀ ℓ p δ U W R` (from the entry): a localized walled piece without curves
    bounds a ball. Its inner case is `IsWalledPieceInput.exists_isPLBallFilling_of_transverse`
    (merge chains and a transverse complex), its outer case
    `IsWalledPieceInput.exists_isPLBallFilling_of_inter_level_eq_empty`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

/-! ### Preconnected covers -/

section Cover

variable {m : ℕ}

/-- `Y` is the union of at most `n` nonempty preconnected sets. -/
def HasPreconnectedCover (Y : Set (Fin m → ℝ)) (n : ℕ) : Prop :=
  ∃ 𝓠 : Finset (Set (Fin m → ℝ)), 𝓠.card ≤ n ∧ (∀ Q ∈ 𝓠, IsPreconnected Q ∧ Q.Nonempty) ∧
    ⋃₀ (𝓠 : Set (Set (Fin m → ℝ))) = Y

/-- **A compact polyhedral set minus a polyhedral set is a finite union of nonempty convex
sets**: the open simplices of a triangulation cut along the convex pieces of the removed set
that miss it. -/
theorem exists_hasPreconnectedCover_sdiff {X A : Set (Fin m → ℝ)} (hX : IsPolyhedralSet X)
    (hXc : IsCompact X) (hA : IsPolyhedralSet A) : ∃ n, HasPreconnectedCover (X \ A) n := by
  classical
  obtain ⟨k, P, hP, rfl⟩ := hA
  obtain ⟨K, hKf, hKX⟩ := hX.exists_simplicialComplex hXc
  obtain ⟨K', hK'K, hK'f, hK'⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hKf hP
  set oc : Finset (Fin m → ℝ) → Set (Fin m → ℝ) := fun s =>
    intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin m → ℝ)))
  set 𝓠 : Finset (Set (Fin m → ℝ)) :=
    (hK'f.toFinset.filter fun s => Disjoint (oc s) (⋃ i, P i)).image oc
  refine ⟨𝓠.card, 𝓠, le_rfl, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hQ
    have hsK := (hK'f.mem_toFinset.1 (Finset.mem_filter.1 hs).1)
    refine ⟨(convex_convexHull ℝ _).intrinsicInterior.isPreconnected,
      Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) ?_⟩
    exact convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 (K'.nonempty_of_mem_faces hsK))
  · ext z
    constructor
    · rintro ⟨Q, hQ, hzQ⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨hsK, hdis⟩ := Finset.mem_filter.1 hs
      refine ⟨?_, Set.disjoint_left.1 hdis hzQ⟩
      rw [← hKX, ← hK'K.space_eq]
      exact Geometry.SimplicialComplex.mem_space_iff.2
        ⟨s, hK'f.mem_toFinset.1 hsK, intrinsicInterior_subset hzQ⟩
    · rintro ⟨hzX, hzA⟩
      rw [← hKX, ← hK'K.space_eq] at hzX
      obtain ⟨s, hs, hzs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hzX
      obtain ⟨t, ht, -, hzt⟩ :=
        Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hs hzs
      have hdis : Disjoint (oc t) (⋃ i, P i) := by
        refine Set.disjoint_left.2 fun y hy hyP => ?_
        obtain ⟨i, hyi⟩ := mem_iUnion.1 hyP
        exact hzA (mem_iUnion.2 ⟨i, hK' t ht i ⟨y, hy, hyi⟩ (intrinsicInterior_subset hzt)⟩)
      exact ⟨oc t, Finset.mem_coe.2 (Finset.mem_image.2
        ⟨t, Finset.mem_filter.2 ⟨hK'f.mem_toFinset.2 ht, hdis⟩, rfl⟩), hzt⟩

theorem HasPreconnectedCover.mono {Y : Set (Fin m → ℝ)} {n n' : ℕ} (h : HasPreconnectedCover Y n)
    (hn : n ≤ n') : HasPreconnectedCover Y n' :=
  let ⟨𝓠, h₁, h₂, h₃⟩ := h
  ⟨𝓠, h₁.trans hn, h₂, h₃⟩

end Cover

/-! ### PL spheres do not lie in finitely many levels -/

section Levels

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}

/-- **A PL sphere does not lie in finitely many levels.** -/
theorem PLHomeo.not_subset_biUnion_level (hℓ : ℓ ≠ 0) {Y : Set (Fin 3 → ℝ)}
    (φ : PLHomeo Y (diskBoundary 3)) (R : Finset ℝ) :
    ¬ Y ⊆ ⋃ r ∈ R, {x : Fin 3 → ℝ | ℓ x = r} := by
  intro hsub
  have hY := φ.isPreconnected_of_diskBoundary_three
  have hYn := φ.nonempty_of_diskBoundary_three
  have hYc : IsCompact Y := φ.isCompact (isCompact_sphere 0 1)
  obtain ⟨F, hF, hYF⟩ := IsPreconnected.exists_subset_of_subset_sUnion hY hYn
    (((R : Set ℝ).toFinite).image fun r => {x : Fin 3 → ℝ | ℓ x = r})
    (by
      rintro F ⟨r, -, rfl⟩
      exact isClosed_eq ℓ.continuous continuous_const)
    (by
      rintro F ⟨r, -, rfl⟩ F' ⟨r', -, rfl⟩ hne
      refine Set.disjoint_left.2 fun x (hx : ℓ x = r) (hx' : ℓ x = r') => hne ?_
      rw [← hx, ← hx'])
    (by
      intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (hsub hx)
      exact ⟨_, ⟨r, Finset.mem_coe.2 hr, rfl⟩, hxr⟩)
  obtain ⟨r, -, rfl⟩ := hF
  have hconv : Convex ℝ {x : Fin 3 → ℝ | ℓ x = r} :=
    convex_hyperplane ℓ.isLinear r
  have he := (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo).eq_of_subset
    (isLocallyPlanar_setOf_apply_eq hℓ r) hYF hYc.isClosed hconv.isPreconnected hYn
  obtain ⟨P⟩ := exists_plHomeo_level hℓ r
  exact noncompact_univ (Fin 2 → ℝ) (P.symm.isCompact (he ▸ hYc))

end Levels

/-! ### The hole measure -/

section Hole

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

theorem mem_levelsCaps_iff {E : Set (Fin 3 → ℝ)} :
    E ∈ levelsCaps 𝓔 ℓ R ↔ E ∈ 𝓔 ∧ ∃ r ∈ R, E ⊆ {x | ℓ x = r} := Iff.rfl

/-- **Every walled piece has a preconnected cover of the complement of its caps at the levels of
`R`.** -/
theorem IsWalledPieceInput.exists_hasPreconnectedCover
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) :
    ∃ n, HasPreconnectedCover (X \ ⋃₀ levelsCaps 𝓔 ℓ R) n := by
  obtain ⟨φ⟩ := hI.sphere
  have hX := φ.symm.isPolyhedralSet (isPolyhedralSet_diskBoundary 3) (isCompact_sphere 0 1)
  have hA : IsPolyhedralSet (⋃₀ levelsCaps 𝓔 ℓ R) := by
    rw [sUnion_eq_biUnion]
    refine isPolyhedralSet_biUnion_of_finite
      (hI.caps.finite.subset fun E (hE : E ∈ levelsCaps 𝓔 ℓ R) => hE.1)
      fun E hE => ?_
    obtain ⟨Ψ⟩ := hI.caps.disk E hE.1
    exact (Ψ.symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
      (isCompact_closedDisk 2)).1
  exact exists_hasPreconnectedCover_sdiff hX.1 hX.2 hA

/-- **A hole compression with the hole measure.** In the situation of `exists_walled_hole_step`,
a preconnected cover of the complement of the caps at the levels of `R` by `n` sets splits into
covers of the corresponding complements in the two pieces by `n₁, n₂ ≥ 1` sets with
`n₁ + n₂ ≤ n`. -/
theorem exists_walled_hole_step_cover (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R ∅) {r : ℝ} (hr : r ∈ R) {D : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r}) (hCX : chartRim Ψ ⊆ X)
    (hcap : ∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ)
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ') {n : ℕ}
    (hcov : HasPreconnectedCover (X \ ⋃₀ levelsCaps 𝓔 ℓ R) n) :
    ∃ D₁ D₂ : Set (Fin 3 → ℝ), ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ n₁ + n₂ ≤ n ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₁ ∪ D) (insert D (capsOn 𝓔 D₁)) ∧
      IsWalledLevelData (D₁ ∪ D) (insert D (capsOn 𝓔 D₁)) ℓ R ∅ ∧
      HasPreconnectedCover ((D₁ ∪ D) \ ⋃₀ levelsCaps (insert D (capsOn 𝓔 D₁)) ℓ R) n₁ ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₂ ∪ D) (insert D (capsOn 𝓔 D₂)) ∧
      IsWalledLevelData (D₂ ∪ D) (insert D (capsOn 𝓔 D₂)) ℓ R ∅ ∧
      HasPreconnectedCover ((D₂ ∪ D) \ ⋃₀ levelsCaps (insert D (capsOn 𝓔 D₂)) ℓ R) n₂ ∧
      ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ D) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ D) B₂) →
        ∃ B, IsPLBallFilling 3 X B) := by
  classical
  obtain ⟨D₁, D₂, hU, hII, hI₁, hN₁, hI₂, hN₂, -, hglue⟩ :=
    exists_walled_hole_step hℓ hI hN hr Ψ hD hCX hcap hrim
  have hDX := hN.inter_eq_of_hole hr Ψ hD hCX hcap
  set C := chartRim Ψ
  set A := ⋃₀ levelsCaps 𝓔 ℓ R
  -- the hole circle lies in the caps at the levels of `R`
  have hCA : C ⊆ A := fun z hz => by
    rcases hN.slice r hr ⟨hCX hz, hD (chartRim_subset Ψ hz)⟩ with h | h
    · obtain ⟨E, ⟨hE, hEr⟩, hzE⟩ := mem_sUnion.1 h
      exact ⟨E, ⟨hE, r, hr, hEr⟩, hzE⟩
    · simp at h
  have hCD : C ⊆ D := chartRim_subset Ψ
  -- both sides are closed
  have hclosed : ∀ (Dⱼ : Set (Fin 3 → ℝ)), Dⱼ ⊆ X → C ⊆ Dⱼ →
      Nonempty (PLHomeo (Dⱼ ∪ D) (diskBoundary 3)) → IsClosed Dⱼ := fun Dⱼ hDX' hCj ⟨φ⟩ => by
    obtain ⟨φX⟩ := hI.sphere
    have h₁ := (φ.isCompact (isCompact_sphere 0 1)).isClosed
    have h₂ := (φX.isCompact (isCompact_sphere 0 1)).isClosed
    have he : Dⱼ = (Dⱼ ∪ D) ∩ X := by
      refine Subset.antisymm (fun z hz => ⟨Or.inl hz, hDX' hz⟩) ?_
      rintro z ⟨hz | hz, hzX⟩
      · exact hz
      · exact hCj (hDX ▸ (⟨hz, hzX⟩ : z ∈ D ∩ X))
    rw [he]
    exact h₁.inter h₂
  have hD₁X : D₁ ⊆ X := hU ▸ subset_union_left
  have hD₂X : D₂ ⊆ X := hU ▸ subset_union_right
  have hC₁ : C ⊆ D₁ := hII ▸ inter_subset_left
  have hC₂ : C ⊆ D₂ := hII ▸ inter_subset_right
  have hc₁ := hclosed D₁ hD₁X hC₁ hI₁.sphere
  have hc₂ := hclosed D₂ hD₂X hC₂ hI₂.sphere
  -- preconnected sets off the hole circle lie on one side
  have hside : ∀ T : Set (Fin 3 → ℝ), IsPreconnected T → T ⊆ X → T ∩ C = ∅ →
      T ⊆ D₁ ∨ T ⊆ D₂ := fun T hT hTX hTC =>
    isPreconnected_iff_subset_of_disjoint_closed.1 hT D₁ D₂ hc₁ hc₂ (hU.symm ▸ hTX)
      (hII.symm ▸ hTC)
  -- every cap lies on one side
  have hcapside : ∀ E ∈ 𝓔, E ⊆ D₁ ∨ E ⊆ D₂ := fun E hE => by
    obtain ⟨Ψ'⟩ := hI.caps.disk E hE
    have hEX := hI.caps.subset E hE
    rcases hside _ (isPreconnected_chartInterior Ψ') (fun z hz => hEX hz.1)
      (chartInterior_inter_eq_empty_of_subset_chartRim Ψ' (hrim E hE Ψ')) with h | h
    · exact Or.inl ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₁))
    · exact Or.inr ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₂))
  obtain ⟨𝓠, hcard, hQ, hQU⟩ := hcov
  have hQX : ∀ Q ∈ 𝓠, Q ⊆ X \ A := fun Q hQ' z hz => hQU ▸ (⟨Q, hQ', hz⟩ : z ∈ ⋃₀ ↑𝓠)
  have hQside : ∀ Q ∈ 𝓠, Q ⊆ D₁ ∨ Q ⊆ D₂ := fun Q hQ' =>
    hside Q (hQ Q hQ').1 (fun z hz => (hQX Q hQ' hz).1)
      (eq_empty_of_forall_notMem fun z ⟨hz, hzC⟩ => (hQX Q hQ' hz).2 (hCA hzC))
  -- the cover of one side
  have key : ∀ (Dⱼ Dₖ : Set (Fin 3 → ℝ)), Dⱼ ∩ Dₖ = C → Dⱼ ∪ Dₖ = X →
      (∀ E ∈ 𝓔, E ⊆ Dⱼ ∨ E ⊆ Dₖ) → (∀ Q ∈ 𝓠, Q ⊆ Dⱼ ∨ Q ⊆ Dₖ) →
      Nonempty (PLHomeo (Dⱼ ∪ D) (diskBoundary 3)) →
      0 < (𝓠.filter (· ⊆ Dⱼ)).card ∧
        ⋃₀ ((𝓠.filter (· ⊆ Dⱼ) : Finset _) : Set (Set (Fin 3 → ℝ))) =
          (Dⱼ ∪ D) \ ⋃₀ levelsCaps (insert D (capsOn 𝓔 Dⱼ)) ℓ R := by
    intro Dⱼ Dₖ hjk hjkU hE hQ' ⟨φ⟩
    have hDlev : D ∈ levelsCaps (insert D (capsOn 𝓔 Dⱼ)) ℓ R :=
      ⟨mem_insert _ _, r, hr, hD⟩
    -- a point of a cover set on the side `Dₖ` that lies in `Dⱼ` lies in the hole circle
    have hjC : ∀ z ∈ Dⱼ, z ∉ C → ∀ Q ∈ 𝓠, z ∈ Q → Q ⊆ Dⱼ := fun z hzj hzC Q hQ'' hzQ => by
      rcases hQ' Q hQ'' with h | h
      · exact h
      · exact (hzC (hjk ▸ (⟨hzj, h hzQ⟩ : z ∈ Dⱼ ∩ Dₖ))).elim
    have hcovj : ∀ z, z ∈ Dⱼ → z ∉ A → ∃ Q ∈ 𝓠, Q ⊆ Dⱼ ∧ z ∈ Q := fun z hzj hzA => by
      have hzC : z ∉ C := fun h => hzA (hCA h)
      have hz : z ∈ ⋃₀ (𝓠 : Set (Set (Fin 3 → ℝ))) := hQU ▸ ⟨hjkU ▸ Or.inl hzj, hzA⟩
      obtain ⟨Q, hQ'', hzQ⟩ := hz
      exact ⟨Q, hQ'', hjC z hzj hzC Q hQ'' hzQ, hzQ⟩
    refine ⟨?_, ?_⟩
    · -- the side is not covered by caps
      obtain ⟨z, hzj, hzA⟩ : ∃ z ∈ Dⱼ, z ∉ A := by
        by_contra hcon
        push Not at hcon
        refine φ.not_subset_biUnion_level hℓ R fun z hz => ?_
        have hzA : z ∈ A ∪ D := by
          rcases hz with hz | hz
          · exact Or.inl (hcon z hz)
          · exact Or.inr hz
        rcases hzA with ⟨E, ⟨-, r', hr', hEr⟩, hzE⟩ | hzD
        · exact mem_iUnion₂.2 ⟨r', hr', hEr hzE⟩
        · exact mem_iUnion₂.2 ⟨r, hr, hD hzD⟩
      obtain ⟨Q, hQ'', hQj, -⟩ := hcovj z hzj hzA
      exact Finset.card_pos.2 ⟨Q, Finset.mem_filter.2 ⟨hQ'', hQj⟩⟩
    · ext z
      constructor
      · rintro ⟨Q, hQ'', hzQ⟩
        obtain ⟨hQ𝓠, hQj⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hQ'')
        obtain ⟨hzX, hzA⟩ := hQX Q hQ𝓠 hzQ
        refine ⟨Or.inl (hQj hzQ), ?_⟩
        rintro ⟨E, ⟨hE | ⟨hE, -⟩, r', hr', hEr⟩, hzE⟩
        · subst hE
          exact hzA (hCA (hDX ▸ (⟨hzE, hzX⟩ : z ∈ E ∩ X)))
        · exact hzA ⟨E, ⟨hE, r', hr', hEr⟩, hzE⟩
      · rintro ⟨hz, hzA'⟩
        have hzD : z ∉ D := fun h => hzA' ⟨D, hDlev, h⟩
        have hzj : z ∈ Dⱼ := hz.resolve_right hzD
        have hzA : z ∉ A := by
          rintro ⟨E, ⟨hE𝓔, r', hr', hEr⟩, hzE⟩
          rcases hE E hE𝓔 with h | h
          · exact hzA' ⟨E, ⟨mem_insert_of_mem _ ⟨hE𝓔, h⟩, r', hr', hEr⟩, hzE⟩
          · exact hzD (hCD (hjk ▸ (⟨hzj, h hzE⟩ : z ∈ Dⱼ ∩ Dₖ)))
        obtain ⟨Q, hQ'', hQj, hzQ⟩ := hcovj z hzj hzA
        exact ⟨Q, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hQ'', hQj⟩), hzQ⟩
  obtain ⟨hpos₁, hU₁⟩ := key D₁ D₂ hII hU hcapside hQside hI₁.sphere
  obtain ⟨hpos₂, hU₂⟩ := key D₂ D₁ (inter_comm D₁ D₂ ▸ hII) (union_comm D₁ D₂ ▸ hU)
    (fun E hE => (hcapside E hE).symm) (fun Q hQ' => (hQside Q hQ').symm) hI₂.sphere
  -- no set of the cover lies on both sides
  have hdisj : Disjoint (𝓠.filter (· ⊆ D₁)) (𝓠.filter (· ⊆ D₂)) := by
    refine Finset.disjoint_left.2 fun Q h₁ h₂ => ?_
    obtain ⟨hQ𝓠, hQ₁⟩ := Finset.mem_filter.1 h₁
    obtain ⟨z, hz⟩ := (hQ Q hQ𝓠).2
    exact (hQX Q hQ𝓠 hz).2 (hCA (hII ▸ (⟨hQ₁ hz, (Finset.mem_filter.1 h₂).2 hz⟩ : z ∈ D₁ ∩ D₂)))
  have hsum : (𝓠.filter (· ⊆ D₁)).card + (𝓠.filter (· ⊆ D₂)).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans hcard
  refine ⟨D₁, D₂, _, _, hpos₁, hpos₂, hsum, hI₁, hN₁,
    ⟨_, le_rfl, fun Q hQ' => hQ Q (Finset.mem_filter.1 hQ').1, hU₁⟩, hI₂, hN₂,
    ⟨_, le_rfl, fun Q hQ' => hQ Q (Finset.mem_filter.1 hQ').1, hU₂⟩, hglue⟩

end Hole

/-! ### The inner induction for walled pieces without curves -/

section Induction

/-- **Hole disks** (planar topology; independent of the entry). If a walled piece without curves
minus its caps at a level `r ∈ R` is not preconnected, the level carries a hole disk: a planar PL
disk at `r` whose rim lies in the piece, which meets every cap only in its own rim, and whose rim
meets every cap only in the rim of that cap. These are exactly the hypotheses of the hole
compression `exists_walled_hole_step`. -/
def WalledHoleDisks (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) : Prop :=
  ∀ (H : Finset ℝ) (X : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ))),
    Nonempty (PLHomeo X (diskBoundary 3)) → IsWalledCapFamily ℓ H X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R ∅ → ∀ r ∈ R,
    ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}) →
    ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ {x | ℓ x = r} ∧
      chartRim Ψ ⊆ X ∧ (∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ) ∧
      ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ'

/-- **Localized base pieces** (from the entry). A walled piece without curves that, at every level
`r ∈ R`, stays connected off its caps at `r`, and therefore lies below all levels of `R`, above all
of them, or between two levels of `R` with none strictly between (`IsWalledLevelData.localize`),
bounds a ball. The inner case is `IsWalledPieceInput.exists_isPLBallFilling_of_transverse` (merge
chains and a transverse complex), the outer case
`IsWalledPieceInput.exists_isPLBallFilling_of_inter_level_eq_empty`. -/
def WalledSlabBaseAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    (∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    ((∀ r ∈ R, X ⊆ {x | ℓ x ≤ r}) ∨ (∀ r ∈ R, X ⊆ {x | r ≤ ℓ x}) ∨
      ∃ r₁ ∈ R, ∃ r₂ ∈ R, X ⊆ {x | r₁ ≤ ℓ x ∧ ℓ x ≤ r₂} ∧ ∀ r ∈ R, r ≤ r₁ ∨ r₂ ≤ r) →
    ∃ B, IsPLBallFilling 3 X B

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **The inner induction for walled pieces without curves.** Given hole disks and the localized
base pieces, every walled piece without curves bounds a ball. Strong induction on the size of a
preconnected cover of the piece minus its caps at the levels of `R`
(`exists_walled_hole_step_cover`). -/
theorem exists_isPLBallFilling_of_walled_noCurves (hℓ : ℓ ≠ 0) (hhole : WalledHoleDisks ℓ R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R ∅) : ∃ B, IsPLBallFilling 3 X B := by
  obtain ⟨n, hn⟩ := hI.exists_hasPreconnectedCover
  induction n using Nat.strong_induction_on generalizing H X 𝓔 with
  | _ n ih =>
    by_cases hc : ∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})
    · exact hbase H a b X 𝓔 hI hN hc (hN.localize hc)
    push Not at hc
    obtain ⟨r, hr, hnc⟩ := hc
    obtain ⟨D, Ψ, hD, hCX, hcap, hrim⟩ := hhole H X 𝓔 hI.sphere hI.caps hN r hr hnc
    obtain ⟨D₁, D₂, n₁, n₂, hp₁, hp₂, hsum, hI₁, hN₁, hc₁, hI₂, hN₂, hc₂, hglue⟩ :=
      exists_walled_hole_step_cover hℓ hI hN hr Ψ hD hCX hcap hrim hn
    exact hglue (ih n₁ (by omega) hI₁ hN₁ hc₁) (ih n₂ (by omega) hI₂ hN₂ hc₂)

end Induction

end FCT.Geometry
