module

public import FCT.Alexander.CompressionSide
public import FCT.Alexander.Triangulation

/-!
# The height induction (conditional on the base case)

The assembly of step 10 of the native Alexander theorem (PLAN §5.2 W3; Hatcher, *Notes on Basic
3-Manifold Topology*, proof of Theorem 1.1). A PL 2-sphere `S₀ ⊆ ℝ³` is triangulated by a finite
complex `K₀` with a linear height `ℓ` injective on the vertices
(`PLHomeo.exists_triangulation_injOn`). One level `r ∈ R₀` is chosen strictly between each pair of
vertex heights, at distance at least `3τ` from every vertex height. The induction runs over PL
spheres `S` (each with some finite triangulation `K`, `K.space = S`) and perturbed level sets
`R₀.image g` with `|g r - r| < τ`, on the intrinsic measure `levelMeasure S ℓ (R₀.image g)`:

* if some level meets `S`, the compression step `exists_compression_step` cuts `S` into two PL
  spheres `Dᵢ ∪ E` of smaller measure at perturbed levels (the `η`/`H` clause, with `η` below the
  slack `τ - |g r - r|` and `H` the vertex heights of a new triangulation of the piece); the caps `E`
  lie at the old levels, so every piece stays inside `K₀.space ∪ {ℓ ∈ H}` for a finite set `H` of
  cap heights, each within `τ` of a level of `R₀`;
* if no level meets `S`, then `S` lies in an open slab `a < ℓ < b` free of levels, which therefore
  contains at most one vertex of `K₀`, and the cap heights stay at distance `> τ` from it: this is
  the base case, stated as the named hypothesis **`AlexanderBaseCase`**.

Main results:
* `AlexanderBaseCase` (the base case, Hatcher's Lemma 1.2 in this setting; not proved here);
* **`ballFilling_three_of_baseCase`**: `AlexanderBaseCase → BallFilling 3`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### The base case -/

/-- **The base case of the height induction** (Hatcher, *Notes on Basic 3-Manifold Topology*,
Lemma 1.2, in the form produced by the induction). Let `K₀` be a finite complex whose space is a PL
2-sphere, `ℓ ≠ 0` a height injective on its vertices, and `H` a finite set of cap heights, none a
vertex height. Let `S` be a PL 2-sphere in the open slab `a < ℓ < b`, which contains at most one
vertex of `K₀`, every vertex height of `K₀` in the slab lying in `(c, d)` and no cap height in
`[c, d]`. If `S ⊆ K₀.space ∪ {ℓ ∈ H}` (pieces of `K₀.space` and horizontal caps), then `S` bounds a
PL ball.

The conclusion is Alexander's theorem for `S`, so the statement is true; the hypotheses are the
structure the induction guarantees for its pieces of measure zero. -/
def AlexanderBaseCase : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ (H : Finset ℝ), (∀ h ∈ H, ∀ v ∈ K₀.vertices, ℓ v ≠ h) →
    ∀ (a b c d : ℝ),
      (∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v ∈ Ioo a b → ℓ w ∈ Ioo a b → v = w) →
      (∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → ℓ v ∈ Ioo c d) → (∀ h ∈ H, h ∉ Icc c d) →
    ∀ (S : Set (Fin 3 → ℝ)), Nonempty (PLHomeo S (diskBoundary 3)) →
      S ⊆ {x | a < ℓ x ∧ ℓ x < b} → S ⊆ K₀.space ∪ {x | ℓ x ∈ H} →
      ∃ B, IsPLBallFilling 3 S B

/-! ### Auxiliary lemmas -/

/-- A finite family of positive reals has a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ η > 0, ∀ i ∈ s, η ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨η, hη, h⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min η (f a), lt_min hη (hf a (Finset.mem_insert_self a s)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

/-- A PL 2-sphere is connected. -/
theorem PLHomeo.isPreconnected_of_diskBoundary_three {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) : IsPreconnected S := by
  have h1 : IsPreconnected (diskBoundary 3) :=
    (isConnected_sphere (by rw [rank_fin_fun]; norm_num) 0 zero_le_one).isPreconnected
  have := isPreconnected_iff_preconnectedSpace.1 h1
  have : PreconnectedSpace S :=
    φ.homeo.symm.surjective.denseRange.preconnectedSpace φ.homeo.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 this

/-- A PL 2-sphere is nonempty. -/
theorem PLHomeo.nonempty_of_diskBoundary_three {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) : S.Nonempty := by
  obtain ⟨z, hz⟩ := diskBoundary_nonempty 3
  exact ⟨_, (φ.homeo.symm ⟨z, hz⟩).2⟩

/-- A height injective on the vertices of a triangulated PL 2-sphere is nonzero. -/
theorem ne_zero_of_injOn_vertices {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (φ : PLHomeo K.space (diskBoundary 3)) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hinj : InjOn ℓ K.vertices) : ℓ ≠ 0 := by
  rintro rfl
  have hV : K.vertices.Subsingleton := fun v hv w hw => hinj hv hw (by simp)
  have hS : K.space ⊆ K.vertices := by
    intro x hx
    rw [Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    have hsV : (s : Set (Fin 3 → ℝ)) ⊆ K.vertices := by
      rw [Geometry.SimplicialComplex.vertices_eq]
      exact subset_biUnion_of_mem (u := fun t : Finset (Fin 3 → ℝ) => (t : Set (Fin 3 → ℝ))) hs
    rw [(hV.anti hsV).convex.convexHull_eq] at hxs
    exact hsV hxs
  have hp : (fun _ => (1 : ℝ) : Fin 3 → ℝ) ∈ diskBoundary 3 := by
    simp [diskBoundary, pi_norm_const]
  have hq : (fun _ => (-1 : ℝ) : Fin 3 → ℝ) ∈ diskBoundary 3 := by
    simp [diskBoundary, pi_norm_const]
  have he := hV (hS (φ.homeo.symm ⟨_, hp⟩).2) (hS (φ.homeo.symm ⟨_, hq⟩).2)
  have he' := congrArg (fun z : diskBoundary 3 => (z : Fin 3 → ℝ) 0)
    (φ.homeo.symm.injective (Subtype.ext he))
  norm_num at he'

/-- **A compact connected set missing finitely many levels lies in an open slab free of them.** -/
theorem exists_slab_of_inter_level_eq_empty {S : Set (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hc : IsCompact S) (hp : IsPreconnected S) (hn : S.Nonempty) {R : Finset ℝ}
    (hR : ∀ r ∈ R, S ∩ {x | ℓ x = r} = ∅) :
    ∃ a b : ℝ, (∀ x ∈ S, a < ℓ x ∧ ℓ x < b) ∧ ∀ r ∈ R, r ∉ Ioo a b := by
  classical
  obtain ⟨x₀, hx₀⟩ := hn
  have hI : IsPreconnected (ℓ '' S) := hp.image _ ℓ.continuous.continuousOn
  have hmiss : ∀ r ∈ R, r ∉ ℓ '' S := by
    rintro r hr ⟨y, hy, rfl⟩
    have : y ∈ S ∩ {x | ℓ x = ℓ y} := ⟨hy, rfl⟩
    rw [hR _ hr] at this
    exact this
  obtain ⟨m, hm⟩ := (hc.image ℓ.continuous).isBounded.bddBelow
  obtain ⟨M, hM⟩ := (hc.image ℓ.continuous).isBounded.bddAbove
  have hlo : ∀ r ∈ insert (m - 1) (R.filter (· < ℓ x₀)), ∀ x ∈ S, r < ℓ x := by
    intro r hr x hx
    rcases Finset.mem_insert.1 hr with rfl | hr
    · linarith [hm (mem_image_of_mem ℓ hx)]
    · rw [Finset.mem_filter] at hr
      by_contra hle
      push Not at hle
      exact hmiss r hr.1 (hI.Icc_subset (mem_image_of_mem ℓ hx) (mem_image_of_mem ℓ hx₀)
        ⟨hle, hr.2.le⟩)
  have hhi : ∀ r ∈ insert (M + 1) (R.filter (ℓ x₀ < ·)), ∀ x ∈ S, ℓ x < r := by
    intro r hr x hx
    rcases Finset.mem_insert.1 hr with rfl | hr
    · linarith [hM (mem_image_of_mem ℓ hx)]
    · rw [Finset.mem_filter] at hr
      by_contra hle
      push Not at hle
      exact hmiss r hr.1 (hI.Icc_subset (mem_image_of_mem ℓ hx₀) (mem_image_of_mem ℓ hx)
        ⟨hr.2.le, hle⟩)
  refine ⟨(insert (m - 1) (R.filter (· < ℓ x₀))).max' (Finset.insert_nonempty _ _),
    (insert (M + 1) (R.filter (ℓ x₀ < ·))).min' (Finset.insert_nonempty _ _),
    fun x hx => ⟨hlo _ (Finset.max'_mem _ _) x hx, hhi _ (Finset.min'_mem _ _) x hx⟩,
    fun r hr hab => ?_⟩
  rcases lt_trichotomy r (ℓ x₀) with h | h | h
  · exact (Finset.le_max' _ r (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, h⟩))).not_gt
      hab.1
  · exact hmiss r hr ⟨x₀, hx₀, h.symm⟩
  · exact (Finset.min'_le _ r (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, h⟩))).not_gt
      hab.2

/-! ### The induction -/

section Induction

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {R₀ : Finset ℝ} {τ : ℝ}

/-- The measure-zero case: a PL sphere in the induction missing all its levels is a base case. -/
theorem exists_isPLBallFilling_of_levels_empty (hB : AlexanderBaseCase)
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) (hτ : 0 < τ)
    (hsep : ∀ r ∈ R₀, ∀ v ∈ K₀.vertices, 3 * τ ≤ |r - ℓ v|)
    (hbetw : ∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v < ℓ w → ∃ r ∈ R₀, ℓ v < r ∧ r < ℓ w)
    {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) {g : ℝ → ℝ} {H : Finset ℝ}
    (hg : ∀ r ∈ R₀, |g r - r| < τ) (hH : ∀ h ∈ H, ∃ r ∈ R₀, |h - r| < τ)
    (hsub : S ⊆ K₀.space ∪ {x | ℓ x ∈ H})
    (hempty : ∀ r ∈ R₀.image g, S ∩ {x | ℓ x = r} = ∅) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  obtain ⟨a, b, hab, hR⟩ := exists_slab_of_inter_level_eq_empty
    φ.isPolyhedralSet_of_diskBoundary.2 φ.isPreconnected_of_diskBoundary_three
    φ.nonempty_of_diskBoundary_three hempty
  -- a level of `R₀` between two vertex heights stays between them after the perturbation
  have hmid : ∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v < ℓ w → ℓ v ∈ Ioo a b →
      ℓ w ∈ Ioo a b → False := by
    intro v hv w hw hvw hva hwa
    obtain ⟨r, hr, hvr, hrw⟩ := hbetw v hv w hw hvw
    have h1 := hsep r hr v hv
    have h2 := hsep r hr w hw
    rw [abs_of_pos (sub_pos.2 hvr)] at h1
    rw [abs_of_neg (sub_neg.2 hrw)] at h2
    have h3 := abs_lt.1 (hg r hr)
    exact hR (g r) (Finset.mem_image_of_mem g hr)
      ⟨by linarith [hva.1], by linarith [hwa.2]⟩
  have hsing : ∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v ∈ Ioo a b → ℓ w ∈ Ioo a b →
      v = w := by
    intro v hv w hw hva hwa
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hinj hv hw h)) with h | h
    · exact hmid v hv w hw h hva hwa
    · exact hmid w hw v hv h hwa hva
  -- cap heights are far from vertex heights
  have hfar : ∀ h ∈ H, ∀ v ∈ K₀.vertices, 2 * τ < |h - ℓ v| := by
    intro h hh v hv
    obtain ⟨r, hr, hhr⟩ := hH h hh
    have h1 := hsep r hr v hv
    have h2 := abs_sub_le r h (ℓ v)
    rw [abs_sub_comm r h] at h2
    linarith
  have hHoff : ∀ h ∈ H, ∀ v ∈ K₀.vertices, ℓ v ≠ h := fun h hh v hv he => by
    have := hfar h hh v hv
    rw [he, sub_self, abs_zero] at this
    linarith
  by_cases hp : ∃ p ∈ K₀.vertices, ℓ p ∈ Ioo a b
  · obtain ⟨p, hp, hpab⟩ := hp
    refine hB K₀ hK₀f hK₀ ℓ hℓ hinj H hHoff a b (ℓ p - τ) (ℓ p + τ) hsing
      (fun v hv hva => ?_) (fun h hh hcd => ?_) S ⟨φ⟩ (fun x hx => hab x hx) hsub
    · rw [hsing v hv p hp hva hpab]
      exact ⟨by linarith, by linarith⟩
    · have := hfar h hh p hp
      have : |h - ℓ p| ≤ τ := abs_sub_le_iff.2 ⟨by linarith [hcd.2], by linarith [hcd.1]⟩
      linarith
  · push Not at hp
    have hc : ∀ h ∈ H, h < (insert 0 H).max' (Finset.insert_nonempty _ _) + 1 := fun h hh =>
      (Finset.le_max' _ h (Finset.mem_insert_of_mem hh)).trans_lt (lt_add_one _)
    exact hB K₀ hK₀f hK₀ ℓ hℓ hinj H hHoff a b _ ((insert 0 H).max' (Finset.insert_nonempty _ _) + 2) hsing (fun v hv hva => absurd hva (hp v hv))
      (fun h hh hcd => (hc h hh).not_ge (mem_Icc.1 hcd).1) S ⟨φ⟩ (fun x hx => hab x hx) hsub

/-- **The height induction.** Every PL sphere `K.space` of the induction (levels `R₀.image g`
within `τ` of `R₀` and off the vertices of `K`, caps at heights within `τ` of `R₀`) bounds a PL
ball, by strong induction on its measure. -/
theorem exists_isPLBallFilling_of_measure (hB : AlexanderBaseCase)
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) (hτ : 0 < τ)
    (hsep : ∀ r ∈ R₀, ∀ v ∈ K₀.vertices, 3 * τ ≤ |r - ℓ v|)
    (hbetw : ∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v < ℓ w → ∃ r ∈ R₀, ℓ v < r ∧ r < ℓ w) :
    ∀ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (g : ℝ → ℝ) (H : Finset ℝ),
      K.faces.Finite → Nonempty (PLHomeo K.space (diskBoundary 3)) →
      (∀ r ∈ R₀, |g r - r| < τ) → (∀ r ∈ R₀, ∀ v ∈ K.vertices, ℓ v ≠ g r) →
      (∀ h ∈ H, ∃ r ∈ R₀, |h - r| < τ) → K.space ⊆ K₀.space ∪ {x | ℓ x ∈ H} →
      levelMeasure K.space ℓ (R₀.image g) = n → ∃ B, IsPLBallFilling 3 K.space B := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K g H hKf hK hg hoff hH hsub hμ
  obtain ⟨φ⟩ := hK
  by_cases hex : ∃ r ∈ R₀.image g, (K.space ∩ {x | ℓ x = r}).Nonempty
  swap
  · exact exists_isPLBallFilling_of_levels_empty hB hK₀f hK₀ hℓ hinj hτ hsep hbetw φ hg hH hsub
      fun r hr => not_nonempty_iff_eq_empty.1 fun h => hex ⟨r, hr, h⟩
  obtain ⟨r₀, hr₀, hne⟩ := hex
  have hoff' : ∀ r ∈ R₀.image g, ∀ v ∈ K.vertices, ℓ v ≠ r := by
    intro r hr v hv
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hr
    exact hoff r' hr' v hv
  obtain ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, hS₁, hS₂, hdec, hrec⟩ :=
    exists_compression_step hKf φ hℓ hoff' hr₀ hne
  obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.1 hr₀
  have piece : ∀ D : Set (Fin 3 → ℝ), D ⊆ K.space →
      Nonempty (PLHomeo (D ∪ E) (diskBoundary 3)) →
      (∀ η > 0, ∀ H' : Finset ℝ, ∃ f : ℝ → ℝ, (∀ r ∈ R₀.image g, |f r - r| < η ∧ f r ∉ H') ∧
        levelMeasure (D ∪ E) ℓ ((R₀.image g).image f) + 1 ≤
          levelMeasure K.space ℓ (R₀.image g)) →
      ∃ B, IsPLBallFilling 3 (D ∪ E) B := by
    intro D hD hDE hdecD
    obtain ⟨ψ⟩ := hDE
    obtain ⟨hPp, hPc⟩ := ψ.isPolyhedralSet_of_diskBoundary
    obtain ⟨K', hK'f, hK'⟩ := hPp.exists_simplicialComplex hPc
    obtain ⟨η, hη, hηle⟩ :=
      exists_pos_forall_le R₀ (fun r => τ - |g r - r|) fun r hr => sub_pos.2 (hg r hr)
    obtain ⟨f, hf, hfμ⟩ := hdecD η hη ((finite_vertices_of_finite hK'f).toFinset.image ℓ)
    rw [Finset.image_image] at hfμ
    rw [← hK']
    refine ih _ (by rw [hK']; omega) K' (f ∘ g) (insert (g r₁) H) hK'f (hK' ▸ ⟨ψ⟩)
      (fun r hr => ?_) (fun r hr v hv he => ?_) (fun h hh => ?_) ?_ rfl
    · have h1 := (hf (g r) (Finset.mem_image_of_mem g hr)).1
      have h2 := hηle r hr
      have h3 := abs_sub_le (f (g r)) (g r) r
      simp only [Function.comp_apply]
      linarith
    · refine (hf (g r) (Finset.mem_image_of_mem g hr)).2 ?_
      rw [Function.comp_apply] at he
      rw [← he]
      exact Finset.mem_image_of_mem ℓ ((Set.Finite.mem_toFinset _).2 hv)
    · rcases Finset.mem_insert.1 hh with rfl | hh
      · exact ⟨r₁, hr₁, hg r₁ hr₁⟩
      · exact hH h hh
    · rw [hK']
      rintro x (hx | hx)
      · rcases hsub (hD hx) with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Finset.mem_insert_of_mem hx)
      · exact Or.inr (by
          rw [mem_ofPred_eq, hc.level hx]
          exact Finset.mem_insert_self _ _)
  have hD₁ : D₁ ⊆ K.space := hc.union_eq ▸ subset_union_left
  have hD₂ : D₂ ⊆ K.space := hc.union_eq ▸ subset_union_right
  exact hrec (piece D₁ hD₁ hS₁ fun η hη H' => (hdec η hη H').1)
    (piece D₂ hD₂ hS₂ fun η hη H' => (hdec η hη H').2)

end Induction

/-- **Alexander's theorem from its base case.** If `AlexanderBaseCase` holds, every PL 2-sphere in
`ℝ³` bounds a PL ball: `BallFilling 3`. -/
theorem ballFilling_three_of_baseCase (hB : AlexanderBaseCase) : BallFilling 3 := by
  classical
  intro S ⟨φ⟩
  obtain ⟨K₀, hK₀f, rfl, ℓ, hinj⟩ := φ.exists_triangulation_injOn
  have hℓ := ne_zero_of_injOn_vertices φ hinj
  have hVf := finite_vertices_of_finite hK₀f
  -- the vertex heights, and one level strictly between each pair of them, off the vertex heights
  obtain ⟨Vh, hVh⟩ : ∃ Vh : Finset ℝ, Vh = hVf.toFinset.image ℓ := ⟨_, rfl⟩
  have hmemV : ∀ v ∈ K₀.vertices, ℓ v ∈ Vh := fun v hv =>
    hVh ▸ Finset.mem_image_of_mem ℓ ((Set.Finite.mem_toFinset _).2 hv)
  have hpick : ∀ s t : ℝ, s < t → ∃ x, s < x ∧ x < t ∧ x ∉ Vh := fun s t hst => by
    obtain ⟨x, hx, hxV⟩ := (Set.Ioo_infinite hst).exists_notMem_finset Vh
    exact ⟨x, hx.1, hx.2, hxV⟩
  choose! pick hpick using hpick
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : Finset ℝ,
      R₀ = ((Vh ×ˢ Vh).filter fun p => p.1 < p.2).image fun p => pick p.1 p.2 := ⟨_, rfl⟩
  have hR₀V : ∀ r ∈ R₀, ∀ v ∈ K₀.vertices, 0 < |r - ℓ v| := by
    intro r hr v hv
    rw [hR₀, Finset.mem_image] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    rw [Finset.mem_filter] at hp
    refine abs_pos.2 (sub_ne_zero.2 fun he => (hpick p.1 p.2 hp.2).2.2 ?_)
    rw [he]
    exact hmemV v hv
  obtain ⟨τ₃, hτ₃, hτ₃le⟩ := exists_pos_forall_le (R₀ ×ˢ hVf.toFinset)
    (fun q => |q.1 - ℓ q.2|) fun q hq => by
      rw [Finset.mem_product, Set.Finite.mem_toFinset] at hq
      exact hR₀V q.1 hq.1 q.2 hq.2
  have hsep : ∀ r ∈ R₀, ∀ v ∈ K₀.vertices, 3 * (τ₃ / 3) ≤ |r - ℓ v| := fun r hr v hv => by
    rw [mul_div_cancel₀ _ three_ne_zero]
    exact hτ₃le (r, v) (Finset.mem_product.2 ⟨hr, (Set.Finite.mem_toFinset _).2 hv⟩)
  have hbetw : ∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v < ℓ w →
      ∃ r ∈ R₀, ℓ v < r ∧ r < ℓ w := fun v hv w hw hvw => by
    refine ⟨pick (ℓ v) (ℓ w), ?_, (hpick _ _ hvw).1, (hpick _ _ hvw).2.1⟩
    rw [hR₀, Finset.mem_image]
    exact ⟨(ℓ v, ℓ w), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hmemV v hv, hmemV w hw⟩, hvw⟩,
      rfl⟩
  refine exists_isPLBallFilling_of_measure hB hK₀f ⟨φ⟩ hℓ hinj (div_pos hτ₃ three_pos) hsep
    hbetw _ K₀ id ∅ hK₀f ⟨φ⟩ (fun r _ => by simpa using div_pos hτ₃ three_pos)
    (fun r hr v hv he => (hR₀V r hr v hv).ne' (by rw [he]; simp))
    (fun h hh => absurd hh (Finset.notMem_empty h)) subset_union_left rfl

end FCT.Geometry
