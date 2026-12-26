module

public import FCT.Alexander.CapBase

/-!
# The height induction with cap families, and the reduction to one vertex

The height induction of the native Alexander theorem (PLAN §5.2 W3, step 10; Hatcher, *Notes on
Basic 3-Manifold Topology*, proof of Theorem 1.1) of `FCT.Alexander.HeightInduction`, run with a
stronger invariant: besides `S ⊆ K₀.space ∪ {ℓ ∈ H}`, every piece carries a **cap family**
(`IsCapFamily`, CapBase.lean) covering its part off `K₀.space`. The caps of a piece are the
compressing disks of earlier steps: they are planar PL disks of the piece, pairwise disjoint, and a
compression at a level off the cap heights sends each old cap to exactly one of the two new pieces
(`IsCapFamily.compress`). The levels are also kept off the cap heights.

The pieces of measure zero are then the hypothesis **`AlexanderCapBaseCase`**: `AlexanderBaseCase`
with the cap family. When the slab contains no vertex of `K₀`, it holds by the vertex-free case
`exists_isPLBallFilling_of_vertexFree` (CapBase.lean), whatever the cap clusters; the remaining case
is **`AlexanderOneVertexCase`**, in which exactly one vertex `p` of `K₀` has its height in the
slab, the cap heights stay out of `[c, d] ∋ ℓ p`, and `S ⊆ K₀.space ∪ ⋃ caps`.

Main results:
* `alexanderCapBaseCase_of_oneVertexCase : AlexanderOneVertexCase → AlexanderCapBaseCase`;
* `ballFilling_three_of_capBaseCase : AlexanderCapBaseCase → BallFilling 3`;
* **`ballFilling_three_of_oneVertexCase : AlexanderOneVertexCase → BallFilling 3`**, and so
  **`alexanderBaseCase_of_oneVertexCase : AlexanderOneVertexCase → AlexanderBaseCase`**;
* the three named hypotheses are each equivalent to `BallFilling 3`
  (`alexanderOneVertexCase_iff`, `alexanderCapBaseCase_iff`, `alexanderBaseCase_iff`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### The base cases -/

/-- **The base case of the height induction with cap families.** As `AlexanderBaseCase`, but the
part of `S` off `K₀.space` is covered by a cap family `𝓔` at the heights `H`: finitely many pairwise
disjoint planar PL disks of `S`. -/
def AlexanderCapBaseCase : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ (H : Finset ℝ), (∀ h ∈ H, ∀ v ∈ K₀.vertices, ℓ v ≠ h) →
    ∀ (a b c d : ℝ),
      (∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v ∈ Ioo a b → ℓ w ∈ Ioo a b → v = w) →
      (∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → ℓ v ∈ Ioo c d) → (∀ h ∈ H, h ∉ Icc c d) →
    ∀ (S : Set (Fin 3 → ℝ)), Nonempty (PLHomeo S (diskBoundary 3)) →
      S ⊆ {x | a < ℓ x ∧ ℓ x < b} →
    ∀ (𝓔 : Set (Set (Fin 3 → ℝ))), IsCapFamily ℓ H S 𝓔 → S ⊆ K₀.space ∪ ⋃₀ 𝓔 →
      ∃ B, IsPLBallFilling 3 S B

/-- **The one-vertex base case** (the input of Plan S, the saddle and extremum vertex models). Let
`K₀` triangulate a PL 2-sphere, `ℓ ≠ 0` injective on its vertices, and let exactly one vertex `p`
have its height in the open slab `a < ℓ < b`, with `ℓ p ∈ (c, d)`. Let `S` be a PL sphere in the
slab with a cap family `𝓔` at heights `H`, none a vertex height and none in `[c, d]`, such that
`S ⊆ K₀.space ∪ ⋃ 𝓔`. Then `S` bounds a PL ball.

Near `p`, in the slab `c ≤ ℓ ≤ d`, the sphere `S` lies in `K₀.space`. The caps are finitely many
pairwise disjoint planar PL disks of `S`, each at a height of `H`; they may come in clusters at
several nearby heights. The conclusion is Alexander's theorem for `S`, so the statement is true
(`alexanderOneVertexCase_iff`). -/
def AlexanderOneVertexCase : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ (H : Finset ℝ), (∀ h ∈ H, ∀ v ∈ K₀.vertices, ℓ v ≠ h) →
    ∀ (a b c d : ℝ),
      (∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v ∈ Ioo a b → ℓ w ∈ Ioo a b → v = w) →
      (∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → ℓ v ∈ Ioo c d) → (∀ h ∈ H, h ∉ Icc c d) →
    ∀ p ∈ K₀.vertices, ℓ p ∈ Ioo a b →
    ∀ (S : Set (Fin 3 → ℝ)), Nonempty (PLHomeo S (diskBoundary 3)) →
      S ⊆ {x | a < ℓ x ∧ ℓ x < b} →
    ∀ (𝓔 : Set (Set (Fin 3 → ℝ))), IsCapFamily ℓ H S 𝓔 → S ⊆ K₀.space ∪ ⋃₀ 𝓔 →
      ∃ B, IsPLBallFilling 3 S B

/-- **The base case reduces to its one-vertex case**: a slab with no vertex is the vertex-free
case `exists_isPLBallFilling_of_vertexFree`. -/
theorem alexanderCapBaseCase_of_oneVertexCase (h : AlexanderOneVertexCase) :
    AlexanderCapBaseCase := by
  intro K₀ hK₀f hK₀ ℓ hℓ hinj H hH a b c d hsing hcd hHcd S hS hSab 𝓔 h𝓔 hcov
  by_cases hp : ∃ p ∈ K₀.vertices, ℓ p ∈ Ioo a b
  · obtain ⟨p, hp, hpab⟩ := hp
    exact h K₀ hK₀f hK₀ ℓ hℓ hinj H hH a b c d hsing hcd hHcd p hp hpab S hS hSab 𝓔 h𝓔 hcov
  · push Not at hp
    exact exists_isPLBallFilling_of_vertexFree hK₀f hK₀ hℓ hp hS hSab h𝓔 hcov

/-! ### Cap families under compression -/

namespace IsCapFamily

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S X : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- A cap family of `S` restricts to a cap family of `S` at any finer set of heights. -/
theorem mono_heights (h : IsCapFamily ℓ H S 𝓔) {H' : Finset ℝ} (hH : H ⊆ H') :
    IsCapFamily ℓ H' S 𝓔 :=
  ⟨h.finite, h.subset, fun E hE => by
    obtain ⟨r, hr, hEr⟩ := h.level E hE
    exact ⟨r, hH hr, hEr⟩, h.disk, h.disjoint⟩

/-- **Caps under a compression.** Let `S = D ∪ D'` with closed `D`, `D'` meeting in the level
`{ℓ = r}`, where `r` is not a cap height, and let `E` be a PL disk in that level. Every cap of `S`
lies in `D` or in `D'`, and the caps in `D` together with `E` form a cap family of `D ∪ E`, covering
its part off `X` if the caps of `S` cover the part of `S` off `X`. -/
theorem compress (h : IsCapFamily ℓ H S 𝓔) (hcov : S ⊆ X ∪ ⋃₀ 𝓔) {r : ℝ} (hr : r ∉ H)
    {D D' E : Set (Fin 3 → ℝ)} (hDD' : D ∪ D' = S) (hI : D ∩ D' ⊆ {x | ℓ x = r})
    (hDc : IsClosed D) (hD'c : IsClosed D') (Ψ : PLHomeo E (closedDisk 2))
    (hE : E ⊆ {x | ℓ x = r}) :
    IsCapFamily ℓ (insert r H) (D ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) ∧
      D ∪ E ⊆ X ∪ ⋃₀ insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D} := by
  classical
  -- caps miss the level `r`
  have hoff : ∀ E' ∈ 𝓔, ∀ x ∈ E', ℓ x ≠ r := fun E' hE' x hx hxr => by
    obtain ⟨s, hs, hE's⟩ := h.level E' hE'
    rw [show ℓ x = s from hE's hx] at hxr
    exact hr (hxr ▸ hs)
  -- every cap lies on one side
  have hside : ∀ E' ∈ 𝓔, E' ⊆ D ∨ E' ⊆ D' := fun E' hE' => by
    obtain ⟨Φ⟩ := h.disk E' hE'
    refine isPreconnected_iff_subset_of_disjoint_closed.1 Φ.isPreconnected_of_closedDisk D D'
      hDc hD'c (hDD' ▸ h.subset E' hE') (eq_empty_of_forall_notMem fun x hx => ?_)
    exact hoff E' hE' x hx.1 (hI hx.2)
  refine ⟨⟨(h.finite.subset fun E' (hE' : E' ∈ {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) => hE'.1).insert E, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro E' (rfl | hE')
    · exact subset_union_right
    · exact hE'.2.trans subset_union_left
  · rintro E' (rfl | hE')
    · exact ⟨r, Finset.mem_insert_self r H, hE⟩
    · obtain ⟨s, hs, hE's⟩ := h.level E' hE'.1
      exact ⟨s, Finset.mem_insert_of_mem hs, hE's⟩
  · rintro E' (rfl | hE')
    · exact ⟨Ψ⟩
    · exact h.disk E' hE'.1
  · refine (h.disjoint.subset fun E' (hE' : E' ∈ {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) => hE'.1).insert fun E' hE' hne => ?_
    exact Set.disjoint_left.2 fun x hxE hxE' => hoff E' hE'.1 x hxE' (hE hxE)
  · rintro x (hx | hx)
    · rcases hcov (hDD' ▸ subset_union_left hx) with hxX | hxC
      · exact Or.inl hxX
      · obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 hxC
        rcases hside E' hE' with hD | hD'
        · exact Or.inr (mem_sUnion.2 ⟨E', Or.inr ⟨hE', hD⟩, hxE'⟩)
        · exact absurd (hI ⟨hx, hD' hxE'⟩) (hoff E' hE' x hxE')
    · exact Or.inr (mem_sUnion.2 ⟨E, Or.inl rfl, hx⟩)

end IsCapFamily

/-! ### The induction -/

section Induction

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {R₀ : Finset ℝ} {τ : ℝ}

/-- The measure-zero case: a PL sphere of the induction missing all its levels is a base case with
caps. -/
theorem exists_isPLBallFilling_of_levels_empty_caps (hB : AlexanderCapBaseCase)
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) (hτ : 0 < τ)
    (hsep : ∀ r ∈ R₀, ∀ v ∈ K₀.vertices, 3 * τ ≤ |r - ℓ v|)
    (hbetw : ∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v < ℓ w → ∃ r ∈ R₀, ℓ v < r ∧ r < ℓ w)
    {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) {g : ℝ → ℝ} {H : Finset ℝ}
    {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hg : ∀ r ∈ R₀, |g r - r| < τ) (hH : ∀ h ∈ H, ∃ r ∈ R₀, |h - r| < τ)
    (h𝓔 : IsCapFamily ℓ H S 𝓔) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔)
    (hempty : ∀ r ∈ R₀.image g, S ∩ {x | ℓ x = r} = ∅) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  obtain ⟨a, b, hab, hR⟩ := exists_slab_of_inter_level_eq_empty
    φ.isPolyhedralSet_of_diskBoundary.2 φ.isPreconnected_of_diskBoundary_three
    φ.nonempty_of_diskBoundary_three hempty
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
      (fun v hv hva => ?_) (fun h hh hcd => ?_) S ⟨φ⟩ (fun x hx => hab x hx) 𝓔 h𝓔 hcov
    · rw [hsing v hv p hp hva hpab]
      exact ⟨by linarith, by linarith⟩
    · have := hfar h hh p hp
      have : |h - ℓ p| ≤ τ := abs_sub_le_iff.2 ⟨by linarith [hcd.2], by linarith [hcd.1]⟩
      linarith
  · push Not at hp
    have hc : ∀ h ∈ H, h < (insert 0 H).max' (Finset.insert_nonempty _ _) + 1 := fun h hh =>
      (Finset.le_max' _ h (Finset.mem_insert_of_mem hh)).trans_lt (lt_add_one _)
    exact hB K₀ hK₀f hK₀ ℓ hℓ hinj H hHoff a b _
      ((insert 0 H).max' (Finset.insert_nonempty _ _) + 2) hsing (fun v hv hva => absurd hva (hp v hv))
      (fun h hh hcd => (hc h hh).not_ge (mem_Icc.1 hcd).1) S ⟨φ⟩ (fun x hx => hab x hx) 𝓔 h𝓔 hcov

/-- **The height induction with cap families.** Every PL sphere `K.space` of the induction (levels
`R₀.image g` within `τ` of `R₀`, off the vertices of `K` and off the cap heights; caps at heights
within `τ` of `R₀`, forming a cap family covering the part of `K.space` off `K₀.space`) bounds a PL
ball, by strong induction on its measure. -/
theorem exists_isPLBallFilling_of_measure_caps (hB : AlexanderCapBaseCase)
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) (hτ : 0 < τ)
    (hsep : ∀ r ∈ R₀, ∀ v ∈ K₀.vertices, 3 * τ ≤ |r - ℓ v|)
    (hbetw : ∀ v ∈ K₀.vertices, ∀ w ∈ K₀.vertices, ℓ v < ℓ w → ∃ r ∈ R₀, ℓ v < r ∧ r < ℓ w) :
    ∀ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (g : ℝ → ℝ) (H : Finset ℝ)
      (𝓔 : Set (Set (Fin 3 → ℝ))),
      K.faces.Finite → Nonempty (PLHomeo K.space (diskBoundary 3)) →
      (∀ r ∈ R₀, |g r - r| < τ) → (∀ r ∈ R₀, ∀ v ∈ K.vertices, ℓ v ≠ g r) →
      (∀ r ∈ R₀, g r ∉ H) → (∀ h ∈ H, ∃ r ∈ R₀, |h - r| < τ) →
      IsCapFamily ℓ H K.space 𝓔 → K.space ⊆ K₀.space ∪ ⋃₀ 𝓔 →
      levelMeasure K.space ℓ (R₀.image g) = n → ∃ B, IsPLBallFilling 3 K.space B := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K g H 𝓔 hKf hK hg hoff hgH hH h𝓔 hcov hμ
  obtain ⟨φ⟩ := hK
  by_cases hex : ∃ r ∈ R₀.image g, (K.space ∩ {x | ℓ x = r}).Nonempty
  swap
  · exact exists_isPLBallFilling_of_levels_empty_caps hB hK₀f hK₀ hℓ hinj hτ hsep hbetw φ hg hH
      h𝓔 hcov fun r hr => not_nonempty_iff_eq_empty.1 fun h => hex ⟨r, hr, h⟩
  obtain ⟨r₀, hr₀, hne⟩ := hex
  have hoff' : ∀ r ∈ R₀.image g, ∀ v ∈ K.vertices, ℓ v ≠ r := by
    intro r hr v hv
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hr
    exact hoff r' hr' v hv
  obtain ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, hS₁, hS₂, hdec, hrec⟩ :=
    exists_compression_step hKf φ hℓ hoff' hr₀ hne
  obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.1 hr₀
  have hrim : chartRim Ψ ⊆ {x | ℓ x = g r₁} := (chartRim_subset Ψ).trans hc.level
  have piece : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = K.space → D ∩ D' = chartRim Ψ →
      IsClosed D → IsClosed D' → Nonempty (PLHomeo (D ∪ E) (diskBoundary 3)) →
      (∀ η > 0, ∀ H' : Finset ℝ, ∃ f : ℝ → ℝ, (∀ r ∈ R₀.image g, |f r - r| < η ∧ f r ∉ H') ∧
        levelMeasure (D ∪ E) ℓ ((R₀.image g).image f) + 1 ≤
          levelMeasure K.space ℓ (R₀.image g)) →
      ∃ B, IsPLBallFilling 3 (D ∪ E) B := by
    intro D D' hDD' hI hDc hD'c hDE hdecD
    obtain ⟨hcap, hcov'⟩ := h𝓔.compress hcov (hgH r₁ hr₁) hDD' (hI ▸ hrim) hDc hD'c Ψ hc.level
    obtain ⟨ψ⟩ := hDE
    obtain ⟨hPp, hPc⟩ := ψ.isPolyhedralSet_of_diskBoundary
    obtain ⟨K', hK'f, hK'⟩ := hPp.exists_simplicialComplex hPc
    obtain ⟨η, hη, hηle⟩ :=
      exists_pos_forall_le R₀ (fun r => τ - |g r - r|) fun r hr => sub_pos.2 (hg r hr)
    obtain ⟨f, hf, hfμ⟩ := hdecD η hη
      ((finite_vertices_of_finite hK'f).toFinset.image ℓ ∪ insert (g r₁) H)
    rw [Finset.image_image] at hfμ
    rw [← hK']
    refine ih _ (by rw [hK']; omega) K' (f ∘ g) (insert (g r₁) H) _ hK'f (hK' ▸ ⟨ψ⟩)
      (fun r hr => ?_) (fun r hr v hv he => ?_) (fun r hr hm => ?_) (fun h hh => ?_)
      (hK' ▸ hcap) (hK' ▸ hcov') rfl
    · have h1 := (hf (g r) (Finset.mem_image_of_mem g hr)).1
      have h2 := hηle r hr
      have h3 := abs_sub_le (f (g r)) (g r) r
      simp only [Function.comp_apply]
      linarith
    · refine (hf (g r) (Finset.mem_image_of_mem g hr)).2 (Finset.mem_union_left _ ?_)
      rw [Function.comp_apply] at he
      rw [← he]
      exact Finset.mem_image_of_mem ℓ ((Set.Finite.mem_toFinset _).2 hv)
    · exact (hf (g r) (Finset.mem_image_of_mem g hr)).2 (Finset.mem_union_right _ hm)
    · rcases Finset.mem_insert.1 hh with rfl | hh
      · exact ⟨r₁, hr₁, hg r₁ hr₁⟩
      · exact hH h hh
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  exact hrec (piece D₁ D₂ hc.union_eq hc.disks_inter hD₁c hD₂c hS₁ fun η hη H' =>
      (hdec η hη H').1)
    (piece D₂ D₁ (by rw [union_comm]; exact hc.union_eq) (by rw [inter_comm]; exact hc.disks_inter)
      hD₂c hD₁c hS₂ fun η hη H' => (hdec η hη H').2)

end Induction

/-- **Alexander's theorem from its base case with caps.** -/
theorem ballFilling_three_of_capBaseCase (hB : AlexanderCapBaseCase) : BallFilling 3 := by
  classical
  intro S ⟨φ⟩
  obtain ⟨K₀, hK₀f, rfl, ℓ, hinj⟩ := φ.exists_triangulation_injOn
  have hℓ := ne_zero_of_injOn_vertices φ hinj
  have hVf := finite_vertices_of_finite hK₀f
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
  refine exists_isPLBallFilling_of_measure_caps hB hK₀f ⟨φ⟩ hℓ hinj (div_pos hτ₃ three_pos) hsep
    hbetw _ K₀ id ∅ ∅ hK₀f ⟨φ⟩ (fun r _ => by simpa using div_pos hτ₃ three_pos)
    (fun r hr v hv he => (hR₀V r hr v hv).ne' (by rw [he]; simp))
    (fun r _ h => absurd h (Finset.notMem_empty _))
    (fun h hh => absurd hh (Finset.notMem_empty h)) (IsCapFamily.empty ℓ ∅ _)
    (by rw [sUnion_empty, union_empty]) rfl

/-- **Alexander's theorem from its one-vertex base case.** -/
theorem ballFilling_three_of_oneVertexCase (h : AlexanderOneVertexCase) : BallFilling 3 :=
  ballFilling_three_of_capBaseCase (alexanderCapBaseCase_of_oneVertexCase h)

/-- **`AlexanderBaseCase` reduces to its one-vertex case.** Its conclusion is Alexander's theorem
for `S`, which follows from `BallFilling 3`. -/
theorem alexanderBaseCase_of_oneVertexCase (h : AlexanderOneVertexCase) : AlexanderBaseCase :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ => ballFilling_three_of_oneVertexCase h hS

/-- The one-vertex base case is equivalent to Alexander's theorem. -/
theorem alexanderOneVertexCase_iff : AlexanderOneVertexCase ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_oneVertexCase,
    fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ => h hS⟩

/-- The base case with caps is equivalent to Alexander's theorem. -/
theorem alexanderCapBaseCase_iff : AlexanderCapBaseCase ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_capBaseCase,
    fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ => h hS⟩

/-- The base case of HeightInduction.lean is equivalent to Alexander's theorem. -/
theorem alexanderBaseCase_iff : AlexanderBaseCase ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_baseCase, fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ => h hS⟩

end FCT.Geometry
