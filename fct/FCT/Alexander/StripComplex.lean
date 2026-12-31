module

public import TauCeti.Analysis.Convex.SimplicialComplex.Glue
public import TauCeti.Analysis.Convex.Extreme

/-!
# Strip complexes

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the
transverse complexes near the levels (`WalledLevelTransverseAt`, `WalledSlabTransverseAt` in
`FCT.Alexander.WalledSlabFlat`; W3 brief §49b). Those ask for a finite simplicial complex without
vertices in a closed band of heights whose space is a given surface inside the band. Near the band
the surface is a union of convex polygons crossing it, and cutting them just outside the band
leaves trapezoids with two vertices on each of the two cut levels. Here such trapezoids are
triangulated, each by one diagonal, into one finite complex whose vertices are the corners:

* **Strips** (`IsSlabStrip ℓ t₁ t₂ a b c d`): the trapezoid `convexHull {a, b, c, d}` with bottom
  side `[a, b]` on the level `ℓ = t₁`, top side `[d, c]` on the level `ℓ = t₂`, and `c - d` a
  positive multiple of `b - a` (so the two parallel sides run the same way and the trapezoid is
  convex). Its diagonal `[a, c]` splits it into the triangles `{a, b, c}` and `{a, c, d}`
  (`IsSlabStrip.convexHull_eq_union`), which are affinely independent
  (`IsSlabStrip.affineIndependent_abc`, `IsSlabStrip.affineIndependent_acd`) and meet in the
  diagonal (`IsSlabStrip.convexHull_inter_subset`): a linear functional vanishing along the diagonal
  is positive at `b` and negative at `d` (`IsSlabStrip.exists_linearMap`).
* **The strip lemma** (**`exists_simplicialComplex_of_slabStrips`**): finitely many strips of the
  same slab which pairwise meet inside the convex hull of a set of common corners containing no
  opposite pair `{b, d}` of either strip (in particular in a common side, a common corner, or not
  at all) form, triangulated by their diagonals, a finite simplicial complex whose space is their
  union and whose vertices are their corners, so every vertex lies on one of the two levels.
* **No vertex in the band** (**`exists_simplicialComplex_of_slabStrips_band`**): for `t₁ < s₁` and
  `s₂ < t₂`, no vertex has its height in `[s₁, s₂]`.

Own proofs. Only Mathlib and `TauCeti` are imported.
-/

@[expose] public section

open Set

namespace FCT.Geometry

section Strip

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ℓ : E →ₗ[ℝ] ℝ} {t₁ t₂ : ℝ} {a b c d : E}

/-- A **strip** of the slab `t₁ ≤ ℓ ≤ t₂`: the corners of the trapezoid `convexHull {a, b, c, d}`
with bottom side `[a, b]` on the level `t₁`, top side `[d, c]` on the level `t₂`, and `c - d` a
positive multiple of `b - a`. -/
structure IsSlabStrip (ℓ : E →ₗ[ℝ] ℝ) (t₁ t₂ : ℝ) (a b c d : E) : Prop where
  bot_a : ℓ a = t₁
  bot_b : ℓ b = t₁
  top_c : ℓ c = t₂
  top_d : ℓ d = t₂
  ne : a ≠ b
  par : ∃ μ : ℝ, 0 < μ ∧ c - d = μ • (b - a)

/-- **A functional across the diagonal**: a linear functional vanishing on `c - a`, positive on
`b - a` and negative on `d - a`. -/
theorem IsSlabStrip.exists_linearMap (h : IsSlabStrip ℓ t₁ t₂ a b c d) (ht : t₁ < t₂) :
    ∃ f : E →ₗ[ℝ] ℝ, f c = f a ∧ f a < f b ∧ f d < f a := by
  obtain ⟨μ, hμ, hcd⟩ := h.par
  have hu : b - a ≠ 0 := sub_ne_zero.2 h.ne.symm
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  set κ : ℝ := (-μ - ψ (d - a)) / (t₂ - t₁)
  have hne : t₂ - t₁ ≠ 0 := (sub_pos.2 ht).ne'
  refine ⟨ψ + κ • ℓ, ?_, ?_, ?_⟩
  · have hc : c = d + μ • (b - a) := by rw [← hcd]; abel
    have : ψ (d - a) + κ * (t₂ - t₁) = -μ := by
      simp only [κ]; field_simp; ring
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_sub] at hψ this ⊢
    rw [hc, map_add, map_add, map_smul, map_smul, map_sub, map_sub, hψ, h.top_d, h.bot_a, h.bot_b]
    linear_combination this
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_sub] at hψ ⊢
    rw [h.bot_a, h.bot_b]
    linarith
  · have : ψ (d - a) + κ * (t₂ - t₁) = -μ := by
      simp only [κ]; field_simp; ring
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_sub] at this ⊢
    rw [h.top_d, h.bot_a] at *
    linarith

/-- Three points, two of them on an affine subspace and the third off it, as a `Finset`. -/
theorem affineIndependent_finset_triple [DecidableEq E] {p₁ p₂ p₃ : E} (h : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    AffineIndependent ℝ ((↑) : ({p₁, p₂, p₃} : Finset E) → E) := by
  classical
  have hr := h.range
  have he : Set.range ![p₁, p₂, p₃] = (({p₁, p₂, p₃} : Finset E) : Set E) := by
    ext x
    simp [Matrix.range_cons, Matrix.range_empty, or_comm, or_left_comm]
  rw [he] at hr
  exact hr

/-- The level of `ℓ` through `x` as an affine subspace. -/
theorem mem_mk'_ker_iff {x y : E} : y ∈ AffineSubspace.mk' x (LinearMap.ker ℓ) ↔ ℓ y = ℓ x := by
  rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]

theorem IsSlabStrip.affineIndependent_abc [DecidableEq E] (h : IsSlabStrip ℓ t₁ t₂ a b c d) (ht : t₁ < t₂) :
    AffineIndependent ℝ ((↑) : ({a, b, c} : Finset E) → E) :=
  affineIndependent_finset_triple <| affineIndependent_of_ne_of_mem_of_mem_of_notMem
    (s := AffineSubspace.mk' a (LinearMap.ker ℓ)) (p₃ := c) h.ne (mem_mk'_ker_iff.2 rfl)
    (mem_mk'_ker_iff.2 (h.bot_b.trans h.bot_a.symm))
    (fun hc => by rw [mem_mk'_ker_iff, h.top_c, h.bot_a] at hc; exact ht.ne' hc)

theorem IsSlabStrip.ne_cd (h : IsSlabStrip ℓ t₁ t₂ a b c d) : c ≠ d := by
  obtain ⟨μ, hμ, hcd⟩ := h.par
  intro he
  rw [he, sub_self, eq_comm, smul_eq_zero] at hcd
  exact hcd.elim hμ.ne' (sub_ne_zero.2 h.ne.symm)

theorem IsSlabStrip.affineIndependent_acd [DecidableEq E] (h : IsSlabStrip ℓ t₁ t₂ a b c d) (ht : t₁ < t₂) :
    AffineIndependent ℝ ((↑) : ({a, c, d} : Finset E) → E) :=
  affineIndependent_finset_triple <| affineIndependent_of_ne_of_notMem_of_mem_of_mem
    (s := AffineSubspace.mk' c (LinearMap.ker ℓ)) (p₁ := a) h.ne_cd
    (fun ha => by rw [mem_mk'_ker_iff, h.top_c, h.bot_a] at ha; exact ht.ne ha)
    (mem_mk'_ker_iff.2 rfl) (mem_mk'_ker_iff.2 (h.top_d.trans h.top_c.symm))

/-- **The two triangles of a strip meet in its diagonal.** -/
theorem IsSlabStrip.convexHull_inter_subset (h : IsSlabStrip ℓ t₁ t₂ a b c d) (ht : t₁ < t₂) :
    convexHull ℝ ({a, b, c} : Set E) ∩ convexHull ℝ {a, c, d} ⊆ convexHull ℝ {a, c} := by
  obtain ⟨f, hfc, hfb, hfd⟩ := h.exists_linearMap ht
  have hle : ∀ x ∈ convexHull ℝ ({a, b, c} : Set E), (-f) x ≤ -f a := by
    intro x hx
    have : convexHull ℝ ({a, b, c} : Set E) ⊆ {y | f a ≤ f y} :=
      convexHull_min (by
        rintro y (rfl | rfl | rfl) <;> simp only [mem_ofPred_eq] <;> linarith)
        ((convex_halfSpace_ge f.isLinear (f a)))
    simpa using this hx
  have hext := LinearMap.isExtreme_setOf_eq_of_le (-f) hle
  rintro x ⟨hx₁, hx₂⟩
  have hfx : f x = f a := by
    have h₂ : convexHull ℝ ({a, c, d} : Set E) ⊆ {y | f y ≤ f a} :=
      convexHull_min (by
        rintro y (rfl | rfl | rfl) <;> simp only [mem_ofPred_eq] <;> linarith)
        ((convex_halfSpace_le f.isLinear (f a)))
    have := hle x hx₁
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
    exact le_antisymm (h₂ hx₂) this
  have hxB : x ∈ {y ∈ convexHull ℝ ({a, b, c} : Set E) | (-f) y = -f a} :=
    ⟨hx₁, by simp [hfx]⟩
  refine convexHull_mono ?_ (hext.convexHull_inter_subset subset_rfl ⟨hx₁, hxB⟩)
  rintro y ⟨hy, -, hyf⟩
  rcases hy with rfl | rfl | rfl
  · exact Or.inl rfl
  · simp only [LinearMap.neg_apply, neg_inj] at hyf
    exact absurd hyf hfb.ne'
  · exact Or.inr rfl

/-- A convex combination of three points lies in their convex hull. -/
theorem combo_mem_convexHull_triple {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (x y z : E) :
    α • x + β • y + γ • z ∈ convexHull ℝ ({x, y, z} : Set E) := by
  have := (convex_convexHull ℝ ({x, y, z} : Set E)).sum_mem (t := Finset.univ)
    (w := ![α, β, γ]) (z := ![x, y, z])
    (fun i _ => by fin_cases i <;> simpa)
    (by simp [Fin.sum_univ_succ, ← add_assoc, hs])
    (fun i _ => by
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  simpa [Fin.sum_univ_succ, add_assoc] using this

/-- **A strip is the union of its two triangles** `{a, b, c}` and `{a, c, d}`. -/
theorem IsSlabStrip.convexHull_eq_union (h : IsSlabStrip ℓ t₁ t₂ a b c d) :
    convexHull ℝ ({a, b, c, d} : Set E) = convexHull ℝ {a, b, c} ∪ convexHull ℝ {a, c, d} := by
  refine subset_antisymm ?_ (union_subset (convexHull_mono (by intro x; simp; tauto))
    (convexHull_mono (by intro x; simp; tauto)))
  obtain ⟨μ, hμ, hcd⟩ := h.par
  have hd : d = c - μ • (b - a) := by rw [← hcd]; abel
  set W : Set E := {x | ∃ α β γ δ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + β + γ + δ = 1 ∧
    x = α • a + β • b + γ • c + δ • d}
  have hW : convexHull ℝ ({a, b, c, d} : Set E) ⊆ W := by
    refine convexHull_min ?_ ?_
    · rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by simp⟩
      · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by simp⟩
      · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by simp⟩
      · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by simp⟩
    · rintro x ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hs, rfl⟩ y ⟨α', β', γ', δ', hα', hβ', hγ', hδ', hs',
        rfl⟩ s t hs0 ht0 hst
      refine ⟨s * α + t * α', s * β + t * β', s * γ + t * γ', s * δ + t * δ', by positivity,
        by positivity, by positivity, by positivity, by linear_combination s * hs + t * hs' + hst,
        by module⟩
  intro x hx
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hs, rfl⟩ := hW hx
  rcases le_total (δ * μ) β with hle | hle
  · left
    have := combo_mem_convexHull_triple (α := α + δ * μ) (β := β - δ * μ) (γ := γ + δ)
      (by positivity) (sub_nonneg.2 hle) (by positivity) (by linear_combination hs) a b c
    convert this using 1
    rw [hd]
    module
  · right
    have hβμ : β / μ ≤ δ := by rw [div_le_iff₀ hμ]; linarith
    have := combo_mem_convexHull_triple (α := α + β) (β := γ + β / μ) (γ := δ - β / μ)
      (by positivity) (by positivity) (sub_nonneg.2 hβμ) (by linear_combination hs) a c d
    convert this using 1
    have hb : b = a + μ⁻¹ • (c - d) := by
      rw [hcd, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]; abel
    rw [hb, div_eq_mul_inv]
    module

/-- The two triangles of a strip, `{a, b, c}` for `false` and `{a, c, d}` for `true`. -/
def stripTriangle [DecidableEq E] (a b c d : E) : Bool → Finset E
  | false => {a, b, c}
  | true => {a, c, d}

omit [AddCommGroup E] [Module ℝ E] in
theorem stripTriangle_subset [DecidableEq E] (a b c d : E) (s : Bool) :
    stripTriangle a b c d s ⊆ {a, b, c, d} := by
  cases s <;> intro x <;> simp [stripTriangle] <;> tauto

theorem IsSlabStrip.affineIndependent_stripTriangle [DecidableEq E]
    (h : IsSlabStrip ℓ t₁ t₂ a b c d) (ht : t₁ < t₂) (s : Bool) :
    AffineIndependent ℝ ((↑) : stripTriangle a b c d s → E) := by
  cases s
  · exact h.affineIndependent_abc ht
  · exact h.affineIndependent_acd ht

/-- The two triangles of a strip meet properly. -/
theorem IsSlabStrip.convexHull_stripTriangle_inter [DecidableEq E]
    (h : IsSlabStrip ℓ t₁ t₂ a b c d) (ht : t₁ < t₂) (s s' : Bool) :
    convexHull ℝ (stripTriangle a b c d s : Set E) ∩ convexHull ℝ (stripTriangle a b c d s') ⊆
      convexHull ℝ ((stripTriangle a b c d s : Set E) ∩ stripTriangle a b c d s') := by
  have key : convexHull ℝ ({a, b, c} : Set E) ∩ convexHull ℝ {a, c, d} ⊆
      convexHull ℝ (({a, b, c} : Set E) ∩ {a, c, d}) :=
    (h.convexHull_inter_subset ht).trans (convexHull_mono (by
      rintro x (rfl | rfl) <;> simp))
  cases s <;> cases s' <;> simp only [stripTriangle, Finset.coe_insert, Finset.coe_singleton,
    inter_self, subset_refl]
  · exact key
  · rw [inter_comm, inter_comm ({a, c, d} : Set E)]; exact key

/-- A triangle of a strip meets the convex hull of a set of corners without the opposite pair
`{b, d}` inside the convex hull of the common corners. -/
theorem IsSlabStrip.convexHull_stripTriangle_inter_convexHull [DecidableEq E]
    (h : IsSlabStrip ℓ t₁ t₂ a b c d) (ht : t₁ < t₂) (s : Bool) {W : Finset E}
    (hW : W ⊆ {a, b, c, d}) (hbd : b ∉ W ∨ d ∉ W) :
    convexHull ℝ (stripTriangle a b c d s : Set E) ∩ convexHull ℝ (W : Set E) ⊆
      convexHull ℝ ((stripTriangle a b c d s ∩ W : Finset E) : Set E) := by
  obtain ⟨s', hs'⟩ : ∃ s', W ⊆ stripTriangle a b c d s' := by
    rcases hbd with hb | hd
    · refine ⟨true, fun x hx => ?_⟩
      have := hW hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [stripTriangle, Finset.mem_insert, Finset.mem_singleton]
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx hb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · refine ⟨false, fun x hx => ?_⟩
      have := hW hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [stripTriangle, Finset.mem_insert, Finset.mem_singleton]
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx hd
  rintro x ⟨hx, hxW⟩
  have h₁ : x ∈ convexHull ℝ ((stripTriangle a b c d s ∩ stripTriangle a b c d s' : Finset E) :
      Set E) := by
    rw [Finset.coe_inter]
    exact h.convexHull_stripTriangle_inter ht s s'
      ⟨hx, convexHull_mono (Finset.coe_subset.2 hs') hxW⟩
  have h₂ := ((h.affineIndependent_stripTriangle ht s').convexHull_inter
    (t₁ := stripTriangle a b c d s ∩ stripTriangle a b c d s') Finset.inter_subset_right hs').ge
    ⟨h₁, hxW⟩
  refine convexHull_mono ?_ h₂
  intro y hy
  simp only [Finset.coe_inter, mem_inter_iff, Finset.mem_coe] at hy ⊢
  exact ⟨hy.1.1, hy.2⟩

/-- **The strip lemma.** Finitely many strips of the slab `t₁ ≤ ℓ ≤ t₂` which pairwise meet
inside the convex hull of a set `W` of common corners containing neither opposite pair `{b, d}`
(for instance in a common side, a common corner, or not at all), triangulated by their diagonals
`[a, c]`, form a finite simplicial complex whose space is the union of the strips and whose
vertices are corners, so lie on the two levels. -/
theorem exists_simplicialComplex_of_slabStrips [DecidableEq E] {ι : Type*} [Finite ι]
    (ht : t₁ < t₂) {a b c d : ι → E} (hs : ∀ i, IsSlabStrip ℓ t₁ t₂ (a i) (b i) (c i) (d i))
    (hm : ∀ i j, i ≠ j → ∃ W : Finset E, W ⊆ {a i, b i, c i, d i} ∧
      W ⊆ {a j, b j, c j, d j} ∧ (b i ∉ W ∨ d i ∉ W) ∧ (b j ∉ W ∨ d j ∉ W) ∧
      convexHull ℝ ({a i, b i, c i, d i} : Set E) ∩ convexHull ℝ {a j, b j, c j, d j} ⊆
        convexHull ℝ (W : Set E)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧
      K.space = ⋃ i, convexHull ℝ ({a i, b i, c i, d i} : Set E) ∧
      K.vertices = ⋃ i, ({a i, b i, c i, d i} : Set E) ∧
      (∀ v ∈ K.vertices, ℓ v = t₁ ∨ ℓ v = t₂) ∧ ∀ s ∈ K.faces, s.card ≤ 3 := by
  set σ : ι × Bool → Finset E := fun k => stripTriangle (a k.1) (b k.1) (c k.1) (d k.1) k.2
  have hsub : ∀ k : ι × Bool, (σ k : Set E) ⊆ {a k.1, b k.1, c k.1, d k.1} := fun k x hx => by
    have := stripTriangle_subset (a k.1) (b k.1) (c k.1) (d k.1) k.2 hx
    simpa using this
  have hindep : ∀ k, AffineIndependent ℝ ((↑) : σ k → E) := fun k =>
    (hs k.1).affineIndependent_stripTriangle ht k.2
  have hinter : ∀ k l, convexHull ℝ ↑(σ k) ∩ convexHull ℝ ↑(σ l) ⊆
      convexHull ℝ ((σ k : Set E) ∩ σ l) := by
    rintro ⟨i, s⟩ ⟨j, s'⟩ x ⟨hx, hx'⟩
    rcases eq_or_ne i j with rfl | hij
    · exact (hs i).convexHull_stripTriangle_inter ht s s' ⟨hx, hx'⟩
    obtain ⟨W, hWi, hWj, hbi, hbj, hW⟩ := hm i j hij
    have hxW : x ∈ convexHull ℝ (W : Set E) :=
      hW ⟨convexHull_mono (hsub (i, s)) hx, convexHull_mono (hsub (j, s')) hx'⟩
    have h₁ := (hs i).convexHull_stripTriangle_inter_convexHull ht s hWi hbi ⟨hx, hxW⟩
    have h₂ := (hs j).convexHull_stripTriangle_inter_convexHull ht s' hWj hbj ⟨hx', hxW⟩
    -- `W` is affinely independent, as a set of corners of one triangle of strip `i`
    obtain ⟨s'', hs''⟩ : ∃ s'', W ⊆ stripTriangle (a i) (b i) (c i) (d i) s'' := by
      rcases hbi with hb | hd
      · refine ⟨true, fun y hy => ?_⟩
        have := hWi hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        simp only [stripTriangle, Finset.mem_insert, Finset.mem_singleton]
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hy hb
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · refine ⟨false, fun y hy => ?_⟩
        have := hWi hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        simp only [stripTriangle, Finset.mem_insert, Finset.mem_singleton]
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hy hd
    have hWind : AffineIndependent ℝ ((↑) : W → E) :=
      ((hs i).affineIndependent_stripTriangle ht s'').mono (Finset.coe_subset.2 hs'')
    have h₃ := (hWind.convexHull_inter (t₁ := σ (i, s) ∩ W) (t₂ := σ (j, s') ∩ W)
      Finset.inter_subset_right Finset.inter_subset_right).ge ⟨h₁, h₂⟩
    refine convexHull_mono ?_ h₃
    intro y hy
    simp only [Finset.coe_inter, mem_inter_iff, Finset.mem_coe] at hy ⊢
    exact ⟨hy.1.1, hy.2.1⟩
  refine ⟨Geometry.SimplicialComplex.ofSimplices σ hindep hinter, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Set.finite_iUnion fun k : ι × Bool => (σ k).powerset.finite_toSet).subset ?_
    intro t ht'
    obtain ⟨-, k, hk⟩ := Geometry.SimplicialComplex.mem_ofSimplices_faces.1 ht'
    exact mem_iUnion.2 ⟨k, Finset.mem_coe.2 (Finset.mem_powerset.2 hk)⟩
  · rw [Geometry.SimplicialComplex.space_ofSimplices]
    ext x
    simp only [mem_iUnion, Prod.exists, Bool.exists_bool]
    refine exists_congr fun i => ?_
    rw [(hs i).convexHull_eq_union]
    simp [σ, stripTriangle]
  · rw [Geometry.SimplicialComplex.vertices_ofSimplices]
    ext x
    simp only [mem_iUnion, Prod.exists, Bool.exists_bool]
    refine exists_congr fun i => ?_
    simp [σ, stripTriangle]
    tauto
  · intro v hv
    rw [Geometry.SimplicialComplex.vertices_ofSimplices] at hv
    obtain ⟨k, hk⟩ := mem_iUnion.1 hv
    have := hsub k hk
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl (hs k.1).bot_a
    · exact Or.inl (hs k.1).bot_b
    · exact Or.inr (hs k.1).top_c
    · exact Or.inr (hs k.1).top_d
  · intro t ht'
    obtain ⟨-, k, hk⟩ := Geometry.SimplicialComplex.mem_ofSimplices_faces.1 ht'
    refine (Finset.card_le_card hk).trans ?_
    rcases k with ⟨i, _ | _⟩ <;> exact Finset.card_le_three

/-- **The strip lemma, no vertex in the band**: as `exists_simplicialComplex_of_slabStrips`, for
strips of a slab `t₁ ≤ ℓ ≤ t₂` around a band `[s₁, s₂]` with `t₁ < s₁` and `s₂ < t₂`. -/
theorem exists_simplicialComplex_of_slabStrips_band [DecidableEq E] {ι : Type*} [Finite ι]
    (ht : t₁ < t₂) {s₁ s₂ : ℝ} (h₁ : t₁ < s₁) (h₂ : s₂ < t₂) {a b c d : ι → E}
    (hs : ∀ i, IsSlabStrip ℓ t₁ t₂ (a i) (b i) (c i) (d i))
    (hm : ∀ i j, i ≠ j → ∃ W : Finset E, W ⊆ {a i, b i, c i, d i} ∧
      W ⊆ {a j, b j, c j, d j} ∧ (b i ∉ W ∨ d i ∉ W) ∧ (b j ∉ W ∨ d j ∉ W) ∧
      convexHull ℝ ({a i, b i, c i, d i} : Set E) ∩ convexHull ℝ {a j, b j, c j, d j} ⊆
        convexHull ℝ (W : Set E)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧
      K.space = ⋃ i, convexHull ℝ ({a i, b i, c i, d i} : Set E) ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc s₁ s₂) ∧ ∀ s ∈ K.faces, s.card ≤ 3 := by
  obtain ⟨K, hKf, hK, -, hv, hcard⟩ := exists_simplicialComplex_of_slabStrips ht hs hm
  refine ⟨K, hKf, hK, fun v hv' hvI => ?_, hcard⟩
  rcases hv v hv' with h | h <;> rw [h] at hvI
  · exact absurd hvI.1 (not_le.2 h₁)
  · exact absurd hvI.2 (not_le.2 h₂)

end Strip

end FCT.Geometry
