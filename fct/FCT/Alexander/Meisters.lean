module

public import FCT.Alexander.SimplePolygon
public import TauCeti.Topology.JordanCurve.Sides

/-!
# Ears of simple polygons and the planar PL Schoenflies theorem for polygons

Every simple polygon in `ℝ²` is PL-standard (`IsSimplePolygon.isPLStandard`), hence bounds a PL
ball filling (`IsSimplePolygon.exists_isPLBallFilling`): the planar PL Schoenflies theorem for
polygons, and the polygon case of `BallFilling 2` (PLAN §5.2 W3, step 5). The proof cuts off ears
(`IsPLStandard.of_ear`, `FCT.Alexander.Ear`) and shows that simple polygons have them
(`hasCleanEars_isSimplePolygon`).

**Ears.** An *inner ear* (`IsInnerEar`) of a vertex cycle on a side `In` is a vertex `b` with
neighbours `a`, `c` in nondegenerate position whose triangle `abc` meets the other edges only in
`a` and `c`, and whose points off the polygon lie in `In`. The existence proof is G. H. Meisters'
two-ears theorem (*Polygons have ears*, Amer. Math. Monthly 82 (1975), 648–651), by induction on
the number of vertices: at the lexicographically lowest vertex `b`, either the triangle is clean,
or the vertex of the rest in the triangle closest to `b` (in the coordinates of the triangle)
gives a diagonal `[b, v]` meeting the polygon only in its endpoints
(`IsSimplePolygon.clean_or_diagonal`, `std_clean_or_diagonal`), which splits the polygon into two
shorter simple polygons (`IsSimplePolygon.step_clean`, `IsSimplePolygon.step_diagonal`). Ears of
the pieces away from the diagonal are ears of the whole polygon, as they lie on the inner side of
their piece and the other piece on its outer side (`HasInnerEars.transfer`).

**Sides without the Jordan curve theorem.** The sides come from the induction itself: a
PL-standard set is carried by an ambient homeomorphism onto the frontier of a solid polytope, so
it has a bounded preconnected side and another side (`IsPLStandard.exists_isSidePair`, with
Tau Ceti's `IsSidePair`). The induction proves PL-standardness and the existence of two inner ears
(`HasInnerEars`: for every edge, an ear on a given bounded side, away from that edge) together.
Locally at a lowest vertex the bounded side is the convex sector between the two edges and the
other side the rest (`eventually_mem_sides_earChart`), which is what decides on which side the
pieces lie.

Only Mathlib and `TauCeti` are imported (with the siblings `FCT.Alexander.SimplePolygon` and
`FCT.Alexander.Ear`).
-/

@[expose] public section

open Set Topology Filter Bornology Metric TauCeti

namespace FCT.Geometry

/-! ### Compactness of polygons -/

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isCompact_segment (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

theorem isCompact_pathSet : ∀ l : List E, IsCompact (pathSet l)
  | [] => isCompact_empty
  | [_] => isCompact_singleton
  | p :: q :: l => (isCompact_segment p q).union (isCompact_pathSet (q :: l))

theorem isCompact_polygonSet : ∀ l : List E, IsCompact (polygonSet l)
  | [] => isCompact_empty
  | p :: l => isCompact_pathSet (p :: (l ++ [p]))

end Compact

/-! ### Sides of PL-standard sets -/

section Sides

variable {n : ℕ}

/-- **A PL-standard set has a bounded preconnected side.** If an ambient homeomorphism carries
`S` onto the frontier of a solid polytope `Q`, the preimages of the interior and the exterior of
`Q` are a pair of sides of `S`, the first bounded and preconnected. -/
theorem IsPLStandard.exists_isSidePair {S : Set (Fin n → ℝ)} (hS : IsPLStandard n S) :
    ∃ In Out : Set (Fin n → ℝ), IsSidePair S In Out ∧ IsBounded In ∧ IsPreconnected In := by
  obtain ⟨h, -, Q, hQ, hhS⟩ := hS univ isOpen_univ convex_univ (subset_univ S)
  set g := h.symm.toHomeomorph
  have hS' : S = g '' frontier Q := by
    rw [← hhS]
    exact (h.symm_image_image S).symm
  have hQc : IsClosed Q := hQ.isConvexPolyhedron.isClosed
  have hcl : closure (interior Q) = Q := by
    rw [hQ.isConvexPolyhedron.convex.closure_interior_eq_closure_of_nonempty_interior
      hQ.interior_nonempty, hQc.closure_eq]
  have hcpt : IsCompact Q := Metric.isCompact_of_isClosed_isBounded hQc hQ.isBounded
  refine ⟨g '' interior Q, g '' Qᶜ, ⟨g.isOpenMap _ isOpen_interior,
    g.isOpenMap _ hQc.isOpen_compl,
    (disjoint_image_iff g.injective).2 (disjoint_compl_right.mono_left interior_subset), ?_, ?_,
    ?_⟩, ?_, ?_⟩
  · rw [hS', ← image_union, ← g.image_compl, hQc.frontier_eq]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
    constructor
    · rintro (hx | hx) hxQ
      · exact hx
      · exact absurd hxQ hx
    · intro hx
      by_cases hxQ : x ∈ Q
      · exact Or.inl (hx hxQ)
      · exact Or.inr hxQ
  · rw [hS', ← g.image_closure, hcl]
    exact image_mono (frontier_subset_closure.trans hQc.closure_eq.subset)
  · rw [hS', ← g.image_closure]
    exact image_mono (frontier_eq_closure_inter_closure (s := Q) ▸ inter_subset_right)
  · exact (hcpt.image g.continuous).isBounded.subset (image_mono interior_subset)
  · exact (hQ.isConvexPolyhedron.convex.interior.isPreconnected).image _
      g.continuous.continuousOn

/-- A set on the right of the vertical line `x₀ = β`, with a bounded side: every point off the set
on or left of that line lies on the other side. -/
theorem _root_.TauCeti.IsSidePair.mem_right_of_le {P In Out : Set (Fin 2 → ℝ)}
    (hside : IsSidePair P In Out)
    (hIn : IsBounded In) {β : ℝ} (hP : ∀ z ∈ P, β ≤ z 0) {y : Fin 2 → ℝ} (hy : y ∉ P)
    (hyβ : y 0 ≤ β) : y ∈ Out := by
  set H : Set (Fin 2 → ℝ) := {z | z 0 < β}
  have hHc : Convex ℝ H := by
    intro x hx z hz s t hs ht hst
    simp only [H, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hz ⊢
    have hm : s * max (x 0) (z 0) + t * max (x 0) (z 0) = max (x 0) (z 0) := by
      rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x 0) (z 0)) hs,
      mul_le_mul_of_nonneg_left (le_max_right (x 0) (z 0)) ht, max_lt hx hz]
  have hHP : Disjoint H P := by
    rw [disjoint_left]
    intro z hz hzP
    exact absurd (hP z hzP) (not_le.2 hz)
  have hHOut : H ⊆ Out := by
    rcases hside.subset_or_subset hHc.isPreconnected hHP with hH | hH
    · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hIn
      set t := |β| + |R| + 1
      have hz : (fun _ : Fin 2 => β - t) ∈ H := by
        simp only [H, mem_ofPred_eq]
        have : 0 < t := by positivity
        linarith
      have h1 := hR _ (hH hz)
      rw [pi_norm_const, Real.norm_eq_abs] at h1
      have h2 : t - |β| ≤ |β - t| := by
        rw [abs_sub_comm]
        have := abs_sub_abs_le_abs_sub t β
        rwa [abs_of_pos (by positivity : (0 : ℝ) < t)] at this
      have h3 := le_abs_self R
      linarith
    · exact hH
  set y' : Fin 2 → ℝ := y - fun _ => 1
  have hy'H : y' ∈ H := by
    simp only [H, y', mem_ofPred_eq, Pi.sub_apply]
    linarith
  have hseg : Disjoint (segment ℝ y y') P := by
    rw [disjoint_left]
    rintro p ⟨s, t, hs, ht, hst, rfl⟩ hpP
    rcases ht.lt_or_eq with ht' | ht'
    · have := hP _ hpP
      simp only [y', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      have hm : s * y 0 + t * y 0 = y 0 := by rw [← add_mul, hst, one_mul]
      nlinarith
    · subst ht'
      have hs1 : s = 1 := by linarith
      subst hs1
      simp only [one_smul, zero_smul, add_zero] at hpP
      exact hy hpP
  exact hside.subset_right (convex_segment y y').isPreconnected hseg
    ⟨y', right_mem_segment ℝ y y', hHOut hy'H⟩ (left_mem_segment ℝ y y')

end Sides

/-! ### The standard corner -/

section StdCorner

theorem mem_segment_zero_earLeft {x : Fin 2 → ℝ} :
    x ∈ segment ℝ 0 earLeft ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp [earLeft, h0, h1]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x 0, ⟨h0, h1⟩, ?_⟩
    ext i
    fin_cases i <;> simp [earLeft, h2]

theorem mem_segment_zero_earRight {x : Fin 2 → ℝ} :
    x ∈ segment ℝ 0 earRight ↔ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 = 0 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp [earRight, h0, h1]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x 1, ⟨h0, h1⟩, ?_⟩
    ext i
    fin_cases i <;> simp [earRight, h2]

/-- **The sides at the standard corner.** If near `0` a set `S` is the union of the segments from
`0` to `earLeft` and `earRight`, and the open third quadrant near `0` lies on the second side, then
near `0` the open first quadrant lies on the first side and every point with a negative coordinate
on the second. -/
theorem eventually_mem_sides_std {S In Out : Set (Fin 2 → ℝ)} (hside : IsSidePair S In Out)
    (hS : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℝ), z ∈ S ↔ z ∈ segment ℝ 0 earLeft ∪ segment ℝ 0 earRight)
    (hOut : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℝ), z 0 < 0 → z 1 < 0 → z ∈ Out) :
    (∀ᶠ z in 𝓝 (0 : Fin 2 → ℝ), 0 < z 0 → 0 < z 1 → z ∈ In) ∧
      ∀ᶠ z in 𝓝 (0 : Fin 2 → ℝ), z 0 < 0 ∨ z 1 < 0 → z ∈ Out := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hS.and hOut)
  have hεpos : 0 < min ε 1 := lt_min hε one_pos
  have hcoord : ∀ z ∈ ball (0 : Fin 2 → ℝ) (min ε 1), ∀ i, |z i| < 1 := fun z hz i =>
    lt_of_le_of_lt (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z i)
      ((mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _))
  have hout : ∀ z ∈ ball (0 : Fin 2 → ℝ) ε, z 0 < 0 ∨ z 1 < 0 → z ∈ Out := by
    intro z hz hneg
    set δ := ε / 2
    have hδ : 0 < δ := by positivity
    set q : Fin 2 → ℝ := fun _ => -δ
    have hq : q ∈ ball (0 : Fin 2 → ℝ) ε := by
      rw [mem_ball_zero_iff, pi_norm_const, norm_neg, Real.norm_eq_abs, abs_of_pos hδ]
      exact half_lt_self hε
    have hqOut : q ∈ Out := (hball q hq).2 (by simp [q, hδ]) (by simp [q, hδ])
    have hneg' : ∀ p ∈ segment ℝ z q, p 0 < 0 ∨ p 1 < 0 := by
      rintro p ⟨s, t, hs, ht, hst, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q]
      rcases ht.lt_or_eq with ht' | ht'
      · rcases hneg with h | h
        · left
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h.le, mul_pos ht' hδ]
        · right
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h.le, mul_pos ht' hδ]
      · subst ht'
        have hs1 : s = 1 := by linarith
        subst hs1
        simpa using hneg
    have hdisj : Disjoint (segment ℝ z q) S := by
      rw [disjoint_left]
      intro p hp hpS
      have hpB := (convex_ball (0 : Fin 2 → ℝ) ε).segment_subset hz hq hp
      rcases (hball p hpB).1.1 hpS with h | h
      · rw [mem_segment_zero_earLeft] at h
        rcases hneg' p hp with h' | h' <;> linarith [h.1, h.2.2]
      · rw [mem_segment_zero_earRight] at h
        rcases hneg' p hp with h' | h' <;> linarith [h.1, h.2.2]
    exact hside.subset_right (convex_segment z q).isPreconnected hdisj
      ⟨q, right_mem_segment ℝ z q, hqOut⟩ (left_mem_segment ℝ z q)
  refine ⟨?_, ?_⟩
  · have h0S : (0 : Fin 2 → ℝ) ∈ S :=
      (hball 0 (mem_ball_self hε)).1.2 (Or.inl (left_mem_segment ℝ 0 earLeft))
    obtain ⟨w, hwB, hwIn⟩ := hside.inter_left_nonempty_of_mem_nhds h0S (ball_mem_nhds 0 hεpos)
    have hwB' : w ∈ ball (0 : Fin 2 → ℝ) ε := ball_subset_ball (min_le_left _ _) hwB
    set Sec : Set (Fin 2 → ℝ) := ball 0 ε ∩ {z | 0 < z 0 ∧ 0 < z 1}
    have hSecc : Convex ℝ Sec := by
      refine (convex_ball 0 ε).inter ?_
      intro x hx z hz s t hs ht hst
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hz ⊢
      have hm : ∀ m : ℝ, s * m + t * m = m := fun m => by rw [← add_mul, hst, one_mul]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (x 0) (z 0)) hs,
          mul_le_mul_of_nonneg_left (min_le_right (x 0) (z 0)) ht, lt_min hx.1 hz.1,
          hm (min (x 0) (z 0))]
      · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (x 1) (z 1)) hs,
          mul_le_mul_of_nonneg_left (min_le_right (x 1) (z 1)) ht, lt_min hx.2 hz.2,
          hm (min (x 1) (z 1))]
    have hSecS : Disjoint Sec S := by
      rw [disjoint_left]
      rintro z ⟨hz, h0, h1⟩ hzS
      rcases (hball z hz).1.1 hzS with h | h
      · rw [mem_segment_zero_earLeft] at h
        linarith [h.2.2]
      · rw [mem_segment_zero_earRight] at h
        linarith [h.2.2]
    have hwS : w ∉ S := fun h => hside.disjoint_left.ne_of_mem hwIn h rfl
    have hnn : ∀ i, 0 ≤ w i := by
      intro i
      by_contra hi
      push Not at hi
      refine hside.disjoint.ne_of_mem hwIn (hout w hwB' ?_) rfl
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    have hw : w ∈ Sec := by
      refine ⟨hwB', ?_, ?_⟩
      · rcases (hnn 0).lt_or_eq with h0 | h0
        · exact h0
        · exfalso
          refine hwS ((hball w hwB').1.2
            (Or.inr (mem_segment_zero_earRight.2 ⟨hnn 1, ?_, h0.symm⟩)))
          exact (le_abs_self _).trans (hcoord w hwB 1).le
      · rcases (hnn 1).lt_or_eq with h1 | h1
        · exact h1
        · exfalso
          refine hwS ((hball w hwB').1.2 (Or.inl (mem_segment_zero_earLeft.2 ⟨hnn 0, ?_, h1.symm⟩)))
          exact (le_abs_self _).trans (hcoord w hwB 0).le
    have hSecIn := hside.subset_left hSecc.isPreconnected hSecS ⟨w, hw, hwIn⟩
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hε] with z hz h0 h1 using hSecIn ⟨hz, h0, h1⟩
  · filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hε] with z hz using hout z hz

end StdCorner

/-! ### Corners in the coordinates of their triangle -/

section Corner

variable {a b c : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![a - b, c - b])

theorem earChart_symm_apply_eq_iff {x z : Fin 2 → ℝ} :
    (earChart a b c hli).symm z = x ↔ z = earChart a b c hli x := by
  constructor
  · rintro rfl
    exact ((earChart a b c hli).apply_symm_apply z).symm
  · rintro rfl
    exact (earChart a b c hli).symm_apply_apply x

theorem preimage_earChart_segment_left :
    earChart a b c hli ⁻¹' segment ℝ b a = segment ℝ 0 earLeft := by
  have : segment ℝ b a = earChart a b c hli '' segment ℝ 0 earLeft := by
    rw [image_segment_continuousAffineEquiv, earChart_zero, earChart_earLeft]
  rw [this, (earChart a b c hli).injective.preimage_image]

theorem preimage_earChart_segment_right :
    earChart a b c hli ⁻¹' segment ℝ b c = segment ℝ 0 earRight := by
  have : segment ℝ b c = earChart a b c hli '' segment ℝ 0 earRight := by
    rw [image_segment_continuousAffineEquiv, earChart_zero, earChart_earRight]
  rw [this, (earChart a b c hli).injective.preimage_image]

/-- **The sides at a corner**, in the coordinates `earChart` of its triangle: if near `b` the set
`P` is the union of the segments from `b` to `a` and `c`, and the open cone opposite to the corner
lies on the second side, then near `b` the open cone of the corner lies on the first side and
everything outside the closed cone on the second. -/
theorem eventually_mem_sides_earChart {P In Out : Set (Fin 2 → ℝ)} (hside : IsSidePair P In Out)
    (hS : ∀ᶠ z in 𝓝 b, z ∈ P ↔ z ∈ segment ℝ b a ∪ segment ℝ b c)
    (hOut : ∀ x : Fin 2 → ℝ, x 0 < 0 → x 1 < 0 → earChart a b c hli x ∈ Out) :
    (∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), 0 < x 0 → 0 < x 1 → earChart a b c hli x ∈ In) ∧
      ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), x 0 < 0 ∨ x 1 < 0 → earChart a b c hli x ∈ Out := by
  set e := earChart a b c hli
  have he : IsOpenEmbedding e := e.toHomeomorph.isOpenEmbedding
  have hside' : IsSidePair (e ⁻¹' P) (e ⁻¹' In) (e ⁻¹' Out) :=
    IsSidePair.preimage he (by rwa [image_preimage_eq _ e.surjective])
  have ht : Tendsto e (𝓝 0) (𝓝 b) := by
    have := e.continuous.tendsto 0
    rwa [earChart_zero] at this
  refine eventually_mem_sides_std hside' ((ht.eventually hS).mono fun x hx => ?_)
    (Eventually.of_forall fun x h0 h1 => hOut x h0 h1)
  rw [mem_preimage, hx, mem_union, mem_union, ← mem_preimage, ← mem_preimage,
    preimage_earChart_segment_left, preimage_earChart_segment_right]

end Corner

/-! ### Lowest vertices -/

section Lowest

/-- A finite nonempty list of points of the plane has a lowest point in the lexicographic order. -/
theorem exists_lexMin {l : List (Fin 2 → ℝ)} (hl : l ≠ []) :
    ∃ b ∈ l, ∀ x ∈ l, toLex (b 0, b 1) ≤ toLex (x 0, x 1) := by
  classical
  obtain ⟨b, hb, hmin⟩ := l.toFinset.exists_min_image (fun x => toLex (x 0, x 1))
    ((List.toFinset_nonempty_iff l).2 hl)
  exact ⟨b, List.mem_toFinset.1 hb, fun x hx => hmin x (List.mem_toFinset.2 hx)⟩

theorem earChart_apply_coord {a b c : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![a - b, c - b])
    (x : Fin 2 → ℝ) (i : Fin 2) :
    earChart a b c hli x i = b i + (x 0 * (a i - b i) + x 1 * (c i - b i)) := by
  rw [earChart_apply]
  simp

/-- **The corner at a lowest vertex is nondegenerate**, when its two edges meet only there. -/
theorem linearIndependent_of_lexMin {a b c : Fin 2 → ℝ} (hab : a ≠ b) (hcb : c ≠ b)
    (ha : toLex (b 0, b 1) ≤ toLex (a 0, a 1)) (hc : toLex (b 0, b 1) ≤ toLex (c 0, c 1))
    (hov : segment ℝ a b ∩ segment ℝ b c ⊆ {b}) : LinearIndependent ℝ ![a - b, c - b] := by
  rw [Prod.Lex.toLex_le_toLex] at ha hc
  simp only at ha hc
  have hne : ∀ {x : Fin 2 → ℝ}, x ≠ b → x 0 ≠ b 0 ∨ x 1 ≠ b 1 := fun {x} hx => by
    by_contra h
    push Not at h
    exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  -- two positive multiples of the edge vectors agree only at `0`
  have hpos : ∀ μ ν : ℝ, 0 < μ → μ ≤ 1 → 0 < ν → ν ≤ 1 → μ • (a - b) ≠ ν • (c - b) := by
    intro μ ν hμ hμ1 hν hν1 heq
    have hp1 : b + μ • (a - b) ∈ segment ℝ a b :=
      ⟨μ, 1 - μ, hμ.le, by linarith, by ring, by module⟩
    have hp2 : b + μ • (a - b) ∈ segment ℝ b c :=
      ⟨1 - ν, ν, by linarith, hν.le, by ring, by rw [heq]; module⟩
    have := hov ⟨hp1, hp2⟩
    rw [mem_singleton_iff, add_eq_left, smul_eq_zero, sub_eq_zero] at this
    rcases this with h | h
    · exact hμ.ne' h
    · exact hab h
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hz : ∀ {r : ℝ} {x : Fin 2 → ℝ}, r ≠ 0 → r * (x 0 - b 0) = 0 → r * (x 1 - b 1) = 0 →
      x = b := fun {r x} hr e0 e1 => by
    have e0' := (mul_eq_zero.1 e0).resolve_left hr
    have e1' := (mul_eq_zero.1 e1).resolve_left hr
    exact funext fun i => by fin_cases i <;> simp <;> linarith
  by_cases hs : s = 0
  · subst hs
    refine ⟨rfl, ?_⟩
    by_contra ht
    exact hcb (hz ht (by linarith) (by linarith))
  by_cases ht : t = 0
  · subst ht
    exact (hab (hz hs (by linarith) (by linarith))).elim
  exfalso
  -- `a - b = κ • (c - b)` with `κ = -t / s`
  set κ := -t / s with hκ
  have hu0 : a 0 - b 0 = κ * (c 0 - b 0) := by
    rw [hκ]; field_simp; linarith
  have hu1 : a 1 - b 1 = κ * (c 1 - b 1) := by
    rw [hκ]; field_simp; linarith
  have hκ0 : κ ≠ 0 := by
    rw [hκ]
    exact div_ne_zero (neg_ne_zero.2 ht) hs
  rcases lt_or_gt_of_ne hκ0 with hκn | hκp
  · -- opposite directions contradict the lexicographic order
    have hc0 : 0 ≤ c 0 - b 0 := by rcases hc with h | ⟨h, -⟩ <;> linarith
    have ha0 : 0 ≤ a 0 - b 0 := by rcases ha with h | ⟨h, -⟩ <;> linarith
    have hc0' : c 0 - b 0 = 0 := by nlinarith
    have ha0' : a 0 = b 0 := by nlinarith
    have hc1 : 0 ≤ c 1 - b 1 := by
      rcases hc with h | h
      · linarith
      · linarith [h.2]
    have ha1 : 0 ≤ a 1 - b 1 := by
      rcases ha with h | h
      · linarith
      · linarith [h.2]
    have hc1' : c 1 - b 1 = 0 := by nlinarith
    exact hcb (funext fun i => by fin_cases i <;> simp <;> linarith)
  · -- the same direction: the two edges overlap
    refine hpos (min 1 κ⁻¹) (min κ 1) (lt_min one_pos (inv_pos.2 hκp)) (min_le_left _ _)
      (lt_min hκp one_pos) (min_le_right _ _) ?_
    have hab' : a - b = κ • (c - b) := by
      ext i
      fin_cases i
      · simpa using hu0
      · simpa using hu1
    rw [hab', smul_smul]
    congr 1
    rcases le_total κ 1 with hk | hk
    · rw [min_eq_left (one_le_inv_iff₀.2 ⟨hκp, hk⟩), min_eq_left hk, one_mul]
    · rw [min_eq_right (inv_le_one_of_one_le₀ hk), min_eq_right hk, inv_mul_cancel₀ hκ0]

/-- Two independent vectors in the closed right half plane do not both lie on the vertical
axis. -/
theorem pos_add_of_linearIndependent {u w : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![u, w])
    (hu : 0 ≤ u 0) (hw : 0 ≤ w 0) : 0 < u 0 + w 0 := by
  by_contra h
  have hu0 : u 0 = 0 := by linarith
  have hw0 : w 0 = 0 := by linarith
  have hvec : w 1 • u + (-u 1) • w = 0 := by
    ext i
    fin_cases i
    · simp [hu0, hw0]
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
  have := LinearIndependent.pair_iff.1 hli (w 1) (-u 1) hvec
  have hu1 : u 1 = 0 := by linarith [this.2]
  exact hli.ne_zero 0 (funext fun i => by fin_cases i <;> simp [hu0, hu1])

/-- A polygon whose vertices lie right of a vertical line lies right of it. -/
theorem polygonSet_subset_of_forall {l : List (Fin 2 → ℝ)} {β : ℝ} (h : ∀ x ∈ l, β ≤ x 0) :
    ∀ z ∈ polygonSet l, β ≤ z 0 := by
  intro z hz
  have hl : l ≠ [] := by rintro rfl; simp [polygonSet] at hz
  obtain ⟨e, he, s, t, hs, ht, hst, rfl⟩ := (mem_polygonSet_iff hl).1 hz
  have h1 := h _ (fst_mem_of_mem_cycleEdges he)
  have h2 := h _ (snd_mem_of_mem_cycleEdges he)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hm : s * β + t * β = β := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

/-- **Near a vertex, a simple polygon is its two edges there.** -/
theorem IsSimplePolygon.eventually_mem_polygonSet_iff {a b c : Fin 2 → ℝ} {l' : List (Fin 2 → ℝ)}
    (h : IsSimplePolygon (a :: b :: c :: l')) :
    ∀ᶠ z in 𝓝 b, z ∈ polygonSet (a :: b :: c :: l') ↔ z ∈ segment ℝ b a ∪ segment ℝ b c := by
  have hR : IsClosed (pathSet (c :: (l' ++ [a]))) := (isCompact_pathSet _).isClosed
  have hbR : b ∉ pathSet (c :: (l' ++ [a])) := by
    intro hb
    have := h.mem_of_mem_pathSet (by simp) (fun e he => mem_cycleEdges_of_mem_pathEdges he) hb
    have hnd := h.nodup
    simp only [List.nodup_cons, List.mem_cons, List.mem_append] at hnd this
    tauto
  filter_upwards [hR.isOpen_compl.mem_nhds hbR] with z hz
  rw [polygonSet_cons_cons_cons, segment_symm ℝ b a]
  simp only [mem_union, mem_compl_iff] at hz ⊢
  tauto

/-- At a lowest vertex, the open cone opposite to the corner lies on the outer side. -/
theorem earChart_mem_right_of_lexMin {P In Out : Set (Fin 2 → ℝ)} (hside : IsSidePair P In Out)
    (hIn : IsBounded In) {a b c : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![a - b, c - b])
    (hP : ∀ z ∈ P, b 0 ≤ z 0) (ha : b 0 ≤ a 0) (hc : b 0 ≤ c 0) (x : Fin 2 → ℝ) (hx0 : x 0 < 0)
    (hx1 : x 1 < 0) : earChart a b c hli x ∈ Out := by
  have hsum := pos_add_of_linearIndependent hli (by simpa using ha) (by simpa using hc)
  simp only [Pi.sub_apply] at hsum
  have hlt : earChart a b c hli x 0 < b 0 := by
    rw [earChart_apply_coord]
    have hM : max (x 0) (x 1) < 0 := max_lt hx0 hx1
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left (x 0) (x 1)) (sub_nonneg.2 ha),
      mul_le_mul_of_nonneg_right (le_max_right (x 0) (x 1)) (sub_nonneg.2 hc),
      mul_neg_of_neg_of_pos hM hsum]
  exact hside.mem_right_of_le hIn hP (fun hy => absurd (hP _ hy) (not_le.2 hlt)) hlt.le

end Lowest

/-! ### The vertex of the rest closest to a corner -/

section Obstruction

/-- A point of the triangle off its two legs at `0` has positive coordinates. -/
theorem pos_of_mem_earTriangle {p : Fin 2 → ℝ} (hp : p ∈ earTriangle)
    (hl : p ∉ segment ℝ 0 earLeft ∪ segment ℝ 0 earRight) : 0 < p 0 ∧ 0 < p 1 := by
  obtain ⟨h0, h1, h2⟩ := hp
  refine ⟨h0.lt_of_ne fun h => hl (Or.inr (mem_segment_zero_earRight.2 ⟨h1, by linarith, h.symm⟩)),
    h1.lt_of_ne fun h => hl (Or.inl (mem_segment_zero_earLeft.2 ⟨h0, by linarith, h.symm⟩))⟩

/-- **Crossing the legs.** From a point of the open first quadrant inside the triangle to a point
outside it below the diagonal line, a segment meets the legs at `0` away from their ends. -/
theorem exists_mem_segment_legs {p x : Fin 2 → ℝ} (hp0 : 0 < p 0) (hp1 : 0 < p 1)
    (hp : p 0 + p 1 ≤ 1) (hx : x ∉ earTriangle) (hxφ : x 0 + x 1 < 1) :
    ∃ r ∈ segment ℝ p x, r ∈ segment ℝ 0 earLeft ∪ segment ℝ 0 earRight ∧ r ≠ earLeft ∧
      r ≠ earRight := by
  have hneg : x 0 < 0 ∨ x 1 < 0 := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2, hxφ.le⟩
  set f : ℝ → ℝ := fun θ => min (p 0 + θ * (x 0 - p 0)) (p 1 + θ * (x 1 - p 1))
  have hf : ContinuousOn f (Icc 0 1) := by fun_prop
  have hf0 : 0 ≤ f 0 := by simp [f, hp0.le, hp1.le]
  have hf1 : f 1 ≤ 0 := by
    simp only [f, one_mul, add_sub_cancel]
    rcases hneg with h | h
    · exact (min_le_left _ _).trans h.le
    · exact (min_le_right _ _).trans h.le
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ := intermediate_value_Icc' zero_le_one hf ⟨hf1, hf0⟩
  have hθpos : 0 < θ := by
    refine hθ0.lt_of_ne fun h => ?_
    subst h
    simp only [f, zero_mul, add_zero] at hθ
    rcases min_choice (p 0) (p 1) with h | h <;> rw [h] at hθ <;> linarith
  set r : Fin 2 → ℝ := p + θ • (x - p)
  have hr0 : r 0 = p 0 + θ * (x 0 - p 0) := by simp [r]
  have hr1 : r 1 = p 1 + θ * (x 1 - p 1) := by simp [r]
  have hmin : min (r 0) (r 1) = 0 := by rw [hr0, hr1]; exact hθ
  have hr0n : 0 ≤ r 0 := hmin ▸ min_le_left _ _
  have hr1n : 0 ≤ r 1 := hmin ▸ min_le_right _ _
  have hrφ : r 0 + r 1 < 1 := by
    rw [hr0, hr1]
    nlinarith
  have hrL : r ≠ earLeft := fun h => by
    have := congrArg (fun z : Fin 2 → ℝ => z 0 + z 1) h
    simp only [earLeft_zero, earLeft_one] at this
    linarith
  have hrR : r ≠ earRight := fun h => by
    have := congrArg (fun z : Fin 2 → ℝ => z 0 + z 1) h
    simp only [earRight_zero, earRight_one] at this
    linarith
  refine ⟨r, ⟨1 - θ, θ, by linarith, hθ0, by ring, by simp only [r]; module⟩, ?_, hrL, hrR⟩
  rcases min_choice (r 0) (r 1) with h | h <;> rw [h] at hmin
  · exact Or.inr (mem_segment_zero_earRight.2 ⟨hr1n, by linarith, hmin⟩)
  · exact Or.inl (mem_segment_zero_earLeft.2 ⟨hr0n, by linarith, hmin⟩)

/-- Along a segment, the sum of the coordinates is at least its value at one of the ends. -/
theorem add_le_of_mem_segment {p w z : Fin 2 → ℝ} (hz : z ∈ segment ℝ p w) :
    p 0 + p 1 ≤ z 0 + z 1 ∨ w 0 + w 1 ≤ z 0 + z 1 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hX : s * p 0 + t * w 0 + (s * p 1 + t * w 1) = s * (p 0 + p 1) + t * (w 0 + w 1) := by
    ring
  rw [hX] at h1 h2
  generalize p 0 + p 1 = A at h1 h2
  generalize w 0 + w 1 = B at h1 h2
  have hA : s * A + t * A = A := by rw [← add_mul, hst, one_mul]
  have hB : s * B + t * B = B := by rw [← add_mul, hst, one_mul]
  rcases le_total A B with h | h
  · linarith [mul_le_mul_of_nonneg_left h ht]
  · linarith [mul_le_mul_of_nonneg_left h hs]

/-- A point of the line `x 0 + x 1 = 1` between two points of it lies on their segment. -/
theorem mem_segment_of_add_eq_one {p w y : Fin 2 → ℝ} (hp : p 0 + p 1 = 1) (hw : w 0 + w 1 = 1)
    (hy : y 0 + y 1 = 1) (h1 : p 0 ≤ y 0) (h2 : y 0 ≤ w 0) : y ∈ segment ℝ p w := by
  rcases (h1.trans h2).lt_or_eq with hlt | heq
  · have hd : 0 < w 0 - p 0 := by linarith
    set κ := (y 0 - p 0) / (w 0 - p 0)
    have hκ : κ * (w 0 - p 0) = y 0 - p 0 := div_mul_cancel₀ _ hd.ne'
    refine ⟨1 - κ, κ, ?_, div_nonneg (by linarith) hd.le, by ring, ?_⟩
    · have : κ ≤ 1 := (div_le_one hd).2 (by linarith)
      linarith
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  · have hy' : y = p := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
    exact hy' ▸ left_mem_segment ℝ p w

variable {m : List (Fin 2 → ℝ)}

theorem mem_chain_iff {x : Fin 2 → ℝ} :
    x ∈ earRight :: (m ++ [earLeft]) ↔ x = earRight ∨ x ∈ m ∨ x = earLeft := by
  simp

/-- An end of an edge through a point of the open first quadrant inside the triangle, with
coordinate sum `< 1`, is a vertex of `m` in the open first quadrant inside the triangle, provided
the path meets the legs only at `earLeft` and `earRight`. -/
theorem mem_of_mem_segment_std
    (h1 : pathSet (earRight :: (m ++ [earLeft])) ∩ (segment ℝ 0 earLeft ∪ segment ℝ 0 earRight) ⊆
      {earLeft, earRight})
    {e : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (he : e ∈ pathEdges (earRight :: (m ++ [earLeft])))
    {z q : Fin 2 → ℝ} (hz : z ∈ segment ℝ e.1 e.2) (hz0 : 0 < z 0) (hz1 : 0 < z 1)
    (hzφ : z 0 + z 1 ≤ 1) (hq : q = e.1 ∨ q = e.2) (hqφ : q 0 + q 1 < 1) :
    q ∈ m ∧ 0 < q 0 ∧ 0 < q 1 := by
  have hseg : segment ℝ z q ⊆ pathSet (earRight :: (m ++ [earLeft])) := by
    refine (segment_subset_iff ℝ).2 fun s t hs ht hst => segment_subset_pathSet he ?_
    rcases hq with rfl | rfl
    · exact (convex_segment _ _) hz (left_mem_segment ℝ _ _) hs ht hst
    · exact (convex_segment _ _) hz (right_mem_segment ℝ _ _) hs ht hst
  have hqP : q ∈ earRight :: (m ++ [earLeft]) := by
    rcases hq with rfl | rfl
    · exact fst_mem_of_mem_pathEdges he
    · exact snd_mem_of_mem_pathEdges he
  have hqL : q ≠ earLeft := fun h => by subst h; simp at hqφ
  have hqR : q ≠ earRight := fun h => by subst h; simp at hqφ
  by_cases hqT : q ∈ earTriangle
  · have hql : q ∉ segment ℝ 0 earLeft ∪ segment ℝ 0 earRight := fun hl => by
      rcases h1 ⟨hseg (right_mem_segment ℝ z q), hl⟩ with h | h
      exacts [hqL h, hqR h]
    refine ⟨?_, pos_of_mem_earTriangle hqT hql⟩
    rcases mem_chain_iff.1 hqP with h | h | h
    exacts [(hqR h).elim, h, (hqL h).elim]
  · obtain ⟨r, hr, hrl, hrL, hrR⟩ := exists_mem_segment_legs hz0 hz1 hzφ hqT hqφ
    rcases h1 ⟨hseg hr, hrl⟩ with h | h
    exacts [(hrL h).elim, (hrR h).elim]

/-- **The obstruction to a clean ear, in standard coordinates.** Let a path run from `earRight`
to `earLeft` through the vertices `m`, meeting the legs of the standard triangle only at its
ends, with no vertex inside another edge and no edge joining `earRight` and `earLeft`. Either the
path meets the closed triangle only at its ends, or some vertex `v` of `m` lies in the triangle
off the legs, and the open segment from `0` to `v` misses the path. -/
theorem std_clean_or_diagonal
    (h1 : pathSet (earRight :: (m ++ [earLeft])) ∩ (segment ℝ 0 earLeft ∪ segment ℝ 0 earRight) ⊆
      {earLeft, earRight})
    (h2 : ∀ e ∈ pathEdges (earRight :: (m ++ [earLeft])), ∀ x ∈ earRight :: (m ++ [earLeft]),
      x ∈ segment ℝ e.1 e.2 → x = e.1 ∨ x = e.2)
    (h3 : ∀ e ∈ pathEdges (earRight :: (m ++ [earLeft])),
      e ≠ (earRight, earLeft) ∧ e ≠ (earLeft, earRight)) :
    pathSet (earRight :: (m ++ [earLeft])) ∩ earTriangle ⊆ {earLeft, earRight} ∨
      ∃ v ∈ m, 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 ≤ 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < 1 → θ • v ∉ pathSet (earRight :: (m ++ [earLeft])) := by
  set ch := earRight :: (m ++ [earLeft])
  set V : Set (Fin 2 → ℝ) := {v | v ∈ m ∧ 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 ≤ 1}
  have hVfin : V.Finite := m.finite_toSet.subset fun v hv => hv.1
  -- every point of the path other than `earRight` lies on an edge
  have hedge : ∀ z ∈ pathSet ch, z ≠ earRight → ∃ e ∈ pathEdges ch, z ∈ segment ℝ e.1 e.2 := by
    intro z hz hzR
    rw [pathSet_cons_eq] at hz
    rcases hz with hz | hz
    · exact (hzR hz).elim
    · simpa using hz
  rcases V.eq_empty_or_nonempty with hV | hV
  · left
    rintro z ⟨hzP, hzT⟩
    by_contra hzLR
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzLR
    obtain ⟨e, he, hze⟩ := hedge z hzP hzLR.2
    have hzl : z ∉ segment ℝ 0 earLeft ∪ segment ℝ 0 earRight := fun hl => by
      rcases h1 ⟨hzP, hl⟩ with h | h
      exacts [hzLR.1 h, hzLR.2 h]
    obtain ⟨hz0, hz1⟩ := pos_of_mem_earTriangle hzT hzl
    have hzφ : z 0 + z 1 ≤ 1 := hzT.2.2
    have hnot : ∀ q, q = e.1 ∨ q = e.2 → 1 ≤ q 0 + q 1 := by
      intro q hq
      by_contra hqφ
      obtain ⟨hqm, hq0, hq1⟩ :=
        mem_of_mem_segment_std h1 he hze hz0 hz1 hzφ hq (not_le.1 hqφ)
      have : q ∈ V := ⟨hqm, hq0, hq1, by linarith⟩
      simp [hV] at this
    -- the ends of `e` lie on the line `x 0 + x 1 = 1`, and so does `z`
    have hzm : z ∉ ch := fun hz => by
      have : z ∈ V := ⟨by
        rcases mem_chain_iff.1 hz with h | h | h
        exacts [(hzLR.2 h).elim, h, (hzLR.1 h).elim], hz0, hz1, hzφ⟩
      simp [hV] at this
    have hp := hnot _ (Or.inl rfl)
    have hw := hnot _ (Or.inr rfl)
    obtain ⟨s, t, hs, ht, hst, hzst⟩ := hze
    have hs' : 0 < s := hs.lt_of_ne fun h => by
      subst h
      simp only [zero_add] at hst
      subst hst
      exact hzm (by rw [← hzst, zero_smul, one_smul, zero_add]; exact snd_mem_of_mem_pathEdges he)
    have ht' : 0 < t := ht.lt_of_ne fun h => by
      subst h
      simp only [add_zero] at hst
      subst hst
      exact hzm (by rw [← hzst, zero_smul, one_smul, add_zero]; exact fst_mem_of_mem_pathEdges he)
    have hz0' : z 0 = s * e.1 0 + t * e.2 0 := by rw [← hzst]; simp
    have hz1' : z 1 = s * e.1 1 + t * e.2 1 := by rw [← hzst]; simp
    have hφ1 : z 0 + z 1 = 1 := by
      apply le_antisymm hzφ
      rw [hz0', hz1']
      nlinarith
    have hpφ : e.1 0 + e.1 1 = 1 := by
      apply le_antisymm _ hp
      by_contra h
      push Not at h
      have : s * (e.1 0 + e.1 1) + t * (e.2 0 + e.2 1) > 1 := by nlinarith
      linarith
    have hwφ : e.2 0 + e.2 1 = 1 := by
      apply le_antisymm _ hw
      by_contra h
      push Not at h
      have : s * (e.1 0 + e.1 1) + t * (e.2 0 + e.2 1) > 1 := by nlinarith
      linarith
    -- an end in the triangle is `earLeft` or `earRight`; others are beyond them on the line
    have hend : ∀ q, q = e.1 ∨ q = e.2 → q 0 + q 1 = 1 → q 0 ≤ 0 ∨ 1 ≤ q 0 := by
      intro q hq hqφ
      by_contra h
      push Not at h
      have hqT : q ∈ earTriangle := ⟨h.1.le, by linarith, hqφ.le⟩
      have hqP : q ∈ ch := by
        rcases hq with rfl | rfl
        exacts [fst_mem_of_mem_pathEdges he, snd_mem_of_mem_pathEdges he]
      have : q ∈ V := ⟨by
        rcases mem_chain_iff.1 hqP with h' | h' | h'
        · subst h'; simp at h
        · exact h'
        · subst h'; simp at h, h.1, by linarith, hqφ.le⟩
      simp [hV] at this
    have hzR0 := hz0
    rw [hz0'] at hzR0
    have hzL0 : s * e.1 0 + t * e.2 0 < 1 := by rw [← hz0']; linarith
    have hRL : ∀ {p w}, p 0 + p 1 = 1 → w 0 + w 1 = 1 → p 0 ≤ 0 → 1 ≤ w 0 →
        earRight ∈ segment ℝ p w ∧ earLeft ∈ segment ℝ p w := fun hpφ' hwφ' hp0 hw0 =>
      ⟨mem_segment_of_add_eq_one hpφ' hwφ' (by simp) (by simpa using hp0) (by simp; linarith),
        mem_segment_of_add_eq_one hpφ' hwφ' (by simp) (by simp; linarith) (by simpa using hw0)⟩
    have hRm : earRight ∈ ch := by simp [ch]
    have hLm : earLeft ∈ ch := by simp [ch]
    rcases hend _ (Or.inl rfl) hpφ with hp0 | hp0 <;>
      rcases hend _ (Or.inr rfl) hwφ with hw0 | hw0
    · nlinarith
    · obtain ⟨hRs, hLs⟩ := hRL hpφ hwφ hp0 hw0
      have hR' : earRight = e.1 := (h2 e he _ hRm hRs).resolve_right fun h => by
        have := congrFun h 0; simp at this; linarith
      have hL' : earLeft = e.2 := (h2 e he _ hLm hLs).resolve_left fun h => by
        have := congrFun h 0; simp at this; linarith
      exact (h3 e he).1 (by rw [hR', hL'])
    · obtain ⟨hRs, hLs⟩ := hRL hwφ hpφ hw0 hp0
      rw [segment_symm] at hRs hLs
      have hR' : earRight = e.2 := (h2 e he _ hRm hRs).resolve_left fun h => by
        have := congrFun h 0; simp at this; linarith
      have hL' : earLeft = e.1 := (h2 e he _ hLm hLs).resolve_right fun h => by
        have := congrFun h 0; simp at this; linarith
      exact (h3 e he).2 (by rw [hR', hL'])
    · nlinarith
  · right
    obtain ⟨v, ⟨hvm, hv0, hv1, hvφ⟩, hmin⟩ := V.exists_min_image (fun x => x 0 + x 1) hVfin hV
    refine ⟨v, hvm, hv0, hv1, hvφ, fun θ hθ0 hθ1 hθv => ?_⟩
    have hr0 : 0 < (θ • v) 0 := by simpa using mul_pos hθ0 hv0
    have hr1 : 0 < (θ • v) 1 := by simpa using mul_pos hθ0 hv1
    have hrφ : (θ • v) 0 + (θ • v) 1 < v 0 + v 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
    obtain ⟨e, he, hre⟩ := hedge _ hθv fun h => by
      rw [h] at hr0; simp at hr0
    have key : ∀ q, q = e.1 ∨ q = e.2 → q 0 + q 1 ≤ (θ • v) 0 + (θ • v) 1 → False := by
      intro q hq hqφ
      obtain ⟨hqm, hq0, hq1⟩ :=
        mem_of_mem_segment_std h1 he hre hr0 hr1 (by linarith) hq (by linarith)
      have := hmin q ⟨hqm, hq0, hq1, by linarith⟩
      linarith
    rcases add_le_of_mem_segment hre with h | h
    exacts [key _ (Or.inl rfl) h, key _ (Or.inr rfl) h]

end Obstruction

/-! ### The obstruction to a clean ear at a vertex -/

section Diagonal

variable {a b c : Fin 2 → ℝ} {l' : List (Fin 2 → ℝ)}

/-- Without further vertices, the rest of a polygon at `b` is not the edge `(c, a)`, and it never
contains `(a, c)`. -/
theorem not_mem_pathEdges_of_nodup (hnd : (a :: b :: c :: l').Nodup) (hl' : l' ≠ []) :
    (c, a) ∉ pathEdges (c :: (l' ++ [a])) ∧ (a, c) ∉ pathEdges (c :: (l' ++ [a])) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, l'', rfl⟩ := List.exists_cons_of_ne_nil hl'
    have h₁ : (c, x) ∈ cycleEdges (a :: b :: c :: x :: l'') := by
      rw [cycleEdges_cons_cons_cons]; simp
    have := snd_eq_of_mem_cycleEdges hnd (mem_cycleEdges_of_mem_pathEdges (b := b) h) h₁
    subst this
    simp at hnd
  · have h₁ : (a, b) ∈ cycleEdges (a :: b :: c :: l') := by rw [cycleEdges_cons_cons_cons]; simp
    have := snd_eq_of_mem_cycleEdges hnd (mem_cycleEdges_of_mem_pathEdges (b := b) h) h₁
    subst this
    simp at hnd

variable (hli : LinearIndependent ℝ ![a - b, c - b])

theorem earChart_symm_earLeft : (earChart a b c hli).symm a = earLeft :=
  (earChart_symm_apply_eq_iff hli).2 (earChart_earLeft hli).symm

theorem earChart_symm_earRight : (earChart a b c hli).symm c = earRight :=
  (earChart_symm_apply_eq_iff hli).2 (earChart_earRight hli).symm

theorem pathSet_map_earChart_symm (w : List (Fin 2 → ℝ)) :
    pathSet (w.map (earChart a b c hli).symm) = earChart a b c hli ⁻¹' pathSet w := by
  have := pathSet_map (earChart a b c hli).symm.toAffineEquiv.toAffineMap w
  refine this.trans ?_
  ext x
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨_, hx, (earChart a b c hli).symm_apply_apply x⟩

/-- **Clean ear or diagonal.** At a corner `b` of a simple polygon `a :: b :: c :: l'` with
`l' ≠ []`, either the rest of the polygon meets the triangle `abc` only in `a` and `c`, or some
other vertex `v` lies in the triangle, off its legs at `b`, and the open segment from `b` to `v`
misses the rest of the polygon. The conditions on `v` are stated in the chart `earChart a b c`. -/
theorem IsSimplePolygon.clean_or_diagonal (h : IsSimplePolygon (a :: b :: c :: l'))
    (hl' : l' ≠ []) :
    pathSet (c :: (l' ++ [a])) ∩ convexHull ℝ {a, b, c} ⊆ {a, c} ∨
      ∃ v ∈ l', 0 < (earChart a b c hli).symm v 0 ∧ 0 < (earChart a b c hli).symm v 1 ∧
        (earChart a b c hli).symm v 0 + (earChart a b c hli).symm v 1 ≤ 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < 1 →
          earChart a b c hli (θ • (earChart a b c hli).symm v) ∉ pathSet (c :: (l' ++ [a])) := by
  set f := earChart a b c hli
  set R := c :: (l' ++ [a])
  have hmap : R.map f.symm = earRight :: (l'.map f.symm ++ [earLeft]) := by
    simp [R, f, earChart_symm_earLeft, earChart_symm_earRight]
  have hP : pathSet (earRight :: (l'.map f.symm ++ [earLeft])) = f ⁻¹' pathSet R := by
    rw [← hmap, pathSet_map_earChart_symm]
  have hRl : ∀ y ∈ R, y ∈ a :: b :: c :: l' := fun y hy => by
    simp only [R, List.mem_cons, List.mem_append] at hy ⊢
    tauto
  have hE : ∀ e ∈ pathEdges (earRight :: (l'.map f.symm ++ [earLeft])),
      ∃ e' ∈ pathEdges R, e = (f.symm e'.1, f.symm e'.2) := by
    intro e he
    rw [← hmap, pathEdges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨e', he', rfl⟩
  have hseg : ∀ p q : Fin 2 → ℝ, segment ℝ (f.symm p) (f.symm q) = f ⁻¹' segment ℝ p q := by
    intro p q
    have : segment ℝ p q = f '' segment ℝ (f.symm p) (f.symm q) := by
      rw [image_segment_continuousAffineEquiv, f.apply_symm_apply, f.apply_symm_apply]
    rw [this, f.injective.preimage_image]
  have hstd := std_clean_or_diagonal (m := l'.map f.symm) ?h1 ?h2 ?h3
  case h1 =>
    rintro x ⟨hx, hl⟩
    rw [hP] at hx
    rw [← preimage_earChart_segment_left hli, ← preimage_earChart_segment_right hli] at hl
    have hx' : f x ∈ pathSet R ∩ (segment ℝ a b ∪ segment ℝ b c) := by
      refine ⟨hx, ?_⟩
      rw [segment_symm ℝ a b]
      simpa [preimage_union] using hl
    rcases h.pathSet_inter_subset hx' with h' | h'
    · left
      have := congrArg f.symm h'
      rwa [f.symm_apply_apply, earChart_symm_earLeft hli] at this
    · right
      have := congrArg f.symm h'
      rwa [f.symm_apply_apply, earChart_symm_earRight hli] at this
  case h2 =>
    intro e he x hx hxe
    obtain ⟨e', he', rfl⟩ := hE e he
    rw [← hmap, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hseg, mem_preimage, f.apply_symm_apply] at hxe
    rcases h.eq_or_eq_of_mem_segment (hRl y hy) (mem_cycleEdges_of_mem_pathEdges he') hxe with
      h' | h'
    · exact Or.inl (by rw [h'])
    · exact Or.inr (by rw [h'])
  case h3 =>
    intro e he
    obtain ⟨e', he', rfl⟩ := hE e he
    obtain ⟨hca, hac⟩ := not_mem_pathEdges_of_nodup h.nodup hl'
    refine ⟨fun h' => hca ?_, fun h' => hac ?_⟩
    · simp only [Prod.mk.injEq] at h'
      have hc : e'.1 = c := f.symm.injective (h'.1.trans (earChart_symm_earRight hli).symm)
      have ha : e'.2 = a := f.symm.injective (h'.2.trans (earChart_symm_earLeft hli).symm)
      rwa [show e' = (c, a) from Prod.ext hc ha] at he'
    · simp only [Prod.mk.injEq] at h'
      have ha : e'.1 = a := f.symm.injective (h'.1.trans (earChart_symm_earLeft hli).symm)
      have hc : e'.2 = c := f.symm.injective (h'.2.trans (earChart_symm_earRight hli).symm)
      rwa [show e' = (a, c) from Prod.ext ha hc] at he'
  rcases hstd with hstd | ⟨v', hv', hv0, hv1, hvφ, hθ⟩
  · left
    rintro y ⟨hy, hyT⟩
    rw [← image_earChart_earTriangle hli] at hyT
    obtain ⟨x, hxT, rfl⟩ := hyT
    have hx : x ∈ pathSet (earRight :: (l'.map f.symm ++ [earLeft])) := by rw [hP]; exact hy
    rcases hstd ⟨hx, hxT⟩ with rfl | rfl
    · exact Or.inl (earChart_earLeft hli)
    · exact Or.inr (earChart_earRight hli)
  · right
    rw [List.mem_map] at hv'
    obtain ⟨v, hv, rfl⟩ := hv'
    refine ⟨v, hv, hv0, hv1, hvφ, fun θ h0 h1 hθv => hθ θ h0 h1 ?_⟩
    rw [hP]
    exact hθv

end Diagonal

/-! ### Inner ears -/

section InnerEar

/-- The corner condition is invariant under rotating the triangle. -/
theorem linearIndependent_rotate {a b c : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![a - b, c - b]) :
    LinearIndependent ℝ ![b - c, a - c] := by
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro s t hst
  have := hli t (-s - t) (by rw [← hst]; module)
  constructor <;> linarith [this.1, this.2]

/-- Something that eventually holds near `0` holds at some `θ • y` with `0 < θ < 1`. -/
theorem exists_mem_Ioo_smul {p : (Fin 2 → ℝ) → Prop} (hp : ∀ᶠ x in 𝓝 0, p x) (y : Fin 2 → ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ p (θ • y) := by
  have ht : Tendsto (fun θ : ℝ => θ • y) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun θ : ℝ => θ • y := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨θ, hθ, hθ'⟩ := ((ht.eventually hp).and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨θ, hθ'.1, hθ'.2, hθ⟩

variable {a b c : Fin 2 → ℝ} {l' : List (Fin 2 → ℝ)}

/-- The lowest vertex of a simple polygon is a nondegenerate corner. -/
theorem IsSimplePolygon.linearIndependent_of_lexMin (h : IsSimplePolygon (a :: b :: c :: l'))
    (hmin : ∀ x ∈ a :: b :: c :: l', toLex (b 0, b 1) ≤ toLex (x 0, x 1)) :
    LinearIndependent ℝ ![a - b, c - b] := by
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  refine FCT.Geometry.linearIndependent_of_lexMin hnd.1.1 (Ne.symm hnd.2.1.1) (hmin a (by simp))
    (hmin c (by simp)) fun x hx => ?_
  have := h.segment_inter_subset (a, b) (by simp [cycleEdges_cons_cons_cons]) (b, c)
    (by simp [cycleEdges_cons_cons_cons]) (by simp [hnd.1.1]) hx
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at this
  obtain ⟨h1, h2⟩ := this
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact (hnd.1.1 (h1.symm.trans h2)).elim
    · exact (hnd.1.2.1 (h1.symm.trans h2)).elim
  · exact h1

/-- **The sides at the lowest vertex** of a simple polygon, in the chart of its corner. -/
theorem IsSimplePolygon.eventually_mem_sides_of_lexMin (h : IsSimplePolygon (a :: b :: c :: l'))
    (hmin : ∀ x ∈ a :: b :: c :: l', toLex (b 0, b 1) ≤ toLex (x 0, x 1))
    (hli : LinearIndependent ℝ ![a - b, c - b]) {In Out : Set (Fin 2 → ℝ)}
    (hside : IsSidePair (polygonSet (a :: b :: c :: l')) In Out) (hIn : IsBounded In) :
    (∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), 0 < x 0 → 0 < x 1 → earChart a b c hli x ∈ In) ∧
      ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), x 0 < 0 ∨ x 1 < 0 → earChart a b c hli x ∈ Out := by
  have h0 : ∀ x ∈ a :: b :: c :: l', b 0 ≤ x 0 := fun x hx => by
    have := hmin x hx
    rw [Prod.Lex.toLex_le_toLex] at this
    rcases this with h' | ⟨h', -⟩
    · exact h'.le
    · exact h'.le
  exact eventually_mem_sides_earChart hli hside h.eventually_mem_polygonSet_iff
    (earChart_mem_right_of_lexMin hside hIn hli (polygonSet_subset_of_forall h0)
      (h0 a (by simp)) (h0 c (by simp)))

theorem preimage_earChart_segment_diag (hli : LinearIndependent ℝ ![a - b, c - b]) :
    earChart a b c hli ⁻¹' segment ℝ c a = segment ℝ earRight earLeft := by
  have : segment ℝ c a = earChart a b c hli '' segment ℝ earRight earLeft := by
    rw [image_segment_continuousAffineEquiv, earChart_earRight, earChart_earLeft]
  rw [this, (earChart a b c hli).injective.preimage_image]

theorem add_eq_one_of_mem_segment {z : Fin 2 → ℝ} (hz : z ∈ segment ℝ earRight earLeft) :
    z 0 + z 1 = 1 := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, earRight_zero, earRight_one,
    earLeft_zero, earLeft_one]
  linarith

theorem coord_eq_zero_of_mem_legs (hli : LinearIndependent ℝ ![a - b, c - b]) {z : Fin 2 → ℝ}
    (hz : earChart a b c hli z ∈ segment ℝ a b ∪ segment ℝ b c) : z 0 = 0 ∨ z 1 = 0 := by
  rw [segment_symm ℝ a b] at hz
  rcases hz with hz | hz
  · rw [← mem_preimage, preimage_earChart_segment_left, mem_segment_zero_earLeft] at hz
    exact Or.inr hz.2.2
  · rw [← mem_preimage, preimage_earChart_segment_right, mem_segment_zero_earRight] at hz
    exact Or.inl hz.2.2

/-- An **inner ear** of a vertex cycle `l` on the side `In`: consecutive edges `(a, b)`, `(b, c)`
in nondegenerate position, such that every other edge but `(c, a)` meets the triangle `abc` only
in `a` and `c`, and the points of the triangle off the polygon lie in `In`. -/
structure IsInnerEar (l : List (Fin 2 → ℝ)) (In : Set (Fin 2 → ℝ)) (a b c : Fin 2 → ℝ) :
    Prop where
  left_mem : (a, b) ∈ cycleEdges l
  right_mem : (b, c) ∈ cycleEdges l
  linearIndependent : LinearIndependent ℝ ![a - b, c - b]
  clean : ∀ e ∈ cycleEdges l, e ≠ (a, b) → e ≠ (b, c) → e ≠ (c, a) →
    segment ℝ e.1 e.2 ∩ convexHull ℝ {a, b, c} ⊆ {a, c}
  inside : convexHull ℝ {a, b, c} \ polygonSet l ⊆ In

/-- A vertex cycle **has inner ears** if for every pair of sides of its polygon, the first
bounded, and every edge, there is an inner ear on the first side whose apex is not on that
edge. -/
def HasInnerEars (l : List (Fin 2 → ℝ)) : Prop :=
  ∀ In Out : Set (Fin 2 → ℝ), IsSidePair (polygonSet l) In Out → IsBounded In →
    ∀ u w, (u, w) ∈ cycleEdges l → ∃ a b c, IsInnerEar l In a b c ∧ b ≠ u ∧ b ≠ w

theorem IsInnerEar.of_isRotated {l l₀ : List (Fin 2 → ℝ)} {In : Set (Fin 2 → ℝ)}
    (h : IsInnerEar l In a b c) (hr : l ~r l₀) : IsInnerEar l₀ In a b c where
  left_mem := (mem_cycleEdges_iff_of_isRotated hr).1 h.left_mem
  right_mem := (mem_cycleEdges_iff_of_isRotated hr).1 h.right_mem
  linearIndependent := h.linearIndependent
  clean e he := h.clean e ((mem_cycleEdges_iff_of_isRotated hr).2 he)
  inside := polygonSet_eq_of_isRotated hr ▸ h.inside

theorem HasInnerEars.of_isRotated {l l₀ : List (Fin 2 → ℝ)} (h : HasInnerEars l) (hr : l ~r l₀) :
    HasInnerEars l₀ := by
  intro In Out hside hIn u w huw
  rw [← polygonSet_eq_of_isRotated hr] at hside
  obtain ⟨a, b, c, he, hu, hw⟩ :=
    h In Out hside hIn u w ((mem_cycleEdges_iff_of_isRotated hr).2 huw)
  exact ⟨a, b, c, he.of_isRotated hr, hu, hw⟩

/-- **The triangle at the lowest vertex lies on the bounded side**, off the polygon, when the
other edges but `(c, a)` meet it only in `a` and `c`. -/
theorem IsSimplePolygon.diff_subset_of_lexMin (h : IsSimplePolygon (a :: b :: c :: l'))
    (hmin : ∀ x ∈ a :: b :: c :: l', toLex (b 0, b 1) ≤ toLex (x 0, x 1))
    (hli : LinearIndependent ℝ ![a - b, c - b]) {In Out : Set (Fin 2 → ℝ)}
    (hside : IsSidePair (polygonSet (a :: b :: c :: l')) In Out) (hIn : IsBounded In)
    (hclean : ∀ e ∈ cycleEdges (a :: b :: c :: l'), e ≠ (a, b) → e ≠ (b, c) → e ≠ (c, a) →
      segment ℝ e.1 e.2 ∩ convexHull ℝ {a, b, c} ⊆ {a, c}) :
    convexHull ℝ {a, b, c} \ polygonSet (a :: b :: c :: l') ⊆ In := by
  set f := earChart a b c hli
  set P := polygonSet (a :: b :: c :: l')
  obtain ⟨hIn0, -⟩ := h.eventually_mem_sides_of_lexMin hmin hli hside hIn
  have hlegP : segment ℝ a b ∪ segment ℝ b c ⊆ P := by
    show _ ⊆ polygonSet _
    rw [polygonSet_cons_cons_cons]; exact subset_union_right
  rintro x ⟨hxT, hxP⟩
  rw [← image_earChart_earTriangle hli] at hxT
  obtain ⟨y, hyT, rfl⟩ := hxT
  have hyl : y ∉ segment ℝ 0 earLeft ∪ segment ℝ 0 earRight := by
    intro hy
    apply hxP
    apply hlegP
    rw [segment_symm ℝ a b, ← mem_preimage, preimage_union, preimage_earChart_segment_left,
      preimage_earChart_segment_right]
    exact hy
  obtain ⟨hy0, hy1⟩ := pos_of_mem_earTriangle hyT hyl
  set S := (fun θ : ℝ => f (θ • y)) '' Ioc 0 1
  have hSc : IsPreconnected S :=
    isPreconnected_Ioc.image _ (by fun_prop : Continuous fun θ : ℝ => f (θ • y)).continuousOn
  have hdisj : Disjoint S P := by
    rw [Set.disjoint_left]
    rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ hP
    rcases hθ1.lt_or_eq with hθ1 | rfl
    · have hz0 : 0 < (θ • y) 0 := by simpa using mul_pos hθ0 hy0
      have hz1 : 0 < (θ • y) 1 := by simpa using mul_pos hθ0 hy1
      have hzφ : (θ • y) 0 + (θ • y) 1 < 1 := by
        have := hyT.2.2
        simp only [Pi.smul_apply, smul_eq_mul]
        nlinarith
      obtain ⟨e, he, hze⟩ := (mem_polygonSet_iff h.ne_nil).1 hP
      by_cases hab : e = (a, b)
      · subst hab
        rcases coord_eq_zero_of_mem_legs hli (Or.inl hze) with h' | h' <;> linarith
      by_cases hbc : e = (b, c)
      · subst hbc
        rcases coord_eq_zero_of_mem_legs hli (Or.inr hze) with h' | h' <;> linarith
      by_cases hca : e = (c, a)
      · subst hca
        have := add_eq_one_of_mem_segment
          (by rw [← preimage_earChart_segment_diag hli]; exact hze)
        linarith
      have hzT : f (θ • y) ∈ convexHull ℝ {a, b, c} := by
        rw [← image_earChart_earTriangle hli]
        exact mem_image_of_mem _ ⟨hz0.le, hz1.le, hzφ.le⟩
      rcases hclean e he hab hbc hca ⟨hze, hzT⟩ with h' | h'
      · change f (θ • y) = a at h'
        have : θ • y = earLeft := by
          have := congrArg f.symm h'
          rwa [f.symm_apply_apply, earChart_symm_earLeft] at this
        rw [this] at hzφ; simp at hzφ
      · change f (θ • y) = c at h'
        have : θ • y = earRight := by
          have := congrArg f.symm h'
          rwa [f.symm_apply_apply, earChart_symm_earRight] at this
        rw [this] at hzφ; simp at hzφ
    · exact hxP (by simpa using hP)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_mem_Ioo_smul hIn0 y
  have hθIn := hθ (by simpa using mul_pos hθ0 hy0) (by simpa using mul_pos hθ0 hy1)
  have hSIn := hside.subset_left hSc hdisj ⟨_, ⟨θ, ⟨hθ0, hθ1.le⟩, rfl⟩, hθIn⟩
  simpa using hSIn ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩

/-- **The bounded side of a piece.** Let `q` be a piece of a polygon `l`, sharing all edges but
one edge `d` of `q`, with the other edges of `l` on the outer side of `q` (up to the ends of `d`).
If the bounded side of `q` comes close to a point of the side `In` of `l` on the polygon `q`, it
lies in `In`, and so do the points of `q` off `l`. -/
theorem _root_.TauCeti.IsSidePair.subset_of_piece {q l : List (Fin 2 → ℝ)}
    {In' Out' In Out : Set (Fin 2 → ℝ)} (hside' : IsSidePair (polygonSet q) In' Out')
    (hIn'c : IsPreconnected In') (hside : IsSidePair (polygonSet l) In Out) (hl : l ≠ [])
    {d : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hd : d ∈ cycleEdges q)
    (hEl : ∀ e ∈ cycleEdges l, e ∈ cycleEdges q ∨ segment ℝ e.1 e.2 ⊆ Out' ∪ {d.1, d.2})
    {μ : Fin 2 → ℝ} (hμ : μ ∈ In) (hμq : μ ∈ polygonSet q) :
    In' ⊆ In ∧ polygonSet q \ polygonSet l ⊆ In := by
  have hd₁ : d.1 ∈ polygonSet q := segment_subset_polygonSet hd (left_mem_segment ℝ _ _)
  have hd₂ : d.2 ∈ polygonSet q := segment_subset_polygonSet hd (right_mem_segment ℝ _ _)
  have hPl : polygonSet l ⊆ polygonSet q ∪ Out' := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := (mem_polygonSet_iff hl).1 hx
    rcases hEl e he with he' | he'
    · exact Or.inl (segment_subset_polygonSet he' hxe)
    · rcases he' hxe with hx' | hx'
      · exact Or.inr hx'
      · rcases hx' with rfl | rfl
        exacts [Or.inl hd₁, Or.inl hd₂]
  have hdisj : Disjoint In' (polygonSet l) := by
    rw [Set.disjoint_left]
    intro x hx hxl
    rcases hPl hxl with h' | h'
    · exact Set.disjoint_left.1 hside'.disjoint_left hx h'
    · exact Set.disjoint_left.1 hside'.disjoint hx h'
  have hsub : In' ⊆ In := by
    refine hside.subset_left hIn'c hdisj ?_
    obtain ⟨x, hx⟩ :=
      mem_closure_iff.1 (hside'.subset_closure_left hμq) In hside.isOpen_left hμ
    exact ⟨x, hx.2, hx.1⟩
  refine ⟨hsub, fun x ⟨hxq, hxl⟩ => ?_⟩
  have : x ∈ closure In := closure_mono hsub (hside'.subset_closure_left hxq)
  rw [hside.closure_left] at this
  exact this.resolve_right hxl

/-- **Transferring inner ears.** Let `q` be a piece of a polygon `l`, sharing all edges but one
edge `d` of `q`, with the other edges of `l` on the outer side of `q` (up to the ends of `d`). An
inner ear of `q` away from `d` is an inner ear of `l`, on any set containing the bounded side of
`q` and the points of `q` off `l`. -/
theorem HasInnerEars.transfer {q l : List (Fin 2 → ℝ)} (hq : HasInnerEars q)
    {In' Out' In : Set (Fin 2 → ℝ)} (hside' : IsSidePair (polygonSet q) In' Out')
    (hIn' : IsBounded In') {d : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hd : d ∈ cycleEdges q)
    (hEq : ∀ e ∈ cycleEdges q, e ≠ d → e ∈ cycleEdges l)
    (hEl : ∀ e ∈ cycleEdges l, e ∈ cycleEdges q ∨ segment ℝ e.1 e.2 ⊆ Out' ∪ {d.1, d.2})
    (hsub : In' ⊆ In) (hqIn : polygonSet q \ polygonSet l ⊆ In) :
    ∃ a b c, IsInnerEar l In a b c ∧ b ∈ q ∧ b ≠ d.1 ∧ b ≠ d.2 := by
  obtain ⟨a, b, c, hE, hb₁, hb₂⟩ := hq In' Out' hside' hIn' d.1 d.2 hd
  have hab : (a, b) ≠ d := fun h => hb₂ (by subst h; rfl)
  have hbc : (b, c) ≠ d := fun h => hb₁ (by subst h; rfl)
  refine ⟨a, b, c, ⟨hEq _ hE.left_mem hab, hEq _ hE.right_mem hbc, hE.linearIndependent, ?_, ?_⟩,
    fst_mem_of_mem_cycleEdges hE.right_mem, hb₁, hb₂⟩
  · intro e he h1 h2 h3 x ⟨hxe, hxT⟩
    rcases hEl e he with heq | hO
    · exact hE.clean e heq h1 h2 h3 ⟨hxe, hxT⟩
    · rcases hO hxe with hxO | hxd
      · exfalso
        have hxq : x ∉ polygonSet q := fun hxq => Set.disjoint_left.1 hside'.disjoint_right hxO hxq
        exact Set.disjoint_left.1 hside'.disjoint (hE.inside ⟨hxT, hxq⟩) hxO
      · by_cases hdca : d = (c, a)
        · subst hdca
          rcases hxd with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        · have hxd' : x ∈ segment ℝ d.1 d.2 := by
            rcases hxd with rfl | rfl
            exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
          exact hE.clean d hd (Ne.symm hab) (Ne.symm hbc) hdca ⟨hxd', hxT⟩
  · rintro x ⟨hxT, hxl⟩
    by_cases hxq : x ∈ polygonSet q
    · exact hqIn ⟨hxq, hxl⟩
    · exact hsub (hE.inside ⟨hxT, hxq⟩)

theorem mem_insert_of_mem_segment_legs {a b c : Fin 2 → ℝ}
    (hli : LinearIndependent ℝ ![a - b, c - b]) {x : Fin 2 → ℝ} (hx : x ∈ segment ℝ a c)
    (hx' : x ∈ segment ℝ a b ∪ segment ℝ b c) : x ∈ ({a, c} : Set (Fin 2 → ℝ)) := by
  set f := earChart a b c hli
  have hx'' : f (f.symm x) ∈ segment ℝ a b ∪ segment ℝ b c := by rwa [f.apply_symm_apply]
  have hd : f.symm x ∈ segment ℝ earRight earLeft := by
    rw [← preimage_earChart_segment_diag hli, mem_preimage, f.apply_symm_apply, segment_symm]
    exact hx
  have hφ := add_eq_one_of_mem_segment hd
  rcases coord_eq_zero_of_mem_legs hli hx'' with h0 | h1
  · right
    have : f.symm x = earRight := by
      ext i; fin_cases i
      · simpa using h0
      · simp only [Fin.mk_one, earRight_one]; linarith
    rw [← f.apply_symm_apply x, this, earChart_earRight]
    rfl
  · left
    have : f.symm x = earLeft := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, earLeft_zero]; linarith
      · simpa using h1
    rw [← f.apply_symm_apply x, this, earChart_earLeft]

/-- **Cutting off a clean ear.** -/
theorem IsSimplePolygon.exists_cut {l : List (Fin 2 → ℝ)} (h : IsSimplePolygon l)
    (h4 : 3 < l.length) (hab : (a, b) ∈ cycleEdges l) (hbc : (b, c) ∈ cycleEdges l)
    (hli : LinearIndependent ℝ ![a - b, c - b])
    (hclean : ∀ e ∈ cycleEdges l, e ≠ (a, b) → e ≠ (b, c) → e ≠ (c, a) →
      segment ℝ e.1 e.2 ∩ convexHull ℝ {a, b, c} ⊆ {a, c}) :
    ∃ l', l ~r a :: b :: c :: l' ∧ pathSet (c :: (l' ++ [a])) ∩ convexHull ℝ {a, b, c} ⊆ {a, c} ∧
      IsSimplePolygon (a :: c :: l') ∧ l'.length + 3 = l.length := by
  obtain ⟨l', hr⟩ := exists_isRotated_of_mem_cycleEdges h.nodup h.three_le_length hab hbc
  have h' := h.of_isRotated hr
  have hlen : l.length = l'.length + 3 := by rw [hr.perm.length_eq]; simp
  have hl' : l' ≠ [] := by rintro rfl; simp at hlen; omega
  have hnd := h'.nodup
  have hR : pathSet (c :: (l' ++ [a])) ∩ convexHull ℝ {a, b, c} ⊆ {a, c} := by
    rintro x ⟨hx, hxT⟩
    rw [pathSet_cons_eq] at hx
    rcases hx with rfl | hx
    · exact Or.inr rfl
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    have he1 : e.1 ∈ c :: l' := by
      have := map_fst_pathEdges (c :: (l' ++ [a])) ▸ List.mem_map_of_mem (f := Prod.fst) he
      rwa [← List.cons_append, List.dropLast_concat] at this
    have hel : e ∈ cycleEdges l :=
      (mem_cycleEdges_iff_of_isRotated hr).2 (mem_cycleEdges_of_mem_pathEdges he)
    refine hclean e hel (fun h => ?_) (fun h => ?_)
      (fun h => (not_mem_pathEdges_of_nodup hnd hl').1 (h ▸ he)) ⟨hxe, hxT⟩
    · rw [h] at he1
      simp only [List.nodup_cons, List.mem_cons] at hnd he1
      tauto
    · rw [h] at he1
      simp only [List.nodup_cons, List.mem_cons] at hnd he1
      tauto
  refine ⟨l', hr, hR, ?_, by omega⟩
  refine h'.of_cycleEdges_subset (d := (a, c)) ?_ ?_ (by simp) (by simp) ?_ ?_
  · obtain ⟨x, l'', rfl⟩ := List.exists_cons_of_ne_nil hl'
    simp
  · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
    tauto
  · rintro x ⟨hx, hxP⟩
    rw [polygonSet_cons_cons_cons] at hxP
    rcases hxP with hxP | hxP
    · exact hR ⟨hxP, segment_subset_convexHull (by simp) (by simp) hx⟩
    · exact mem_insert_of_mem_segment_legs hli hx hxP
  · intro e he
    change e ∈ (a, c) :: pathEdges (c :: (l' ++ [a])) at he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl (mem_cycleEdges_of_mem_pathEdges he)

/-- A connected arc meeting a set with sides only at its ends, with a point on the second side,
lies on the second side apart from its ends. -/
theorem _root_.TauCeti.IsSidePair.subset_right_union {Q In' Out' A : Set (Fin 2 → ℝ)}
    (hside' : IsSidePair Q In' Out') {x z y : Fin 2 → ℝ} (hpre : IsPreconnected (A \ {x, z}))
    (hdisj : A ∩ Q ⊆ {x, z}) (hy : y ∈ A) (hyxz : y ∉ ({x, z} : Set (Fin 2 → ℝ)))
    (hyO : y ∈ Out') : A ⊆ Out' ∪ {x, z} := by
  have hsub := hside'.subset_right hpre
    (Set.disjoint_left.2 fun p hp hpQ => hp.2 (hdisj ⟨hp.1, hpQ⟩)) ⟨y, ⟨hy, hyxz⟩, hyO⟩
  intro p hp
  by_cases hp' : p ∈ ({x, z} : Set (Fin 2 → ℝ))
  · exact Or.inr hp'
  · exact Or.inl (hsub ⟨hp, hp'⟩)

theorem pathSet_triple (a b c : Fin 2 → ℝ) :
    pathSet [a, b, c] = segment ℝ a b ∪ segment ℝ b c := by
  rw [pathSet_cons_cons, pathSet_cons_cons, pathSet_singleton,
    union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ b c))]

theorem IsSimplePolygon.cut (h : IsSimplePolygon (a :: b :: c :: l')) (hl' : l' ≠ [])
    (hli : LinearIndependent ℝ ![a - b, c - b])
    (hR : pathSet (c :: (l' ++ [a])) ∩ convexHull ℝ {a, b, c} ⊆ {a, c}) :
    IsSimplePolygon (a :: c :: l') := by
  have hnd := h.nodup
  refine h.of_cycleEdges_subset (d := (a, c)) ?_ ?_ (by simp) (by simp) ?_ ?_
  · obtain ⟨x, l'', rfl⟩ := List.exists_cons_of_ne_nil hl'
    simp
  · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
    tauto
  · rintro x ⟨hx, hxP⟩
    rw [polygonSet_cons_cons_cons] at hxP
    rcases hxP with hxP | hxP
    · exact hR ⟨hxP, segment_subset_convexHull (by simp) (by simp) hx⟩
    · exact mem_insert_of_mem_segment_legs hli hx hxP
  · intro e he
    change e ∈ (a, c) :: pathEdges (c :: (l' ++ [a])) at he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl (mem_cycleEdges_of_mem_pathEdges he)

theorem isPLStandard_cut (hli : LinearIndependent ℝ ![a - b, c - b])
    (hR : pathSet (c :: (l' ++ [a])) ∩ convexHull ℝ {a, b, c} ⊆ {a, c})
    (hq : IsPLStandard 2 (polygonSet (a :: c :: l'))) :
    IsPLStandard 2 (polygonSet (a :: b :: c :: l')) := by
  rw [polygonSet_cons_cons_cons]
  rw [polygonSet_cons_cons] at hq
  exact hq.of_ear hli (isSegmentUnion_pathSet _) hR

/-- The edges of `a :: b :: c :: l'` other than the two at `b` lie on the rest. -/
theorem clean_of_pathSet
    (hR : pathSet (c :: (l' ++ [a])) ∩ convexHull ℝ {a, b, c} ⊆ {a, c}) :
    ∀ e ∈ cycleEdges (a :: b :: c :: l'), e ≠ (a, b) → e ≠ (b, c) → e ≠ (c, a) →
      segment ℝ e.1 e.2 ∩ convexHull ℝ {a, b, c} ⊆ {a, c} := by
  intro e he h1 h2 _ x hx
  rw [cycleEdges_cons_cons_cons] at he
  rcases List.mem_cons.1 he with rfl | he
  · exact (h1 rfl).elim
  rcases List.mem_cons.1 he with rfl | he
  · exact (h2 rfl).elim
  exact hR ⟨segment_subset_pathSet he hx.1, hx.2⟩

theorem earChart_earMid_mem (hli : LinearIndependent ℝ ![a - b, c - b]) :
    earChart a b c hli earMid ∈ segment ℝ a c := by
  have : earChart a b c hli '' segment ℝ earLeft earRight = segment ℝ a c := by
    rw [image_segment_continuousAffineEquiv, earChart_earLeft, earChart_earRight]
  exact this ▸ mem_image_of_mem _ earMid_mem_segment

/-- **The clean case of the induction step**: the corner at the lowest vertex is a clean ear. -/
theorem IsSimplePolygon.step_clean (h : IsSimplePolygon (a :: b :: c :: l')) (hl' : l' ≠ [])
    (hmin : ∀ x ∈ a :: b :: c :: l', toLex (b 0, b 1) ≤ toLex (x 0, x 1))
    (hli : LinearIndependent ℝ ![a - b, c - b])
    (hR : pathSet (c :: (l' ++ [a])) ∩ convexHull ℝ {a, b, c} ⊆ {a, c})
    (ih : ∀ q : List (Fin 2 → ℝ), IsSimplePolygon q → q.length < (a :: b :: c :: l').length →
      IsPLStandard 2 (polygonSet q) ∧ HasInnerEars q) :
    IsPLStandard 2 (polygonSet (a :: b :: c :: l')) ∧ HasInnerEars (a :: b :: c :: l') := by
  have hq := h.cut hl' hli hR
  obtain ⟨hqS, hqE⟩ := ih _ hq (by simp)
  refine ⟨isPLStandard_cut hli hR hqS, ?_⟩
  have hclean := clean_of_pathSet hR
  have hnd := h.nodup
  have hbq : b ∉ a :: c :: l' := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
    tauto
  intro In Out hside hIn u w huw
  have hT := h.diff_subset_of_lexMin hmin hli hside hIn hclean
  have hab : (a, b) ∈ cycleEdges (a :: b :: c :: l') := by simp [cycleEdges_cons_cons_cons]
  have hbc : (b, c) ∈ cycleEdges (a :: b :: c :: l') := by simp [cycleEdges_cons_cons_cons]
  have ear0 : IsInnerEar (a :: b :: c :: l') In a b c := ⟨hab, hbc, hli, hclean, hT⟩
  by_cases hb : b ≠ u ∧ b ≠ w
  · exact ⟨a, b, c, ear0, hb⟩
  obtain ⟨In', Out', hside', hIn'b, hIn'c⟩ := hqS.exists_isSidePair
  -- the two edges at `b` lie on the outer side of the cut polygon
  have h0 : ∀ x ∈ a :: b :: c :: l', b 0 ≤ x 0 := fun x hx => by
    have := hmin x hx
    rw [Prod.Lex.toLex_le_toLex] at this
    rcases this with h' | ⟨h', -⟩
    · exact h'.le
    · exact h'.le
  have hZ : segment ℝ a b ∪ segment ℝ b c ⊆ Out' ∪ {a, c} := by
    rw [← pathSet_triple]
    have hdisj : pathSet [a, b, c] ∩ polygonSet (a :: c :: l') ⊆ {a, c} := by
      rintro x ⟨hx, hxq⟩
      rw [pathSet_triple] at hx
      rw [polygonSet_cons_cons] at hxq
      rcases hxq with hxq | hxq
      · exact h.pathSet_inter_subset ⟨hxq, hx⟩
      · exact mem_insert_of_mem_segment_legs hli hxq hx
    have hbabc : b ∉ ({a, c} : Set (Fin 2 → ℝ)) := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨Ne.symm hnd.1.1, hnd.2.1.1⟩
    refine hside'.subset_right_union
      (h.isPreconnected_pathSet_diff (m := [b]) (by simp) (by simp)
        (by
          have := hnd
          simp only [List.nodup_cons, List.mem_cons, not_or, List.cons_append,
            List.nil_append, List.not_mem_nil, List.nodup_nil] at this ⊢
          tauto) ?_) hdisj (by simp [pathSet_triple, left_mem_segment, right_mem_segment]) hbabc ?_
    · intro e he
      simp only [List.cons_append, List.nil_append, pathEdges_cons_cons, pathEdges_singleton,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [hab, hbc]
    · refine hside'.mem_right_of_le hIn'b
        (polygonSet_subset_of_forall fun x hx => h0 x (by
          rcases List.mem_cons.1 hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        (fun hbP => hbabc (hdisj ⟨by rw [pathSet_triple]; exact Or.inl (right_mem_segment ℝ a b),
          hbP⟩))
        le_rfl
  have hμ : earChart a b c hli earMid ∈ In := by
    refine hT ⟨?_, fun hP => ?_⟩
    · rw [← image_earChart_earTriangle hli]
      exact mem_image_of_mem _ earMid_mem_earTriangle
    · rw [polygonSet_cons_cons_cons] at hP
      rcases hP with hP | hP
      · rcases hR ⟨hP, segment_subset_convexHull (by simp) (by simp)
          (earChart_earMid_mem hli)⟩ with h' | h'
        · exact earMid_ne_earLeft
            ((earChart a b c hli).injective (h'.trans (earChart_earLeft hli).symm))
        · exact earMid_ne_earRight
            ((earChart a b c hli).injective (h'.trans (earChart_earRight hli).symm))
      · rcases coord_eq_zero_of_mem_legs hli hP with h' | h' <;> simp at h'
  have hEq : ∀ e ∈ cycleEdges (a :: c :: l'), e ≠ (a, c) → e ∈ cycleEdges (a :: b :: c :: l') := by
    intro e he hne
    change e ∈ (a, c) :: pathEdges (c :: (l' ++ [a])) at he
    rcases List.mem_cons.1 he with rfl | he
    · exact (hne rfl).elim
    · exact mem_cycleEdges_of_mem_pathEdges he
  have hEl : ∀ e ∈ cycleEdges (a :: b :: c :: l'), e ∈ cycleEdges (a :: c :: l') ∨
      segment ℝ e.1 e.2 ⊆ Out' ∪ {(a, c).1, (a, c).2} := by
    intro e he
    rw [cycleEdges_cons_cons_cons] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inr fun x hx => hZ (Or.inl hx)
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inr fun x hx => hZ (Or.inr hx)
    · left
      change e ∈ (a, c) :: pathEdges (c :: (l' ++ [a]))
      exact List.mem_cons_of_mem _ he
  have hd : (a, c) ∈ cycleEdges (a :: c :: l') := by simp [cycleEdges_cons]
  obtain ⟨hsub, hqIn⟩ := hside'.subset_of_piece hIn'c hside h.ne_nil hd hEl hμ
    (segment_subset_polygonSet hd (earChart_earMid_mem hli))
  obtain ⟨a', b', c', hE', hb'q, hb'1, hb'2⟩ := hqE.transfer hside' hIn'b hd hEq hEl hsub hqIn
  refine ⟨a', b', c', hE', ?_⟩
  have hb'b : b' ≠ b := fun h => hbq (h ▸ hb'q)
  rw [not_and_or, not_not, not_not] at hb
  rcases hb with rfl | rfl
  · have := snd_eq_of_mem_cycleEdges hnd huw hbc
    subst this
    exact ⟨hb'b, hb'2⟩
  · have := fst_eq_of_mem_cycleEdges hnd huw hab
    subst this
    exact ⟨hb'1, hb'b⟩

theorem IsSimplePolygon.isPLStandard_of_isInnerEar {l : List (Fin 2 → ℝ)} (h : IsSimplePolygon l)
    (h4 : 3 < l.length) {In : Set (Fin 2 → ℝ)} (hE : IsInnerEar l In a b c)
    (ih : ∀ q : List (Fin 2 → ℝ), IsSimplePolygon q → q.length < l.length →
      IsPLStandard 2 (polygonSet q)) :
    IsPLStandard 2 (polygonSet l) := by
  obtain ⟨l'', hr, hR, hq, hlen⟩ :=
    h.exists_cut h4 hE.left_mem hE.right_mem hE.linearIndependent hE.clean
  rw [polygonSet_eq_of_isRotated hr]
  exact isPLStandard_cut hE.linearIndependent hR (ih _ hq (by simp; omega))

theorem earChart_smul_mem_segment (hli : LinearIndependent ℝ ![a - b, c - b]) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (x : Fin 2 → ℝ) :
    earChart a b c hli (τ • x) ∈ segment ℝ b (earChart a b c hli x) := by
  refine ⟨1 - τ, τ, by linarith, hτ0, by ring, ?_⟩
  rw [earChart_apply, earChart_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  module

/-- The vertex `c` in the chart of the corner `a, b, v`, for `v` inside the corner `a, b, c`. -/
theorem earChart_left_corner (hli : LinearIndependent ℝ ![a - b, c - b]) {v : Fin 2 → ℝ}
    (hli₁ : LinearIndependent ℝ ![a - b, v - b]) (hv1 : (earChart a b c hli).symm v 1 ≠ 0) :
    earChart a b v hli₁ ![-((earChart a b c hli).symm v 0 / (earChart a b c hli).symm v 1),
      1 / (earChart a b c hli).symm v 1] = c := by
  set v' := (earChart a b c hli).symm v
  have hv : v - b = v' 0 • (a - b) + v' 1 • (c - b) := by
    have := earChart_apply hli v'
    rw [(earChart a b c hli).apply_symm_apply] at this
    rw [this]; abel
  rw [earChart_apply, hv]
  ext i
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- The vertex `a` in the chart of the corner `v, b, c`, for `v` inside the corner `a, b, c`. -/
theorem earChart_right_corner (hli : LinearIndependent ℝ ![a - b, c - b]) {v : Fin 2 → ℝ}
    (hli₂ : LinearIndependent ℝ ![v - b, c - b]) (hv0 : (earChart a b c hli).symm v 0 ≠ 0) :
    earChart v b c hli₂ ![1 / (earChart a b c hli).symm v 0,
      -((earChart a b c hli).symm v 1 / (earChart a b c hli).symm v 0)] = a := by
  set v' := (earChart a b c hli).symm v
  have hv : v - b = v' 0 • (a - b) + v' 1 • (c - b) := by
    have := earChart_apply hli v'
    rw [(earChart a b c hli).apply_symm_apply] at this
    rw [this]; abel
  rw [earChart_apply, hv]
  ext i
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

theorem earChart_smul (hli : LinearIndependent ℝ ![a - b, c - b]) (τ : ℝ) (x : Fin 2 → ℝ) :
    earChart a b c hli (τ • x) = (1 - τ) • b + τ • earChart a b c hli x := by
  rw [earChart_apply, earChart_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  module

theorem pathSet_subset_polygonSet {l w : List (Fin 2 → ℝ)} (hw : 2 ≤ w.length)
    (hE : ∀ e ∈ pathEdges w, e ∈ cycleEdges l) : pathSet w ⊆ polygonSet l := by
  match w, hw with
  | p :: q :: m, _ =>
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_pathSet_iff.1 hx
    exact segment_subset_polygonSet (hE e he) hxe

/-- **The diagonal case of the induction step**: a diagonal from the lowest vertex splits the
polygon into two shorter ones, whose inner ears away from the diagonal are inner ears of the
whole polygon. -/
theorem IsSimplePolygon.step_diagonal {l₁ l₂ : List (Fin 2 → ℝ)} {v : Fin 2 → ℝ}
    (h : IsSimplePolygon (a :: b :: c :: (l₁ ++ v :: l₂)))
    (hmin : ∀ x ∈ a :: b :: c :: (l₁ ++ v :: l₂), toLex (b 0, b 1) ≤ toLex (x 0, x 1))
    (hli : LinearIndependent ℝ ![a - b, c - b])
    (hv0 : 0 < (earChart a b c hli).symm v 0) (hv1 : 0 < (earChart a b c hli).symm v 1)
    (hθ : ∀ θ : ℝ, 0 < θ → θ < 1 → earChart a b c hli (θ • (earChart a b c hli).symm v) ∉
      pathSet (c :: (l₁ ++ v :: l₂ ++ [a])))
    (ih : ∀ q : List (Fin 2 → ℝ), IsSimplePolygon q →
      q.length < (a :: b :: c :: (l₁ ++ v :: l₂)).length →
      IsPLStandard 2 (polygonSet q) ∧ HasInnerEars q) :
    IsPLStandard 2 (polygonSet (a :: b :: c :: (l₁ ++ v :: l₂))) ∧
      HasInnerEars (a :: b :: c :: (l₁ ++ v :: l₂)) := by
  set L := a :: b :: c :: (l₁ ++ v :: l₂) with hL
  set f := earChart a b c hli
  set v' := f.symm v
  have hfv : f v' = v := f.apply_symm_apply v
  have hnd := h.nodup
  have hnd' := hnd
  simp only [hL, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
    not_or] at hnd'
  obtain ⟨⟨hab, hac, ha1, hav, ha2⟩, ⟨hbc, hb1, hbv, hb2⟩, ⟨hc1, hcv, hc2⟩, hn1, ⟨hv2, hn2⟩,
    h12⟩ := hnd'
  have hdis : ∀ x ∈ l₁, x ∉ l₂ := fun x hx hx' => h12 x hx x (Or.inr hx') rfl
  have hv1' : ∀ x ∈ l₁, x ≠ v := fun x hx => h12 x hx v (Or.inl rfl)
  set A := pathEdges (c :: (l₁ ++ [v]))
  set B := pathEdges (v :: (l₂ ++ [a]))
  have hEL : cycleEdges L = (a, b) :: (b, c) :: (A ++ B) := by
    rw [hL, cycleEdges_cons_cons_cons]
    have := pathEdges_append_cons (c :: l₁) v (l₂ ++ [a])
    simp only [List.cons_append, List.append_assoc] at this ⊢
    rw [this]
  set P1 := a :: b :: v :: l₂
  set P2 := v :: b :: c :: l₁
  have hEP1 : cycleEdges P1 = (a, b) :: (b, v) :: B := cycleEdges_cons_cons_cons _ _ _ _
  have hEP2 : cycleEdges P2 = (v, b) :: (b, c) :: A := cycleEdges_cons_cons_cons _ _ _ _
  set wX := b :: ((c :: l₁) ++ [v])
  set wY := v :: ((l₂ ++ [a]) ++ [b])
  have hEX : pathEdges wX = (b, c) :: A := rfl
  have hEY : pathEdges wY = B ++ [(a, b)] := by
    have := pathEdges_append_cons (v :: l₂) a [b]
    simp only [List.cons_append] at this
    simp only [wY, List.append_assoc, this, B, pathEdges_cons_cons,
      pathEdges_singleton, List.cons_append, List.nil_append]
  have hmemL : ∀ e ∈ cycleEdges L, e = (a, b) ∨ e = (b, c) ∨ e ∈ A ∨ e ∈ B := by
    intro e he
    rw [hEL] at he
    simpa using he
  have hAL : ∀ e ∈ A, e ∈ cycleEdges L := fun e he => by rw [hEL]; simp [he]
  have hBL : ∀ e ∈ B, e ∈ cycleEdges L := fun e he => by rw [hEL]; simp [he]
  have habL : (a, b) ∈ cycleEdges L := by rw [hEL]; simp
  have hbcL : (b, c) ∈ cycleEdges L := by rw [hEL]; simp
  have hXL : ∀ e ∈ pathEdges wX, e ∈ cycleEdges L := fun e he => by
    rw [hEX] at he
    rcases List.mem_cons.1 he with rfl | he
    exacts [hbcL, hAL e he]
  have hYL : ∀ e ∈ pathEdges wY, e ∈ cycleEdges L := fun e he => by
    rw [hEY] at he
    rcases List.mem_append.1 he with he | he
    · exact hBL e he
    · rw [List.mem_singleton.1 he]; exact habL
  -- the diagonal
  have hdiag : segment ℝ b v ∩ polygonSet L ⊆ {b, v} := by
    rintro x ⟨⟨s, t, hs, ht, hst, rfl⟩, hxP⟩
    have hx : s • b + t • v = f (t • v') := by
      rw [earChart_smul, hfv, ← hst]; congr 1; ring_nf
    rcases ht.lt_or_eq with ht' | rfl
    · rcases (show t ≤ 1 by linarith).lt_or_eq with ht'' | rfl
      · exfalso
        rw [hx, polygonSet_cons_cons_cons] at hxP
        rcases hxP with hxP | hxP
        · exact hθ t ht' ht'' hxP
        · rcases coord_eq_zero_of_mem_legs hli hxP with h0 | h0 <;>
            simp only [Pi.smul_apply, smul_eq_mul] at h0
          · exact (mul_pos ht' hv0).ne' h0
          · exact (mul_pos ht' hv1).ne' h0
      · right
        simp only [mem_singleton_iff]
        rw [show s = 0 by linarith]; simp
    · left
      rw [show s = 1 by linarith]; simp
  have hbL : b ∈ L := by simp [hL]
  have hvL : v ∈ L := by simp [hL]
  have h1 : IsSimplePolygon P1 := by
    refine h.of_cycleEdges_subset (d := (b, v)) (by simp [P1]) ?_ hbL hvL hdiag ?_
    · simp only [P1, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hab, hav, ha2⟩, ⟨hbv, hb2⟩, hv2, hn2⟩
    · intro e he
      rw [hEP1] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl habL
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr rfl
      · exact Or.inl (hBL e he)
  have h2 : IsSimplePolygon P2 := by
    refine h.of_cycleEdges_subset (d := (v, b)) (by simp [P2]) ?_ hvL hbL
      (by show segment ℝ v b ∩ _ ⊆ {v, b}; rw [segment_symm, Set.pair_comm]; exact hdiag) ?_
    · simp only [P2, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨Ne.symm hbv, Ne.symm hcv, fun h => hv1' v h rfl⟩, ⟨hbc, hb1⟩, hc1, hn1⟩
    · intro e he
      rw [hEP2] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr rfl
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl hbcL
      · exact Or.inl (hAL e he)
  have hmin1 : ∀ x ∈ P1, toLex (b 0, b 1) ≤ toLex (x 0, x 1) := fun x hx => hmin x (by
    simp only [P1, hL, List.mem_cons, List.mem_append] at hx ⊢; tauto)
  have hmin2 : ∀ x ∈ P2, toLex (b 0, b 1) ≤ toLex (x 0, x 1) := fun x hx => hmin x (by
    simp only [P2, hL, List.mem_cons, List.mem_append] at hx ⊢; tauto)
  obtain ⟨hS1, hI1⟩ := ih P1 h1 (by simp only [P1, hL, List.length_cons, List.length_append]; omega)
  obtain ⟨hS2, hI2⟩ := ih P2 h2 (by simp only [P2, hL, List.length_cons, List.length_append]; omega)
  obtain ⟨In1, Out1, hside1, hIn1b, hIn1c⟩ := hS1.exists_isSidePair
  obtain ⟨In2, Out2, hside2, hIn2b, hIn2c⟩ := hS2.exists_isSidePair
  -- the two arcs of `L` between `b` and `v`
  have hX2 : 2 ≤ wX.length := by simp [wX]
  have hY2 : 2 ≤ wY.length := by simp [wY]
  have hrot : ((b :: c :: l₁) ++ (v :: (l₂ ++ [a]))).Nodup := by
    have := (List.nodup_rotate (n := 1)).2 hnd
    simpa [hL] using this
  obtain ⟨hndX, hndY, hsep⟩ := List.nodup_append.1 hrot
  have hXY : pathSet wX ∩ pathSet wY ⊆ {b, v} := by
    refine (h.pathSet_inter_pathSet_subset hXL hYL ?_ hX2 hY2).trans ?_
    · intro e he he'
      have h1' : e.1 ∈ wX.dropLast := map_fst_pathEdges wX ▸ List.mem_map_of_mem he
      have h2' : e.1 ∈ wY.dropLast := map_fst_pathEdges wY ▸ List.mem_map_of_mem he'
      rw [show wX = (b :: c :: l₁) ++ [v] from rfl, List.dropLast_concat] at h1'
      rw [show wY = (v :: (l₂ ++ [a])) ++ [b] from rfl, List.dropLast_concat] at h2'
      exact hsep _ h1' _ h2' rfl
    · rintro x ⟨h1', h2'⟩
      rw [show wX = (b :: c :: l₁) ++ [v] from rfl, List.mem_append, List.mem_singleton] at h1'
      rw [show wY = (v :: (l₂ ++ [a])) ++ [b] from rfl, List.mem_append,
        List.mem_singleton] at h2'
      rcases h1' with h1' | rfl
      · rcases h2' with h2' | rfl
        · exact (hsep _ h1' _ h2' rfl).elim
        · exact Or.inl rfl
      · exact Or.inr rfl
  have hPX : pathSet wX ⊆ polygonSet L := pathSet_subset_polygonSet hX2 hXL
  have hPY : pathSet wY ⊆ polygonSet L := pathSet_subset_polygonSet hY2 hYL
  have hP1 : polygonSet P1 = pathSet wY ∪ segment ℝ b v := by
    have := pathSet_append_cons (v :: l₂) a [b]
    simp only [List.cons_append] at this
    simp only [P1, wY, polygonSet_cons_cons_cons, List.append_assoc, List.singleton_append, this,
      pathSet_cons_cons, pathSet_singleton,
      union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ a b)), union_assoc]
  have hP2 : polygonSet P2 = pathSet wX ∪ segment ℝ v b := by
    simp only [P2, wX, polygonSet_cons_cons_cons, List.cons_append, pathSet_cons_cons]
    ext x
    simp only [mem_union]
    tauto
  have hbXY : b ∉ ({b, v} : Set (Fin 2 → ℝ)) → False := fun h => h (Or.inl rfl)
  -- the arc `wX` lies on the outer side of `P1`
  have hli1 := h1.linearIndependent_of_lexMin hmin1
  have hli2 := h2.linearIndependent_of_lexMin hmin2
  have hX : pathSet wX ⊆ Out1 ∪ {b, v} := by
    have hO1 := (h1.eventually_mem_sides_of_lexMin hmin1 hli1 hside1 hIn1b).2
    have hw1 := earChart_left_corner hli hli1 hv1.ne'
    obtain ⟨τ, hτ0, hτ1, hτO⟩ := exists_mem_Ioo_smul hO1
      ![-(v' 0 / v' 1), 1 / v' 1]
    have hneg : (τ • ![-(v' 0 / v' 1), 1 / v' 1]) 0 < 0 := by
      simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      have : 0 < v' 0 / v' 1 := div_pos hv0 hv1
      nlinarith
    have hy := earChart_smul_mem_segment hli1 hτ0.le hτ1.le ![-(v' 0 / v' 1), 1 / v' 1]
    rw [hw1] at hy
    refine hside1.subset_right_union
      (h.isPreconnected_pathSet_diff (m := c :: l₁) hbL hvL ?_ hXL) ?_
      (segment_subset_pathSet (List.mem_cons_self (a := (b, c))) hy) ?_ (hτO (Or.inl hneg))
    · show ((b :: c :: l₁) ++ [v]).Nodup
      refine List.nodup_append.2 ⟨hndX, List.nodup_singleton v, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy
      exact hy ▸ hsep x hx v List.mem_cons_self
    · rintro x ⟨hx, hx1⟩
      rw [hP1] at hx1
      rcases hx1 with hx1 | hx1
      · exact hXY ⟨hx, hx1⟩
      · exact hdiag ⟨hx1, hPX hx⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun hyb => ?_, fun hyv => ?_⟩
      · have := congrFun ((earChart a b v hli1).injective (hyb.trans (earChart_zero hli1).symm)) 0
        rw [Pi.zero_apply] at this
        exact hneg.ne this
      · rw [hyv] at hy
        rcases h.eq_or_eq_of_mem_segment hvL hbcL hy with h' | h'
        exacts [hbv h'.symm, hcv h'.symm]
  -- the arc `wY` lies on the outer side of `P2`
  have hY : pathSet wY ⊆ Out2 ∪ {v, b} := by
    have hO2 := (h2.eventually_mem_sides_of_lexMin hmin2 hli2 hside2 hIn2b).2
    have hw2 := earChart_right_corner hli hli2 hv0.ne'
    obtain ⟨τ, hτ0, hτ1, hτO⟩ := exists_mem_Ioo_smul hO2
      ![1 / v' 0, -(v' 1 / v' 0)]
    have hneg : (τ • ![1 / v' 0, -(v' 1 / v' 0)]) 1 < 0 := by
      have e1 : (τ • ![1 / v' 0, -(v' 1 / v' 0)]) 1 = τ * -(v' 1 / v' 0) := by simp
      have : 0 < v' 1 / v' 0 := div_pos hv1 hv0
      rw [e1]
      nlinarith
    have hy := earChart_smul_mem_segment hli2 hτ0.le hτ1.le ![1 / v' 0, -(v' 1 / v' 0)]
    rw [hw2, segment_symm] at hy
    have habY : (a, b) ∈ pathEdges wY := by rw [hEY]; simp
    refine hside2.subset_right_union
      (h.isPreconnected_pathSet_diff (m := l₂ ++ [a]) hvL hbL ?_ hYL) ?_
      (segment_subset_pathSet habY hy) ?_ (hτO (Or.inr hneg))
    · show ((v :: (l₂ ++ [a])) ++ [b]).Nodup
      refine List.nodup_append.2 ⟨hndY, List.nodup_singleton b, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy
      exact hy ▸ (hsep b List.mem_cons_self x hx).symm
    · rintro x ⟨hx, hx2⟩
      rw [hP2] at hx2
      rw [Set.pair_comm]
      rcases hx2 with hx2 | hx2
      · exact hXY ⟨hx2, hx⟩
      · exact hdiag ⟨by rw [segment_symm]; exact hx2, hPY hx⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun hyv => ?_, fun hyb => ?_⟩
      · rw [hyv] at hy
        rcases h.eq_or_eq_of_mem_segment hvL habL hy with h' | h'
        exacts [hav h'.symm, hbv h'.symm]
      · have := congrFun ((earChart v b c hli2).injective (hyb.trans (earChart_zero hli2).symm)) 1
        rw [Pi.zero_apply] at this
        exact hneg.ne this
  -- the pieces and their shared edges
  have hd1 : (b, v) ∈ cycleEdges P1 := by rw [hEP1]; simp
  have hd2 : (v, b) ∈ cycleEdges P2 := by rw [hEP2]; simp
  have hEq1 : ∀ e ∈ cycleEdges P1, e ≠ (b, v) → e ∈ cycleEdges L := by
    intro e he hne
    rw [hEP1] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact habL
    rcases List.mem_cons.1 he with rfl | he
    · exact (hne rfl).elim
    · exact hBL e he
  have hEq2 : ∀ e ∈ cycleEdges P2, e ≠ (v, b) → e ∈ cycleEdges L := by
    intro e he hne
    rw [hEP2] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact (hne rfl).elim
    rcases List.mem_cons.1 he with rfl | he
    · exact hbcL
    · exact hAL e he
  have hEl1 : ∀ e ∈ cycleEdges L, e ∈ cycleEdges P1 ∨
      segment ℝ e.1 e.2 ⊆ Out1 ∪ {(b, v).1, (b, v).2} := by
    intro e he
    rcases hmemL e he with rfl | rfl | he | he
    · left; rw [hEP1]; simp
    · right; exact fun x hx => hX (segment_subset_pathSet (by rw [hEX]; simp) hx)
    · right
      exact fun x hx =>
        hX (segment_subset_pathSet (by rw [hEX]; exact List.mem_cons_of_mem _ he) hx)
    · left; rw [hEP1]; simp [he]
  have hEl2 : ∀ e ∈ cycleEdges L, e ∈ cycleEdges P2 ∨
      segment ℝ e.1 e.2 ⊆ Out2 ∪ {(v, b).1, (v, b).2} := by
    intro e he
    rcases hmemL e he with rfl | rfl | he | he
    · right; exact fun x hx => hY (segment_subset_pathSet (by rw [hEY]; simp) hx)
    · left; rw [hEP2]; simp
    · left; rw [hEP2]; simp [he]
    · right
      exact fun x hx =>
        hY (segment_subset_pathSet (by rw [hEY]; exact List.mem_append_left _ he) hx)
  have hlen : 3 < L.length := by simp only [hL, List.length_cons, List.length_append]; omega
  obtain ⟨a₁, b₁, c₁, hE₁, -⟩ := hI1.transfer hside1 hIn1b hd1 hEq1 hEl1
    (In := In1 ∪ (polygonSet P1 \ polygonSet L)) subset_union_left subset_union_right
  refine ⟨h.isPLStandard_of_isInnerEar hlen hE₁ fun q hq hlt => (ih q hq hlt).1, ?_⟩
  -- two inner ears, one in each piece
  intro In Out hside hIn u w huw
  obtain ⟨θ, hθ0, hθ1, hθIn⟩ :=
    exists_mem_Ioo_smul (h.eventually_mem_sides_of_lexMin hmin hli hside hIn).1 v'
  have hμ := hθIn (by simpa using mul_pos hθ0 hv0) (by simpa using mul_pos hθ0 hv1)
  have hμd : f (θ • v') ∈ segment ℝ b v := hfv ▸ earChart_smul_mem_segment hli hθ0.le hθ1.le v'
  obtain ⟨hsub1, hq1⟩ := hside1.subset_of_piece hIn1c hside h.ne_nil hd1 hEl1 hμ
    (segment_subset_polygonSet hd1 hμd)
  obtain ⟨hsub2, hq2⟩ := hside2.subset_of_piece hIn2c hside h.ne_nil hd2 hEl2 hμ
    (segment_subset_polygonSet hd2 (by rw [segment_symm]; exact hμd))
  obtain ⟨a₁, b₁, c₁, hE₁, hb₁, hb₁b, hb₁v⟩ := hI1.transfer hside1 hIn1b hd1 hEq1 hEl1 hsub1 hq1
  obtain ⟨a₂, b₂, c₂, hE₂, hb₂, hb₂v, hb₂b⟩ := hI2.transfer hside2 hIn2b hd2 hEq2 hEl2 hsub2 hq2
  by_cases h₁ : b₁ ≠ u ∧ b₁ ≠ w
  · exact ⟨a₁, b₁, c₁, hE₁, h₁⟩
  by_cases h₂ : b₂ ≠ u ∧ b₂ ≠ w
  · exact ⟨a₂, b₂, c₂, hE₂, h₂⟩
  exfalso
  rw [not_and_or, not_not, not_not] at h₁ h₂
  -- the two apexes would be the ends of an edge of `L`, but no edge joins the two pieces
  have hcommon : ∀ x ∈ P1, x ∈ P2 → x = b ∨ x = v := by
    intro x hx1 hx2
    simp only [P1, P2, List.mem_cons] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl | hx1
    · rcases hx2 with h' | h' | h' | h'
      exacts [(hav h').elim, (hab h').elim, (hac h').elim, (ha1 h').elim]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hx2 with rfl | rfl | rfl | h'
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact (hc2 hx1).elim
      · exact (hdis _ h' hx1).elim
  have hsubA : ∀ x ∈ c :: (l₁ ++ [v]), x ∈ P2 := by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · simp [P2]
    · simp [P2, hx]
    · simp [P2]
  have hsubB : ∀ x ∈ v :: (l₂ ++ [a]), x ∈ P1 := by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · simp [P1]
    · simp [P1, hx]
    · simp [P1]
  have hsplit : ∀ e ∈ cycleEdges L, (e.1 ∈ P1 ∧ e.2 ∈ P1) ∨ (e.1 ∈ P2 ∧ e.2 ∈ P2) := by
    intro e he
    rcases hmemL e he with rfl | rfl | he | he
    · left; simp [P1]
    · right; simp [P2]
    · right
      exact ⟨hsubA _ (fst_mem_of_mem_pathEdges he), hsubA _ (snd_mem_of_mem_pathEdges he)⟩
    · left
      exact ⟨hsubB _ (fst_mem_of_mem_pathEdges he), hsubB _ (snd_mem_of_mem_pathEdges he)⟩
  have hb₁₂ : ∀ x ∈ P1, x ∈ P2 → x ≠ b₁ := fun x hx1 hx2 hx => by
    subst hx
    rcases hcommon _ hx1 hx2 with h' | h'
    exacts [hb₁b h', hb₁v h']
  have hb₂₁ : ∀ x ∈ P1, x ∈ P2 → x ≠ b₂ := fun x hx1 hx2 hx => by
    subst hx
    rcases hcommon _ hx1 hx2 with h' | h'
    exacts [hb₂b h', hb₂v h']
  rcases hsplit _ huw with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · rcases h₂ with rfl | rfl
    · exact hb₂₁ _ hu hb₂ rfl
    · exact hb₂₁ _ hw hb₂ rfl
  · rcases h₁ with rfl | rfl
    · exact hb₁₂ _ hb₁ hu rfl
    · exact hb₁₂ _ hb₁ hw rfl

end InnerEar

/-! ### Meisters' theorem and the planar PL Schoenflies theorem for polygons -/

section Meisters

variable {l : List (Fin 2 → ℝ)}

theorem cycleEdges_triple (a b c : Fin 2 → ℝ) :
    cycleEdges [a, b, c] = [(a, b), (b, c), (c, a)] := rfl

/-- **Meisters' two-ears theorem, with PL-standardness.** A simple polygon is PL-standard, and
for every pair of sides of it, the first bounded, and every edge, it has an inner ear on the first
side whose apex is not on that edge. -/
theorem IsSimplePolygon.isPLStandard_and_hasInnerEars (h : IsSimplePolygon l) :
    IsPLStandard 2 (polygonSet l) ∧ HasInnerEars l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  have ih' : ∀ q : List (Fin 2 → ℝ), IsSimplePolygon q → q.length < l.length →
      IsPLStandard 2 (polygonSet q) ∧ HasInnerEars q :=
    fun q hq hlt => ih _ (hn ▸ hlt) hq rfl
  obtain ⟨b, hb, hmin⟩ := exists_lexMin h.ne_nil
  obtain ⟨a, c, l', hr⟩ := exists_isRotated_cons_cons_cons h.three_le_length hb
  have h' := h.of_isRotated hr
  have hmin' : ∀ x ∈ a :: b :: c :: l', toLex (b 0, b 1) ≤ toLex (x 0, x 1) :=
    fun x hx => hmin x (hr.mem_iff.2 hx)
  have ih'' : ∀ q : List (Fin 2 → ℝ), IsSimplePolygon q →
      q.length < (a :: b :: c :: l').length → IsPLStandard 2 (polygonSet q) ∧ HasInnerEars q :=
    fun q hq hlt => ih' q hq (hr.perm.length_eq ▸ hlt)
  suffices H : IsPLStandard 2 (polygonSet (a :: b :: c :: l')) ∧ HasInnerEars (a :: b :: c :: l') by
    rw [polygonSet_eq_of_isRotated hr]
    exact ⟨H.1, H.2.of_isRotated hr.symm⟩
  have hli := h'.linearIndependent_of_lexMin hmin'
  by_cases hl' : l' = []
  · subst hl'
    refine ⟨polygonSet_triple a b c ▸ isPLStandard_triangle hli, ?_⟩
    intro In Out hside hIn u w huw
    have hT := h'.diff_subset_of_lexMin hmin' hli hside hIn (fun e he h1 h2 h3 => by
      rw [cycleEdges_triple] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      exacts [(h1 rfl).elim, (h2 rfl).elim, (h3 rfl).elim])
    have hnd := h'.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hvac : ∀ e ∈ cycleEdges [a, b, c], e ≠ (a, b) → e ≠ (b, c) → e ≠ (c, a) → False := by
      intro e he h1 h2 h3
      rw [cycleEdges_triple] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      exacts [h1 rfl, h2 rfl, h3 rfl]
    have hEab : (a, b) ∈ cycleEdges [a, b, c] := by simp [cycleEdges_triple]
    have hEbc : (b, c) ∈ cycleEdges [a, b, c] := by simp [cycleEdges_triple]
    have hEca : (c, a) ∈ cycleEdges [a, b, c] := by simp [cycleEdges_triple]
    have hS1 : ({b, c, a} : Set (Fin 2 → ℝ)) = {a, b, c} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    have hS2 : ({c, a, b} : Set (Fin 2 → ℝ)) = {a, b, c} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    have e1 : IsInnerEar [a, b, c] In a b c :=
      ⟨hEab, hEbc, hli, fun e he h1 h2 h3 => (hvac e he h1 h2 h3).elim, hT⟩
    have e2 : IsInnerEar [a, b, c] In b c a :=
      ⟨hEbc, hEca, linearIndependent_rotate hli,
        fun e he h1 h2 h3 => (hvac e he h3 h1 h2).elim, hS1 ▸ hT⟩
    have e3 : IsInnerEar [a, b, c] In c a b :=
      ⟨hEca, hEab, linearIndependent_rotate (linearIndependent_rotate hli),
        fun e he h1 h2 h3 => (hvac e he h2 h3 h1).elim, hS2 ▸ hT⟩
    rw [cycleEdges_triple] at huw
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huw
    rcases huw with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> rw [hu, hw]
    · exact ⟨b, c, a, e2, Ne.symm hnd.1.2, Ne.symm hnd.2.1⟩
    · exact ⟨c, a, b, e3, hnd.1.1, hnd.1.2⟩
    · exact ⟨a, b, c, e1, hnd.2.1, Ne.symm hnd.1.1⟩
  rcases h'.clean_or_diagonal hli hl' with hR | ⟨v, hv, hv0, hv1, -, hθ⟩
  · exact h'.step_clean hl' hmin' hli hR ih''
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
    exact h'.step_diagonal hmin' hli hv0 hv1 hθ ih''

/-- **Simple polygons are PL-standard**: some PL automorphism of the plane, supported in any
given open convex neighbourhood, carries a simple polygon onto the frontier of a solid
polytope. -/
theorem IsSimplePolygon.isPLStandard (h : IsSimplePolygon l) : IsPLStandard 2 (polygonSet l) :=
  h.isPLStandard_and_hasInnerEars.1

/-- **A polygonal Jordan theorem**: a simple polygon has a pair of sides (in the sense of
`IsSidePair`), the first bounded and preconnected. -/
theorem IsSimplePolygon.exists_isSidePair (h : IsSimplePolygon l) :
    ∃ In Out : Set (Fin 2 → ℝ), IsSidePair (polygonSet l) In Out ∧ IsBounded In ∧
      IsPreconnected In :=
  h.isPLStandard.exists_isSidePair

/-- **The planar PL Schoenflies theorem for polygons**: a simple polygon bounds a PL ball
filling. -/
theorem IsSimplePolygon.exists_isPLBallFilling (h : IsSimplePolygon l) :
    ∃ B, IsPLBallFilling 2 (polygonSet l) B :=
  h.isPLStandard.exists_isPLBallFilling

/-- **Meisters' two-ears theorem.** A simple polygon with at least four vertices has an inner ear
away from any given edge, on the bounded side of any pair of sides. -/
theorem IsSimplePolygon.hasInnerEars (h : IsSimplePolygon l) : HasInnerEars l :=
  h.isPLStandard_and_hasInnerEars.2

/-- **Simple polygons have clean ears**, in the sense of the ear induction `HasCleanEars`. -/
theorem hasCleanEars_isSimplePolygon : HasCleanEars IsSimplePolygon := by
  intro l h
  by_cases h4 : 3 < l.length
  · obtain ⟨In, Out, hside, hIn, -⟩ := h.isPLStandard.exists_isSidePair
    obtain ⟨y, hy⟩ := exists_mem_cycleEdges_fst (List.head_mem h.ne_nil)
    obtain ⟨a, b, c, hE, -⟩ := h.hasInnerEars In Out hside hIn _ _ hy
    obtain ⟨l', hr, hR, hq, hlen⟩ :=
      h.exists_cut h4 hE.left_mem hE.right_mem hE.linearIndependent hE.clean
    exact ⟨a, b, c, l', polygonSet_eq_of_isRotated hr, hE.linearIndependent,
      Or.inr ⟨hR, hq, by omega⟩⟩
  · obtain ⟨b, hb, hmin⟩ := exists_lexMin h.ne_nil
    obtain ⟨a, c, l', hr⟩ := exists_isRotated_cons_cons_cons h.three_le_length hb
    have hli := (h.of_isRotated hr).linearIndependent_of_lexMin
      fun x hx => hmin x (hr.mem_iff.2 hx)
    have hlen := hr.perm.length_eq
    refine ⟨a, b, c, l', polygonSet_eq_of_isRotated hr, hli, Or.inl ?_⟩
    simp only [List.length_cons] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)

end Meisters

end FCT.Geometry
