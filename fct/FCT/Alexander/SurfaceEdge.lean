module

public import FCT.Alexander.CapLift
public import FCT.Alexander.Triangulation
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Triangulated PL spheres are surfaces: every edge lies in exactly two triangles

Part of step 9 of the native Alexander theorem (PLAN §5.2 W3). A subset `S` of a space is
**locally planar** (`IsLocallyPlanar S`) when every point of `S` has a neighbourhood in `S`
carried homeomorphically onto an open subset of the plane, with the chart and its inverse given
by ambient formulas (`χ`, `ψ`). The cube boundary is locally planar through the cap chart and its
flip (`isLocallyPlanar_diskBoundary_three`), and local planarity passes to homeomorphic sets
(`IsLocallyPlanar.of_homeomorph`), so every subset of `ℝ³` homeomorphic to the cube boundary is
locally planar (`isLocallyPlanar_of_homeomorph_diskBoundary`).

For a finite geometric simplicial complex `K` with locally planar space, **every edge lies in
exactly two triangles, and in no other face but itself** (`IsLocallyPlanar.edge_faces`). The proof
is invariance of domain (Tau Ceti `TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`) at the
midpoint `x` of the edge `[a, b]`:

* *at least two triangles*: otherwise all faces through `x` lie in one triangle `abc` (a triangle
  of `K`, or any triangle on `[a, b]` when no face of `K` contains the edge). Near `x` the space is
  then inside the triangle, and the planar chart composed with affine coordinates of the
  triangle (`exists_triangleCoord`) would be an injective continuous map of an open planar set
  onto a neighbourhood of `x` in a closed half-plane (`not_forall_subset_triangle`);
* *at most two*: two triangles `abc`, `abd` of `K` unfold to a planar neighbourhood of the
  midpoint (`unfoldMap`, injective because the triangles meet only in the edge), whose image is a
  neighbourhood of `x` in the space by invariance of domain. The open simplex of any third face
  through `x` comes arbitrarily close to `x`, so it meets one of the two triangles, and is a face
  of it (`subset_or_subset_of_two_triangles`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology Module

namespace FCT.Geometry

/-! ### Locally planar sets -/

section LocallyPlanar

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- A set is **locally planar** when every point has a neighbourhood in the set carried onto an
open set of the plane by a map `χ`, continuous on the neighbourhood, with an inverse `ψ` continuous
on the open set. -/
def IsLocallyPlanar (S : Set E) : Prop :=
  ∀ x ∈ S, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ (χ : E → Fin 2 → ℝ) (ψ : (Fin 2 → ℝ) → E),
    ContinuousOn χ (S ∩ W) ∧ ContinuousOn ψ (χ '' (S ∩ W)) ∧ IsOpen (χ '' (S ∩ W)) ∧
      ∀ y ∈ S ∩ W, ψ (χ y) = y

/-- Local planarity passes to homeomorphic sets. -/
theorem IsLocallyPlanar.of_homeomorph {S : Set E} {T : Set E'} (hT : IsLocallyPlanar T)
    (h : S ≃ₜ T) : IsLocallyPlanar S := by
  classical
  intro x hx
  obtain ⟨W', hW', hxW', χ, ψ, hχ, hψ, hV, hψχ⟩ := hT _ (h ⟨x, hx⟩).2
  -- ambient extensions of `h` and its inverse
  obtain ⟨t₀, ht₀⟩ : T.Nonempty := ⟨_, (h ⟨x, hx⟩).2⟩
  let H : E → E' := fun z => if hz : z ∈ S then h ⟨z, hz⟩ else t₀
  let G : E' → E := fun z => if hz : z ∈ T then h.symm ⟨z, hz⟩ else x
  have hH : ∀ z : S, H z = h z := fun z => by simp [H, z.2]
  have hG : ∀ z : T, G z = h.symm z := fun z => by simp [G, z.2]
  have hHc : ContinuousOn H S := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp h.continuous using 1
    ext z
    exact hH z
  have hGc : ContinuousOn G T := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp h.symm.continuous using 1
    ext z
    exact hG z
  -- the neighbourhood in `S` is the preimage of `T ∩ W'`
  obtain ⟨W, hW, hWeq⟩ := (continuousOn_iff'.1 hHc) W' hW'
  have hmemW : ∀ z ∈ S, z ∈ W ↔ H z ∈ W' := fun z hz => by
    have := congrArg (z ∈ ·) hWeq
    simp only [mem_inter_iff, mem_preimage, hz, and_true, eq_iff_iff] at this
    exact this.symm
  have hHT : ∀ z ∈ S, H z ∈ T := fun z hz => by rw [hH ⟨z, hz⟩]; exact (h _).2
  have hGH : ∀ z ∈ S, G (H z) = z := fun z hz => by
    rw [hG ⟨H z, hHT z hz⟩]
    simp [hH ⟨z, hz⟩]
  have hHG : ∀ z ∈ T, H (G z) = z := fun z hz => by
    have h1 : G z ∈ S := by rw [hG ⟨z, hz⟩]; exact (h.symm _).2
    rw [hH ⟨G z, h1⟩]
    simp [hG ⟨z, hz⟩]
  have himage : H '' (S ∩ W) = T ∩ W' := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyS, hyW⟩, rfl⟩
      exact ⟨hHT y hyS, (hmemW y hyS).1 hyW⟩
    · rintro ⟨hzT, hzW⟩
      have h1 : G z ∈ S := by rw [hG ⟨z, hzT⟩]; exact (h.symm _).2
      exact ⟨G z, ⟨h1, (hmemW _ h1).2 (by rwa [hHG z hzT])⟩, hHG z hzT⟩
  refine ⟨W, hW, (hmemW x hx).2 (by rwa [hH ⟨x, hx⟩]), χ ∘ H, G ∘ ψ, ?_, ?_, ?_, ?_⟩
  · exact hχ.comp (hHc.mono inter_subset_left) (fun y hy => himage ▸ mem_image_of_mem H hy)
  · rw [image_comp, himage]
    refine hGc.comp hψ fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := hz
    rw [hψχ y hy]
    exact hy.1
  · rwa [image_comp, himage]
  · intro y hy
    have hy' : H y ∈ T ∩ W' := himage ▸ mem_image_of_mem H hy
    simp only [Function.comp_apply, hψχ _ hy', hGH y hy.1]

end LocallyPlanar

/-- The negation of a point of the cube boundary lies in the cube boundary. -/
theorem neg_mem_diskBoundary {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ diskBoundary n) :
    -x ∈ diskBoundary n := by
  simpa [diskBoundary] using hx

/-- **The cube boundary of `ℝ³` is locally planar**: below the top face through the cap chart,
above the bottom face through the cap chart of the negation. -/
theorem isLocallyPlanar_diskBoundary_three : IsLocallyPlanar (diskBoundary 3) := by
  have hcap : ContinuousOn capMap univ := (isPLOn_capMap univ).continuousOn
  have hinv : ContinuousOn capInv univ := (isPLOn_capInv univ).continuousOn
  -- the image of the part below the top face is the open square of radius `3`
  have himage : capMap '' (diskBoundary 3 ∩ {y | y 0 < 1}) = ball 0 3 := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
      exact mem_ball_zero_iff.2 ((norm_capMap_lt_three_iff (mem_capDomain_of_lt hy hy1)).2 hy1)
    · intro hz
      have hz' : z ∈ closedBall (0 : Fin 2 → ℝ) 3 := ball_subset_closedBall hz
      have hd := capInv_mem hz'
      refine ⟨capInv z, ⟨hd.1, ?_⟩, capMap_capInv z⟩
      change capInv z 0 < 1
      rw [← norm_capMap_lt_three_iff hd, capMap_capInv]
      exact mem_ball_zero_iff.1 hz
  intro x hx
  by_cases hx1 : x 0 < 1
  · refine ⟨{y | y 0 < 1}, isOpen_lt (continuous_apply 0) continuous_const, hx1, capMap, capInv,
      hcap.mono (subset_univ _), ?_, ?_, ?_⟩
    · exact hinv.mono (subset_univ _)
    · rw [himage]; exact isOpen_ball
    · rintro y ⟨hy, hy1⟩
      exact capInv_capMap (mem_capDomain_of_lt hy hy1)
  · -- above the bottom face: negate
    have hneg : ∀ y : Fin 3 → ℝ, y ∈ diskBoundary 3 ∩ {y | -1 < y 0} ↔
        -y ∈ diskBoundary 3 ∩ {y | y 0 < 1} := fun y => by
      constructor
      · rintro ⟨hy, hy1⟩
        have hy1' : -1 < y 0 := hy1
        refine ⟨neg_mem_diskBoundary hy, ?_⟩
        change -y 0 < 1
        linarith
      · rintro ⟨hy, hy1⟩
        have hy1' : -y 0 < 1 := hy1
        refine ⟨by simpa using neg_mem_diskBoundary hy, ?_⟩
        change -1 < y 0
        linarith
    have hx0 : -1 < x 0 := by
      have h0 : ‖x 0‖ ≤ ‖x‖ := norm_le_pi_norm x 0
      rw [mem_sphere_zero_iff_norm.1 hx, Real.norm_eq_abs] at h0
      linarith [(abs_le.1 h0).1, not_lt.1 hx1]
    have himage' : (capMap ∘ Neg.neg) '' (diskBoundary 3 ∩ {y | -1 < y 0}) = ball 0 3 := by
      rw [image_comp, ← himage]
      congr 1
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hneg w).1 hw
      · intro hy
        exact ⟨-y, (hneg (-y)).2 (by simpa using hy), neg_neg y⟩
    refine ⟨{y | -1 < y 0}, isOpen_lt continuous_const (continuous_apply 0), hx0,
      capMap ∘ Neg.neg, Neg.neg ∘ capInv, ?_, ?_, ?_, ?_⟩
    · exact (hcap.mono (subset_univ _)).comp continuous_neg.continuousOn (fun _ _ => mem_univ _)
    · exact continuous_neg.continuousOn.comp (hinv.mono (subset_univ _)) (fun _ _ => mem_univ _)
    · rw [himage']; exact isOpen_ball
    · intro y hy
      have h := (hneg y).1 hy
      simp only [Function.comp_apply, capInv_capMap (mem_capDomain_of_lt h.1 h.2), neg_neg]

/-- Subsets homeomorphic to the cube boundary of `ℝ³` are locally planar. -/
theorem isLocallyPlanar_of_homeomorph_diskBoundary {E : Type*} [TopologicalSpace E] {S : Set E}
    (h : S ≃ₜ diskBoundary 3) : IsLocallyPlanar S :=
  isLocallyPlanar_diskBoundary_three.of_homeomorph h

/-! ### Triangles in `ℝᵐ` -/

section Triangle

variable {m : ℕ}

/-- Points of a triangle, in coordinates. -/
theorem mem_convexHull_triangle {a b c : Fin m → ℝ} {w : Fin 2 → ℝ} (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1)
    (h01 : w 0 + w 1 ≤ 1) :
    a + w 0 • (b - a) + w 1 • (c - a) ∈ convexHull ℝ ({a, b, c} : Set (Fin m → ℝ)) := by
  have key := (convex_convexHull ℝ ({a, b, c} : Set (Fin m → ℝ))).sum_mem
    (t := Finset.univ) (w := ![1 - w 0 - w 1, w 0, w 1]) (z := ![a, b, c])
    (fun i _ => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring) (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
  convert key using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  module

/-- **Affine coordinates of a triangle**: a continuous map inverting the parametrization
`w ↦ a + w₀ (b - a) + w₁ (c - a)`, and the description of the closed triangle in these
coordinates. -/
theorem exists_triangleCoord {a b c : Fin m → ℝ} (h : LinearIndependent ℝ ![b - a, c - a]) :
    ∃ L : (Fin m → ℝ) → Fin 2 → ℝ, Continuous L ∧
      (∀ w : Fin 2 → ℝ, L (a + w 0 • (b - a) + w 1 • (c - a)) = w) ∧
      ∀ y ∈ convexHull ℝ ({a, b, c} : Set (Fin m → ℝ)), ∃ w : Fin 2 → ℝ,
        y = a + w 0 • (b - a) + w 1 • (c - a) ∧ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1 := by
  set f := Fintype.linearCombination ℝ ![b - a, c - a]
  have hf : ∀ w, f w = w 0 • (b - a) + w 1 • (c - a) := fun w => by
    simp [f, Fintype.linearCombination_apply, Fin.sum_univ_two]
  have hinj : Function.Injective f := linearIndependent_iff_injective_fintypeLinearCombination.1 h
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨fun y => g (y - a), (LinearMap.continuous_of_finiteDimensional g).comp
    (continuous_id.sub continuous_const), fun w => ?_, ?_⟩
  · have : a + w 0 • (b - a) + w 1 • (c - a) - a = f w := by rw [hf]; abel
    change g (a + w 0 • (b - a) + w 1 • (c - a) - a) = w
    rw [this]
    exact LinearMap.congr_fun hg w
  · refine fun y hy => (convexHull_min (t := {y | ∃ w : Fin 2 → ℝ,
        y = a + w 0 • (b - a) + w 1 • (c - a) ∧ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1}) ?_ ?_) hy
    · rintro y (rfl | rfl | rfl)
      · exact ⟨0, by simp, by simp, by simp, by simp⟩
      · exact ⟨![1, 0], by simp, by simp, by simp, by simp⟩
      · exact ⟨![0, 1], by simp, by simp, by simp, by simp⟩
    · rintro y ⟨u, rfl, hu0, hu1, hu01⟩ z ⟨w, rfl, hw0, hw1, hw01⟩ α β hα hβ hαβ
      refine ⟨α • u + β • w, ?_, ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show β = 1 - α by linarith]
        module
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith

/-- The midpoint of `[a, b]` in triangle coordinates. -/
theorem midpoint_eq_triangle (a b c : Fin m → ℝ) :
    midpoint ℝ a b = a + (![1 / 2, 0] : Fin 2 → ℝ) 0 • (b - a) + (![1 / 2, 0] : Fin 2 → ℝ) 1 • (c - a) := by
  simp only [midpoint_eq_smul_add, invOf_eq_inv, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero]
  module

end Triangle

/-! ### Edges of locally planar complexes -/

section Edge

variable {m : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}

/-- **No boundary edges.** If all faces through the midpoint of `[a, b]` lie in one triangle
`abc`, the space of a finite complex is not locally planar there: near the midpoint the space would
be a neighbourhood of a point on the edge of a closed half-plane, against invariance of domain. -/
theorem IsLocallyPlanar.not_forall_subset_triangle (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) {a b c : Fin m → ℝ} (hli : LinearIndependent ℝ ![b - a, c - a])
    (hx : midpoint ℝ a b ∈ K.space)
    (h : ∀ s ∈ K.faces, midpoint ℝ a b ∈ convexHull ℝ (s : Set (Fin m → ℝ)) →
      convexHull ℝ (s : Set (Fin m → ℝ)) ⊆ convexHull ℝ {a, b, c}) : False := by
  set x := midpoint ℝ a b with hxdef
  obtain ⟨W, hW, hxW, χ, ψ, hχ, hψ, hV, hψχ⟩ := hS x hx
  obtain ⟨L, hLc, hLw, hLrep⟩ := exists_triangleCoord hli
  -- the faces missing `x` are at positive distance
  set I : Set (Finset (Fin m → ℝ)) := {s | s ∈ K.faces ∧ x ∉ convexHull ℝ (s : Set (Fin m → ℝ))}
  have hI : ∀ s, s ∈ I ↔ s ∈ K.faces ∧ x ∉ convexHull ℝ (s : Set (Fin m → ℝ)) := fun _ => Iff.rfl
  set F := ⋃ s ∈ I, convexHull ℝ (s : Set (Fin m → ℝ))
  have hF : IsClosed F :=
    (hKf.subset fun s hs => ((hI s).1 hs).1).isClosed_biUnion fun s _ =>
      s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
  have hsub : ∀ y ∈ K.space, y ∉ F → y ∈ convexHull ℝ {a, b, c} := by
    intro y hy hyF
    obtain ⟨s, hs, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    by_cases hxs : x ∈ convexHull ℝ (s : Set (Fin m → ℝ))
    · exact h s hs hxs hys
    · exact absurd (mem_biUnion ((hI s).2 ⟨hs, hxs⟩) hys) hyF
  have hxF : x ∉ F := by
    simp only [F, mem_iUnion, not_exists]
    exact fun s hs => ((hI s).1 hs).2
  set V := χ '' (K.space ∩ W) ∩ ψ ⁻¹' Fᶜ
  have hVo : IsOpen V := hψ.isOpen_inter_preimage hV hF.isOpen_compl
  have hψV : ∀ z ∈ V, ψ z ∈ K.space ∧ ψ z ∉ F ∧ χ (ψ z) = z := by
    rintro z ⟨⟨y, hy, rfl⟩, hz⟩
    rw [hψχ y hy]
    exact ⟨hy.1, by simpa [hψχ y hy] using hz, rfl⟩
  have hcont : ContinuousOn (L ∘ ψ) V := hLc.comp_continuousOn (hψ.mono inter_subset_left)
  have hinj : InjOn (L ∘ ψ) V := by
    intro z₁ hz₁ z₂ hz₂ hz
    obtain ⟨h1S, h1F, h1⟩ := hψV z₁ hz₁
    obtain ⟨h2S, h2F, h2⟩ := hψV z₂ hz₂
    obtain ⟨w₁, hw₁, -⟩ := hLrep _ (hsub _ h1S h1F)
    obtain ⟨w₂, hw₂, -⟩ := hLrep _ (hsub _ h2S h2F)
    have : w₁ = w₂ := by
      have := hz
      simp only [Function.comp_apply, hw₁, hw₂, hLw] at this
      exact this
    rw [← h1, ← h2, hw₁, hw₂, this]
  have hO := hVo.image_of_continuousOn_of_injOn (E := Fin 2 → ℝ) (F := Fin 2 → ℝ) hcont hinj rfl
  have hxV : χ x ∈ V := ⟨⟨x, ⟨hx, hxW⟩, rfl⟩, by simpa [hψχ x ⟨hx, hxW⟩] using hxF⟩
  have hLx : L x = ![1 / 2, 0] := by rw [hxdef, midpoint_eq_triangle a b c, hLw]
  have hLxO : L x ∈ (L ∘ ψ) '' V := ⟨χ x, hxV, by simp [hψχ x ⟨hx, hxW⟩]⟩
  -- move down from `L x` inside the open image
  have ht : Tendsto (fun δ : ℝ => L x - δ • Pi.single 1 1) (𝓝[>] 0) (𝓝 (L x)) := by
    have : Continuous fun δ : ℝ => L x - δ • (Pi.single 1 1 : Fin 2 → ℝ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδO, hδ⟩ := ((ht.eventually (hO.mem_nhds hLxO)).and self_mem_nhdsWithin).exists
  obtain ⟨z, hz, hzeq⟩ := hδO
  obtain ⟨hzS, hzF, -⟩ := hψV z hz
  obtain ⟨w, hw, -, hw1, -⟩ := hLrep _ (hsub _ hzS hzF)
  have : L (ψ z) 1 = -δ := by
    rw [show L (ψ z) = (L ∘ ψ) z from rfl, hzeq, hLx]
    simp
  rw [hw, hLw] at this
  have hδ' : (0 : ℝ) < δ := hδ
  linarith

/-- The unfolding of two triangles `abc`, `abd` on a common edge: the upper half-plane goes to
`abc`, the lower one to `abd`. -/
def unfoldMap (a b c d : Fin m → ℝ) (p : Fin 2 → ℝ) : Fin m → ℝ :=
  a + p 0 • (b - a) + max (p 1) 0 • (c - a) + max (-p 1) 0 • (d - a)

theorem continuous_unfoldMap (a b c d : Fin m → ℝ) : Continuous (unfoldMap a b c d) := by
  unfold unfoldMap
  fun_prop

theorem unfoldMap_of_nonneg (a b c d : Fin m → ℝ) {p : Fin 2 → ℝ} (hp : 0 ≤ p 1) :
    unfoldMap a b c d p = a + p 0 • (b - a) + p 1 • (c - a) := by
  simp [unfoldMap, max_eq_left hp, max_eq_right (neg_nonpos.2 hp)]

theorem unfoldMap_of_nonpos (a b c d : Fin m → ℝ) {p : Fin 2 → ℝ} (hp : p 1 ≤ 0) :
    unfoldMap a b c d p = a + (![p 0, -p 1] : Fin 2 → ℝ) 0 • (b - a) +
      (![p 0, -p 1] : Fin 2 → ℝ) 1 • (d - a) := by
  simp [unfoldMap, max_eq_right hp, max_eq_left (neg_nonneg.2 hp)]

/-- Points of the edge `[a, b]` in triangle coordinates. -/
theorem exists_eq_of_mem_segment {a b : Fin m → ℝ} {y : Fin m → ℝ} (hy : y ∈ segment ℝ a b)
    (c : Fin m → ℝ) : ∃ μ : ℝ, y = a + (![μ, 0] : Fin 2 → ℝ) 0 • (b - a) +
      (![μ, 0] : Fin 2 → ℝ) 1 • (c - a) := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨μ, -, rfl⟩ := hy
  refine ⟨μ, ?_⟩
  simp only [AffineMap.lineMap_apply_module, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero]
  module

/-- The unfolding is injective on the closed diamond half `0 ≤ p₀`, `p₀ + |p₁| ≤ 1` when the two
triangles meet only in their common edge. -/
theorem injOn_unfoldMap {a b c d : Fin m → ℝ} (hli₁ : LinearIndependent ℝ ![b - a, c - a])
    (hli₂ : LinearIndependent ℝ ![b - a, d - a])
    (h₁₂ : convexHull ℝ {a, b, c} ∩ convexHull ℝ {a, b, d} ⊆ segment ℝ a b) :
    InjOn (unfoldMap a b c d) {p | 0 ≤ p 0 ∧ p 0 + |p 1| ≤ 1} := by
  obtain ⟨L₁, -, hL₁, -⟩ := exists_triangleCoord hli₁
  obtain ⟨L₂, -, hL₂, -⟩ := exists_triangleCoord hli₂
  -- the values on the two closed halves
  have hmem₁ : ∀ p : Fin 2 → ℝ, 0 ≤ p 0 → p 0 + |p 1| ≤ 1 → 0 ≤ p 1 →
      unfoldMap a b c d p ∈ convexHull ℝ {a, b, c} := fun p h0 h1 hp => by
    rw [unfoldMap_of_nonneg _ _ _ _ hp]
    exact mem_convexHull_triangle h0 hp (by rwa [abs_of_nonneg hp] at h1)
  have hmem₂ : ∀ p : Fin 2 → ℝ, 0 ≤ p 0 → p 0 + |p 1| ≤ 1 → p 1 ≤ 0 →
      unfoldMap a b c d p ∈ convexHull ℝ {a, b, d} := fun p h0 h1 hp => by
    rw [unfoldMap_of_nonpos _ _ _ _ hp]
    exact mem_convexHull_triangle (by simpa using h0) (by simpa using hp)
      (by simpa [abs_of_nonpos hp] using h1)
  have hv₁ : ∀ p : Fin 2 → ℝ, 0 ≤ p 1 → L₁ (unfoldMap a b c d p) = p := fun p hp => by
    rw [unfoldMap_of_nonneg _ _ _ _ hp, hL₁]
  have hv₂ : ∀ p : Fin 2 → ℝ, p 1 ≤ 0 → L₂ (unfoldMap a b c d p) = ![p 0, -p 1] := fun p hp => by
    rw [unfoldMap_of_nonpos _ _ _ _ hp, hL₂]
  -- a point on both halves is on the edge, where both coordinates vanish
  have hmixed : ∀ p q : Fin 2 → ℝ, p ∈ {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ p 0 + |p 1| ≤ 1} →
      q ∈ {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ p 0 + |p 1| ≤ 1} → 0 ≤ p 1 → q 1 ≤ 0 →
      unfoldMap a b c d p = unfoldMap a b c d q → p = q := by
    intro p q hp hq hp1 hq1 hpq
    have hy := h₁₂ ⟨hmem₁ p hp.1 hp.2 hp1, hpq ▸ hmem₂ q hq.1 hq.2 hq1⟩
    obtain ⟨μ, hμ⟩ := exists_eq_of_mem_segment hy c
    obtain ⟨μ', hμ'⟩ := exists_eq_of_mem_segment hy d
    have e₁ := hv₁ p hp1
    rw [hμ, hL₁] at e₁
    have e₂ := hv₂ q hq1
    rw [← hpq, hμ', hL₂] at e₂
    have hp0 := congrFun e₁ 0
    have hp1' := congrFun e₁ 1
    have hq0 := congrFun e₂ 0
    have hq1' := congrFun e₂ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1' hq0 hq1'
    -- `μ = μ'` from the two descriptions of the same point
    have hμμ : μ = μ' := by
      have := hμ.symm.trans hμ'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero,
        add_right_inj] at this
      have hba : b - a ≠ 0 := hli₁.ne_zero 0
      exact smul_left_injective ℝ hba this
    funext i
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  rintro p hp q hq hpq
  rcases le_total 0 (p 1) with hp1 | hp1 <;> rcases le_total 0 (q 1) with hq1 | hq1
  · rw [← hv₁ p hp1, ← hv₁ q hq1, hpq]
  · exact hmixed p q hp hq hp1 hq1 hpq
  · exact (hmixed q p hq hp hq1 hp1 hpq.symm).symm
  · have := (hv₂ p hp1).symm.trans (hpq ▸ hv₂ q hq1)
    funext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1

/-- **No branching edges.** Let `abc` and `abd` be two triangles of a complex with locally planar
space, meeting only in the edge `[a, b]`. Then every face through the midpoint of the edge is a
face of one of the two triangles: their unfolding is a neighbourhood of the midpoint in the space,
by invariance of domain, while the open simplex of any other face comes arbitrarily close. -/
theorem IsLocallyPlanar.subset_or_subset_of_two_triangles (hS : IsLocallyPlanar K.space)
    {a b c d : Fin m → ℝ} (hli₁ : LinearIndependent ℝ ![b - a, c - a])
    (hli₂ : LinearIndependent ℝ ![b - a, d - a]) {t₁ t₂ : Finset (Fin m → ℝ)}
    (ht₁ : t₁ ∈ K.faces) (ht₂ : t₂ ∈ K.faces) (ht₁e : (t₁ : Set (Fin m → ℝ)) = {a, b, c})
    (ht₂e : (t₂ : Set (Fin m → ℝ)) = {a, b, d})
    (h₁₂ : convexHull ℝ {a, b, c} ∩ convexHull ℝ {a, b, d} ⊆ segment ℝ a b)
    {s : Finset (Fin m → ℝ)} (hs : s ∈ K.faces)
    (hxs : midpoint ℝ a b ∈ convexHull ℝ (s : Set (Fin m → ℝ))) : s ⊆ t₁ ∨ s ⊆ t₂ := by
  set x := midpoint ℝ a b with hxdef
  have hx : x ∈ K.space := Geometry.SimplicialComplex.convexHull_subset_space hs hxs
  obtain ⟨W, hW, hxW, χ, ψ, hχ, -, -, hψχ⟩ := hS x hx
  have hf : Continuous (unfoldMap a b c d) := continuous_unfoldMap a b c d
  have hsp₁ : convexHull ℝ {a, b, c} ⊆ K.space := by
    rw [← ht₁e]; exact Geometry.SimplicialComplex.convexHull_subset_space ht₁
  have hsp₂ : convexHull ℝ {a, b, d} ⊆ K.space := by
    rw [← ht₂e]; exact Geometry.SimplicialComplex.convexHull_subset_space ht₂
  -- the unfolding of the open diamond half near the midpoint
  have hDo : IsOpen {p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} := (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt ((continuous_apply 0).add (continuous_abs.comp (continuous_apply 1)))
      continuous_const)
  have hVo : IsOpen ({p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} ∩ unfoldMap a b c d ⁻¹' W) :=
    hDo.inter (hW.preimage hf)
  have hfD : ∀ p : Fin 2 → ℝ, 0 < p 0 ∧ p 0 + |p 1| < 1 → unfoldMap a b c d p ∈ convexHull ℝ {a, b, c} ∪ convexHull ℝ {a, b, d} := by
    intro p hp
    rcases le_total 0 (p 1) with hp1 | hp1
    · left
      rw [unfoldMap_of_nonneg _ _ _ _ hp1]
      exact mem_convexHull_triangle hp.1.le hp1 (by rw [abs_of_nonneg hp1] at hp; exact hp.2.le)
    · right
      rw [unfoldMap_of_nonpos _ _ _ _ hp1]
      exact mem_convexHull_triangle (by simpa using hp.1.le) (by simpa using hp1)
        (by simpa [abs_of_nonpos hp1] using hp.2.le)
  have hmaps : MapsTo (unfoldMap a b c d)
      ({p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} ∩ unfoldMap a b c d ⁻¹' W) (K.space ∩ W) :=
    fun p (hp : (0 < p 0 ∧ p 0 + |p 1| < 1) ∧ unfoldMap a b c d p ∈ W) =>
      ⟨(hfD p hp.1).elim (fun h => hsp₁ h) (fun h => hsp₂ h), hp.2⟩
  have hχinj : InjOn χ (K.space ∩ W) := fun y hy z hz hyz => by
    rw [← hψχ y hy, ← hψχ z hz, hyz]
  have hfinj : InjOn (unfoldMap a b c d)
      ({p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} ∩ unfoldMap a b c d ⁻¹' W) :=
    (injOn_unfoldMap hli₁ hli₂ h₁₂).mono
      fun p (hp : (0 < p 0 ∧ p 0 + |p 1| < 1) ∧ unfoldMap a b c d p ∈ W) =>
        show 0 ≤ p 0 ∧ p 0 + |p 1| ≤ 1 from ⟨hp.1.1.le, hp.1.2.le⟩
  have hpx : (![1 / 2, 0] : Fin 2 → ℝ) ∈
      {p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 + |p 1| < 1} ∩ unfoldMap a b c d ⁻¹' W := by
    refine ⟨show 0 < (![1 / 2, 0] : Fin 2 → ℝ) 0 ∧ _ from ⟨by norm_num, by norm_num⟩, ?_⟩
    show unfoldMap a b c d ![1 / 2, 0] ∈ W
    rw [unfoldMap_of_nonneg _ _ _ _ (by simp), ← midpoint_eq_triangle]
    exact hxW
  have hfx : unfoldMap a b c d ![1 / 2, 0] = x := by
    rw [unfoldMap_of_nonneg _ _ _ _ (by simp), ← midpoint_eq_triangle]
  have hnhds := IsOpen.image_mem_nhdsWithin_of_continuousOn_of_injOn (E := Fin 2 → ℝ)
    (F := Fin 2 → ℝ) hVo hχ hχinj hmaps (hχ.comp hf.continuousOn hmaps) (hχinj.comp hfinj hmaps)
    rfl hpx
  rw [hfx] at hnhds
  obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.1 hnhds
  -- a point of the open simplex of `s` near the midpoint
  have hne : (convexHull ℝ (s : Set (Fin m → ℝ))).Nonempty :=
    convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 (K.nonempty_of_mem_faces hs))
  obtain ⟨β, hβ⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hne
  have hlim : Tendsto (fun ε : ℝ => AffineMap.lineMap x β ε) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun ε : ℝ => AffineMap.lineMap x β ε := by
      exact AffineMap.lineMap_continuous
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := by
    exact nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  obtain ⟨ε, ⟨hεO, hεW⟩, hε1, hε0⟩ :=
    ((hlim.eventually ((hO.inter hW).mem_nhds ⟨hxO, hxW⟩)).and (hev.and self_mem_nhdsWithin)).exists
  have hε0' : (0 : ℝ) < ε := hε0
  set y := AffineMap.lineMap x β ε
  have hyint : y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin m → ℝ))) := by
    refine (convex_convexHull ℝ _).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hβ (subset_intrinsicClosure hxs) ?_
    rw [openSegment_symm, openSegment_eq_image_lineMap]
    exact ⟨ε, ⟨hε0', hε1⟩, rfl⟩
  have hyS : y ∈ K.space :=
    Geometry.SimplicialComplex.convexHull_subset_space hs (intrinsicInterior_subset hyint)
  obtain ⟨p, hp, hpy⟩ := hOsub ⟨hεO, hyS, hεW⟩
  rcases hfD p (show (0 < p 0 ∧ p 0 + |p 1| < 1) ∧ _ from hp).1 with h | h
  · left
    rw [← ht₁e] at h
    exact Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull hs ht₁ hyint
      (hpy ▸ h)
  · right
    rw [← ht₂e] at h
    exact Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull hs ht₂ hyint
      (hpy ▸ h)

/-- The two edge vectors of a triangle of a complex are linearly independent. -/
theorem linearIndependent_of_mem_faces {a b c : Fin m → ℝ}
    (ht : ({a, b, c} : Finset (Fin m → ℝ)) ∈ K.faces) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent ℝ ![b - a, c - a] := by
  classical
  have hind := K.indep ht
  have hinj : Function.Injective (![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩] :
      Fin 3 → ({a, b, c} : Finset (Fin m → ℝ))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]
  have h3 : AffineIndependent ℝ ![a, b, c] := by
    convert hind.comp_embedding ⟨_, hinj⟩ using 1
    funext i
    fin_cases i <;> rfl
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))] at h3
  convert h3 using 1
  funext i
  fin_cases i <;> rfl

/-- The midpoint of an edge is in the open edge. -/
theorem midpoint_mem_intrinsicInterior {a b : Fin m → ℝ} (hab : a ≠ b) :
    midpoint ℝ a b ∈
      intrinsicInterior ℝ (convexHull ℝ ((({a, b} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ))) := by
  rw [Finset.coe_pair, convexHull_pair, TauCeti.intrinsicInterior_segment hab]
  exact midpoint_mem_openSegment a b

/-- **Every edge of a locally planar finite complex lies in exactly two triangles**, and in no other
face but itself. -/
theorem IsLocallyPlanar.edge_faces (hm : 1 < m) (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) {a b : Fin m → ℝ} (hab : a ≠ b)
    (he : ({a, b} : Finset (Fin m → ℝ)) ∈ K.faces) :
    ∃ c d : Fin m → ℝ, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      ({a, b, c} : Finset (Fin m → ℝ)) ∈ K.faces ∧ ({a, b, d} : Finset (Fin m → ℝ)) ∈ K.faces ∧
      ∀ s ∈ K.faces, ({a, b} : Finset (Fin m → ℝ)) ⊆ s →
        s = {a, b} ∨ s = {a, b, c} ∨ s = {a, b, d} := by
  classical
  set x := midpoint ℝ a b
  have hxint := midpoint_mem_intrinsicInterior hab
  have hxK : x ∈ K.space :=
    Geometry.SimplicialComplex.convexHull_subset_space he (intrinsicInterior_subset hxint)
  -- faces through the midpoint are the faces containing the edge
  have hthrough : ∀ s ∈ K.faces, x ∈ convexHull ℝ (s : Set (Fin m → ℝ)) →
      ({a, b} : Finset (Fin m → ℝ)) ⊆ s := fun s hs hxs =>
    Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull he hs hxint hxs
  -- a third vertex of a face containing the edge spans a triangle of the complex
  have htri : ∀ s ∈ K.faces, ({a, b} : Finset (Fin m → ℝ)) ⊆ s → ∀ c ∈ s, c ≠ a → c ≠ b →
      ({a, b, c} : Finset (Fin m → ℝ)) ∈ K.faces := fun s hs hes c hc hca hcb =>
    K.down_closed hs (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hes (by simp)
      · exact hes (by simp)
      · exact hc) (by simp)
  have hconv : ∀ c : Fin m → ℝ, ∀ s : Finset (Fin m → ℝ), s ⊆ {a, b, c} →
      convexHull ℝ (s : Set (Fin m → ℝ)) ⊆ convexHull ℝ {a, b, c} := fun c s hs =>
    convexHull_mono (by simpa using Finset.coe_subset.2 hs)
  -- a first triangle
  obtain ⟨c, hca, hcb, hc⟩ : ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset (Fin m → ℝ)) ∈ K.faces := by
    by_contra hno
    push Not at hno
    have hfin : 1 < finrank ℝ (Fin m → ℝ) := by simpa using hm
    obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_finrank hfin (sub_ne_zero.2 hab.symm)
    refine hS.not_forall_subset_triangle hKf (c := a + v) (by simpa using hv) hxK fun s hs hxs => ?_
    have hes := hthrough s hs hxs
    have : s = {a, b} := by
      refine (Finset.Subset.antisymm hes ?_).symm
      intro y hy
      by_contra hy'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
      exact hno y hy'.1 hy'.2 (htri s hs hes y hy hy'.1 hy'.2)
    rw [this]
    exact hconv _ _ (by intro y; simp; tauto)
  have hli₁ := linearIndependent_of_mem_faces hc hab hca.symm hcb.symm
  -- a second triangle
  obtain ⟨d, hda, hdb, hdc, hd⟩ : ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      ({a, b, d} : Finset (Fin m → ℝ)) ∈ K.faces := by
    by_contra hno
    push Not at hno
    refine hS.not_forall_subset_triangle hKf hli₁ hxK fun s hs hxs => hconv _ _ ?_
    have hes := hthrough s hs hxs
    intro y hy
    by_contra hy'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    exact hno y hy'.1 hy'.2.1 hy'.2.2 (htri s hs hes y hy hy'.1 hy'.2.1)
  have hli₂ := linearIndependent_of_mem_faces hd hab hda.symm hdb.symm
  -- the two triangles meet in the edge
  have h₁₂ : convexHull ℝ {a, b, c} ∩ convexHull ℝ {a, b, d} ⊆ segment ℝ a b := by
    have := K.convexHull_inter_convexHull hc hd
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    rw [this, ← convexHull_pair]
    refine convexHull_mono ?_
    rintro y ⟨hy₁, hy₂⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hy₁ hy₂ ⊢
    rcases hy₁ with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hy₂ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h.symm hdc
  refine ⟨c, d, hca, hcb, hda, hdb, hdc.symm, hc, hd, fun s hs hes => ?_⟩
  have hxs : x ∈ convexHull ℝ (s : Set (Fin m → ℝ)) :=
    convexHull_mono (Finset.coe_subset.2 hes) (intrinsicInterior_subset hxint)
  have key : ∀ e : Fin m → ℝ, s ⊆ {a, b, e} → s = {a, b} ∨ s = {a, b, e} := fun e hse => by
    by_cases hes' : e ∈ s
    · right
      refine Finset.Subset.antisymm hse ?_
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hes (by simp)
      · exact hes (by simp)
      · exact hes'
    · left
      refine Finset.Subset.antisymm ?_ hes
      intro y hy
      have := hse hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hy) hes'
  rcases hS.subset_or_subset_of_two_triangles hli₁ hli₂ hc hd (by simp) (by simp) h₁₂ hs hxs with
    h | h
  · rcases key c h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · rcases key d h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

/-- Faces of a locally planar finite complex have at most three vertices. -/
theorem IsLocallyPlanar.card_le_three (hm : 1 < m) (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) {s : Finset (Fin m → ℝ)} (hs : s ∈ K.faces) : s.card ≤ 3 := by
  classical
  by_contra h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
  have hes : ({a, b} : Finset (Fin m → ℝ)) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨c, d, -, -, -, -, -, -, -, hall⟩ :=
    hS.edge_faces hm hKf hab (K.down_closed hs hes (by simp))
  rcases hall s hs hes with rfl | rfl | rfl
  · exact h (Finset.card_le_two.trans (by norm_num))
  · exact h Finset.card_le_three
  · exact h Finset.card_le_three

end Edge

end FCT.Geometry
