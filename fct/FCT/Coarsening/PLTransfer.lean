module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
public import TauCeti.Topology.PL.Map

/-!
# Simplexwise linear maps between linear realizations are piecewise linear

A building block for the piecewise linear classifying mesh coarsenings and linear meshes of
Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700 (Constr 4.125 in its piecewise
linear form, and linear meshes in §5.2, Polyhedrality), used by the flat framed Hauptvermutung
(Cor 5.6).

Let `K` be a finite simplicial complex and `p, q` vertex data in finite-dimensional real normed
spaces.  If the linear extension `L = K.linearExtension p` is injective, the map
`L x ↦ K.linearExtension q x` on the image of `L` is the restriction of a map that is piecewise
linear there (Tau Ceti `IsPLOn`): on the image `convexHull (p σ)` of each closed simplex it is the
affine map that reads off barycentric coordinates and recombines them with `q`.

* **`AbstractSimplicialComplex.exists_isPLOn_linearExtension`**: the coordinate formula.
* **`AbstractSimplicialComplex.linearExtensionHomeo`**: if both linear extensions are injective,
  the homeomorphism between their images, with **`exists_isPLOn_linearExtensionHomeo`**: it and its
  inverse are piecewise linear.
-/

@[expose] public section

noncomputable section

open Set Function TauCeti TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι E E' : Type*} [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {K : AbstractSimplicialComplex ι} {p : ι → E}

/-- **A simplexwise linear map out of an injective linear realization is piecewise linear**: if the
linear extension of `p` over a finite complex is injective, then `K.linearExtension q` factors
through it by a map that is piecewise linear on its image. -/
theorem exists_isPLOn_linearExtension (hp : Injective (K.linearExtension p)) (q : ι → E') :
    ∃ F : E → E', IsPLOn F (range (K.linearExtension p)) ∧
      ∀ x, F (K.linearExtension p x) = K.linearExtension q x := by
  classical
  let F : E → E' := fun y ↦
    if h : y ∈ range (K.linearExtension p) then K.linearExtension q h.choose else 0
  have hF : ∀ x, F (K.linearExtension p x) = K.linearExtension q x := fun x ↦ by
    have h : K.linearExtension p x ∈ range (K.linearExtension p) := mem_range_self x
    simp only [F, h, dite_true]
    rw [hp h.choose_spec]
  refine ⟨F, ?_, hF⟩
  -- the barycentric coordinates of each closed simplex, as a global affine map
  have hB : ∀ σ : Face K, ∃ B : E →ᵃ[ℝ] (σ.val → ℝ),
      ∀ w : σ.val → ℝ, ∑ i, w i = 1 → B (∑ i, w i • p i) = w := fun σ ↦ by
    obtain ⟨B, hB, -, -⟩ :=
      (affineIndependent_of_injective_linearExtension hp σ.2).exists_affineMap_barycentricCoord
    exact ⟨B, hB⟩
  choose B hB using hB
  let A : Face K → (E →ᴬ[ℝ] E') := fun σ ↦
    ⟨(Fintype.linearCombination ℝ (fun a : σ.val ↦ q a)).toAffineMap.comp (B σ),
      AffineMap.continuous_of_finiteDimensional _⟩
  refine (isPiecewiseAffineOn_of_finite (ι := Face K)
    (C := fun σ ↦ convexHull ℝ (range fun a : σ.val ↦ p a)) (A := A)
    (fun σ ↦ (finite_range _).isConvexPolyhedron_convexHull) ?_ ?_).isPLOn
  · rintro _ ⟨x, rfl⟩
    refine mem_iUnion.2 ⟨carrier K x, ?_⟩
    rw [← range_linearExtension_comp_faceInclusion]
    obtain ⟨s, hs⟩ := (mem_range_faceInclusion_iff K (carrier K x) x).2 (carrier_val K x).ge
    exact ⟨s, by rw [comp_apply, hs]⟩
  · rintro σ _ ⟨⟨x, rfl⟩, hy⟩
    rw [← range_linearExtension_comp_faceInclusion] at hy
    obtain ⟨s, hs⟩ := hy
    have hx : x = faceInclusion K σ s := (hp hs).symm
    subst hx
    rw [hF]
    have hsupp : (faceInclusion K σ s).val.support ⊆ σ.val :=
      (mem_range_faceInclusion_iff K σ _).1 (mem_range_self s)
    have hsum : ∑ a : σ.val, (faceInclusion K σ s).val a = 1 := by
      rw [Finset.sum_coe_sort σ.val (fun a ↦ (faceInclusion K σ s).val a),
        ← Finset.sum_subset hsupp fun a _ ha ↦ Finsupp.notMem_support_iff.1 ha]
      exact Realization.sum_eq_one _ _
    rw [linearExtension_eq_sum_of_support_subset q hsupp,
      linearExtension_eq_sum_of_support_subset p hsupp]
    change _ = Fintype.linearCombination ℝ (fun a : σ.val ↦ q a) (B σ _)
    rw [hB σ _ hsum, Fintype.linearCombination_apply]

/-- **Two injective linear realizations of a finite complex are piecewise linearly
homeomorphic**, by the simplexwise linear map `K.linearExtension p x ↦ K.linearExtension q x`. -/
theorem exists_homeomorph_isPLOn [FiniteDimensional ℝ E'] {q : ι → E'}
    (hp : Injective (K.linearExtension p)) (hq : Injective (K.linearExtension q)) :
    ∃ e : range (K.linearExtension p) ≃ₜ range (K.linearExtension q),
      (∀ x, (e ⟨_, mem_range_self x⟩).1 = K.linearExtension q x) ∧
      ∃ (F : E → E') (G : E' → E), IsPLOn F (range (K.linearExtension p)) ∧
        IsPLOn G (range (K.linearExtension q)) ∧ (∀ y, F y.1 = (e y).1) ∧
        ∀ y, G y.1 = (e.symm y).1 := by
  obtain ⟨F, hF, hFe⟩ := exists_isPLOn_linearExtension hp q
  obtain ⟨G, hG, hGe⟩ := exists_isPLOn_linearExtension hq p
  have hFm : MapsTo F (range (K.linearExtension p)) (range (K.linearExtension q)) := by
    rintro _ ⟨x, rfl⟩; rw [hFe]; exact mem_range_self x
  have hGm : MapsTo G (range (K.linearExtension q)) (range (K.linearExtension p)) := by
    rintro _ ⟨x, rfl⟩; rw [hGe]; exact mem_range_self x
  let e : range (K.linearExtension p) ≃ₜ range (K.linearExtension q) :=
    { toFun := fun y ↦ ⟨F y.1, hFm y.2⟩
      invFun := fun y ↦ ⟨G y.1, hGm y.2⟩
      left_inv := fun y ↦ by
        obtain ⟨_, x, rfl⟩ := y
        exact Subtype.ext (by simp only [hFe, hGe])
      right_inv := fun y ↦ by
        obtain ⟨_, x, rfl⟩ := y
        exact Subtype.ext (by simp only [hFe, hGe])
      continuous_toFun := (hF.continuousOn.comp_continuous continuous_subtypeVal
        fun y ↦ y.2).subtype_mk _
      continuous_invFun := (hG.continuousOn.comp_continuous continuous_subtypeVal
        fun y ↦ y.2).subtype_mk _ }
  exact ⟨e, fun x ↦ hFe x, F, G, hF, hG, fun _ ↦ rfl, fun _ ↦ rfl⟩

end AbstractSimplicialComplex
