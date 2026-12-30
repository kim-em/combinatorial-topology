module

public import FCT.ManifoldDiagram.TangleFlat
public import FCT.Geometry.AmbientDisk
public import FCT.Geometry.Desuspension
public import FCT.Tangle.PointTangle
public import FCT.Tangle.LowDimSingularities

/-!
# The standard PL pair hypothesis in low dimensions (MD arXiv:2208.13758, §3.1)

`TangleFlat` proves that an MD tangle truss is a Wei tangle under the explicit hypothesis
`LSTower.HasStandardLinkPairs` ("a poset sphere spans a standard sphere pair",
`FCT.Geometry.SpherePairStandard`).  This file proves that hypothesis unconditionally whenever
the marked sphere has dimension at most `0`, that is in codimension `m - k ≤ 1` of the link.

* **`STower.standardSpherePair_Iio_completion_incl`**: in the completion of a fibrewise open
  tower over a finite point, the lower link of every old cell `x` is a standard PL
  `(n - k - 1)`-sphere, `k` the total dimension of `x`.  The old part is an open `n`-cube
  (`STower.exists_closedDisk`, Wei Prop. 3.34), so everything is flat in dimensions `(n, n)` and
  the link clause of Wei Prop. 3.12 (`STower.link_of_locallyFlatAt_mem_stratumImage`) applies.
* `FCT.Truss.IsPosetSphere.isEmpty_zero`: a `(-1)`-sphere is empty;
  `IsPosetSphere.exists_pair_one`: a `0`-sphere is a pair of incomparable elements (an edge
  `a < b` would give infinitely many points).
* **`FCT.Geometry.StandardSpherePair.of_homogeneous`**: a standard sphere chart can be followed by
  a positively homogeneous PL bijection of `ℝʳ` (via the pseudo-radial projection of
  `standardSpherePair_of_cone`).  **`exists_homogeneous_two_rays`**: two distinct points `a`,
  `b` of the unit sphere are moved onto the two rays of `ℝ¹ ⊆ ℝʳ`, `2 ≤ r`, by such a map: a
  linear map onto `e₀, e₁` followed by `(x, y) ↦ (x - y, min x y)`, or a linear map when
  `b = -a`.  So **two points of a PL sphere form a standard `(r, 1)` pair**
  (`StandardSpherePair.pair`).
* **`FCT.Geometry.spherePairStandard_of_le_one`**: in a standard PL sphere `spanned T`, every
  `S ⊆ T` satisfies `SpherePairStandard (spanned T) S r s` for `s ≤ 1`, `s < r`.
* **`LSTower.standardLinkPairAt_of_le_one`**: a fibrewise open tower over a finite point
  satisfies the standard PL pair hypothesis at every cell `x` with `m - k ≤ 1` (`m < n`);
  `LSTower.hasStandardLinkPairs_iff`: the hypothesis needs checking only at the marked cells
  with `m - k ≥ 2`, and **`hasStandardLinkPairs_of_le_one`**: it holds for `m ≤ 1`.
* **`LSTower.isTangle_iff_isTangleTruss_of_le_one`**: for `m ≤ 1`, a normal fibrewise-open
  Boolean tower over a finite point is a Wei `m`-tangle iff it is an MD `m`-tangle truss, with no
  extra hypothesis; `IsTangleTruss.isTangle_of_le_one`, `isTangle_iff_isTangleTruss_nf_of_le_one`.
  This covers the `1`-dimensional diagrams (cups and caps).
* `LSTower.IsTangleTruss.isTangle_of_critical`: for any `m`, standard link pairs at the marked
  cells with `m - k ≥ 2` suffice; for surfaces (`m = 2`) these are the cells of total transverse
  dimension `0` (`Torus.isTangle_movie_of_critical`), where the marked link is a circle in a PL
  `2`-sphere, the case of the planar PL Schoenflies theorem.
-/

@[expose] public section

open Set Function TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P]

/-! ### Low-dimensional poset spheres -/

lemma not_mem_diskBoundary_zero (v : Fin 0 → ℝ) : v ∉ diskBoundary 0 := fun h => by
  simp only [diskBoundary, Metric.mem_sphere, dist_zero_right] at h
  rw [Subsingleton.elim v 0, norm_zero] at h
  exact zero_ne_one h

/-- **A `(-1)`-sphere is empty.** -/
theorem _root_.FCT.Truss.IsPosetSphere.isEmpty_zero {Q : Type*} [PartialOrder Q]
    (h : FCT.Truss.IsPosetSphere Q 0) : IsEmpty Q := by
  obtain ⟨φ⟩ := h
  exact ⟨fun q => not_mem_diskBoundary_zero _ (φ (vertex (orderComplex Q) q)).2⟩

lemma diskBoundary_one :
    diskBoundary 1 = {(fun _ => (1 : ℝ)), (fun _ => (-1 : ℝ))} := by
  have hc : ∀ v : Fin 1 → ℝ, v = fun _ => v 0 := fun v => funext fun i => by
    rw [Subsingleton.elim i 0]
  ext v
  simp only [diskBoundary, Metric.mem_sphere, dist_zero_right, mem_insert_iff,
    mem_singleton_iff]
  rw [hc v, pi_norm_const, Real.norm_eq_abs]
  constructor
  · intro h
    rcases (abs_eq (zero_le_one' ℝ)).1 h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · rintro (h | h) <;> simp [congrFun h 0]

lemma natCard_diskBoundary_one : Nat.card (diskBoundary 1) = 2 := by
  rw [Nat.card_coe_set_eq, diskBoundary_one, ncard_pair]
  intro h
  have := congrFun h 0
  norm_num at this

/-- In a poset with `a < b`, the realisation contains the open edge from `a` to `b`, so it is
infinite. -/
lemma infinite_ordReal_of_lt {Q : Type*} [PartialOrder Q] {a b : Q} (hab : a < b) :
    Infinite (OrdReal Q) := by
  classical
  have hne : a ≠ b := hab.ne
  let w : Ioo (0 : ℝ) 1 → Q →₀ ℝ := fun t =>
    Finsupp.single a (t : ℝ) + Finsupp.single b (1 - (t : ℝ))
  have hwa (t : Ioo (0 : ℝ) 1) : w t a = t := by
    simp [w, hne.symm]
  have h0 (t : Ioo (0 : ℝ) 1) (q : Q) : 0 ≤ w t q := by
    simp only [w, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    have := t.2.1.le; have := t.2.2
    split_ifs <;> linarith
  have h1 (t : Ioo (0 : ℝ) 1) : (w t).sum (fun _ r => r) = 1 := by
    simp only [w]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    ring
  have hch (t : Ioo (0 : ℝ) 1) : IsChain (· ≤ ·) ((w t).support : Set Q) := by
    have hsub : ((w t).support : Set Q) ⊆ {a, b} := by
      intro q hq
      have := Finsupp.support_add hq
      simp only [Finset.mem_union] at this
      rcases this with h | h
      · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
      · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
    refine IsChain.mono hsub ?_
    intro x hx y hy _
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl hab.le
    · exact Or.inr hab.le
    · exact Or.inl le_rfl
  let pt : Ioo (0 : ℝ) 1 → OrdReal Q := fun t => OrdReal.ofWeights (w t) (h0 t) (h1 t) (hch t)
  have hinj : Injective pt := fun s t hst => by
    have := congrArg (fun x : OrdReal Q => x.val a) hst
    simp only [pt, OrdReal.ofWeights_val, hwa] at this
    exact Subtype.ext this
  have : Infinite (Ioo (0 : ℝ) 1) := (Set.Ioo_infinite zero_lt_one).to_subtype
  exact Infinite.of_injective pt hinj

/-- **A `0`-sphere is a pair of incomparable elements.** -/
theorem _root_.FCT.Truss.IsPosetSphere.exists_pair_one {Q : Type*} [PartialOrder Q]
    (h : FCT.Truss.IsPosetSphere Q 1) :
    ∃ u v : Q, u ≠ v ∧ (∀ q, q = u ∨ q = v) ∧ ∀ p q : Q, p ≤ q → p = q := by
  classical
  obtain ⟨φ⟩ := h
  have : Finite (diskBoundary 1) := by
    rw [diskBoundary_one]; exact (toFinite _).to_subtype
  have hfin : Finite (OrdReal Q) := Finite.of_equiv _ φ.toEquiv.symm
  have hanti : ∀ p q : Q, p ≤ q → p = q := fun p q hpq => by
    by_contra hne
    exact (infinite_ordReal_of_lt (lt_of_le_of_ne hpq hne)).not_finite hfin
  -- every point of the realisation of an antichain is a vertex
  have hsurj : Surjective (vertex (orderComplex Q)) := fun x => by
    refine ⟨OrdReal.leastVertex x, (Realization.eq_vertex_of_support_eq _ x ?_).symm⟩
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨OrdReal.leastVertex_mem x, fun q hq => ?_⟩
    exact (hanti _ _ (OrdReal.leastVertex_le x hq)).symm
  have hbij : Bijective (vertex (orderComplex Q)) := ⟨vertex_injective _, hsurj⟩
  have hcard : Nat.card Q = 2 := by
    rw [Nat.card_eq_of_bijective _ hbij, Nat.card_congr φ.toEquiv, natCard_diskBoundary_one]
  obtain ⟨u, v, huv, huv'⟩ := Nat.card_eq_two_iff.1 hcard
  refine ⟨u, v, huv, fun q => ?_, hanti⟩
  have : q ∈ ({u, v} : Set Q) := huv' ▸ mem_univ q
  exact this

/-! ### Homogeneous PL bijections of the ambient space -/

/-- **Following a sphere chart by a homogeneous PL bijection**: if `φ` is a PL chart of
`spanned S` onto the unit sphere of `ℝʳ` and `Ψ` is a positively homogeneous PL bijection of
`ℝʳ`, then `spanned S`, with the points `y` such that `Ψ (φ y) ∈ ℝˢ` marked, is a standard
`(r, s)` sphere pair (the pseudo-radial projection of `standardSpherePair_of_cone`). -/
theorem StandardSpherePair.of_homogeneous [Finite P] {S : Set P} {r s : ℕ}
    {φ : spanned S ≃ₜ diskBoundary r} (hφ : IsPLChart (spanned S) (diskBoundary r) φ)
    {Ψ : (Fin r → ℝ) → (Fin r → ℝ)} (hΨ : TauCeti.IsPLOn Ψ Set.univ) (hinj : Injective Ψ)
    (hsurj : Surjective Ψ) (hhom : ∀ c : ℝ, 0 < c → ∀ w, Ψ (c • w) = c • Ψ w)
    {B : Set (OrdReal P)}
    (hB : ∀ y : spanned S, (y : OrdReal P) ∈ B ↔ Ψ (φ y) ∈ coordinatePlane r s) :
    StandardSpherePair (spanned S) B r s := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨⟨f, hf, hfφ⟩, -⟩ := hφ
  have hΨ0 : Ψ 0 = 0 := by
    have := hhom 2 two_pos 0
    rw [smul_zero, two_smul] at this
    simpa using this
  have hnorm (y : spanned S) : ‖(φ y : Fin r → ℝ)‖ = 1 := mem_sphere_zero_iff_norm.1 (φ y).2
  have hΛ (y : OrdReal P) (hy : y ∈ spanned S) : (Ψ ∘ f) (coords y) = Ψ (φ ⟨y, hy⟩) := by
    rw [comp_apply, hfφ ⟨y, hy⟩]
  refine standardSpherePair_of_cone (Λ := Ψ ∘ f) (hΨ.comp hf fun _ _ => mem_univ _)
    (fun y hy h => ?_) (fun y hy y' hy' c hc h => ?_) (fun q hq => ?_) (fun y hy => ?_)
  · rw [hΛ y hy, ← hΨ0] at h
    have := hnorm ⟨y, hy⟩
    rw [hinj h, norm_zero] at this
    exact zero_ne_one this
  · rw [hΛ y hy, hΛ y' hy', ← hhom c hc] at h
    have h' := hinj h
    have hc1 : c = 1 := by
      have := congrArg norm h'
      rw [hnorm, norm_smul, hnorm, Real.norm_eq_abs, abs_of_pos hc, mul_one] at this
      exact this.symm
    rw [hc1, one_smul] at h'
    exact congrArg Subtype.val (φ.injective (Subtype.ext h'))
  · obtain ⟨w, rfl⟩ := hsurj q
    have hw : w ≠ 0 := fun h => hq (by rw [h, hΨ0])
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hu : ‖w‖⁻¹ • w ∈ diskBoundary r := by
      rw [diskBoundary, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hwn.ne']
    refine ⟨φ.symm ⟨_, hu⟩, (φ.symm ⟨_, hu⟩).2, ‖w‖⁻¹, inv_pos.2 hwn, ?_⟩
    rw [hΛ _ (φ.symm ⟨_, hu⟩).2, Subtype.coe_eta, Homeomorph.apply_symm_apply,
      hhom _ (inv_pos.2 hwn)]
  · rw [hB ⟨y, hy⟩, hΛ y hy]

section TwoRays

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two linearly independent pairs of a finite-dimensional real vector space are exchanged by a
linear automorphism. -/
lemma exists_linearEquiv_apply_pair [FiniteDimensional ℝ V] {a b c d : V} (hab : LinearIndependent ℝ ![a, b])
    (hcd : LinearIndependent ℝ ![c, d]) : ∃ g : V ≃ₗ[ℝ] V, g a = c ∧ g b = d := by
  let f := (Module.Basis.span hab).equiv (Module.Basis.span hcd) (Equiv.refl (Fin 2))
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_, ?_⟩
  · have := hg (Module.Basis.span hab 0)
    rw [Module.Basis.equiv_apply] at this
    simpa using this.symm
  · have := hg (Module.Basis.span hab 1)
    rw [Module.Basis.equiv_apply] at this
    simpa using this.symm

/-- Two nonzero vectors of a finite-dimensional real vector space are exchanged by a linear
automorphism. -/
lemma exists_linearEquiv_apply_single [FiniteDimensional ℝ V] {a c : V} (ha : a ≠ 0) (hc : c ≠ 0) :
    ∃ g : V ≃ₗ[ℝ] V, g a = c := by
  let f := (LinearEquiv.toSpanNonzeroSingleton ℝ V a ha).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton ℝ V c hc)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 : (LinearEquiv.toSpanNonzeroSingleton ℝ V a ha).symm
      ⟨a, Submodule.mem_span_singleton_self a⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  have := hg ⟨a, Submodule.mem_span_singleton_self a⟩
  rw [← this]
  change ((LinearEquiv.toSpanNonzeroSingleton ℝ V c hc)
    ((LinearEquiv.toSpanNonzeroSingleton ℝ V a ha).symm
      ⟨a, Submodule.mem_span_singleton_self a⟩) : V) = c
  rw [h1, LinearEquiv.toSpanNonzeroSingleton_one]

end TwoRays

section Fold

variable {j : ℕ}

lemma fin_zero_ne_one' : (0 : Fin (j + 2)) ≠ 1 := by simp

/-- **The fold** `(x, y, z) ↦ (x - y, min x y, z)` of `ℝʲ⁺²`: a positively homogeneous PL
bijection carrying the two rays `ℝ≥0 e₀`, `ℝ≥0 e₁` exactly onto the line `ℝ e₀`. -/
def foldMap (w : Fin (j + 2) → ℝ) : Fin (j + 2) → ℝ := fun i =>
  if i = 0 then w 0 - w 1 else if i = 1 then min (w 0) (w 1) else w i

@[simp] lemma foldMap_zero (w : Fin (j + 2) → ℝ) : foldMap w 0 = w 0 - w 1 := by simp [foldMap]

@[simp] lemma foldMap_one (w : Fin (j + 2) → ℝ) : foldMap w 1 = min (w 0) (w 1) := by
  simp [foldMap, fin_zero_ne_one'.symm]

lemma foldMap_of_ne {w : Fin (j + 2) → ℝ} {i : Fin (j + 2)} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    foldMap w i = w i := by
  simp [foldMap, h0, h1]

lemma isPLOn_min_coord :
    TauCeti.IsPLOn (fun w : Fin (j + 2) → ℝ => min (w 0) (w 1)) Set.univ := by
  let p₀ : (Fin (j + 2) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin (j + 2) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let ℓ₁ : (Fin (j + 2) → ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • (p₀ + p₁)
  let ℓ₂ : (Fin (j + 2) → ℝ) →L[ℝ] ℝ := p₀ - p₁
  have habs : TauCeti.IsPLOn (fun w : Fin (j + 2) → ℝ => |ℓ₂ w|) Set.univ :=
    (TauCeti.isPLOn_abs Set.univ).comp
      (TauCeti.isPLOn_continuousAffineMap ℓ₂.toContinuousAffineMap Set.univ) fun _ _ => mem_univ _
  refine ((TauCeti.isPLOn_continuousAffineMap ℓ₁.toContinuousAffineMap Set.univ).add'
    (habs.smul_const' (-(1 / 2 : ℝ)))).congr fun w _ => ?_
  change min (w 0) (w 1) = (1 / 2 : ℝ) * (w 0 + w 1) + |w 0 - w 1| * (-(1 / 2 : ℝ))
  rw [min_def]
  split_ifs with h
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

lemma isPLOn_foldMap : TauCeti.IsPLOn (foldMap (j := j)) Set.univ := by
  let e₀ : Fin (j + 2) → ℝ := Pi.single 0 1
  let e₁ : Fin (j + 2) → ℝ := Pi.single 1 1
  let L : (Fin (j + 2) → ℝ) →L[ℝ] (Fin (j + 2) → ℝ) := ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.proj 1).smulRight e₀ - (ContinuousLinearMap.proj 1).smulRight e₁
  refine ((TauCeti.isPLOn_continuousAffineMap L.toContinuousAffineMap Set.univ).add'
    (isPLOn_min_coord.smul_const' e₁)).congr fun w _ => ?_
  funext i
  change foldMap w i = w i - w 1 * e₀ i - w 1 * e₁ i + min (w 0) (w 1) * e₁ i
  by_cases h0 : i = 0
  · subst h0; simp [e₀, e₁]
  by_cases h1 : i = 1
  · subst h1; simp [e₀, e₁, fin_zero_ne_one'.symm]
  · simp [foldMap_of_ne h0 h1, e₀, e₁, h0, h1]

lemma foldMap_smul {c : ℝ} (hc : 0 ≤ c) (w : Fin (j + 2) → ℝ) :
    foldMap (c • w) = c • foldMap w := by
  funext i
  simp only [foldMap, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · exact (mul_min_of_nonneg _ _ hc).symm
  · rfl

lemma foldMap_injective : Injective (foldMap (j := j)) := fun v w h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [foldMap_zero, foldMap_zero] at h0
  rw [foldMap_one, foldMap_one] at h1
  have key : v 0 = w 0 ∧ v 1 = w 1 := by
    rcases le_total (v 1) (v 0) with hv | hv
    · have hw : w 1 ≤ w 0 := by linarith
      rw [min_eq_right hv, min_eq_right hw] at h1
      exact ⟨by linarith, h1⟩
    · have hw : w 0 ≤ w 1 := by linarith
      rw [min_eq_left hv, min_eq_left hw] at h1
      exact ⟨h1, by linarith⟩
  funext i
  by_cases hi0 : i = 0
  · subst hi0; exact key.1
  by_cases hi1 : i = 1
  · subst hi1; exact key.2
  have := congrFun h i
  rwa [foldMap_of_ne hi0 hi1, foldMap_of_ne hi0 hi1] at this

lemma foldMap_surjective : Surjective (foldMap (j := j)) := fun u => by
  let v : Fin (j + 2) → ℝ := fun i =>
    if i = 0 then u 1 + max (u 0) 0 else if i = 1 then u 1 - min (u 0) 0 else u i
  have hv0 : v 0 = u 1 + max (u 0) 0 := by simp [v]
  have hv1 : v 1 = u 1 - min (u 0) 0 := by simp [v, fin_zero_ne_one'.symm]
  refine ⟨v, funext fun i => ?_⟩
  by_cases hi0 : i = 0
  · subst hi0
    rw [foldMap_zero, hv0, hv1]
    linarith [max_add_min (u 0) 0]
  by_cases hi1 : i = 1
  · subst hi1
    rw [foldMap_one, hv0, hv1]
    rcases le_total (u 0) 0 with h | h
    · rw [max_eq_right h, min_eq_left h, add_zero, min_eq_left (by linarith)]
    · rw [max_eq_left h, min_eq_right h, sub_zero, min_eq_right (by linarith)]
  · rw [foldMap_of_ne hi0 hi1]
    simp [v, hi0, hi1]

lemma one_le_val_iff {i : Fin (j + 2)} : 1 ≤ i.val ↔ i ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, Ne, Ne, Fin.ext_iff, Fin.val_zero]

/-- The fold carries exactly the two rays `ℝ≥0 e₀`, `ℝ≥0 e₁` into the line `ℝ e₀ = ℝ¹`. -/
lemma foldMap_mem_coordinatePlane_iff (w : Fin (j + 2) → ℝ) :
    foldMap w ∈ coordinatePlane (j + 2) 1 ↔
      ∃ c : ℝ, 0 ≤ c ∧ (w = c • Pi.single 0 1 ∨ w = c • Pi.single 1 1) := by
  simp only [coordinatePlane, mem_ofPred_eq, one_le_val_iff]
  constructor
  · intro h
    have hm := h 1 fin_zero_ne_one'.symm
    rw [foldMap_one] at hm
    have hrest : ∀ i : Fin (j + 2), i ≠ 0 → i ≠ 1 → w i = 0 := fun i h0 h1 => by
      rw [← foldMap_of_ne (w := w) h0 h1]; exact h i h0
    rcases le_total (w 0) (w 1) with hw | hw
    · rw [min_eq_left hw] at hm
      refine ⟨w 1, hm ▸ hw, Or.inr (funext fun i => ?_)⟩
      by_cases h1 : i = 1
      · subst h1; simp
      by_cases h0 : i = 0
      · subst h0; simp [hm]
      · simp [hrest i h0 h1, h1]
    · rw [min_eq_right hw] at hm
      refine ⟨w 0, hm ▸ hw, Or.inl (funext fun i => ?_)⟩
      by_cases h0 : i = 0
      · subst h0; simp
      by_cases h1 : i = 1
      · subst h1; simp [hm, fin_zero_ne_one'.symm]
      · simp [hrest i h0 h1, h0]
  · rintro ⟨c, hc, rfl | rfl⟩ i hi
    · by_cases h1 : i = 1
      · subst h1; simp [fin_zero_ne_one'.symm, hc]
      · rw [foldMap_of_ne hi h1]; simp [hi]
    · by_cases h1 : i = 1
      · subst h1; simp [hc]
      · rw [foldMap_of_ne hi h1]; simp [h1]

/-- The line `ℝ¹ ⊆ ℝʲ⁺²` is spanned by `e₀`. -/
lemma mem_coordinatePlane_one_iff (v : Fin (j + 2) → ℝ) :
    v ∈ coordinatePlane (j + 2) 1 ↔ ∃ c : ℝ, v = c • Pi.single 0 1 := by
  simp only [coordinatePlane, mem_ofPred_eq, one_le_val_iff]
  constructor
  · intro h
    refine ⟨v 0, funext fun i => ?_⟩
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h i h0, h0]
  · rintro ⟨c, rfl⟩ i hi
    simp [hi]

/-- **Two points of the unit sphere are moved onto the line `ℝ¹`** by a positively homogeneous
PL bijection of `ℝʲ⁺²` that carries no other ray into it.  If `b = -a` a linear map does it;
otherwise a linear map takes `a`, `b` to `e₀`, `e₁` and the fold folds the quadrant they span
onto the upper half-plane. -/
theorem exists_homogeneous_two_rays {a b : Fin (j + 2) → ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) :
    ∃ Ψ : (Fin (j + 2) → ℝ) → (Fin (j + 2) → ℝ), TauCeti.IsPLOn Ψ Set.univ ∧ Injective Ψ ∧
      Surjective Ψ ∧ (∀ c : ℝ, 0 < c → ∀ w, Ψ (c • w) = c • Ψ w) ∧
      ∀ w, Ψ w ∈ coordinatePlane (j + 2) 1 ↔ ∃ c : ℝ, 0 ≤ c ∧ (w = c • a ∨ w = c • b) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have he0 : (Pi.single 0 1 : Fin (j + 2) → ℝ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  by_cases hli : LinearIndependent ℝ ![a, b]
  · have hli' : LinearIndependent ℝ
        ![(Pi.single 0 1 : Fin (j + 2) → ℝ), Pi.single 1 1] :=
      LinearIndependent.pair_iff.2 fun s t h => by
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp [fin_zero_ne_one'.symm] at h0 h1
        exact ⟨h0, h1⟩
    obtain ⟨g, hga, hgb⟩ := exists_linearEquiv_apply_pair hli hli'
    let G := LinearEquiv.toContinuousLinearEquiv g
    have hGa : G a = Pi.single 0 1 := hga
    have hGb : G b = Pi.single 1 1 := hgb
    refine ⟨foldMap ∘ G, isPLOn_foldMap.comp (TauCeti.isPLOn_continuousAffineMap
        G.toContinuousLinearMap.toContinuousAffineMap Set.univ) (fun _ _ => mem_univ _),
      foldMap_injective.comp G.injective, foldMap_surjective.comp G.surjective,
      fun c hc w => ?_, fun w => ?_⟩
    · simp only [comp_apply, map_smul, foldMap_smul hc.le]
    · rw [comp_apply, foldMap_mem_coordinatePlane_iff]
      refine exists_congr fun c => and_congr Iff.rfl (or_congr ?_ ?_)
      · rw [← hGa, ← map_smul]; exact G.injective.eq_iff
      · rw [← hGb, ← map_smul]; exact G.injective.eq_iff
  · -- `a`, `b` are dependent unit vectors, so `b = -a`
    have hba : b = -a := by
      rw [LinearIndependent.pair_iff] at hli
      push Not at hli
      obtain ⟨s, t, hst, hne⟩ := hli
      have ht : t ≠ 0 := fun ht => by
        subst ht
        rw [zero_smul, add_zero, smul_eq_zero] at hst
        rcases hst with hs | hs
        · exact hne hs rfl
        · exact ha0 hs
      have hb' : b = (-(s / t)) • a := by
        refine smul_right_injective _ ht ?_
        change t • b = t • ((-(s / t)) • a)
        rw [smul_smul, show t * -(s / t) = -s by field_simp, neg_smul]
        exact eq_neg_of_add_eq_zero_right hst
      have hc : |(-(s / t))| = 1 := by
        rw [hb', norm_smul, ha, mul_one, Real.norm_eq_abs] at hb
        exact hb
      rcases (abs_eq (zero_le_one' ℝ)).1 hc with h | h
      · exact absurd (by rw [hb', h, one_smul]) hab
      · rw [hb', h, neg_one_smul]
    obtain ⟨g, hga⟩ := exists_linearEquiv_apply_single ha0 he0
    let G := LinearEquiv.toContinuousLinearEquiv g
    have hGa : G a = Pi.single 0 1 := hga
    refine ⟨G, TauCeti.isPLOn_continuousAffineMap
        G.toContinuousLinearMap.toContinuousAffineMap Set.univ, G.injective, G.surjective,
      fun c _ w => map_smul G c w, fun w => ?_⟩
    rw [mem_coordinatePlane_one_iff]
    constructor
    · rintro ⟨c, hc⟩
      have hw : w = c • a := G.injective (by rw [hc, map_smul, hGa])
      rcases le_total 0 c with h | h
      · exact ⟨c, h, Or.inl hw⟩
      · exact ⟨-c, by linarith, Or.inr (by rw [hw, hba, smul_neg, neg_smul, neg_neg])⟩
    · rintro ⟨c, -, rfl | rfl⟩
      · exact ⟨c, by rw [map_smul, hGa]⟩
      · exact ⟨-c, by rw [hba, smul_neg, map_neg, map_smul, hGa, neg_smul]⟩

end Fold

/-- **Two points of a PL sphere form a standard `(r, 1)` pair**, `2 ≤ r`: if `spanned T` is a
standard PL `(r - 1)`-sphere and `B` meets it in two distinct points, then `(spanned T, B)` is a
standard `(r, 1)` sphere pair. -/
theorem StandardSpherePair.pair [Finite P] {T : Set P} {r : ℕ} (hr : 2 ≤ r) {A : Set (OrdReal P)} {s : ℕ}
    (h : StandardSpherePair (spanned T) A r s) {p q : OrdReal P} (hp : p ∈ spanned T)
    (hq : q ∈ spanned T) (hpq : p ≠ q) {B : Set (OrdReal P)}
    (hB : ∀ y ∈ spanned T, y ∈ B ↔ y = p ∨ y = q) : StandardSpherePair (spanned T) B r 1 := by
  obtain ⟨φ, hφ, -⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
  have hnorm (y : spanned T) : ‖(φ y : Fin (j + 2) → ℝ)‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (φ y).2
  have hab : (φ ⟨p, hp⟩ : Fin (j + 2) → ℝ) ≠ φ ⟨q, hq⟩ := fun e =>
    hpq (congrArg Subtype.val (φ.injective (Subtype.ext e)))
  obtain ⟨Ψ, hΨ, hi, hs, hh, hpl⟩ := exists_homogeneous_two_rays (hnorm _) (hnorm _) hab
  -- a point of the sphere on the ray of a point of the sphere is that point
  have key {y z : spanned T} {c : ℝ} (hc : 0 ≤ c)
      (e : (φ y : Fin (j + 2) → ℝ) = c • (φ z : Fin (j + 2) → ℝ)) : (y : OrdReal P) = z := by
    have hc1 : c = 1 := by
      have := congrArg norm e
      rw [hnorm, norm_smul, hnorm, Real.norm_eq_abs, abs_of_nonneg hc, mul_one] at this
      exact this.symm
    rw [hc1, one_smul] at e
    exact congrArg Subtype.val (φ.injective (Subtype.ext e))
  refine StandardSpherePair.of_homogeneous hφ hΨ hi hs hh fun y => ?_
  rw [hB y y.2, hpl]
  constructor
  · rintro (e | e)
    · refine ⟨1, zero_le_one, Or.inl ?_⟩
      rw [one_smul]
      exact congrArg (fun z => (φ z : Fin (j + 2) → ℝ)) (Subtype.ext e)
    · refine ⟨1, zero_le_one, Or.inr ?_⟩
      rw [one_smul]
      exact congrArg (fun z => (φ z : Fin (j + 2) → ℝ)) (Subtype.ext e)
  · rintro ⟨c, hc, e | e⟩
    · exact Or.inl (key hc e)
    · exact Or.inr (key hc e)

/-- **The standard PL pair hypothesis for spheres of dimension at most `0`**: in a standard PL
`(r - 1)`-sphere `spanned T`, a set `S ⊆ T` that is an `(s - 1)`-sphere with `s ≤ 1` spans the
marked part of a standard `(r, s)` sphere pair (`s = 0`: `S` is empty; `s = 1`: `S` is a pair of
incomparable vertices, `2 ≤ r`). -/
theorem spherePairStandard_of_le_one [Finite P] {T S : Set P} (hST : S ⊆ T) {r s : ℕ} (hs : s ≤ 1)
    (hr : s = 1 → 2 ≤ r) (h : StandardSpherePair (spanned T) ∅ r 0) :
    SpherePairStandard (spanned T) S r s := by
  intro hS
  interval_cases s
  · have := hS.isEmpty_zero
    have : spanned S = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨v, hv⟩ := AbstractSimplicialComplex.support_nonempty _ y
      exact isEmptyElim (⟨v, hy hv⟩ : S)
    rw [this]
    exact h
  · obtain ⟨u, v, huv, hall, hanti⟩ := hS.exists_pair_one
    have hanti' : IsAntichain (· ≤ ·) S := fun x hx y hy hne hle =>
      hne (congrArg Subtype.val (hanti ⟨x, hx⟩ ⟨y, hy⟩ hle))
    have hmem (w : S) : vertex (orderComplex P) (w : P) ∈ spanned T := fun q hq => by
      rw [support_vertex, Finset.coe_singleton, mem_singleton_iff] at hq
      exact hq ▸ hST w.2
    refine h.pair (hr rfl) (hmem u) (hmem v)
      (fun e => huv (Subtype.ext (vertex_injective _ e))) fun y _ => ?_
    rw [spanned_eq_image_vertex hanti']
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hall ⟨w, hw⟩ with e | e
      · exact Or.inl (by rw [← e])
      · exact Or.inr (by rw [← e])
    · rintro (rfl | rfl)
      · exact ⟨u, u.2, rfl⟩
      · exact ⟨v, v.2, rfl⟩

end FCT.Geometry

namespace FCT.Truss.STower

open FCT.Geometry STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}

/-- **Lower links of old cells in the completion are standard PL spheres**: for a fibrewise open
tower over a finite point, the lower link of `incl x` in the completion is a standard PL
`(n - k - 1)`-sphere, `k` the total dimension of `x`.  The old part is an open `n`-cube
(`exists_closedDisk`, Wei Prop. 3.34), so it is flat in dimensions `(n, n)` at the vertex of
`incl x`, and the link clause of Wei Prop. 3.12 (`link_of_locallyFlatAt_mem_stratumImage`)
gives a standard `(n - k, n - k)` pair. -/
theorem standardSpherePair_Iio_completion_incl {F : PartOrd.{u}} (T : STower B n F)
    (hT : T.IsFibOpen) (x : F) :
    StandardSpherePair (spanned (Iio (T.completion.incl x))) ∅ (n - totalDim (T.dimSig x)) 0 := by
  classical
  have : Nonempty B := ⟨T.proj x⟩
  obtain ⟨φ, hφ, hold⟩ := exists_closedDisk T hT
  have hW : chartImage φ (T.completion.oldPart ∩ Set.univ) = openDisk n := by
    ext v
    constructor
    · rintro ⟨hv, hvo, -⟩
      have := (hold (φ.symm ⟨v, hv⟩)).1 hvo
      rwa [Homeomorph.apply_symm_apply] at this
    · intro hv
      refine ⟨Metric.ball_subset_closedBall hv, (hold _).2 ?_, mem_univ _⟩
      rwa [Homeomorph.apply_symm_apply]
  have hp0 : vertex (orderComplex T.completion.top) (T.completion.incl x) ∈
      T.completion.stratumImage x := vertex_mem_dualCell _
  have hpo : vertex (orderComplex T.completion.top) (T.completion.incl x) ∈
      T.completion.oldPart ∩ Set.univ := ⟨⟨x, hp0.symm⟩, mem_univ _⟩
  have hflat : LocallyFlatAt T.completion.oldPart (T.completion.markedImage Set.univ)
      (vertex (orderComplex T.completion.top) (T.completion.incl x)) n n := by
    refine LocallyFlatAt.of_isOpen isOpen_univ hpo (hW ▸ isOpen_openDisk n)
      (restrictChart φ _) (isPLChart_restrictChart hφ _) ?_ fun y => ?_
    · rw [coordinatePlane_of_le le_rfl]; exact mem_univ _
    · rw [coordinatePlane_of_le le_rfl, markedImage, image_univ]
      exact iff_of_true y.2.1 (mem_univ _)
  obtain ⟨-, hl⟩ := link_of_locallyFlatAt_mem_stratumImage T hT isUpperSet_univ (mem_univ x)
    hp0 hflat
  rw [completion_dimSig_incl] at hl
  exact hl.empty

end FCT.Truss.STower

namespace FCT.Truss.LSTower

open FCT.Geometry STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}

/-- **The normalised link is a standard PL sphere**: for a fibrewise open tower over a finite
point, the lower link of the apex in the completion of the normal form of the local brace of `x`
is a standard PL `(n - k - 1)`-sphere, `k` the total transverse dimension of `x`. -/
theorem standardSpherePair_nfLink (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) (x : A.top) :
    StandardSpherePair
      (spanned (Iio ((A.localBraceOver x _ rfl).nf.tgt.tower.completion.incl (A.nfApex x)))) ∅
      (n - totalDim (A.tdimSig x)) 0 :=
  STower.standardSpherePair_Iio_completion_incl _
    ((A.localBraceOver x _ rfl).nf.map.isCoarsening.isFibOpen
      (A.tower.isFibOpen_localBraceOver hA x _ rfl)) (A.nfApex x)

/-- **The standard PL pair hypothesis holds in link codimension at most one**: for a fibrewise
open tower over a finite point and `m < n`, `StandardLinkPairAt A m x` holds at every cell `x`
whose total transverse dimension `k` has `m - k ≤ 1` (the marked link is empty or a pair of
points). -/
theorem standardLinkPairAt_of_le_one (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hmn : m < n) (x : A.top) (hs : m - totalDim (A.tdimSig x) ≤ 1) :
    A.StandardLinkPairAt m x :=
  have := (A.localBraceOver x _ rfl).nf.tgt.tower.completion.tower.finite_top
  spherePairStandard_of_le_one inter_subset_right hs (fun _ => by omega)
    (A.standardSpherePair_nfLink hA x)

/-- **Standard link pairs need checking only in link codimension at least two**: for a fibrewise
open tower over a finite point and `m < n`, `HasStandardLinkPairs A m` holds iff
`StandardLinkPairAt A m x` holds at the marked cells `x` with `m - k ≥ 2`. -/
theorem hasStandardLinkPairs_iff (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hmn : m < n) :
    A.HasStandardLinkPairs m ↔ ∀ x, A.label.obj x = true →
      2 ≤ m - totalDim (A.tdimSig x) → A.StandardLinkPairAt m x :=
  ⟨fun h x hx _ => h x hx, fun h x hx =>
    if hs : m - totalDim (A.tdimSig x) ≤ 1 then A.standardLinkPairAt_of_le_one hA hmn x hs
    else h x hx (by omega)⟩

/-- **Standard link pairs for curves and points**: for `m ≤ 1`, a fibrewise open tower over a
finite point with `m < n` has standard link pairs. -/
theorem hasStandardLinkPairs_of_le_one (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hmn : m < n) (hm : m ≤ 1) : A.HasStandardLinkPairs m :=
  fun x _ => A.standardLinkPairAt_of_le_one hA hmn x (by omega)

/-- **MD tangle trusses of dimension at most one are Wei tangles**, with no extra hypothesis. -/
theorem IsTangleTruss.isTangle_of_le_one {m : ℕ} {A : LSTower B n Bool} (h : A.IsTangleTruss m)
    (hm : m ≤ 1) : A.IsTangle m :=
  h.isTangle (A.hasStandardLinkPairs_of_le_one h.2.1 h.1 hm)

/-- **MD tangle trusses with standard link pairs at their critical cells are Wei tangles**: an
`m`-tangle truss over a finite point is a Wei tangle as soon as the standard PL pair hypothesis
holds at the marked cells `x` with `m - k ≥ 2` (for surfaces, `m = 2`, the cells of total
transverse dimension `0`, where the marked link is a circle in a PL `2`-sphere). -/
theorem IsTangleTruss.isTangle_of_critical {m : ℕ} {A : LSTower B n Bool}
    (h : A.IsTangleTruss m)
    (hst : ∀ x, A.label.obj x = true → 2 ≤ m - totalDim (A.tdimSig x) →
      A.StandardLinkPairAt m x) : A.IsTangle m :=
  h.isTangle ((A.hasStandardLinkPairs_iff h.2.1 h.1).2 hst)

/-- **Wei tangles of dimension at most one are exactly the MD tangle trusses**: for `m ≤ 1`, a
normal fibrewise-open Boolean tower over a finite point is a Wei `m`-tangle iff it is an MD
`m`-tangle truss.  No PL pair hypothesis is needed. -/
theorem isTangle_iff_isTangleTruss_of_le_one {m : ℕ} {A : LSTower B n Bool}
    (hO : A.tower.IsFibOpen) (hN : A.IsNormal) (hm : m ≤ 1) :
    A.IsTangle m ↔ A.IsTangleTruss m :=
  ⟨fun h => h.isTangleTruss hO hN, fun h => h.isTangle_of_le_one hm⟩

/-- **The same for normal forms**: for `m ≤ 1`, a fibrewise-open Boolean tower over a finite
point is a Wei `m`-tangle iff its normal form is an MD `m`-tangle truss. -/
theorem isTangle_iff_isTangleTruss_nf_of_le_one {m : ℕ} {A : LSTower B n Bool}
    (hO : A.tower.IsFibOpen) (hm : m ≤ 1) : A.IsTangle m ↔ A.nf.tgt.IsTangleTruss m := by
  rw [isTangle_iff_isTangleTruss_nf hO]
  exact and_iff_left_of_imp fun h => A.nf.tgt.hasStandardLinkPairs_of_le_one h.2.1 h.1 hm

end FCT.Truss.LSTower

namespace FCT.Truss.Torus

open LSTower

/-- **The planar cap is a Wei tangle, from its MD tangle truss structure**: `isTangleTruss_planar_cap`
and the unconditional `1`-dimensional case `IsTangleTruss.isTangle_of_le_one` (compare the direct
proof `isTangle_planar_cap` through reference links). -/
theorem isTangle_planar_cap_of_isTangleTruss : (planar capPiece).IsTangle 1 :=
  isTangleTruss_planar_cap.isTangle_of_le_one le_rfl

/-- **The planar cup is a Wei tangle, from its MD tangle truss structure.** -/
theorem isTangle_planar_cup_of_isTangleTruss : (planar cupPiece).IsTangle 1 :=
  isTangleTruss_planar_cup.isTangle_of_le_one le_rfl

/-- **The torus movie needs the PL pair hypothesis only at its critical cells**: it is a Wei
`2`-tangle as soon as `StandardLinkPairAt` holds at its marked cells of total transverse
dimension `0` (a circle in a PL `2`-sphere: planar PL Schoenflies). -/
theorem isTangle_movie_of_critical
    (h : ∀ x, movie.label.obj x = true → totalDim (movie.tdimSig x) = 0 →
      movie.StandardLinkPairAt 2 x) : movie.IsTangle 2 :=
  isTangleTruss_movie.isTangle_of_critical fun x hx hk => h x hx (by omega)

end FCT.Truss.Torus
