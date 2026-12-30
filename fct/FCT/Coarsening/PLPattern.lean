module

public import TauCeti.Topology.PL.Simplicial
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
public import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Topology.PL.Compact
public import FCT.Alexander.PLArith

/-!
# Piecewise linear functions with a prescribed order pattern

A building block for the flat framed Hauptvermutung (Dorn–Douglas, *Framed combinatorial
topology*, arXiv:2112.14700, Cor 5.6) in every dimension.

Let `σ 0, …, σ M` be piecewise linear on the polyhedron `X` of a finite geometric simplicial
complex, and let some of them be prescribed elsewhere: `p j`, piecewise linear on a closed
polyhedral part `D j ⊆ X`, such that at every point the prescribed values are in the same order as
the corresponding `σ j`.  Then there are functions `τ 0, …, τ M`, piecewise linear on `X`, with
`τ j = p j` on `D j`, that are at every point of `X` in the same order as the `σ j`
(**`PLPattern.exists_transfer`**; the simplicial form is `PLPattern.exists_transfer_simplicial`).

Proof: subdivide so that all the functions are affine on every simplex, the polyhedra `D j` are
subcomplexes, and any two `σ i, σ j` are comparable on every simplex.  At each vertex choose values
in the order of the `σ j` extending the prescribed ones (`PLPattern.exists_compat`, by inserting
one value at a time), and interpolate linearly on the simplices.  On a simplex where `σ i ≤ σ j`,
both differences `σ j - σ i` and `τ j - τ i` are nonnegative affine functions with the same zeros
among the vertices, hence with the same zeros on the whole simplex.

In the flat framed Hauptvermutung this places the target sections of a section tower: the sections
that cut out strata of the target are prescribed, the others only have to be in the same position
relative to all sections as the source sections, and no extension of the prescribed sections beyond
their domains has to be chosen by hand.
-/

@[expose] public section

noncomputable section

open Set Function Finset

namespace FCT.Mesh.PLPattern

/-! ### Finitely many values in a prescribed order -/

/-- The values `t j` for the indices `j ≤ M` satisfying `P` are in the same order as the `s j`. -/
def Compat (P : ℕ → Prop) (M : ℕ) (s t : ℕ → ℝ) : Prop :=
  ∀ i ≤ M, ∀ j ≤ M, P i → P j → (t i ≤ t j ↔ s i ≤ s j)

/-- Between two finite sets of reals, one below the other, there is a real number. -/
lemma exists_between_finset (A B : Finset ℝ) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ c, (∀ a ∈ A, a < c) ∧ ∀ b ∈ B, c < b := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨B.min' hB - 1, by simp, fun b hb ↦ by linarith [B.min'_le b hb]⟩
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨A.max' hA + 1, fun a ha ↦ by linarith [A.le_max' a ha], by simp⟩
    · have := h _ (A.max'_mem hA) _ (B.min'_mem hB)
      refine ⟨(A.max' hA + B.min' hB) / 2, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · linarith [A.le_max' a ha]
      · linarith [B.min'_le b hb]

/-- **One more value in the prescribed order.** -/
lemma exists_compat_update {P : ℕ → Prop} {M : ℕ} {s t : ℕ → ℝ} (h : Compat P M s t) (i : ℕ) :
    ∃ c, Compat (fun j ↦ P j ∨ j = i) M s (update t i c) := by
  classical
  by_cases hex : ∃ j ≤ M, P j ∧ s j = s i
  · obtain ⟨j, hj, hPj, hsj⟩ := hex
    refine ⟨t j, ?_⟩
    have key : ∀ k ≤ M, (P k ∨ k = i) → ∃ k' ≤ M, P k' ∧ s k' = s k ∧ update t i (t j) k = t k' := by
      intro k hk hPk
      by_cases hki : k = i
      · subst hki; exact ⟨j, hj, hPj, hsj, by simp⟩
      · exact ⟨k, hk, hPk.resolve_right hki, rfl, by simp [hki]⟩
    intro a ha b hb hPa hPb
    obtain ⟨a', ha', hPa', hsa, hta⟩ := key a ha hPa
    obtain ⟨b', hb', hPb', hsb, htb⟩ := key b hb hPb
    rw [hta, htb, ← hsa, ← hsb]
    exact h a' ha' b' hb' hPa' hPb'
  · push Not at hex
    set A := ((range (M + 1)).filter fun j ↦ P j ∧ s j < s i).image t
    set B := ((range (M + 1)).filter fun j ↦ P j ∧ s i < s j).image t
    have hA : ∀ j ≤ M, P j → s j < s i → t j ∈ A := fun j hj hPj hs ↦
      mem_image_of_mem _ (mem_filter.2 ⟨Finset.mem_range.2 (by omega), hPj, hs⟩)
    have hB : ∀ j ≤ M, P j → s i < s j → t j ∈ B := fun j hj hPj hs ↦
      mem_image_of_mem _ (mem_filter.2 ⟨Finset.mem_range.2 (by omega), hPj, hs⟩)
    obtain ⟨c, hcA, hcB⟩ := exists_between_finset A B (by
      intro x hx y hy
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨ha, hPa, hsa⟩ := mem_filter.1 ha'
      obtain ⟨hb, hPb, hsb⟩ := mem_filter.1 hb'
      rw [Finset.mem_range] at ha hb
      exact lt_of_not_ge fun hle ↦
        absurd ((h b (by omega) a (by omega) hPb hPa).1 hle) (not_le.2 (hsa.trans hsb)))
    refine ⟨c, ?_⟩
    -- the position of a prescribed value relative to `c`
    have hpos : ∀ k ≤ M, P k → (c ≤ t k ↔ s i ≤ s k) ∧ (t k ≤ c ↔ s k ≤ s i) := by
      intro k hk hPk
      rcases lt_or_gt_of_ne (hex k hk hPk) with hlt | hlt
      · have := hcA _ (hA k hk hPk hlt)
        exact ⟨⟨fun h' ↦ absurd h' (not_le.2 this), fun h' ↦ absurd h' (not_le.2 hlt)⟩,
          ⟨fun _ ↦ hlt.le, fun _ ↦ this.le⟩⟩
      · have := hcB _ (hB k hk hPk hlt)
        exact ⟨⟨fun _ ↦ hlt.le, fun _ ↦ this.le⟩,
          ⟨fun h' ↦ absurd h' (not_le.2 this), fun h' ↦ absurd h' (not_le.2 hlt)⟩⟩
    intro a ha b hb hPa hPb
    by_cases hai : a = i <;> by_cases hbi : b = i
    · subst hai hbi; simp
    · subst hai
      rw [update_self, update_of_ne hbi]
      exact (hpos b hb (hPb.resolve_right hbi)).1
    · subst hbi
      rw [update_self, update_of_ne hai]
      exact (hpos a ha (hPa.resolve_right hai)).2
    · rw [update_of_ne hai, update_of_ne hbi]
      exact h a ha b hb (hPa.resolve_right hai) (hPb.resolve_right hbi)

/-- **Finitely many values in a prescribed order.** Values prescribed at some indices `j ≤ M`, in
the same order as the `s j`, extend to values at all indices `j ≤ M` in the order of the `s j`. -/
lemma exists_compat {P : ℕ → Prop} {M : ℕ} {s p : ℕ → ℝ} (h : Compat P M s p) :
    ∃ t, (∀ j ≤ M, P j → t j = p j) ∧ Compat (fun _ ↦ True) M s t := by
  -- all the indices from `m` on are prescribed
  suffices H : ∀ m (P : ℕ → Prop) (t : ℕ → ℝ), Compat P M s t → (∀ j ≤ M, m ≤ j → P j) →
      ∃ t', (∀ j ≤ M, P j → t' j = t j) ∧ Compat (fun _ ↦ True) M s t' from
    H (M + 1) P p h fun j hj hj' ↦ absurd hj' (by omega)
  intro m
  induction m with
  | zero =>
    intro P t ht hP
    exact ⟨t, fun _ _ _ ↦ rfl, fun i hi j hj _ _ ↦ ht i hi j hj (hP i hi (Nat.zero_le _))
      (hP j hj (Nat.zero_le _))⟩
  | succ m ih =>
    intro P t ht hP
    by_cases hm : P m
    · exact ih P t ht fun j hj hmj ↦ (Nat.lt_or_eq_of_le hmj).elim
        (fun h' ↦ hP j hj h') fun h' ↦ h' ▸ hm
    · obtain ⟨c, hc⟩ := exists_compat_update ht m
      obtain ⟨t', ht', hc'⟩ := ih _ _ hc fun j hj hmj ↦ (Nat.lt_or_eq_of_le hmj).elim
        (fun h' ↦ Or.inl (hP j hj h')) fun h' ↦ Or.inr h'.symm
      refine ⟨t', fun j hj hPj ↦ ?_, hc'⟩
      have hjm : j ≠ m := fun h' ↦ hm (h' ▸ hPj)
      rw [ht' j hj (Or.inl hPj), update_of_ne hjm]

/-! ### Affine functions on a simplex -/

section Simplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset E} {x : E}

/-- A function agreeing with an affine map on the convex hull of `s`. -/
def AffOn (f : E → ℝ) (s : Finset E) : Prop :=
  ∃ A : E →ᵃ[ℝ] ℝ, EqOn f A (convexHull ℝ (s : Set E))

/-- The barycentric weights of a point of a simplex, which evaluate every function affine on it. -/
lemma exists_weights (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ w : E → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ ∀ f, AffOn f s → f x = ∑ y ∈ s, w y * f y := by
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  refine ⟨w, hw0, fun f ⟨A, hA⟩ ↦ ?_⟩
  have hv : ∀ y ∈ s, f y = A y := fun y hy ↦ hA (subset_convexHull ℝ _ hy)
  have hc : ∑ y ∈ s, w y • y = s.affineCombination ℝ id w :=
    (s.affineCombination_eq_linear_combination id w hw1).symm
  rw [hA hx, ← hwx, hc, s.map_affineCombination id w hw1 A,
    s.affineCombination_eq_linear_combination _ w hw1]
  exact Finset.sum_congr rfl fun y hy ↦ by rw [smul_eq_mul, comp_apply, id, hv y hy]

lemma le_of_vertices (hx : x ∈ convexHull ℝ (s : Set E)) {f g : E → ℝ} (hf : AffOn f s)
    (hg : AffOn g s) (h : ∀ v ∈ s, f v ≤ g v) : f x ≤ g x := by
  obtain ⟨w, hw0, hw⟩ := exists_weights hx
  rw [hw f hf, hw g hg]
  exact Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (h v hv) (hw0 v hv)

lemma AffOn.sub {f g : E → ℝ} (hf : AffOn f s) (hg : AffOn g s) : AffOn (fun y ↦ f y - g y) s := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A - B, fun y hy ↦ by simp [hA hy, hB hy]⟩

/-- Two pairs of functions affine on a simplex, each ordered at the vertices, coincide at the same
points of the simplex if they coincide at the same vertices. -/
lemma eq_iff_of_vertices (hx : x ∈ convexHull ℝ (s : Set E)) {f₁ g₁ f₂ g₂ : E → ℝ}
    (hf₁ : AffOn f₁ s) (hg₁ : AffOn g₁ s) (hf₂ : AffOn f₂ s) (hg₂ : AffOn g₂ s)
    (h₁ : ∀ v ∈ s, f₁ v ≤ g₁ v) (h₂ : ∀ v ∈ s, f₂ v ≤ g₂ v)
    (h : ∀ v ∈ s, (f₁ v = g₁ v ↔ f₂ v = g₂ v)) : f₁ x = g₁ x ↔ f₂ x = g₂ x := by
  obtain ⟨w, hw0, hw⟩ := exists_weights hx
  have key : ∀ f g : E → ℝ, AffOn f s → AffOn g s → (∀ v ∈ s, f v ≤ g v) →
      (f x = g x ↔ ∀ v ∈ s, w v = 0 ∨ f v = g v) := by
    intro f g hf hg hfg
    have hfg' : f x = g x ↔ g x - f x = 0 := by rw [sub_eq_zero, eq_comm]
    rw [hfg', hw _ (hg.sub hf),
      Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦ mul_nonneg (hw0 v hv) (sub_nonneg.2 (hfg v hv))]
    refine forall₂_congr fun v _ ↦ ?_
    rw [mul_eq_zero, sub_eq_zero, eq_comm (a := g v)]
  rw [key f₁ g₁ hf₁ hg₁ h₁, key f₂ g₂ hf₂ hg₂ h₂]
  exact forall₂_congr fun v hv ↦ or_congr_right (h v hv)

end Simplex

/-! ### The simplicial form -/

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {M : ℕ} {σ p : ℕ → E → ℝ} {D : ℕ → Set E}

/-- **Functions with a prescribed order pattern, simplicial form.** Let `σ 0, …, σ M` be affine on
each simplex of a finite complex `K`, any two of them comparable on each simplex, and let `p j` be
prescribed on a union `D j` of simplices, affine on them, with the prescribed values at each point
in the order of the `σ j`.  Then some `τ j`, piecewise linear on `K.space` and equal to `p j` on
`D j`, are at each point of `K.space` in the order of the `σ j`. -/
theorem exists_transfer_simplicial (hK : K.faces.Finite)
    (hσ : ∀ s ∈ K.faces, ∀ j ≤ M, AffOn (σ j) s)
    (hsg : ∀ s ∈ K.faces, ∀ i ≤ M, ∀ j ≤ M, (∀ y ∈ convexHull ℝ (s : Set E), σ i y ≤ σ j y) ∨
      ∀ y ∈ convexHull ℝ (s : Set E), σ j y ≤ σ i y)
    (hD : ∀ j ≤ M, ∀ x ∈ D j, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
      convexHull ℝ (s : Set E) ⊆ D j)
    (hp : ∀ s ∈ K.faces, ∀ j ≤ M, convexHull ℝ (s : Set E) ⊆ D j → AffOn (p j) s)
    (hc : ∀ x ∈ K.space, ∀ i ≤ M, ∀ j ≤ M, x ∈ D i → x ∈ D j →
      (p i x ≤ p j x ↔ σ i x ≤ σ j x)) :
    ∃ τ : ℕ → E → ℝ, (∀ j, TauCeti.IsPLOn (τ j) K.space) ∧ (∀ j ≤ M, EqOn (τ j) (p j) (D j)) ∧
      ∀ x ∈ K.space, ∀ i ≤ M, ∀ j ≤ M, (τ i x ≤ τ j x ↔ σ i x ≤ σ j x) := by
  classical
  -- values at the points of `K.space`, in the order of the `σ j`, extending the prescribed ones
  have hv : ∀ x ∈ K.space, ∃ t : ℕ → ℝ, (∀ j ≤ M, x ∈ D j → t j = p j x) ∧
      Compat (fun _ ↦ True) M (fun j ↦ σ j x) t := fun x hx ↦
    exists_compat (P := fun j ↦ x ∈ D j) (s := fun j ↦ σ j x) (p := fun j ↦ p j x)
      fun i hi j hj hPi hPj ↦ hc x hx i hi j hj hPi hPj
  choose! t ht ht' using hv
  have hlf : LocallyFinite fun s : K.faces ↦ convexHull ℝ (s : Set E) := by
    have : Finite K.faces := hK.to_subtype
    exact locallyFinite_of_finite _
  -- linear interpolation of the vertex values
  choose τ hτc hτe hτ using fun j ↦ K.exists_continuousOn_simplexwise_affine hlf (fun x ↦ t x j)
  have hτa : ∀ j, ∀ s ∈ K.faces, AffOn (τ j) s := fun j s hs ↦
    let ⟨A, _, hA⟩ := hτ j s hs; ⟨A.toAffineMap, hA⟩
  have hτv : ∀ j, ∀ s ∈ K.faces, ∀ v ∈ s, τ j v = t v j := fun j s hs v hv ↦ by
    obtain ⟨A, hA1, hA2⟩ := hτ j s hs
    exact (hA2 (subset_convexHull ℝ _ hv)).trans (hA1 hv)
  have hvK : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ K.space := fun s hs v hv ↦
    Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, subset_convexHull ℝ _ hv⟩
  refine ⟨τ, fun j ↦ ?_, fun j hj x hx ↦ ?_, fun x hx i hi j hj ↦ ?_⟩
  · refine (Geometry.SimplicialComplex.isPLOn_space_iff_exists_isSubdivision hK).2
      ⟨K, Geometry.SimplicialComplex.IsSubdivision.refl K, hK, fun s hs ↦ ?_⟩
    obtain ⟨A, _, hA⟩ := hτ j s hs
    exact ⟨A, hA⟩
  · -- the prescribed values
    obtain ⟨s, hs, hxs, hsD⟩ := hD j hj x hx
    obtain ⟨w, -, hw⟩ := exists_weights hxs
    rw [hw _ (hτa j s hs), hw _ (hp s hs j hj hsD)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hτv j s hs v hv, ht v (hvK s hs v hv) j hj (hsD (subset_convexHull ℝ _ hv))]
  · -- the order pattern
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    have hvp : ∀ a ≤ M, ∀ b ≤ M, ∀ v ∈ s, (τ a v ≤ τ b v ↔ σ a v ≤ σ b v) :=
      fun a ha b hb v hv ↦ by
        rw [hτv a s hs v hv, hτv b s hs v hv]
        exact ht' v (hvK s hs v hv) a ha b hb trivial trivial
    have hord : ∀ a ≤ M, ∀ b ≤ M, (∀ y ∈ convexHull ℝ (s : Set E), σ a y ≤ σ b y) →
        (τ a x ≤ τ b x ↔ σ a x ≤ σ b x) ∧ (τ b x ≤ τ a x ↔ σ b x ≤ σ a x) := by
      intro a ha b hb hab
      have hab' : ∀ v ∈ s, σ a v ≤ σ b v := fun v hv ↦ hab v (subset_convexHull ℝ _ hv)
      have hτab : ∀ v ∈ s, τ a v ≤ τ b v := fun v hv ↦ (hvp a ha b hb v hv).2 (hab' v hv)
      have h1 : τ a x ≤ τ b x := le_of_vertices hxs (hτa a s hs) (hτa b s hs) hτab
      have h2 := hab x hxs
      refine ⟨iff_of_true h1 h2, ?_⟩
      have e1 : τ b x ≤ τ a x ↔ τ a x = τ b x := ⟨fun h ↦ le_antisymm h1 h, fun h ↦ h.ge⟩
      have e2 : σ b x ≤ σ a x ↔ σ a x = σ b x := ⟨fun h ↦ le_antisymm h2 h, fun h ↦ h.ge⟩
      rw [e1, e2]
      refine eq_iff_of_vertices hxs (hτa a s hs) (hτa b s hs) (hσ s hs a ha) (hσ s hs b hb) hτab
        hab' fun v hv ↦ ?_
      rw [le_antisymm_iff, le_antisymm_iff, hvp a ha b hb v hv, hvp b hb a ha v hv]
    rcases hsg s hs i hi j hj with h | h
    · exact (hord i hi j hj h).1
    · exact (hord j hj i hi h).2

omit [FiniteDimensional ℝ E] in
/-- The cells of a piecewise affine function, as a finset of cells with affine maps. -/
lemma exists_finset_cells {f : E → ℝ} {V : Set E} (h : TauCeti.IsPiecewiseAffineOn f V) :
    ∃ Q : Finset (Set E × (E →ᴬ[ℝ] ℝ)), (∀ q ∈ Q, TauCeti.IsConvexPolyhedron q.1 ∧
      EqOn f q.2 (V ∩ q.1)) ∧ ∀ x ∈ V, ∃ q ∈ Q, x ∈ q.1 := by
  classical
  obtain ⟨n, C, A, hC, hcov, hA⟩ := TauCeti.isPiecewiseAffineOn_iff.1 h
  refine ⟨Finset.univ.image fun l ↦ (C l, A l), fun q hq ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨hC l, hA l⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov hx)
    exact ⟨(C l, A l), Finset.mem_image_of_mem _ (Finset.mem_univ l), hl⟩

/-- **Piecewise linear functions with a prescribed order pattern** (a building block for
DD arXiv:2112.14700, Cor 5.6, every `n`).  Let `σ 0, …, σ M` be piecewise linear on the polyhedron
of a finite complex `K`, and `p j` piecewise linear on `D j = K.space ∩ ⋃ P j` for finitely many
convex polyhedra `P j`, with the prescribed values at each point in the order of the `σ j`.  Then
some `τ j`, piecewise linear on `K.space` and equal to `p j` on `D j`, are at each point of
`K.space` in the order of the `σ j`. -/
theorem exists_transfer (hK : K.faces.Finite) (hσ : ∀ j ≤ M, TauCeti.IsPLOn (σ j) K.space)
    (hD : ∀ j ≤ M, ∃ P : Finset (Set E), (∀ C ∈ P, TauCeti.IsConvexPolyhedron C) ∧
      D j = K.space ∩ ⋃₀ (P : Set (Set E)))
    (hp : ∀ j ≤ M, TauCeti.IsPLOn (p j) (D j))
    (hc : ∀ x ∈ K.space, ∀ i ≤ M, ∀ j ≤ M, x ∈ D i → x ∈ D j →
      (p i x ≤ p j x ↔ σ i x ≤ σ j x)) :
    ∃ τ : ℕ → E → ℝ, (∀ j, TauCeti.IsPLOn (τ j) K.space) ∧ (∀ j ≤ M, EqOn (τ j) (p j) (D j)) ∧
      ∀ x ∈ K.space, ∀ i ≤ M, ∀ j ≤ M, (τ i x ≤ τ j x ↔ σ i x ≤ σ j x) := by
  classical
  -- 1. a subdivision on whose simplices the `σ j` are affine
  have hsig : TauCeti.IsPLOn (fun x (j : Fin (M + 1)) ↦ σ j x) K.space :=
    FCT.Geometry.isPLOn_pi_fin fun j ↦ hσ j (Nat.lt_succ_iff.1 j.2)
  obtain ⟨K₁, h₁, hK₁, hA₁⟩ := hsig.exists_isSubdivision_eqOn hK
  choose! A₁ hA₁ using hA₁
  let a₁ : Finset E → Fin (M + 1) → E →ᴬ[ℝ] ℝ := fun s j ↦
    (ContinuousLinearMap.proj j : (Fin (M + 1) → ℝ) →L[ℝ] ℝ).toContinuousAffineMap.comp (A₁ s)
  have ha₁ : ∀ s ∈ K₁.faces, ∀ j : Fin (M + 1),
      EqOn (σ j) (a₁ s j) (convexHull ℝ (s : Set E)) := fun s hs j x hx ↦ by
    have := congrFun (hA₁ s hs hx) j
    simpa [a₁] using this
  -- 2. a subdivision on whose simplices any two `σ i, σ j` are comparable
  have : Finite K₁.faces := hK₁.to_subtype
  obtain ⟨K₂, h₂, hK₂, hsg₂⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_forall_nonneg_or_forall_nonpos hK₁
      (ι := K₁.faces × Fin (M + 1) × Fin (M + 1)) fun q ↦ a₁ q.1 q.2.2 - a₁ q.1 q.2.1
  -- 3. a subdivision whose simplices lie in the cells of the `p j` and in the parts of the `D j`
  choose! P hP hDP using hD
  have hcpt : ∀ j ≤ M, IsCompact (D j) := fun j hj ↦ by
    rw [hDP j hj]
    exact (Geometry.SimplicialComplex.isCompact_space_of_finite hK).inter_right
      (Set.Finite.isClosed_sUnion (P j).finite_toSet fun C hC ↦ (hP j hj C hC).isClosed)
  have hQ : ∀ j ≤ M, ∃ Q : Finset (Set E × (E →ᴬ[ℝ] ℝ)), (∀ q ∈ Q,
      TauCeti.IsConvexPolyhedron q.1 ∧ EqOn (p j) q.2 (D j ∩ q.1)) ∧
      ∀ x ∈ D j, ∃ q ∈ Q, x ∈ q.1 := fun j hj ↦
    exists_finset_cells ((hp j hj).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (hcpt j hj))
  choose! Q hQ hQc using hQ
  set S : Finset (Set E) := (Finset.range (M + 1)).biUnion fun j ↦ (Q j).image Prod.fst ∪ P j
  have hS : ∀ C : S, TauCeti.IsConvexPolyhedron C.1 := fun C ↦ by
    obtain ⟨j, hj, hC⟩ := Finset.mem_biUnion.1 C.2
    have hj' : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rcases Finset.mem_union.1 hC with hC | hC
    · obtain ⟨q, hq, hqC⟩ := Finset.mem_image.1 hC
      exact hqC ▸ (hQ j hj' q hq).1
    · exact hP j hj' _ hC
  have hQS : ∀ j ≤ M, ∀ q ∈ Q j, q.1 ∈ S := fun j hj q hq ↦
    Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)⟩
  have hPS : ∀ j ≤ M, ∀ C ∈ P j, C ∈ S := fun j hj C hC ↦
    Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), Finset.mem_union_right _ hC⟩
  obtain ⟨K₃, h₃, hK₃, hsub₃⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hK₂
      (C := fun C : S ↦ C.1) hS
  have h₃₁ := h₃.trans h₂
  have hspace : K₃.space = K.space := (h₃₁.trans h₁).space_eq
  have hsK : ∀ s ∈ K₃.faces, convexHull ℝ (s : Set E) ⊆ K.space := fun s hs ↦
    hspace ▸ Geometry.SimplicialComplex.convexHull_subset_space hs
  have hri : ∀ s ∈ K₃.faces, (intrinsicInterior ℝ (convexHull ℝ (s : Set E))).Nonempty :=
    fun s hs ↦ ((Finset.coe_nonempty.2 (K₃.nonempty_of_mem_faces hs)).convexHull
      (𝕜 := ℝ)).intrinsicInterior (convex_convexHull ℝ _)
  obtain ⟨τ, hτ, hτp, hτo⟩ := exists_transfer_simplicial (K := K₃) (σ := σ) (p := p) (D := D) hK₃
    (fun s hs j hj ↦ by
      obtain ⟨t₁, ht₁, hst⟩ := h₃₁.exists_convexHull_subset hs
      exact ⟨(a₁ t₁ ⟨j, by omega⟩).toAffineMap, (ha₁ t₁ ht₁ ⟨j, by omega⟩).mono hst⟩)
    (fun s hs i hi j hj ↦ by
      obtain ⟨t₂, ht₂, hst₂⟩ := h₃.exists_convexHull_subset hs
      obtain ⟨t₁, ht₁, ht₂₁⟩ := h₂.exists_convexHull_subset ht₂
      have hi' := ha₁ t₁ ht₁ ⟨i, by omega⟩
      have hj' := ha₁ t₁ ht₁ ⟨j, by omega⟩
      rcases hsg₂ t₂ ht₂ (⟨t₁, ht₁⟩, ⟨i, by omega⟩, ⟨j, by omega⟩) with h | h
      · left
        intro y hy
        have := h y (hst₂ hy)
        simp only [ContinuousAffineMap.coe_sub, Pi.sub_apply, sub_nonneg] at this
        rw [hi' (ht₂₁ (hst₂ hy)), hj' (ht₂₁ (hst₂ hy))]
        exact this
      · right
        intro y hy
        have := h y (hst₂ hy)
        simp only [ContinuousAffineMap.coe_sub, Pi.sub_apply, sub_nonpos] at this
        rw [hi' (ht₂₁ (hst₂ hy)), hj' (ht₂₁ (hst₂ hy))]
        exact this)
    (fun j hj x hx ↦ by
      have hxK : x ∈ K₃.space := by rw [hspace, hDP j hj] at *; exact hx.1
      obtain ⟨s, ⟨hs, hxs⟩, -⟩ :=
        Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hxK
      have hx' := hx
      rw [hDP j hj] at hx'
      obtain ⟨C, hC, hxC⟩ := hx'.2
      have hsC := hsub₃ s hs ⟨C, hPS j hj C hC⟩ ⟨x, hxs, hxC⟩
      refine ⟨s, hs, intrinsicInterior_subset hxs, fun y hy ↦ ?_⟩
      rw [hDP j hj]
      exact ⟨hsK s hs hy, C, hC, hsC hy⟩)
    (fun s hs j hj hsD ↦ by
      obtain ⟨y, hy⟩ := hri s hs
      obtain ⟨q, hq, hyq⟩ := hQc j hj y (hsD (intrinsicInterior_subset hy))
      have hsq := hsub₃ s hs ⟨q.1, hQS j hj q hq⟩ ⟨y, hy, hyq⟩
      exact ⟨q.2.toAffineMap, fun z hz ↦ (hQ j hj q hq).2 ⟨hsD hz, hsq hz⟩⟩)
    (fun x hx ↦ hc x (hspace ▸ hx))
  exact ⟨τ, fun j ↦ hspace ▸ hτ j, hτp, fun x hx ↦ hτo x (hspace.symm ▸ hx)⟩

end Transfer

end FCT.Mesh.PLPattern
