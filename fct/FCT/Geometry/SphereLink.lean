module

public import FCT.Geometry.FlatLink

/-!
# Links in standard sphere pairs

A standard `(r, s)` sphere pair `(X, A)` is locally flat in dimensions `(r - 1, s - 1)` at every
point of `A`, and then `s ≥ 1` (`StandardSpherePair.locallyFlatAt`).  The chart of `X` onto the
boundary of the cube `[-1, 1]ʳ` is composed with a PL flattening of the cube boundary near the
image `q` of the point.

* Let `I` be the set of coordinates where `|qᵢ| = 1`, and `n = ∑_{i ∈ I} qᵢ eᵢ`.  Near `q`, the
  cube boundary is `q + T`, where `T` is the cone `max_{i ∈ I} qᵢ wᵢ = 0`.
* For `i₀ ∈ I`, the linear map `w ↦ w - q_{i₀} w_{i₀} n` sends `T` onto the hyperplane
  `w_{i₀} = 0`, with the PL inverse `u ↦ u - (max_{i ∈ I} qᵢ uᵢ) n`.  Dropping the coordinate `i₀`
  identifies the hyperplane with `ℝʳ⁻¹`.
* `q` lies in `ℝˢ`, so `I` lies below `s`, and both maps keep the coordinate planes: `ℝˢ` goes to
  `ℝˢ⁻¹`.

With the links at flat vertices (`standardSpherePair_link_of_locallyFlatAt`), the link of a marked
vertex of a standard sphere pair on a span is a standard `(r - 1, s - 1)` pair
(`standardSpherePair_link_of_standardSpherePair`).  Only `TauCeti` and Mathlib are imported (with
the sibling `FCT.Geometry.FlatLink`).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

/-! ### Maxima of linear forms -/

/-- The maximum of finitely many linear forms is PL. -/
lemma isPLOn_sup' {k : ℕ} {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (ℓ : ι → (Fin k → ℝ) →L[ℝ] ℝ) (s : Set (Fin k → ℝ)) :
    TauCeti.IsPLOn (fun v => t.sup' ht fun i => ℓ i v) s := by
  classical
  let C : t → Set (Fin k → ℝ) := fun i =>
    {v | ∀ j : t, ((ℓ j - ℓ i : (Fin k → ℝ) →L[ℝ] ℝ).toContinuousAffineMap) v ≤ 0}
  have eC (i j : t) (v : Fin k → ℝ) :
      ((ℓ j - ℓ i : (Fin k → ℝ) →L[ℝ] ℝ).toContinuousAffineMap) v = ℓ j v - ℓ i v := rfl
  refine (TauCeti.isPiecewiseAffineOn_of_finite (C := C)
    (A := fun i => (ℓ i).toContinuousAffineMap) (fun i => TauCeti.isConvexPolyhedron_setOf_forall _)
    (fun v _ => ?_) (fun i v hv => ?_)).isPLOn
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' ht fun i => ℓ i v
    refine mem_iUnion.2 ⟨⟨i, hi⟩, fun j => ?_⟩
    rw [eC, sub_nonpos, ← heq]
    exact Finset.le_sup' (fun i => ℓ i v) j.2
  · change t.sup' ht (fun i => ℓ i v) = ℓ i v
    refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) (Finset.le_sup' (fun i => ℓ i v) i.2)
    have := hv.2 ⟨j, hj⟩
    rw [eC, sub_nonpos] at this
    exact this

/-! ### Dropping a coordinate -/

lemma mem_coordinatePlane_succAbove {r s : ℕ} {i₀ : Fin (r + 1)} (hi₀ : i₀.val < s + 1)
    {u : Fin (r + 1) → ℝ} :
    (fun j => u (i₀.succAbove j)) ∈ coordinatePlane r s ↔
      u ∈ coordinatePlane (r + 1) (s + 1) := by
  constructor
  · intro h i hi
    have hne : i ≠ i₀ := fun he => by rw [he] at hi; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    by_cases hj : Fin.castSucc j < i₀
    · rw [Fin.succAbove_of_castSucc_lt _ _ hj] at hi
      have : (Fin.castSucc j).val < i₀.val := hj
      simp only [Fin.val_castSucc] at hi this
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 hj)] at hi ⊢
      have h2 := h j (by simp only [Fin.val_succ] at hi; omega)
      simp only at h2
      rwa [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 hj)] at h2
  · intro h j hj
    refine h _ ?_
    have hle : i₀ ≤ Fin.castSucc j := by
      change i₀.val ≤ (Fin.castSucc j).val
      simp only [Fin.val_castSucc]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
    omega

/-- Insertion of a zero coordinate, as a continuous linear map. -/
noncomputable def insZero {r : ℕ} (i₀ : Fin (r + 1)) : (Fin r → ℝ) →L[ℝ] (Fin (r + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => Fin.insertNth i₀ 0 h
      map_add' := fun h h' => by
        funext i
        refine Fin.succAboveCases i₀ ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c h => by
        funext i
        refine Fin.succAboveCases i₀ ?_ (fun j => ?_) i <;> simp }

/-- Deletion of a coordinate, as a continuous linear map. -/
noncomputable def delCoord {r : ℕ} (i₀ : Fin (r + 1)) : (Fin (r + 1) → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i₀.succAbove j)

lemma insZero_apply {r : ℕ} (i₀ : Fin (r + 1)) (h : Fin r → ℝ) :
    insZero i₀ h = Fin.insertNth i₀ 0 h := rfl

lemma delCoord_apply {r : ℕ} (i₀ : Fin (r + 1)) (u : Fin (r + 1) → ℝ) (j : Fin r) :
    delCoord i₀ u j = u (i₀.succAbove j) := rfl

lemma delCoord_insZero {r : ℕ} (i₀ : Fin (r + 1)) (h : Fin r → ℝ) :
    delCoord i₀ (insZero i₀ h) = h := by
  funext j
  rw [delCoord_apply, insZero_apply, Fin.insertNth_apply_succAbove]

lemma insZero_delCoord {r : ℕ} (i₀ : Fin (r + 1)) {u : Fin (r + 1) → ℝ} (hu : u i₀ = 0) :
    insZero i₀ (delCoord i₀ u) = u := by
  funext i
  refine Fin.succAboveCases i₀ ?_ (fun j => ?_) i
  · rw [insZero_apply, Fin.insertNth_apply_same, hu]
  · rw [insZero_apply, Fin.insertNth_apply_succAbove, delCoord_apply]

lemma insZero_apply_self {r : ℕ} (i₀ : Fin (r + 1)) (h : Fin r → ℝ) : insZero i₀ h i₀ = 0 := by
  rw [insZero_apply, Fin.insertNth_apply_same]

/-! ### Flat charts of standard sphere pairs -/

variable {P : Type*} [PartialOrder P]

lemma abs_add_eq_abs_one_add {a x : ℝ} (ha : |a| = 1) : |a + x| = |1 + a * x| := by
  have ha2 : a * a = 1 := by rw [← abs_mul_abs_self, ha, one_mul]
  calc |a + x| = |a| * |a + x| := by rw [ha, one_mul]
    _ = |a * (a + x)| := (abs_mul _ _).symm
    _ = |1 + a * x| := by rw [mul_add, ha2]

/-- **A standard sphere pair is locally flat at its marked points**, in dimensions
`(r - 1, s - 1)`, and then `s ≥ 1`. -/
theorem StandardSpherePair.locallyFlatAt {X A : Set (OrdReal P)} {r s : ℕ}
    (h : StandardSpherePair X A r s) {p : OrdReal P} (hpX : p ∈ X) (hpA : p ∈ A) :
    1 ≤ s ∧ LocallyFlatAt X A p (r - 1) (s - 1) := by
  classical
  obtain ⟨φ, ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩, hm⟩ := h
  set q : Fin r → ℝ := (φ ⟨p, hpX⟩ : Fin r → ℝ) with hqdef
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 (φ ⟨p, hpX⟩).2
  have hqP : q ∈ coordinatePlane r s := (hm ⟨p, hpX⟩).1 hpA
  have hq0 : q ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq1; exact zero_ne_one hq1
  obtain ⟨i₀, hi₀⟩ := exists_abs_eq_norm q hq0
  rw [hq1] at hi₀
  have hi₀s : i₀.val < s := by
    by_contra hs
    have := hqP i₀ (not_lt.1 hs)
    rw [this, abs_zero] at hi₀
    exact zero_ne_one hi₀
  refine ⟨by omega, ?_⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  cases r with
  | zero => exact i₀.elim0
  | succ r' =>
  simp only [Nat.add_sub_cancel]
  -- the saturated coordinates and the normal direction
  let I : Finset (Fin (r' + 1)) := Finset.univ.filter fun i => |q i| = 1
  have hi₀I : i₀ ∈ I := by simp [I, hi₀]
  have hI : I.Nonempty := ⟨i₀, hi₀I⟩
  have hmemI {i : Fin (r' + 1)} : i ∈ I ↔ |q i| = 1 := by simp [I]
  have hqq {i : Fin (r' + 1)} (hi : i ∈ I) : q i * q i = 1 := by
    rw [← abs_mul_abs_self, hmemI.1 hi, one_mul]
  let n : Fin (r' + 1) → ℝ := fun i => if i ∈ I then q i else 0
  have hn {i : Fin (r' + 1)} (hi : i ∈ I) : n i = q i := by simp only [n, hi, ite_true]
  have hnP : n ∈ coordinatePlane (r' + 1) (s' + 1) := fun i hi => by
    change (if i ∈ I then q i else 0) = 0
    split_ifs
    · exact hqP i hi
    · rfl
  let m : (Fin (r' + 1) → ℝ) → ℝ := fun u => I.sup' hI fun i => q i * u i
  have hmle {u : Fin (r' + 1) → ℝ} {i : Fin (r' + 1)} (hi : i ∈ I) : q i * u i ≤ m u :=
    Finset.le_sup' (fun i => q i * u i) hi
  have hm_sub (u : Fin (r' + 1) → ℝ) (c : ℝ) : m (u - c • n) = m u - c := by
    have h1 : m (u - c • n) = I.sup' hI fun i => q i * u i - c :=
      Finset.sup'_congr hI rfl fun i hi => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hn hi]
        linear_combination (-c) * hqq hi
    rw [h1]
    refine le_antisymm (Finset.sup'_le _ _ fun i hi => by linarith [hmle (u := u) hi]) ?_
    have : m u ≤ (I.sup' hI fun i => q i * u i - c) + c :=
      Finset.sup'_le _ _ fun i hi => by
        have := Finset.le_sup' (fun i => q i * u i - c) hi
        linarith
    linarith
  have hmpl : TauCeti.IsPLOn m univ :=
    (isPLOn_sup' I hI (fun i => q i • ContinuousLinearMap.proj i) univ).congr fun u _ => rfl
  have hmc : Continuous m := continuousOn_univ.1 hmpl.continuousOn
  -- the flattening and its inverse
  let G : (Fin (r' + 1) → ℝ) → (Fin (r' + 1) → ℝ) := fun u => u - m u • n
  have hGc : Continuous G := continuous_id.sub (hmc.smul continuous_const)
  have hmG (u : Fin (r' + 1) → ℝ) : m (G u) = 0 := by
    change m (u - m u • n) = 0
    rw [hm_sub, sub_self]
  let Fl : (Fin (r' + 1) → ℝ) →L[ℝ] (Fin (r' + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ - (q i₀ • ContinuousLinearMap.proj i₀).smulRight n
  have hFl (w : Fin (r' + 1) → ℝ) : Fl w = w - (q i₀ * w i₀) • n := by
    simp [Fl]
  have hFl0 (w : Fin (r' + 1) → ℝ) : Fl w i₀ = 0 := by
    rw [hFl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hn hi₀I]
    linear_combination (-w i₀) * hqq hi₀I
  have hFlG {u : Fin (r' + 1) → ℝ} (hu : u i₀ = 0) : Fl (G u) = u := by
    have h1 : q i₀ * G u i₀ = - m u := by
      change q i₀ * (u i₀ - m u * n i₀) = - m u
      rw [hu, hn hi₀I]
      linear_combination (-m u) * hqq hi₀I
    rw [hFl, h1]
    change u - m u • n - (-m u) • n = u
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hGFl {w : Fin (r' + 1) → ℝ} (hw : m w = 0) : G (Fl w) = w := by
    change Fl w - m (Fl w) • n = w
    rw [hFl, hm_sub, hw, zero_sub, neg_smul, sub_neg_eq_add, sub_add_cancel]
  -- the radius
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => if |q i| < 1 then 1 - |q i| else 1
  have hε : 0 < ε := (Finset.lt_inf'_iff _).2 fun i _ => by
    split_ifs with h
    · linarith
    · exact one_pos
  have hε1 : ε ≤ 1 := (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (by
    simp [hi₀])
  have hqle (i : Fin (r' + 1)) : |q i| ≤ 1 := by
    have := norm_le_pi_norm q i
    rwa [hq1, Real.norm_eq_abs] at this
  have hεq {i : Fin (r' + 1)} (hi : i ∉ I) : |q i| + ε ≤ 1 := by
    have hlt : |q i| < 1 := lt_of_le_of_ne (hqle i) (fun h => hi (hmemI.2 h))
    have := Finset.inf'_le (fun i => if |q i| < 1 then 1 - |q i| else 1) (Finset.mem_univ i)
    simp only [hlt, ite_true] at this
    linarith
  have hcoord {w : Fin (r' + 1) → ℝ} (hw : ‖w‖ < ε) (i : Fin (r' + 1)) : |w i| < ε := by
    have := norm_le_pi_norm w i
    rw [Real.norm_eq_abs] at this
    linarith
  -- near `q`, the cube boundary is `q + T`
  have hmw {w : Fin (r' + 1) → ℝ} (hw : ‖w‖ < ε) (hqw : ‖q + w‖ = 1) : m w = 0 := by
    have hle {i : Fin (r' + 1)} (hi : i ∈ I) : q i * w i ≤ 0 := by
      have h1 := norm_le_pi_norm (q + w) i
      rw [hqw, Real.norm_eq_abs, Pi.add_apply, abs_add_eq_abs_one_add (hmemI.1 hi)] at h1
      linarith [le_abs_self (1 + q i * w i)]
    obtain ⟨j, hj⟩ := exists_abs_eq_norm (q + w) (fun h0 => by
      rw [h0, norm_zero] at hqw; exact zero_ne_one hqw)
    rw [hqw, Pi.add_apply] at hj
    have hjI : j ∈ I := by
      by_contra hjI
      have := abs_add_le (q j) (w j)
      linarith [hεq hjI, hcoord hw j]
    have hqj : |q j * w j| < 1 := by
      rw [abs_mul, hmemI.1 hjI, one_mul]
      linarith [hcoord hw j]
    have hj0 : q j * w j = 0 := by
      rw [abs_add_eq_abs_one_add (hmemI.1 hjI)] at hj
      have hpos : 0 < 1 + q j * w j := by linarith [neg_abs_le (q j * w j)]
      rw [abs_of_pos hpos] at hj
      linarith
    refine le_antisymm (Finset.sup'_le _ _ fun i hi => hle hi) ?_
    rw [← hj0]
    exact hmle hjI
  have hsph {u : Fin (r' + 1) → ℝ} (hu : ‖G u‖ < ε) : ‖q + G u‖ = 1 := by
    have hle {i : Fin (r' + 1)} (hi : i ∈ I) : q i * G u i ≤ 0 := (hmle hi).trans (hmG u).le
    obtain ⟨j, hjI, hj⟩ := Finset.exists_mem_eq_sup' hI fun i => q i * G u i
    have hj0 : q j * G u j = 0 := hj.symm.trans (hmG u)
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
    · rw [Real.norm_eq_abs, Pi.add_apply]
      by_cases hi : i ∈ I
      · rw [abs_add_eq_abs_one_add (hmemI.1 hi)]
        have h2 : |q i * G u i| < 1 := by
          rw [abs_mul, hmemI.1 hi, one_mul]
          linarith [hcoord hu i]
        rw [abs_le]
        constructor <;> linarith [hle hi, neg_abs_le (q i * G u i)]
      · linarith [abs_add_le (q i) (G u i), hεq hi, hcoord hu i]
    · have := norm_le_pi_norm (q + G u) j
      rwa [Real.norm_eq_abs, Pi.add_apply, abs_add_eq_abs_one_add (hmemI.1 hjI), hj0, add_zero,
        abs_one] at this
  -- the marked planes
  have hplane (v : Fin (r' + 1) → ℝ) : v ∈ coordinatePlane (r' + 1) (s' + 1) ↔
      delCoord i₀ (Fl (v - q)) ∈ coordinatePlane r' s' := by
    have hi₀s' : i₀.val < s' + 1 := hi₀s
    change _ ↔ (fun j => Fl (v - q) (i₀.succAbove j)) ∈ _
    rw [mem_coordinatePlane_succAbove hi₀s', hFl,
      sub_mem_coordinatePlane_iff (q := (q i₀ * (v - q) i₀) • n)
        (fun i hi => by rw [Pi.smul_apply, hnP i hi, smul_zero]),
      sub_mem_coordinatePlane_iff hqP]
  -- the chart domain
  obtain ⟨Wo, hWo, hWoe⟩ := isOpen_induced_iff.mp
    (isOpen_ball.preimage (continuous_subtypeVal.comp φ.continuous) :
      IsOpen ((fun x : X => (φ x : Fin (r' + 1) → ℝ)) ⁻¹' ball q ε))
  have hWm (x : X) : (x : OrdReal P) ∈ Wo ↔ (φ x : Fin (r' + 1) → ℝ) ∈ ball q ε :=
    Set.ext_iff.mp hWoe x
  let Wt : Set (Fin r' → ℝ) := {h | ‖G (insZero i₀ h)‖ < ε}
  have hWt : IsOpen Wt :=
    isOpen_lt (continuous_norm.comp (hGc.comp (insZero i₀).continuous)) continuous_const
  let j : ↥(X ∩ Wo) → X := fun x => ⟨x, x.2.1⟩
  have hjc : Continuous j := continuous_subtypeVal.subtype_mk _
  have hdist (x : ↥(X ∩ Wo)) : ‖(φ (j x) : Fin (r' + 1) → ℝ) - q‖ < ε := by
    have := (hWm (j x)).1 x.2.2
    rwa [mem_ball, dist_eq_norm] at this
  have hmx (x : ↥(X ∩ Wo)) : m ((φ (j x) : Fin (r' + 1) → ℝ) - q) = 0 :=
    hmw (hdist x) (by rw [add_sub_cancel]; exact mem_sphere_zero_iff_norm.1 (φ (j x)).2)
  have hfwd (x : ↥(X ∩ Wo)) :
      G (insZero i₀ (delCoord i₀ (Fl ((φ (j x) : Fin (r' + 1) → ℝ) - q)))) =
        (φ (j x) : Fin (r' + 1) → ℝ) - q := by
    rw [insZero_delCoord _ (hFl0 _), hGFl (hmx x)]
  have hinvD (h : Wt) : q + G (insZero i₀ h) ∈ diskBoundary (r' + 1) :=
    mem_sphere_zero_iff_norm.2 (hsph h.2)
  have hinvW (h : Wt) : ((φ.symm ⟨_, hinvD h⟩ : X) : OrdReal P) ∈ Wo := by
    rw [hWm, Homeomorph.apply_symm_apply, mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact h.2
  let H : ↥(X ∩ Wo) ≃ₜ Wt :=
    { toFun := fun x => ⟨delCoord i₀ (Fl ((φ (j x) : Fin (r' + 1) → ℝ) - q)), by
        change ‖G (insZero i₀ _)‖ < ε
        rw [hfwd]
        exact hdist x⟩
      invFun := fun h => ⟨φ.symm ⟨_, hinvD h⟩, (φ.symm ⟨_, hinvD h⟩).2, hinvW h⟩
      left_inv := fun x => by
        apply Subtype.ext
        change ((φ.symm ⟨_, hinvD _⟩ : X) : OrdReal P) = x
        have he : φ.symm ⟨_, hinvD ⟨_, by
            change ‖G (insZero i₀ _)‖ < ε
            rw [hfwd]
            exact hdist x⟩⟩ = j x := by
          rw [Homeomorph.symm_apply_eq]
          apply Subtype.ext
          change q + G (insZero i₀ (delCoord i₀ (Fl ((φ (j x) : Fin (r' + 1) → ℝ) - q)))) = _
          rw [hfwd, add_sub_cancel]
        rw [he]
      right_inv := fun h => by
        apply Subtype.ext
        change delCoord i₀ (Fl ((φ (φ.symm ⟨_, hinvD h⟩) : Fin (r' + 1) → ℝ) - q)) = h
        rw [Homeomorph.apply_symm_apply, add_sub_cancel_left, hFlG (insZero_apply_self _ _),
          delCoord_insZero]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (delCoord i₀).continuous.comp (Fl.continuous.comp
          ((continuous_subtypeVal.comp (φ.continuous.comp hjc)).sub continuous_const))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_subtypeVal.comp (φ.symm.continuous.comp ?_)
        exact (continuous_const.add (hGc.comp ((insZero i₀).continuous.comp
          continuous_subtypeVal))).subtype_mk _ }
  have hpW : p ∈ X ∩ Wo := ⟨hpX, (hWm ⟨p, hpX⟩).2 (by rw [← hqdef]; exact mem_ball_self hε)⟩
  refine LocallyFlatAt.of_isOpen hWo hpW hWt H ⟨⟨fun w => delCoord i₀ (Fl (f w - q)), ?_,
    fun x => ?_⟩, ⟨fun h => g (q + G (insZero i₀ h)), ?_, fun h => ?_⟩⟩ ?_ fun x => ?_
  · have haff : TauCeti.IsPLOn (fun v : Fin (r' + 1) → ℝ => delCoord i₀ (Fl (v - q))) univ :=
      (TauCeti.isPLOn_continuousAffineMap (((delCoord i₀).comp Fl).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ _ ((delCoord i₀).comp Fl q)) univ).congr fun v _ => by
        simp [map_sub]
    exact haff.comp (hf.mono (image_mono inter_subset_left)) fun _ _ => mem_univ _
  · change delCoord i₀ (Fl (f (coords (x : OrdReal P)) - q)) = _
    rw [hfφ (j x)]
    rfl
  · have hlin : TauCeti.IsPLOn (fun h : Fin r' → ℝ => (insZero i₀ h + q) +
        m (insZero i₀ h) • (-n)) Wt :=
      (TauCeti.isPLOn_continuousAffineMap ((insZero i₀).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ _ q) Wt).add'
        ((hmpl.comp (TauCeti.isPLOn_continuousAffineMap (insZero i₀).toContinuousAffineMap Wt)
          fun _ _ => mem_univ _).smul_const' (-n))
    refine hg.comp (hlin.congr fun h _ => ?_) fun h hh => ?_
    · change q + (insZero i₀ h - m (insZero i₀ h) • n) =
        insZero i₀ h + q + m (insZero i₀ h) • -n
      rw [smul_neg]
      abel
    · exact hinvD ⟨h, hh⟩
  · change g (q + G (insZero i₀ h)) = coords ((φ.symm ⟨_, hinvD h⟩ : X) : OrdReal P)
    exact hgφ ⟨_, hinvD h⟩
  · change delCoord i₀ (Fl ((φ ⟨p, hpX⟩ : Fin (r' + 1) → ℝ) - q)) ∈ _
    rw [← hqdef, sub_self, map_zero, map_zero]
    exact zero_mem_coordinatePlane r' s'
  · change (x : OrdReal P) ∈ A ↔ delCoord i₀ (Fl ((φ (j x) : Fin (r' + 1) → ℝ) - q)) ∈ _
    rw [← hplane]
    exact hm (j x)

/-! ### Links of marked vertices -/

variable [Fintype P] [DecidableEq P] {z : P}

local notation "vz" => AbstractSimplicialComplex.vertex (orderComplex P) z

omit [Fintype P] [DecidableEq P] in
lemma vertex_mem_spanned {M : Set P} (hzM : z ∈ M) : vz ∈ spanned M := by
  intro p hp
  rw [AbstractSimplicialComplex.vertex_val] at hp
  have := Finsupp.support_single_subset hp
  rw [Finset.mem_singleton] at this
  rw [this]
  exact hzM

/-- **Links of marked vertices of standard sphere pairs are standard.**  If `(spanned M, A)` is a
standard `(r, s)` sphere pair and `vertex z ∈ A`, and the cone points over a point `y` of the link
lie in `A` exactly when `y ∈ B`, then `s ≥ 1` and the link of `z` in `M` with `B` is a standard
`(r - 1, s - 1)` sphere pair. -/
theorem standardSpherePair_link_of_standardSpherePair {M : Set P} (hzM : z ∈ M)
    {A B : Set (OrdReal P)} {r s : ℕ} (h : StandardSpherePair (spanned M) A r s) (hzA : vz ∈ A)
    (hA : ∀ y (hy : y ∈ spanned (Iio z ∪ Ioi z)), y ∈ spanned M → ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      0 < t → t < 1 → (conePt hy t ht ∈ A ↔ y ∈ B)) :
    1 ≤ s ∧ StandardSpherePair (spanned (M ∩ (Iio z ∪ Ioi z))) B (r - 1) (s - 1) := by
  obtain ⟨hs, hflat⟩ := h.locallyFlatAt (vertex_mem_spanned hzM) hzA
  exact ⟨hs, standardSpherePair_link_of_locallyFlatAt hzM rfl hA hflat⟩

end FCT.Geometry
