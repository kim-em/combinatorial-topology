module

public import FCT.Alexander.CapPush

/-!
# The thickness and height of the cone push

`FCT.Alexander.CapPush` pushes a flat cap `E` at the level of the vertex `p` off the level by the
ambient automorphism `levelPush`, given push data (`IsCapPushData`): a collar `E'` and two PL
functions, a thickness `g` and a height `φ`. This file builds `g` and `φ` once the collar is known,
so the named step `PetalCapPushAt` reduces to a statement about the collar alone.

* `IsConicalAt X p ρ`: near `p`, the set `X` is a union of rays from `p`. A polyhedral set (a
  finite union of convex polyhedra) is conical at each of its points
  (`IsPolyhedralSet.exists_isConicalAt`), since each polyhedron is cut out by finitely many
  affine inequalities.
* PL bumps on `ℝⁿ` in the sup norm: `farBump c s` (positive exactly on the open ball of radius
  `s` about `c`) and the **sector bump** `coneBump q ρ c s`, homogeneous of degree one about `q`
  up to radius `ρ`: positive at `q + t • u` (`‖u‖ = 1`, `0 < t < ρ`) exactly when `‖u - c‖ < s`.
  `pushMaxList` is the maximum of `0` and a list of functions.
* **`exists_capPush_functions`**: let `E` be compact in the level `ℓ = ℓ p`, `F` closed with
  `E ∩ F ⊆ {p}`, both conical at `p`. Then for every `ε > 0` and every direction `v` there are PL
  `g ≤ ε` and `φ` with `φ > 0` on `E \ {p}`, `φ ≤ 0` at `p`, `2 φ ≤ g` on `E`, and, at every
  point `x` of `F`, `φ ≤ 0` or `g ≤ |ℓ x - ℓ p|` (all evaluated at `pushProj ℓ v x`). Take
  `g = min ε' (κ ‖y - q‖)` and `φ = min (g / 2) ψ`, where `ψ` is a maximum of sector bumps covering
  the directions of `E` at `p` and of ball bumps covering `E` away from `p`. The directions of `E`
  and of `F` at `p` are disjoint compact sets, so they have a positive distance; a point of `F` in
  the thin wedge `|ℓ x - ℓ p| < g` has, after projection, almost its own direction, hence misses
  every bump.
* **`PetalCapCollarAt`** (the remaining local geometry, a named Prop): a collar `E'` of the cap on
  one side, and a polyhedral set `F ⊇ S \ E'` meeting the cap in `⊆ {p}`.
  **`petalCapPushAt_of_collarAt`** proves `PetalCapPushAt` from it.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### Conical sets -/

section Conical

variable {n : ℕ}

/-- `X` is **conical at `p` up to radius `ρ`**: for a point `y` of `X` closer than `ρ` to `p`,
every point of the ray from `p` through `y` closer than `ρ` to `p` lies in `X`. -/
def IsConicalAt (X : Set (Fin n → ℝ)) (p : Fin n → ℝ) (ρ : ℝ) : Prop :=
  ∀ y ∈ X, ‖y - p‖ < ρ → ∀ t : ℝ, 0 ≤ t → ‖t • (y - p)‖ < ρ → p + t • (y - p) ∈ X

theorem IsConicalAt.mono {X : Set (Fin n → ℝ)} {p : Fin n → ℝ} {ρ ρ' : ℝ}
    (h : IsConicalAt X p ρ) (hρ : ρ' ≤ ρ) : IsConicalAt X p ρ' :=
  fun y hy hyp t ht htp => h y hy (hyp.trans_le hρ) t ht (htp.trans_le hρ)

/-- **A polyhedral set is conical at each point.** -/
theorem IsPolyhedralSet.exists_isConicalAt {X : Set (Fin n → ℝ)} (hX : IsPolyhedralSet X)
    (p : Fin n → ℝ) : ∃ ρ > 0, IsConicalAt X p ρ := by
  obtain ⟨m, P, hP, rfl⟩ := hX
  choose k G hG using fun i => TauCeti.isConvexPolyhedron_iff.1 (hP i)
  -- the neighbourhood of `p` where the inactive inequalities stay strict
  have hW : ∀ᶠ z in nhds p, ∀ i, (p ∉ P i → z ∉ P i) ∧ ∀ j, G i j p < 0 → G i j z < 0 := by
    refine Filter.eventually_all.2 fun i => ?_
    refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun j => ?_)
    · by_cases hp : p ∈ P i
      · exact Filter.Eventually.of_forall fun _ h => absurd hp h
      · have hc : IsClosed (P i) := by
          rw [hG i, ofPred_forall]
          exact isClosed_iInter fun j => isClosed_le (G i j).continuous continuous_const
        filter_upwards [hc.isOpen_compl.mem_nhds hp] with z hz _ using hz
    · by_cases hj : G i j p < 0
      · filter_upwards [(G i j).continuous.continuousAt.eventually (gt_mem_nhds hj)] with z hz _
          using hz
      · exact Filter.Eventually.of_forall fun _ h => absurd h hj
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨ρ, hρ, fun y hy hyp t ht htp => ?_⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
  have hyW := hball (show y ∈ Metric.ball p ρ by rwa [Metric.mem_ball, dist_eq_norm])
  have hzW := hball (show p + t • (y - p) ∈ Metric.ball p ρ by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])
  have hpi : p ∈ P i := by
    by_contra hp
    exact (hyW i).1 hp hyi
  refine mem_iUnion.2 ⟨i, ?_⟩
  rw [hG i] at hpi hyi ⊢
  intro j
  by_cases hj : G i j p < 0
  · exact ((hzW i).2 j hj).le
  · have h0 : G i j p = 0 := le_antisymm (hpi j) (not_lt.1 hj)
    have hlin : G i j (p + t • (y - p)) = G i j p + t * (G i j y - G i j p) := by
      have h1 : p + t • (y - p) = AffineMap.lineMap p y t := by
        rw [AffineMap.lineMap_apply_module']; abel
      rw [h1, ← ContinuousAffineMap.coe_toAffineMap, AffineMap.apply_lineMap,
        AffineMap.lineMap_apply_ring']
      ring
    rw [hlin, h0]
    have := hyi j
    nlinarith

end Conical

/-! ### PL bumps in the sup norm -/

section Bump

variable {n : ℕ}

/-- The maximum of `0` and a list of functions. -/
noncomputable def pushMaxList {α : Type*} : List (α → ℝ) → α → ℝ
  | [] => fun _ => 0
  | f :: l => fun y => max (f y) (pushMaxList l y)

theorem pushMaxList_nonneg {α : Type*} (l : List (α → ℝ)) (y : α) : 0 ≤ pushMaxList l y := by
  induction l with
  | nil => exact le_rfl
  | cons f l ih => exact le_max_of_le_right ih

theorem le_pushMaxList {α : Type*} {l : List (α → ℝ)} {f : α → ℝ} (hf : f ∈ l) (y : α) :
    f y ≤ pushMaxList l y := by
  induction l with
  | nil => exact absurd hf List.not_mem_nil
  | cons g l ih =>
    rcases List.mem_cons.1 hf with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem pushMaxList_le {α : Type*} {l : List (α → ℝ)} {y : α} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ l, f y ≤ c) : pushMaxList l y ≤ c := by
  induction l with
  | nil => exact hc
  | cons g l ih =>
    exact max_le (h g List.mem_cons_self) (ih fun f hf => h f (List.mem_cons_of_mem g hf))

theorem isPLOn_pushMaxList {l : List ((Fin n → ℝ) → ℝ)} {s : Set (Fin n → ℝ)}
    (h : ∀ f ∈ l, TauCeti.IsPLOn f s) : TauCeti.IsPLOn (pushMaxList l) s := by
  induction l with
  | nil => exact isPLOn_const 0 s
  | cons g l ih =>
    exact (h g List.mem_cons_self).max (ih fun f hf => h f (List.mem_cons_of_mem g hf))

theorem isPLOn_sub_const (c : Fin n → ℝ) (s : Set (Fin n → ℝ)) :
    TauCeti.IsPLOn (fun y : Fin n → ℝ => y - c) s :=
  (TauCeti.isPLOn_continuousAffineMap
    (ContinuousAffineEquiv.constVAdd ℝ (Fin n → ℝ) (-c)).toContinuousAffineMap s).congr
      fun y _ => by
        change y - c = -c + y
        abel

theorem isPLOn_norm_sub_fin (c : Fin n → ℝ) (s : Set (Fin n → ℝ)) :
    TauCeti.IsPLOn (fun y : Fin n → ℝ => ‖y - c‖) s :=
  (isPLOn_norm_fin univ).comp (isPLOn_sub_const c s) fun _ _ => mem_univ _

/-- The **ball bump**: `max 0 (s - ‖y - c‖)`, positive exactly on the open ball `‖y - c‖ < s`. -/
noncomputable def farBump (c : Fin n → ℝ) (s : ℝ) (y : Fin n → ℝ) : ℝ := max 0 (s - ‖y - c‖)

theorem isPLOn_farBump (c : Fin n → ℝ) (s : ℝ) (t : Set (Fin n → ℝ)) :
    TauCeti.IsPLOn (farBump c s) t :=
  (isPLOn_const 0 t).max ((isPLOn_const s t).sub (isPLOn_norm_sub_fin c t))

theorem farBump_pos {c y : Fin n → ℝ} {s : ℝ} (h : ‖y - c‖ < s) : 0 < farBump c s y :=
  lt_max_of_lt_right (by linarith)

theorem farBump_eq_zero {c y : Fin n → ℝ} {s : ℝ} (h : s ≤ ‖y - c‖) : farBump c s y = 0 :=
  max_eq_left (by linarith)

/-- The **sector bump** about `q` up to radius `ρ`, of aperture `s` about the direction `c`:
`max 0 (min (ρ - ‖y - q‖) (s ‖y - q‖ - ‖(y - q) - ‖y - q‖ • c‖))`. -/
noncomputable def coneBump (q : Fin n → ℝ) (ρ : ℝ) (c : Fin n → ℝ) (s : ℝ) (y : Fin n → ℝ) : ℝ :=
  max 0 (min (ρ - ‖y - q‖) (s * ‖y - q‖ - ‖(y - q) - ‖y - q‖ • c‖))

theorem isPLOn_coneBump (q : Fin n → ℝ) (ρ : ℝ) (c : Fin n → ℝ) (s : ℝ) (t : Set (Fin n → ℝ)) :
    TauCeti.IsPLOn (coneBump q ρ c s) t := by
  have hN := isPLOn_norm_sub_fin q t
  have hw : TauCeti.IsPLOn (fun y : Fin n → ℝ => (y - q) - ‖y - q‖ • c) t :=
    (((isPLOn_sub_const q t).prodMk (hN.clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight c))).clm_comp
        (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _)).congr fun y _ => by simp
  exact (isPLOn_const 0 t).max (((isPLOn_const ρ t).sub hN).min
    ((hN.const_mul s).sub ((isPLOn_norm_fin univ).comp hw fun _ _ => mem_univ _)))

theorem coneBump_pos {q y c : Fin n → ℝ} {ρ s : ℝ} (hy : y ≠ q) (hρ : ‖y - q‖ < ρ)
    (hc : ‖‖y - q‖⁻¹ • (y - q) - c‖ < s) : 0 < coneBump q ρ c s y := by
  set N := ‖y - q‖
  have hN : 0 < N := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have he : (y - q) - N • c = N • (N⁻¹ • (y - q) - c) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  have hn : ‖(y - q) - N • c‖ = N * ‖N⁻¹ • (y - q) - c‖ := by
    rw [he, norm_smul, Real.norm_of_nonneg hN.le]
  refine lt_max_of_lt_right (lt_min (by linarith) ?_)
  rw [hn]
  nlinarith

theorem coneBump_le_zero {q y c : Fin n → ℝ} {ρ s : ℝ}
    (h : ρ ≤ ‖y - q‖ ∨ s * ‖y - q‖ ≤ ‖(y - q) - ‖y - q‖ • c‖) : coneBump q ρ c s y ≤ 0 := by
  refine max_le le_rfl ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

end Bump

/-! ### The thickness and the height -/

section Functions

variable {n : ℕ}

/-- Disjoint compact and closed sets have a positive distance. -/
theorem exists_pos_le_norm_sub {A B : Set (Fin n → ℝ)} (hA : IsCompact A) (hB : IsClosed B)
    (hAB : Disjoint A B) : ∃ d > 0, ∀ a ∈ A, ∀ b ∈ B, d ≤ ‖a - b‖ := by
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hA hB hAB
  refine ⟨r, hr, fun a ha b hb => ?_⟩
  have h1 := h a ha b hb
  rw [eDist_nnDist, ENNReal.coe_lt_coe] at h1
  rw [← dist_eq_norm]
  exact (NNReal.coe_lt_coe.2 h1).le

/-- The unit directions `u` with `p + ρ • u ∈ X`. -/
def conicalDirs (X : Set (Fin n → ℝ)) (p : Fin n → ℝ) (ρ : ℝ) : Set (Fin n → ℝ) :=
  {u | ‖u‖ = 1 ∧ p + ρ • u ∈ X}

theorem isCompact_conicalDirs {X : Set (Fin n → ℝ)} (hX : IsClosed X) (p : Fin n → ℝ) (ρ : ℝ) :
    IsCompact (conicalDirs X p ρ) := by
  have : conicalDirs X p ρ = Metric.sphere 0 1 ∩ (fun u => p + ρ • u) ⁻¹' X := by
    ext u
    simp [conicalDirs]
  rw [this]
  exact (isCompact_sphere 0 1).inter_right (hX.preimage (by fun_prop))

theorem mem_conicalDirs {X : Set (Fin n → ℝ)} {p y : Fin n → ℝ} {ρ ρ₀ : ℝ}
    (hX : IsConicalAt X p ρ₀) (hρ : 0 ≤ ρ) (hρ₀ : ρ < ρ₀) (hy : y ∈ X) (hyp : y ≠ p)
    (hyρ : ‖y - p‖ < ρ₀) : ‖y - p‖⁻¹ • (y - p) ∈ conicalDirs X p ρ := by
  have hN : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hyp)
  refine ⟨norm_smul_inv_norm (sub_ne_zero.2 hyp), ?_⟩
  rw [smul_smul]
  refine hX y hy hyρ _ (mul_nonneg hρ (inv_nonneg.2 hN.le)) ?_
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ (inv_nonneg.2 hN.le)), mul_assoc,
    inv_mul_cancel₀ hN.ne', mul_one]
  exact hρ₀

variable {ℓ : (Fin n → ℝ) →L[ℝ] ℝ} {v p : Fin n → ℝ}

theorem pushProj_sub_pushProj (x y : Fin n → ℝ) :
    pushProj ℓ v x - pushProj ℓ v y = (x - y) - (ℓ x - ℓ y) • v := by
  simp only [pushProj, sub_smul]
  abel

/-- **The thickness and the height of a cone push.** Let `E` be compact in the level `ℓ = ℓ p`,
`F` closed with `E ∩ F ⊆ {p}`, and both conical at `p`. For every `ε > 0` and every `v` there are
PL functions `g ≤ ε` and `φ` with `φ > 0` on `E \ {p}`, `φ ≤ 0` at `p`, `2 φ ≤ g` on `E`, and at
every point `x` of `F` either `φ ≤ 0` or `g ≤ |ℓ x - ℓ p|`, all evaluated at `pushProj ℓ v x`. -/
theorem exists_capPush_functions {E F : Set (Fin n → ℝ)} {ρ₀ ε : ℝ} (hE : IsCompact E)
    (hF : IsClosed F) (hEl : E ⊆ {x | ℓ x = ℓ p}) (hEF : E ∩ F ⊆ {p}) (hρ₀ : 0 < ρ₀)
    (hEc : IsConicalAt E p ρ₀) (hFc : IsConicalAt F p ρ₀) (hε : 0 < ε) :
    ∃ g φ : (Fin n → ℝ) → ℝ, TauCeti.IsPLOn g univ ∧ TauCeti.IsPLOn φ univ ∧
      (∀ y, g y ≤ ε) ∧ (∀ x ∈ E, x ≠ p → 0 < φ (pushProj ℓ v x)) ∧
      φ (pushProj ℓ v p) ≤ 0 ∧ (∀ x ∈ E, 2 * φ (pushProj ℓ v x) ≤ g (pushProj ℓ v x)) ∧
      ∀ x ∈ F, φ (pushProj ℓ v x) ≤ 0 ∨ g (pushProj ℓ v x) ≤ |ℓ x - ℓ p| := by
  classical
  set ρ := ρ₀ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρρ₀ : ρ < ρ₀ := by linarith
  -- the directions of `E` and of `F` at `p` are a positive distance apart
  obtain ⟨d, hd, hdUF⟩ := exists_pos_le_norm_sub (isCompact_conicalDirs hE.isClosed p ρ)
    (isCompact_conicalDirs hF p ρ).isClosed (by
      refine Set.disjoint_left.2 fun u hu hu' => ?_
      have h := hEF ⟨hu.2, hu'.2⟩
      rw [mem_singleton_iff, add_eq_left, smul_eq_zero] at h
      rcases h with h | h
      · exact hρ.ne' h
      · exact one_ne_zero (hu.1 ▸ norm_eq_zero.2 h))
  -- the part of `E` away from `p` is a positive distance from `F`
  set Efar := E ∩ {z | ρ / 2 ≤ ‖z - p‖}
  have hEfar : IsCompact Efar :=
    hE.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨d', hd', hd'F⟩ := exists_pos_le_norm_sub hEfar hF (by
    refine Set.disjoint_left.2 fun z hz hzF => ?_
    have h := hEF ⟨hz.1, hzF⟩
    rw [mem_singleton_iff] at h
    have : ρ / 2 ≤ ‖z - p‖ := hz.2
    rw [h, sub_self, norm_zero] at this
    linarith)
  obtain ⟨tE, htE, htEf, hcovE⟩ :=
    (isCompact_conicalDirs hE.isClosed p ρ).finite_cover_balls (show 0 < d / 2 by positivity)
  obtain ⟨tF, htF, htFf, hcovF⟩ := hEfar.finite_cover_balls (show 0 < d' / 2 by positivity)
  -- the constants
  set V := ‖v‖ + 1 with hV
  have hV0 : 0 < V := by positivity
  have hvV : ‖v‖ < V := by linarith
  set η := min (1 / 2) (d / 4) with hη
  have hη0 : 0 < η := by positivity
  set κ := η / V with hκ
  have hκ0 : 0 < κ := by positivity
  have hκv : κ * ‖v‖ ≤ η := by
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ hV0]
    exact mul_le_mul_of_nonneg_left hvV.le hη0.le
  set ε' := min ε (d' / (2 * V)) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hε'v : ε' * ‖v‖ ≤ d' / 2 := by
    have h1 : ε' ≤ d' / (2 * V) := min_le_right _ _
    calc ε' * ‖v‖ ≤ d' / (2 * V) * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ d' / (2 * V) * V := mul_le_mul_of_nonneg_left hvV.le (by positivity)
      _ = d' / 2 := by field_simp
  set q := pushProj ℓ v p
  -- the functions
  set g : (Fin n → ℝ) → ℝ := fun y => min ε' (κ * ‖y - q‖) with hg
  set lst : List ((Fin n → ℝ) → ℝ) :=
    htFf.toFinset.toList.map (fun c => farBump (pushProj ℓ v c) (d' / 2)) ++
      htEf.toFinset.toList.map (fun c => coneBump q ρ c (d / 2)) with hlst
  set ψ := pushMaxList lst
  set φ : (Fin n → ℝ) → ℝ := fun y => min (g y / 2) (ψ y) with hφ
  have hgPL : TauCeti.IsPLOn g univ :=
    (isPLOn_const ε' univ).min ((isPLOn_norm_sub_fin q univ).const_mul κ)
  have hψPL : TauCeti.IsPLOn ψ univ := by
    refine isPLOn_pushMaxList fun f hf => ?_
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
      exact isPLOn_farBump _ _ _
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
      exact isPLOn_coneBump _ _ _ _ _
  have hmemF : ∀ c ∈ tF, farBump (pushProj ℓ v c) (d' / 2) ∈ lst := fun c hc =>
    List.mem_append_left _ (List.mem_map.2 ⟨c, Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 hc),
      rfl⟩)
  have hmemE : ∀ c ∈ tE, coneBump q ρ c (d / 2) ∈ lst := fun c hc =>
    List.mem_append_right _ (List.mem_map.2 ⟨c, Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 hc),
      rfl⟩)
  have hsubE : ∀ x ∈ E, pushProj ℓ v x - q = x - p := fun x hx => by
    rw [pushProj_sub_pushProj, show ℓ x = ℓ p from hEl hx, sub_self, zero_smul, sub_zero]
  refine ⟨g, φ, hgPL, ((hgPL.const_mul (1 / 2)).congr fun y _ => by ring).min hψPL,
    fun y => (min_le_left _ _).trans (min_le_left _ _), fun x hx hxp => ?_, ?_, fun x _ => ?_, fun x hx => ?_⟩
  · -- positivity on `E \ {p}`
    set y := pushProj ℓ v x
    have hyq : y - q = x - p := hsubE x hx
    have hN : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
    have hg0 : 0 < g y := lt_min hε'0 (by rw [hyq]; positivity)
    refine lt_min (by linarith) ?_
    by_cases hfar : ρ / 2 ≤ ‖x - p‖
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcovF ⟨hx, hfar⟩)
      have hcE : c ∈ E := (htF hc).1
      have hbump : 0 < farBump (pushProj ℓ v c) (d' / 2) y := by
        refine farBump_pos ?_
        rw [pushProj_sub_pushProj, show ℓ x = ℓ c by rw [hEl hx, hEl hcE], sub_self,
          zero_smul, sub_zero, ← dist_eq_norm]
        exact hxc
      exact hbump.trans_le (le_pushMaxList (hmemF c hc) y)
    · push Not at hfar
      have hu := mem_conicalDirs hEc hρ.le hρρ₀ hx hxp (by linarith)
      obtain ⟨c, hc, huc⟩ := mem_iUnion₂.1 (hcovE hu)
      have hyq' : y ≠ q := fun h => hxp (sub_eq_zero.1 (hyq ▸ sub_eq_zero.2 h))
      have hbump : 0 < coneBump q ρ c (d / 2) y := by
        refine coneBump_pos hyq' (by rw [hyq]; linarith) ?_
        rw [hyq, ← dist_eq_norm]
        exact huc
      exact hbump.trans_le (le_pushMaxList (hmemE c hc) y)
  · -- at the vertex
    have : g q = 0 := by
      simp only [hg, sub_self, norm_zero, mul_zero]
      exact min_eq_right hε'0.le
    exact (min_le_left _ _).trans (by rw [this]; norm_num)
  · -- half
    have := min_le_left (g (pushProj ℓ v x) / 2) (ψ (pushProj ℓ v x))
    simp only [hφ]
    linarith
  · -- the points of `F`
    set y := pushProj ℓ v x
    set h := ℓ x - ℓ p
    by_cases hgy : g y ≤ |h|
    · exact Or.inr hgy
    left
    push Not at hgy
    have hhε : |h| < ε' := hgy.trans_le (min_le_left _ _)
    have hhκ : |h| < κ * ‖y - q‖ := hgy.trans_le (min_le_right _ _)
    have hyq : y - q = (x - p) - h • v := pushProj_sub_pushProj x p
    refine (min_le_right _ _).trans (pushMaxList_le le_rfl fun f hf => ?_)
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      have hc' : c ∈ tF := (Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hc)
      have hcE := htF hc'
      refine (farBump_eq_zero ?_).le
      have hxc : d' ≤ ‖c - x‖ := hd'F c hcE x hx
      have hyc : y - pushProj ℓ v c = (x - c) - h • v := by
        rw [pushProj_sub_pushProj, show ℓ c = ℓ p from hEl hcE.1]
      rw [hyc]
      have h1 : ‖h • v‖ ≤ d' / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right hhε.le (norm_nonneg _)).trans hε'v
      have h2 := norm_sub_norm_le (x - c) (h • v)
      rw [norm_sub_rev] at hxc
      linarith [norm_sub_rev (x - c) (h • v)]
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      have hc' : c ∈ tE := (Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hc)
      have hcU := htE hc'
      refine coneBump_le_zero ?_
      set w := y - q
      set N := ‖w‖
      by_cases hNρ : ρ ≤ N
      · exact Or.inl hNρ
      right
      push Not at hNρ
      have hhv : ‖h • v‖ ≤ η * N := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |h| * ‖v‖ ≤ κ * N * ‖v‖ := mul_le_mul_of_nonneg_right hhκ.le (norm_nonneg _)
          _ = κ * ‖v‖ * N := by ring
          _ ≤ η * N := mul_le_mul_of_nonneg_right hκv (norm_nonneg _)
      have hzw : x - p = w + h • v := by rw [hyq]; abel
      by_cases hN0 : N = 0
      · rw [hN0, mul_zero]; exact norm_nonneg _
      have hN : 0 < N := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hN0)
      have hη2 : η ≤ 1 / 2 := min_le_left _ _
      have hηd : η ≤ d / 4 := min_le_right _ _
      have hz1 : ‖x - p‖ ≤ N + η * N := by
        rw [hzw]; exact (norm_add_le _ _).trans (by linarith)
      have hz2 : N - η * N ≤ ‖x - p‖ := by
        rw [hzw]
        have := norm_sub_norm_le w (-(h • v))
        rw [sub_neg_eq_add, norm_neg] at this
        linarith
      have hzpos : 0 < ‖x - p‖ := by nlinarith
      have hxp : x ≠ p := fun h' => by rw [h', sub_self, norm_zero] at hzpos; exact lt_irrefl _ hzpos
      have hxρ : ‖x - p‖ < ρ₀ := by
        have : N + η * N < ρ₀ := by nlinarith
        linarith
      set u := ‖x - p‖⁻¹ • (x - p)
      have huF : u ∈ conicalDirs F p ρ := mem_conicalDirs hFc hρ.le hρρ₀ hx hxp hxρ
      have hcu : d ≤ ‖c - u‖ := hdUF c hcU u huF
      have hu1 : ‖u‖ = 1 := huF.1
      -- `w` is close to `N • u`
      have hwu : ‖w - N • u‖ ≤ 2 * (η * N) := by
        have hzu : ‖x - p‖ • u = x - p := by
          rw [smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]
        have e : w - N • u = -(h • v) + (‖x - p‖ - N) • u := by
          rw [sub_smul ‖x - p‖ N u, hzu, hzw]; abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul (‖x - p‖ - N) u, hu1, mul_one, Real.norm_eq_abs]
        have : |‖x - p‖ - N| ≤ η * N := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      have hmain : N * d ≤ ‖w - N • c‖ + ‖w - N • u‖ := by
        have e : N • (u - c) = (w - N • c) - (w - N • u) := by rw [smul_sub]; abel
        have h1 : ‖N • (u - c)‖ = N * ‖c - u‖ := by
          rw [norm_smul, Real.norm_of_nonneg hN.le, norm_sub_rev]
        have h2 := norm_sub_le (w - N • c) (w - N • u)
        rw [← e, h1] at h2
        nlinarith
      nlinarith

end Functions

/-! ### The collar step -/

section Collar

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **A collar of every flat cap at the level of `p`** (the remaining local geometry of the cone
push, without the functions). In a relaxed thin piece with level data, every cap `E` lying in the
level of `p` has, for every `ε > 0` and on one side of the level (for `ℓ' = ℓ` or `ℓ' = -ℓ`), a PL
disk `E' ⊇ E` of `S` in `{ℓ' p ≤ ℓ' < ℓ' p + ε}` meeting the level only in `E`, and a polyhedral
set `F ⊇ S \ E'` meeting `E` in at most `p`. Away from `p`, `E'` is a neighbourhood of the rim of
`E` in `S`; near `p` it is the cone over the arc of `E` and the two adjacent arcs of the link, so
the other sheets of `S` through `p` stay in `F`. -/
def PetalCapCollarAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → ∀ ε > 0,
      ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
        ∃ E' F : Set (Fin 3 → ℝ), Nonempty (PLHomeo E' (closedDisk 2)) ∧ E ⊆ E' ∧ E' ⊆ S ∧
          E' ∩ {x | ℓ' x = ℓ' p} ⊆ E ∧ E' ⊆ {x | ℓ' p ≤ ℓ' x ∧ ℓ' x < ℓ' p + ε} ∧
          IsPolyhedralSet F ∧ S \ E' ⊆ F ∧ E ∩ F ⊆ {p}

/-- A nonzero functional takes the value `1`. -/
theorem exists_apply_eq_one {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) : ∃ v, ℓ v = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  exact ⟨(ℓ w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩

/-- **The collar step gives the push step**: the thickness and the height are built by
`exists_capPush_functions`. -/
theorem petalCapPushAt_of_collarAt (hℓ : ℓ ≠ 0) (h : PetalCapCollarAt K₀ ℓ p δ) :
    PetalCapPushAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD E hE hEl ε hε
  obtain ⟨ℓ', hℓ', E', F, hE', hEE', hE'S, hE'l, hE'slab, hFp, hSF, hEF⟩ :=
    h H a b c d S 𝓔 L P hI hD E hE hEl ε hε
  have hℓ'0 : ℓ' ≠ 0 := by
    rcases hℓ' with rfl | rfl
    · exact hℓ
    · exact neg_ne_zero.2 hℓ
  obtain ⟨v, hv⟩ := exists_apply_eq_one hℓ'0
  have hEl' : E ⊆ {x | ℓ' x = ℓ' p} := fun x hx => by
    have : ℓ x = ℓ p := hEl hx
    rcases hℓ' with rfl | rfl
    · exact this
    · change -ℓ x = -ℓ p
      rw [this]
  obtain ⟨Ψ⟩ := hI.caps.disk E hE
  obtain ⟨hEpoly, hEc⟩ :=
    Ψ.symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
      (isCompact_closedDisk 2)
  obtain ⟨ρ₁, hρ₁, hEcon⟩ := hEpoly.exists_isConicalAt p
  obtain ⟨ρ₂, hρ₂, hFcon⟩ := hFp.exists_isConicalAt p
  obtain ⟨g, φ, hg, hφ, hgε, hpos, hat, hhalf, hfix⟩ :=
    exists_capPush_functions (ℓ := ℓ') (v := v) hEc hFp.isClosed hEl' hEF (lt_min hρ₁ hρ₂)
      (hEcon.mono (min_le_left _ _)) (hFcon.mono (min_le_right _ _)) hε
  exact ⟨ℓ', hℓ', v, E', g, φ, hv, hg, hφ, hE',
    { subset_collar := hEE'
      collar_subset := hE'S
      level := hEl'
      collar_level := hE'l
      collar_ge := fun x hx => (hE'slab hx).1
      collar_lt := fun x hx => (hE'slab hx).2
      le_eps := hgε
      pos := hpos
      at_vertex := hat
      half := hhalf
      fix := fun x hx hx' => hfix x (hSF ⟨hx, hx'⟩) }⟩

end Collar

end FCT.Geometry
