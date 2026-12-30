module

public import FCT.Alexander.PetalWalled

/-!
# Entry into the walled induction: generic flat box charts and planar disks

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), the entry step of
the walled induction (`FCT.Alexander.PetalWalled`) for the nested petals at a saddle vertex `p`.

* **Generic flat box charts** (`IsGenericFlatBoxChart`, **`exists_isGenericFlatBoxChart`**): a
  flat box chart (`IsFlatBoxChart`) in which every point of the star of `p` on the two diagonal
  planes `|e x 1 - e p 1| = |e x 2 - e p 2|` is steeper than the diagonal. So no point of the star
  lies on a vertical edge of a box `e ⁻¹' closedBall (e p) ρ`
  (`IsGenericFlatBoxChart.lt_of_corner`), and the rays of the star in the level of `p` meet the
  boxes off the four corners of the square (`IsGenericFlatBoxChart.abs_ne_of_level`). Such charts
  exist for a finite complex of dimension at most two (`σ.card ≤ 3`), a nonzero height and no
  neighbour of `p` at the height of `p`: shear the square of a flat box chart off the finitely many
  directions of the rays of the star in the level of `p`, then shrink it (compactness of the
  opposite faces).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Generic flat box charts -/

section GenericChart

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ}

/-- A **generic flat box chart** at `p`: a flat box chart in which every point `x ≠ p` of the star
of `p` on one of the two diagonal planes `|e x 1 - e p 1| = |e x 2 - e p 2|` is steeper than the
diagonal. So the star meets no vertical edge of a box `e ⁻¹' closedBall (e p) ρ`, and its rays in
the level of `p` meet the boxes off the corners of the square. -/
structure IsGenericFlatBoxChart (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) : Prop
    extends IsFlatBoxChart K₀ ℓ p e where
  diag : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), x ≠ p →
    |e x 1 - e p 1| = |e x 2 - e p 2| → |e x 1 - e p 1| < |ℓ x - ℓ p|

/-- **No point of the star lies on a vertical edge of a box** of a generic flat box chart: a
point of the star at horizontal distance `ρ > 0` in both directions is higher or lower than `ρ`. -/
theorem IsGenericFlatBoxChart.lt_of_corner {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : IsGenericFlatBoxChart K₀ ℓ p e) {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K₀.faces)
    (hpσ : p ∈ σ) {x : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) {ρ : ℝ}
    (hρ : 0 < ρ) (h₁ : |e x 1 - e p 1| = ρ) (h₂ : |e x 2 - e p 2| = ρ) : ρ < |ℓ x - ℓ p| := by
  have hxp : x ≠ p := by
    rintro rfl
    rw [sub_self, abs_zero] at h₁
    exact hρ.ne h₁
  have := he.diag σ hσ hpσ x hx hxp (h₁.trans h₂.symm)
  rwa [h₁] at this

/-- **The rays of the star in the level of `p` avoid the diagonals** of a generic flat box chart,
so they meet the boxes off the corners of the square. -/
theorem IsGenericFlatBoxChart.abs_ne_of_level {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : IsGenericFlatBoxChart K₀ ℓ p e) {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K₀.faces)
    (hpσ : p ∈ σ) {x : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) (hxp : x ≠ p)
    (hxl : ℓ x = ℓ p) : |e x 1 - e p 1| ≠ |e x 2 - e p 2| := fun h => by
  have := he.diag σ hσ hpσ x hx hxp h
  rw [hxl, sub_self, abs_zero] at this
  exact (abs_nonneg _).not_gt this

/-- In the convex hull of at most two points off the level `r`, at most one point lies on the
level. -/
theorem subsingleton_convexHull_inter_level {s : Finset (Fin 3 → ℝ)} (hs : s.card ≤ 2) {r : ℝ}
    (hne : ∀ v ∈ s, ℓ v ≠ r) :
    {y | y ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)) ∧ ℓ y = r}.Subsingleton := by
  classical
  interval_cases h : s.card
  · rw [Finset.card_eq_zero] at h
    subst h
    rintro y ⟨hy, -⟩
    simp at hy
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    rintro y ⟨hy, hyr⟩
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hy
    subst hy
    exact absurd hyr (hne _ (Finset.mem_singleton_self _))
  · obtain ⟨v, u, -, rfl⟩ := Finset.card_eq_two.1 h
    have hv := hne v (by simp)
    have hu := hne u (by simp)
    rw [Finset.coe_pair, convexHull_pair]
    rintro y ⟨⟨a, b, ha, hb, hab, rfl⟩, hyr⟩ y' ⟨⟨a', b', ha', hb', hab', rfl⟩, hyr'⟩
    simp only [map_add, map_smul, smul_eq_mul] at hyr hyr'
    have hb₁ : b = 1 - a := by linarith
    have hb₁' : b' = 1 - a' := by linarith
    subst hb₁ hb₁'
    have hvu : ℓ v ≠ ℓ u := fun h => hv (by rw [← hyr, h]; ring)
    have : (a - a') * (ℓ v - ℓ u) = 0 := by linarith
    have haa : a = a' := by
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd (sub_eq_zero.1 h) hvu
    rw [haa]

/-- The shear-and-shrink map `y ↦ (y₀, τ (y₁ + c y₂), τ y₂)`. -/
noncomputable def shearShrink (c τ : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi ![LinearMap.proj 0, τ • (LinearMap.proj 1 + c • LinearMap.proj 2),
    τ • LinearMap.proj 2]

theorem shearShrink_apply_zero (c τ : ℝ) (y : Fin 3 → ℝ) : shearShrink c τ y 0 = y 0 := by
  simp [shearShrink]

theorem shearShrink_apply_one (c τ : ℝ) (y : Fin 3 → ℝ) :
    shearShrink c τ y 1 = τ * (y 1 + c * y 2) := by
  simp [shearShrink, mul_add]

theorem shearShrink_apply_two (c τ : ℝ) (y : Fin 3 → ℝ) : shearShrink c τ y 2 = τ * y 2 := by
  simp [shearShrink]

theorem shearShrink_injective (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (shearShrink c τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h0 := shearShrink_apply_zero c τ y
  have h1 := shearShrink_apply_one c τ y
  have h2 := shearShrink_apply_two c τ y
  rw [hy] at h0 h1 h2
  simp only [Pi.zero_apply] at h0 h1 h2
  have hy2 : y 2 = 0 := (mul_eq_zero.1 h2.symm).resolve_left hτ
  have hy1 : y 1 = 0 := by
    have := (mul_eq_zero.1 h1.symm).resolve_left hτ
    rw [hy2, mul_zero, add_zero] at this
    exact this
  funext i
  fin_cases i
  · exact h0.symm
  · exact hy1
  · exact hy2

/-- **Generic flat box charts exist** for a finite complex of dimension at most two, a nonzero
height under which no neighbour of `p` has the height of `p`: shear the square of a flat box chart
so that the finitely many rays of the star in the level of `p` avoid the diagonals, then shrink
it until the star is steep on the diagonal planes (by compactness of the faces opposite to `p`). -/
theorem exists_isGenericFlatBoxChart (hKf : K₀.faces.Finite) (hℓ : ℓ ≠ 0)
    (hne : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v ≠ ℓ p)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) :
    ∃ e, IsGenericFlatBoxChart K₀ ℓ p e := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_isFlatBoxChart hKf hℓ hne
  -- the horizontal and vertical differences in the chart `e₀`
  set d : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i y => e₀ y i - e₀ p i with hd
  have hd0 : ∀ y, d 0 y = ℓ y - ℓ p := fun y => by rw [hd]; simp only [he₀.height]
  -- the faces at `p`, and their faces opposite to `p`
  set F : Set (Finset (Fin 3 → ℝ)) := {σ | σ ∈ K₀.faces ∧ p ∈ σ} with hF
  have hFf : F.Finite := hKf.subset fun σ hσ => hσ.1
  have hpnot : ∀ σ ∈ F, p ∉ convexHull ℝ ((σ.erase p : Finset _) : Set (Fin 3 → ℝ)) := by
    rintro σ ⟨hσ, hpσ⟩ hp
    by_cases hs : (σ.erase p).Nonempty
    · have hsf : σ.erase p ∈ K₀.faces := K₀.down_closed hσ (Finset.erase_subset _ _) hs
      have hpf : ({p} : Finset _) ∈ K₀.faces :=
        K₀.down_closed hσ (Finset.singleton_subset_iff.2 hpσ) (Finset.singleton_nonempty p)
      have := K₀.inter_subset_convexHull hpf hsf
        ⟨by rw [Finset.coe_singleton]; exact subset_convexHull ℝ _ rfl, hp⟩
      rw [Finset.coe_singleton, singleton_inter_eq_empty.2 (by simp), convexHull_empty] at this
      exact this
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.coe_empty, convexHull_empty] at hp
      exact hp
  -- the crossing points: points of the opposite faces in the level of `p`
  set Y : Set (Fin 3 → ℝ) :=
    ⋃ σ ∈ F, {y | y ∈ convexHull ℝ ((σ.erase p : Finset _) : Set (Fin 3 → ℝ)) ∧ ℓ y = ℓ p}
    with hY
  have hYf : Y.Finite := by
    refine hFf.biUnion fun σ hσ => (subsingleton_convexHull_inter_level ?_ ?_).finite
    · have := Finset.card_erase_of_mem hσ.2 (s := σ)
      have := hdim σ hσ.1
      omega
    · intro v hv
      exact hne σ hσ.1 hσ.2 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  have hYp : ∀ y ∈ Y, y ≠ p := by
    intro y hy hyp
    obtain ⟨σ, hσ, hyσ, -⟩ := mem_iUnion₂.1 hy
    exact hpnot σ hσ (hyp ▸ hyσ)
  -- choose the shear `c` off the finitely many bad values
  set bad : Set ℝ := (fun q : (Fin 3 → ℝ) × ℝ => (q.2 * d 2 q.1 - d 1 q.1) / d 2 q.1) ''
    (Y ×ˢ {1, -1}) with hbad
  have hbadf : bad.Finite := (hYf.prod (toFinite _)).image _
  obtain ⟨c, hc⟩ := hbadf.exists_notMem
  have hcY : ∀ y ∈ Y, |d 1 y + c * d 2 y| ≠ |d 2 y| := by
    intro y hy h
    by_cases h2 : d 2 y = 0
    · rw [h2, mul_zero, add_zero, abs_zero, abs_eq_zero] at h
      refine hYp y hy (e₀.injective (funext fun i => ?_))
      obtain ⟨-, -, -, hyl⟩ := mem_iUnion₂.1 hy
      fin_cases i
      · change e₀ y 0 = e₀ p 0
        rw [he₀.height, he₀.height, hyl]
      · exact sub_eq_zero.1 h
      · exact sub_eq_zero.1 h2
    · refine hc ⟨(y, if d 1 y + c * d 2 y = d 2 y then 1 else -1), ⟨hy, ?_⟩, ?_⟩
      · split_ifs <;> simp
      · rcases abs_eq_abs.1 h with h' | h'
        · simp only [h', ↓reduceIte]
          field_simp
          linarith
        · by_cases h'' : d 1 y + c * d 2 y = d 2 y
          · simp only [h'', ↓reduceIte]
            field_simp
            linarith
          · simp only [h'', ↓reduceIte]
            field_simp
            linarith
  -- on the diagonal planes the opposite faces are off the level of `p`
  have hK : ∀ σ ∈ F, ∀ᶠ τ in 𝓝 (0 : ℝ),
      ∀ y ∈ convexHull ℝ ((σ.erase p : Finset _) : Set (Fin 3 → ℝ)) ∩
        {y | |d 1 y + c * d 2 y| = |d 2 y|}, τ * |d 1 y + c * d 2 y| < |d 0 y| := by
    intro σ hσ
    have hcont : ∀ i, Continuous (d i) := fun i =>
      ((continuous_apply i).comp e₀.continuous).sub continuous_const
    refine IsCompact.eventually_forall_of_forall_eventually ?_ fun y hy => ?_
    · exact ((Finset.finite_toSet _).isCompact_convexHull ℝ).inter_right
        (isClosed_eq ((hcont 1).add (continuous_const.mul (hcont 2))).abs (hcont 2).abs)
    · have hy0 : 0 < |d 0 y| := by
        refine abs_pos.2 fun h0 => ?_
        rw [hd0, sub_eq_zero] at h0
        exact hcY y (mem_iUnion₂.2 ⟨σ, hσ, hy.1, h0⟩) hy.2
      refine ContinuousAt.eventually_lt ?_ ?_ (by simpa using hy0)
      · have h1 : Continuous fun y => |d 1 y + c * d 2 y| :=
          ((hcont 1).add (continuous_const.mul (hcont 2))).abs
        exact (continuous_fst.mul (h1.comp continuous_snd)).continuousAt
      · exact ((hcont 0).abs.comp continuous_snd).continuousAt
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ * (1 + |c|) < 1 ∧ ∀ σ ∈ F,
      ∀ y ∈ convexHull ℝ ((σ.erase p : Finset _) : Set (Fin 3 → ℝ)) ∩
        {y | |d 1 y + c * d 2 y| = |d 2 y|}, τ * |d 1 y + c * d 2 y| < |d 0 y| := by
    have h0 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := eventually_mem_nhdsWithin
    refine h0.and (Eventually.and ?_ (nhdsWithin_le_nhds (hFf.eventually_all.2 hK)))
    exact nhdsWithin_le_nhds
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  obtain ⟨τ, hτ0, hτc, hτK⟩ := hev.exists
  -- the chart
  set A : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    ((LinearEquiv.ofInjectiveEndo _
      (shearShrink_injective c hτ0.ne')).toContinuousLinearEquiv).toContinuousAffineEquiv with hA
  set e := e₀.trans A with he
  have heq : ∀ x, e x = shearShrink c τ (e₀ x) := fun x => rfl
  have he1 : ∀ x, e x 1 - e p 1 = τ * (d 1 x + c * d 2 x) := fun x => by
    rw [heq, heq, shearShrink_apply_one, shearShrink_apply_one, hd]
    ring
  have he2 : ∀ x, e x 2 - e p 2 = τ * d 2 x := fun x => by
    rw [heq, heq, shearShrink_apply_two, shearShrink_apply_two, hd]
    ring
  have hc1 : 0 ≤ |c| := abs_nonneg c
  refine ⟨e, ⟨fun x => by rw [heq, shearShrink_apply_zero, he₀.height], ?_⟩, ?_⟩
  · intro σ hσ hpσ v hv hvp i hi
    have h1 : |d 1 v| < |ℓ v - ℓ p| := he₀.steep σ hσ hpσ v hv hvp 1 (by decide)
    have h2 : |d 2 v| < |ℓ v - ℓ p| := he₀.steep σ hσ hpσ v hv hvp 2 (by decide)
    have hpos : 0 < |ℓ v - ℓ p| := (abs_nonneg _).trans_lt h1
    fin_cases i
    · exact absurd rfl hi
    · change |e v 1 - e p 1| < _
      rw [he1, abs_mul, abs_of_pos hτ0]
      have : |d 1 v + c * d 2 v| ≤ |d 1 v| + |c| * |d 2 v| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
      calc τ * |d 1 v + c * d 2 v| ≤ τ * (|d 1 v| + |c| * |d 2 v|) :=
            mul_le_mul_of_nonneg_left this hτ0.le
        _ ≤ τ * ((1 + |c|) * |ℓ v - ℓ p|) := by
            refine mul_le_mul_of_nonneg_left ?_ hτ0.le
            nlinarith [mul_le_mul_of_nonneg_left h2.le hc1]
        _ = (τ * (1 + |c|)) * |ℓ v - ℓ p| := by ring
        _ < |ℓ v - ℓ p| := mul_lt_of_lt_one_left hpos hτc
    · change |e v 2 - e p 2| < _
      rw [he2, abs_mul, abs_of_pos hτ0]
      have hτ1 : τ ≤ 1 := by nlinarith
      calc τ * |d 2 v| ≤ 1 * |d 2 v| := mul_le_mul_of_nonneg_right hτ1 (abs_nonneg _)
        _ < |ℓ v - ℓ p| := by rw [one_mul]; exact h2
  · intro σ hσ hpσ x hx hxp hdiag
    rw [he1, he2, abs_mul, abs_mul, abs_of_pos hτ0] at hdiag
    have hdiag' : |d 1 x + c * d 2 x| = |d 2 x| := mul_left_cancel₀ hτ0.ne' hdiag
    rw [he1, abs_mul, abs_of_pos hτ0, ← hd0]
    -- write `x` on a segment from `p` to the opposite face
    have hs : (σ.erase p).Nonempty := by
      by_contra hs
      rw [Finset.not_nonempty_iff_eq_empty] at hs
      have hσp : σ = {p} := by
        rw [← Finset.insert_erase hpσ, hs]
        rfl
      rw [hσp, Finset.coe_singleton, convexHull_singleton] at hx
      exact hxp hx
    rw [← Finset.insert_erase hpσ, Finset.coe_insert,
      convexHull_insert (Finset.coe_nonempty.2 hs)] at hx
    obtain ⟨q, hq, y, hy, hxy⟩ := mem_convexJoin.1 hx
    rw [mem_singleton_iff] at hq
    rw [hq] at hxy
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxy
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [add_zero] at hab
      rw [hab, one_smul, zero_smul, add_zero] at hxp
      exact hxp rfl
    have hcomb : ∀ i, d i (a • p + b • y) = b * d i y := fun i => by
      have h := Convex.combo_affine_apply (f := e₀.toAffineEquiv.toAffineMap) (x := p) (y := y)
        hab
      have h' : e₀ (a • p + b • y) = a • e₀ p + b • e₀ y := h
      rw [hd]
      simp only
      rw [h']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : a = 1 - b := by linarith
      rw [this]
      ring
    rw [hcomb, hcomb] at hdiag'
    rw [hcomb, hcomb, hcomb]
    have hbpos : 0 < b := lt_of_le_of_ne hb hb0.symm
    have hdy : |d 1 y + c * d 2 y| = |d 2 y| := by
      rw [← mul_assoc, mul_comm c b, mul_assoc, ← mul_add, abs_mul, abs_mul,
        abs_of_pos hbpos] at hdiag'
      exact mul_left_cancel₀ hbpos.ne' hdiag'
    have := hτK σ ⟨hσ, hpσ⟩ y ⟨hy, hdy⟩
    rw [← mul_assoc, mul_comm c b, mul_assoc, ← mul_add, abs_mul, abs_mul, abs_of_pos hbpos]
    nlinarith

end GenericChart

end FCT.Geometry
