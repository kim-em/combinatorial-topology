module

public import FCT.Geometry.StarTransport
public import FCT.Geometry.Desuspension

/-!
# Flatness along a dual cell is flatness at its vertex

Let `z` be a vertex of a finite order complex whose upper link `spanned (Ioi z)` is a PL
`(d-1)`-sphere, and let `A` agree on the open star of `z` with the cells of a set `K ∋ z` that is
upward closed below `z`.  If `A` is locally flat at one point of the dual cell of `z`, it is
locally flat at `vertex z` (`locallyFlatAt_vertex_of_mem_dualCell`), hence at every point of the
dual cell, and the lower link pair of `z` is standard (`links_of_locallyFlatAt_mem_dualCell`).

The open star is read on its upper cone coordinate `v` and its lower part `u`
(`relHomeo`, `FCT.Geometry.StarTransport`), as the set of pairs with `‖v‖ + Σ u < 1`; the dual cell
is `u = 0`.  For `‖v₀‖ < 1` the PL **push map** (`pushFwd`) moves the fibre over each `u`, the
open ball of radius `ρ = 1 - Σ u`, onto itself, keeping `u`, and sends `(v₀, 0)` to `(0, 0)`:
with `y = v - ρ v₀` it is `v ↦ y + g(y) v₀`, where `g` is the gauge of the ball `B(1) - v₀`
(`pushGauge`, a maximum of linear forms), and its inverse is `v' ↦ v' + (ρ - ‖v'‖) v₀`
(`pushInv`).  The identities behind this are `‖y + g(y) v₀‖ = g(y)` and `g(v' - ‖v'‖ v₀) = ‖v'‖`.
Since the marks depend only on `u`, the push map carries flat charts at a point of the dual cell to
flat charts at the vertex (`LocallyFlatAt.of_homeomorph`).

Only `TauCeti` and Mathlib are imported (with the siblings `FCT.Geometry.StarTransport` and
`FCT.Geometry.Desuspension`).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

open OrdReal

/-! ### The gauge of a translated ball -/

section Gauge

variable {d : ℕ}

/-- The linear forms whose maximum is the gauge of `B(1) - v₀`. -/
noncomputable def pushForm (v₀ : Fin d → ℝ) : Option (Fin d × Bool) → (Fin d → ℝ) →L[ℝ] ℝ
  | none => 0
  | some (i, true) => (1 - v₀ i)⁻¹ • ContinuousLinearMap.proj i
  | some (i, false) => (-(1 + v₀ i)⁻¹) • ContinuousLinearMap.proj i

/-- **The gauge of the ball `B(1) - v₀`** (sup norm): the least `t ≥ 0` with
`‖y + t v₀‖ ≤ t`, when `‖v₀‖ < 1` (`pushGauge_le_iff`). -/
noncomputable def pushGauge (v₀ : Fin d → ℝ) (y : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun o => pushForm v₀ o y

lemma pushForm_true (v₀ y : Fin d → ℝ) (i : Fin d) :
    pushForm v₀ (some (i, true)) y = (1 - v₀ i)⁻¹ * y i := rfl

lemma pushForm_false (v₀ y : Fin d → ℝ) (i : Fin d) :
    pushForm v₀ (some (i, false)) y = -(1 + v₀ i)⁻¹ * y i := rfl

lemma isPLOn_pushGauge (v₀ : Fin d → ℝ) (s : Set (Fin d → ℝ)) :
    TauCeti.IsPLOn (pushGauge v₀) s :=
  isPLOn_sup' _ _ _ s

lemma pushGauge_nonneg (v₀ y : Fin d → ℝ) : 0 ≤ pushGauge v₀ y :=
  Finset.le_sup'_of_le _ (Finset.mem_univ none) (by simp [pushForm])

variable {v₀ : Fin d → ℝ}

lemma abs_lt_one_of_norm_lt_one (hv₀ : ‖v₀‖ < 1) (i : Fin d) : |v₀ i| < 1 :=
  (Real.norm_eq_abs _ ▸ norm_le_pi_norm v₀ i).trans_lt hv₀

lemma pushGauge_le_iff (hv₀ : ‖v₀‖ < 1) (y : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    pushGauge v₀ y ≤ t ↔ ‖y + t • v₀‖ ≤ t := by
  rw [pushGauge, Finset.sup'_le_iff, pi_norm_le_iff_of_nonneg ht]
  constructor
  · intro h i
    have h1 := h (some (i, true)) (Finset.mem_univ _)
    have h2 := h (some (i, false)) (Finset.mem_univ _)
    have hi := abs_lt_one_of_norm_lt_one hv₀ i
    have ha : 0 < 1 - v₀ i := by linarith [(abs_lt.1 hi).2]
    have hb : 0 < 1 + v₀ i := by linarith [(abs_lt.1 hi).1]
    rw [pushForm_true] at h1
    rw [pushForm_false] at h2
    rw [inv_mul_le_iff₀ ha] at h1
    rw [neg_mul, ← mul_neg, inv_mul_le_iff₀ hb] at h2
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · intro h o _
    rcases o with _ | ⟨i, _ | _⟩
    · simpa [pushForm] using ht
    · have hi := abs_lt_one_of_norm_lt_one hv₀ i
      have hb : 0 < 1 + v₀ i := by linarith [(abs_lt.1 hi).1]
      have h1 := abs_le.1 ((Real.norm_eq_abs _).symm ▸ h i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [pushForm_false, neg_mul, ← mul_neg, inv_mul_le_iff₀ hb]
      nlinarith
    · have hi := abs_lt_one_of_norm_lt_one hv₀ i
      have ha : 0 < 1 - v₀ i := by linarith [(abs_lt.1 hi).2]
      have h1 := abs_le.1 ((Real.norm_eq_abs _).symm ▸ h i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [pushForm_true, inv_mul_le_iff₀ ha]
      nlinarith

lemma pushGauge_zero (hv₀ : ‖v₀‖ < 1) : pushGauge v₀ 0 = 0 :=
  le_antisymm ((pushGauge_le_iff hv₀ 0 le_rfl).2 (by simp)) (pushGauge_nonneg _ _)

/-- If `‖y + b v₀‖ ≤ a < b` with `0 ≤ a`, the gauge of `y` is below `b`. -/
lemma pushGauge_lt (hv₀ : ‖v₀‖ < 1) {y : Fin d → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : ‖y + b • v₀‖ ≤ a) : pushGauge v₀ y < b := by
  have hn := norm_nonneg v₀
  set t := b - (b - a) / (1 + ‖v₀‖)
  have hc : (b - a) / (1 + ‖v₀‖) ≤ b - a := div_le_self (by linarith) (by linarith)
  have hc' : 0 < (b - a) / (1 + ‖v₀‖) := div_pos (by linarith) (by linarith)
  have ht : 0 ≤ t := by linarith
  have hkey : (b - a) / (1 + ‖v₀‖) * (1 + ‖v₀‖) = b - a := div_mul_cancel₀ _ (by linarith)
  refine ((pushGauge_le_iff hv₀ y ht).2 ?_).trans_lt (by linarith)
  have he : y + t • v₀ = (y + b • v₀) - ((b - a) / (1 + ‖v₀‖)) • v₀ := by
    simp only [t, sub_smul]; abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc']
  nlinarith

lemma norm_add_pushGauge_smul (hv₀ : ‖v₀‖ < 1) (y : Fin d → ℝ) :
    ‖y + pushGauge v₀ y • v₀‖ = pushGauge v₀ y := by
  refine le_antisymm ((pushGauge_le_iff hv₀ y (pushGauge_nonneg _ _)).1 le_rfl) ?_
  by_contra hlt
  exact lt_irrefl _ (pushGauge_lt hv₀ (norm_nonneg _) (not_le.1 hlt) le_rfl)

lemma pushGauge_sub_norm_smul (hv₀ : ‖v₀‖ < 1) (v : Fin d → ℝ) :
    pushGauge v₀ (v - ‖v‖ • v₀) = ‖v‖ := by
  refine le_antisymm ((pushGauge_le_iff hv₀ _ (norm_nonneg v)).2 (by simp)) ?_
  set g := pushGauge v₀ (v - ‖v‖ • v₀)
  have hg := (pushGauge_le_iff hv₀ (v - ‖v‖ • v₀) (pushGauge_nonneg _ _)).1 le_rfl
  by_contra hlt
  push Not at hlt
  have he : v = (v - ‖v‖ • v₀ + g • v₀) + (‖v‖ - g) • v₀ := by rw [sub_smul]; abel
  have h1 : ‖v‖ ≤ g + (‖v‖ - g) * ‖v₀‖ := by
    conv_lhs => rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  nlinarith

end Gauge

/-! ### The push map of the model of an open star -/

section Push

variable {d : ℕ} {S : Type*} [Fintype S]

/-- The radius `1 - Σ u` of the fibre of the model `relW` over `u`. -/
def pushRad (y : (Fin d → ℝ) × (S → ℝ)) : ℝ := 1 - ∑ s, y.2 s

/-- **The push map**: on the fibre over `u` (radius `ρ`), `v ↦ y + g(y) v₀` with `y = v - ρ v₀`. -/
noncomputable def pushFwd (v₀ : Fin d → ℝ) (y : (Fin d → ℝ) × (S → ℝ)) :
    (Fin d → ℝ) × (S → ℝ) :=
  (y.1 - pushRad y • v₀ + pushGauge v₀ (y.1 - pushRad y • v₀) • v₀, y.2)

/-- The inverse of the push map: `v' ↦ v' + (ρ - ‖v'‖) v₀`. -/
noncomputable def pushInv (v₀ : Fin d → ℝ) (y : (Fin d → ℝ) × (S → ℝ)) :
    (Fin d → ℝ) × (S → ℝ) :=
  (y.1 + (pushRad y - ‖y.1‖) • v₀, y.2)

variable {v₀ : Fin d → ℝ}

lemma pushInv_pushFwd (hv₀ : ‖v₀‖ < 1) (y : (Fin d → ℝ) × (S → ℝ)) :
    pushInv v₀ (pushFwd v₀ y) = y := by
  refine Prod.ext ?_ rfl
  change y.1 - pushRad y • v₀ + pushGauge v₀ (y.1 - pushRad y • v₀) • v₀ +
    (pushRad y - ‖y.1 - pushRad y • v₀ + pushGauge v₀ (y.1 - pushRad y • v₀) • v₀‖) • v₀ = y.1
  rw [norm_add_pushGauge_smul hv₀, sub_smul]
  abel

lemma pushFwd_pushInv (hv₀ : ‖v₀‖ < 1) (y : (Fin d → ℝ) × (S → ℝ)) :
    pushFwd v₀ (pushInv v₀ y) = y := by
  refine Prod.ext ?_ rfl
  have he : y.1 + (pushRad y - ‖y.1‖) • v₀ - pushRad y • v₀ = y.1 - ‖y.1‖ • v₀ := by
    rw [sub_smul]; abel
  simp only [pushInv, pushFwd, pushRad] at he ⊢
  rw [he, pushGauge_sub_norm_smul hv₀]
  abel

lemma pushFwd_v₀ (hv₀ : ‖v₀‖ < 1) : pushFwd v₀ ((v₀, 0) : (Fin d → ℝ) × (S → ℝ)) = 0 := by
  simp [pushFwd, pushRad, pushGauge_zero hv₀]

lemma isPLOn_pushRad (t : Set ((Fin d → ℝ) × (S → ℝ))) :
    TauCeti.IsPLOn (pushRad (d := d) (S := S)) t := by
  let aff : (Fin d → ℝ) × (S → ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ _ 1 +
    (-((∑ s, ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (S → ℝ)))).toContinuousAffineMap
  refine (TauCeti.isPLOn_continuousAffineMap aff t).congr fun y _ => ?_
  change pushRad y = 1 + -(∑ s, ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ) y.2
  simp [pushRad, sub_eq_add_neg]

lemma isPLOn_pushFwd (v₀ : Fin d → ℝ) (t : Set ((Fin d → ℝ) × (S → ℝ))) :
    TauCeti.IsPLOn (pushFwd v₀) t := by
  have hfst := TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (S → ℝ)).toContinuousAffineMap t
  have hsnd := TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (S → ℝ)).toContinuousAffineMap t
  have hy : TauCeti.IsPLOn (fun y : (Fin d → ℝ) × (S → ℝ) => y.1 - pushRad y • v₀) t :=
    (hfst.add' ((isPLOn_pushRad t).smul_const' (-v₀))).congr fun y _ => by
      simp [sub_eq_add_neg]
  have hg := ((isPLOn_pushGauge v₀ univ).comp hy fun _ _ => mem_univ _).smul_const' v₀
  exact (hy.add' hg).prodMk hsnd

lemma isPLOn_pushInv (v₀ : Fin d → ℝ) (t : Set ((Fin d → ℝ) × (S → ℝ))) :
    TauCeti.IsPLOn (pushInv v₀) t := by
  have hfst := TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (S → ℝ)).toContinuousAffineMap t
  have hsnd := TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (S → ℝ)).toContinuousAffineMap t
  have hn : TauCeti.IsPLOn (fun y : (Fin d → ℝ) × (S → ℝ) => pushRad y - ‖y.1‖) t :=
    ((isPLOn_pushRad t).add' (((isPLOn_norm univ).comp hfst fun _ _ => mem_univ _).smul_const'
      (-1 : ℝ))).congr fun y _ => by simp [sub_eq_add_neg]
  exact (hfst.add' (hn.smul_const' v₀)).prodMk hsnd

variable [PartialOrder S]

lemma pushFwd_mem_relW (hv₀ : ‖v₀‖ < 1) {y : (Fin d → ℝ) × (S → ℝ)} (hy : y ∈ relW d S) :
    pushFwd v₀ y ∈ relW d S := by
  refine ⟨hy.1, hy.2.1, ?_⟩
  have hρ : ‖y.1‖ < pushRad y := by have := hy.2.2; simp only [pushRad]; linarith
  have hlt : pushGauge v₀ (y.1 - pushRad y • v₀) < pushRad y :=
    pushGauge_lt hv₀ (norm_nonneg _) hρ (by simp)
  change ‖y.1 - pushRad y • v₀ + pushGauge v₀ (y.1 - pushRad y • v₀) • v₀‖ + ∑ s, y.2 s < 1
  rw [norm_add_pushGauge_smul hv₀]
  simp only [pushRad] at hlt ⊢
  linarith

lemma pushInv_mem_relW (hv₀ : ‖v₀‖ < 1) {y : (Fin d → ℝ) × (S → ℝ)} (hy : y ∈ relW d S) :
    pushInv v₀ y ∈ relW d S := by
  refine ⟨hy.1, hy.2.1, ?_⟩
  have hρ : ‖y.1‖ < pushRad y := by have := hy.2.2; simp only [pushRad]; linarith
  change ‖y.1 + (pushRad y - ‖y.1‖) • v₀‖ + ∑ s, y.2 s < 1
  have h1 : ‖y.1 + (pushRad y - ‖y.1‖) • v₀‖ < pushRad y := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [norm_nonneg v₀]
  simp only [pushRad] at h1 ⊢
  linarith

/-- **The push map of the model**, a homeomorphism of `relW d S` keeping the lower part. -/
noncomputable def pushHomeo (hv₀ : ‖v₀‖ < 1) : relW d S ≃ₜ relW d S where
  toFun y := ⟨pushFwd v₀ y, pushFwd_mem_relW hv₀ y.2⟩
  invFun y := ⟨pushInv v₀ y, pushInv_mem_relW hv₀ y.2⟩
  left_inv y := Subtype.ext (by exact pushInv_pushFwd hv₀ y.1)
  right_inv y := Subtype.ext (by exact pushFwd_pushInv hv₀ y.1)
  continuous_toFun := ((continuousOn_univ.1 (isPLOn_pushFwd v₀ univ).continuousOn).comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuousOn_univ.1 (isPLOn_pushInv v₀ univ).continuousOn).comp
    continuous_subtypeVal).subtype_mk _

end Push

/-! ### Flatness at the vertex -/

section Vertex

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {z : P}

local notation "vz" => AbstractSimplicialComplex.vertex (orderComplex P) z

/-- **The push map of an open star.**  For a point `p` of the dual cell of `z`, with the upper
link of `z` a PL sphere, a self-homeomorphism of `openStar z`, PL both ways in ambient
coordinates, keeping the lower part of every point and sending `p` to `vertex z`. -/
theorem exists_pushStar {d : ℕ} (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0)
    {p : OrdReal P} (hp : p ∈ dualCell z) :
    ∃ H : openStar z ≃ₜ openStar z,
      (∃ f : (P → ℝ) → (P → ℝ), TauCeti.IsPLOn f (coords '' openStar z) ∧
        ∀ x : openStar z, f (coords (x : OrdReal P)) = coords (H x : OrdReal P)) ∧
      (∃ g : (P → ℝ) → (P → ℝ), TauCeti.IsPLOn g (coords '' openStar z) ∧
        ∀ y : openStar z, g (coords (y : OrdReal P)) = coords (H.symm y : OrdReal P)) ∧
      (∀ x : openStar z, restr (Iio z) (coords (H x : OrdReal P)) =
        restr (Iio z) (coords (x : OrdReal P))) ∧
      (H ⟨p, dualCell_subset_openStar z hp⟩ : OrdReal P) = vz := by
  classical
  obtain ⟨ψ, ⟨⟨fψ, hfψ, hfψe⟩, ⟨gψ, hgψ, hgψe⟩⟩, -⟩ := hup
  let ι : Iio z ↪o P := OrderEmbedding.subtype _
  have hι : ∀ q, q ∈ range ι ↔ q < z := fun q => ⟨by rintro ⟨q, rfl⟩; exact q.2,
    fun hq => ⟨⟨q, hq⟩, rfl⟩⟩
  let R := relHomeo (ι := ι) hι hfψe hgψe hfψ hgψ
  have hpO : p ∈ openStar z := dualCell_subset_openStar z hp
  set v₀ := (R ⟨p, hpO⟩ : (Fin d → ℝ) × (Iio z → ℝ)).1
  have hlow0 : (R ⟨p, hpO⟩ : (Fin d → ℝ) × (Iio z → ℝ)).2 = 0 :=
    (mem_dualCell_iff_lowRead hι hpO).1 hp
  have hv₀ : ‖v₀‖ < 1 := by
    have := (R ⟨p, hpO⟩).2.2.2
    rw [hlow0] at this
    simpa using this
  let H : openStar z ≃ₜ openStar z := R.trans ((pushHomeo hv₀).trans R.symm)
  have hcoordsH (x : openStar z) : coords (H x : OrdReal P) =
      relInv z ι gψ (pushFwd v₀ (relFwd z ι fψ (coords (x : OrdReal P)))) :=
    coords_relHomeo_symm hι hfψe hgψe hfψ hgψ (pushHomeo hv₀ (R x))
  refine ⟨H, ⟨fun w => relInv z ι gψ (pushFwd v₀ (relFwd z ι fψ w)), ?_,
    fun x => (hcoordsH x).symm⟩, ⟨fun w => relInv z ι gψ (pushInv v₀ (relFwd z ι fψ w)), ?_,
    fun y => (coords_relHomeo_symm hι hfψe hgψe hfψ hgψ ((pushHomeo hv₀).symm (R y))).symm⟩,
    fun x => ?_, ?_⟩
  · exact (isPLOn_relInv hgψ univ).comp (((isPLOn_pushFwd v₀ univ).comp
      ((isPLOn_relFwd hfψ).mono (image_subset_range _ _)) fun _ _ => mem_univ _))
      fun _ _ => mem_univ _
  · exact (isPLOn_relInv hgψ univ).comp (((isPLOn_pushInv v₀ univ).comp
      ((isPLOn_relFwd hfψ).mono (image_subset_range _ _)) fun _ _ => mem_univ _))
      fun _ _ => mem_univ _
  · have hlow : lowRead ι (coords (H x : OrdReal P)) = lowRead ι (coords (x : OrdReal P)) := by
      rw [hcoordsH]
      exact congrArg Prod.snd (relFwd_relInv hι hfψe hgψe _)
    funext q
    by_cases hq : q ∈ Iio z
    · rw [restr_apply_of_mem _ hq, restr_apply_of_mem _ hq]
      exact congrFun hlow ⟨q, hq⟩
    · rw [restr_apply_of_notMem _ hq, restr_apply_of_notMem _ hq]
  · apply coords_injective
    rw [hcoordsH]
    have hR : relFwd z ι fψ (coords p) = (v₀, 0) := Prod.ext rfl hlow0
    rw [hR, pushFwd_v₀ hv₀]
    funext q
    rw [coords_vertex_apply]
    simp only [relInv, coneInv_zero, Prod.fst_zero, Prod.snd_zero, norm_zero, Pi.zero_apply,
      Finset.sum_const_zero, add_zero, sub_zero, one_smul, map_zero, zero_add]
    rw [Pi.single_apply]

omit [Fintype P] [DecidableEq P] in
/-- In the open star, the least vertex lies in a set `K ∋ z`, upward closed below `z`, according
to the lower part of the point only. -/
lemma leastVertex_mem_iff_of_restr_eq {K : Set P} (hzK : z ∈ K)
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K) {x x' : OrdReal P} (hx : x ∈ openStar z)
    (hx' : x' ∈ openStar z) (h : restr (Iio z) (coords x) = restr (Iio z) (coords x')) :
    leastVertex x ∈ K ↔ leastVertex x' ∈ K := by
  classical
  let ι : Iio z ↪o P := OrderEmbedding.subtype _
  have hι : ∀ q, q ∈ range ι ↔ q < z := fun q => ⟨by rintro ⟨q, rfl⟩; exact q.2,
    fun hq => ⟨⟨q, hq⟩, rfl⟩⟩
  have hl : lowRead ι (coords x) = lowRead ι (coords x') := by
    funext q
    have := congrFun h q
    rwa [restr_apply_of_mem _ q.2, restr_apply_of_mem _ q.2] at this
  rw [leastVertex_mem_iff_lowRead hι hzK hK hx, leastVertex_mem_iff_lowRead hι hzK hK hx', hl]

/-- **Flatness along a dual cell is flatness at its vertex.**  Let `X ⊇ openStar z`, and let `A`
agree on the open star with the cells of a set `K ∋ z` that is upward closed below `z`.  If the
upper link of `z` is a PL `(d - 1)`-sphere, then at every point of the dual cell of `z`, `A` is
locally flat in `X` exactly when it is at `vertex z`, in the same dimensions. -/
theorem locallyFlatAt_iff_vertex_of_mem_dualCell {X A : Set (OrdReal P)} {K : Set P}
    (hX : openStar z ⊆ X) (hA : ∀ x ∈ openStar z, x ∈ A ↔ leastVertex x ∈ K) (hzK : z ∈ K)
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K) {d : ℕ}
    (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0) {p : OrdReal P} (hp : p ∈ dualCell z)
    {r s : ℕ} : LocallyFlatAt X A p r s ↔ LocallyFlatAt X A vz r s := by
  obtain ⟨H, hf, hg, hlow, hHp⟩ := exists_pushStar hup hp
  have hpO : p ∈ openStar z := dualCell_subset_openStar z hp
  have hvO : vz ∈ openStar z := dualCell_subset_openStar z (vertex_mem_dualCell z)
  have hHp' : H ⟨p, hpO⟩ = ⟨vz, hvO⟩ := Subtype.ext hHp
  have hO := isOpen_openStar z
  have hXO : X ∩ openStar z = openStar z := inter_eq_right.2 hX
  have hmark (x : openStar z) : (x : OrdReal P) ∈ A ↔ (H x : OrdReal P) ∈ A := by
    rw [hA _ x.2, hA _ (H x).2]
    exact leastVertex_mem_iff_of_restr_eq hzK hK x.2 (H x).2 (hlow x).symm
  rw [← locallyFlatAt_inter_isOpen_iff hO hpO, ← locallyFlatAt_inter_isOpen_iff hO hvO, hXO]
  constructor
  · intro h
    have h2 := LocallyFlatAt.of_homeomorph (p := ⟨p, hpO⟩) hO H hf hg hmark h
    rwa [hHp'] at h2
  · intro h
    have h2 := LocallyFlatAt.of_homeomorph (p := ⟨vz, hvO⟩) hO H.symm hg
      (by simpa only [Homeomorph.symm_symm] using hf)
      (fun y => by rw [hmark (H.symm y), Homeomorph.apply_symm_apply]) h
    rwa [← hHp', Homeomorph.symm_apply_apply] at h2

/-- **Standard lower links from flatness at one point of the dual cell** (the necessity half of
Wei's Prop 3.12, along a dual cell): under the hypotheses of `links_of_locallyFlatAt`, flatness at
any point of the dual cell of `z` gives `d ≤ s` and a standard `(r - d, s - d)` lower link pair. -/
theorem links_of_locallyFlatAt_mem_dualCell {X A : Set (OrdReal P)} {K : Set P}
    (hX : openStar z ⊆ X) (hA : ∀ x ∈ openStar z, x ∈ A ↔ leastVertex x ∈ K) (hzK : z ∈ K)
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K) {d : ℕ}
    (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0) {p : OrdReal P} (hp : p ∈ dualCell z)
    {r s : ℕ} (h : LocallyFlatAt X A p r s) :
    d ≤ s ∧ StandardSpherePair (spanned (Iio z)) (spanned (K ∩ Iio z)) (r - d) (s - d) :=
  links_of_locallyFlatAt hX hA hzK hK hup
    ((locallyFlatAt_iff_vertex_of_mem_dualCell hX hA hzK hK hup hp).1 h)

end Vertex

end FCT.Geometry
