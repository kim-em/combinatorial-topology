module

public import FCT.Geometry.StarChart
public import TauCeti.Topology.PL.Germ

/-!
# Links at flat vertices are standard

Let `z` be an element of a finite poset `P`.  A point of the open star of the vertex `z` other than
the vertex itself is a cone point `(1 - t) • vertex z + t • y` (`conePt`, `exists_eq_conePt`) with
`0 < t < 1` and `y` in the link `spanned (Iio z ∪ Ioi z)`.

If a pair `(X, A)` is locally flat in dimensions `(r, s)` at `vertex z`, and `X` agrees with the
span of a set `M ∋ z` on the open star, then the link of `z` in `M`, with the marked set read on
the cone points, is a standard `(r, s)` sphere pair (`standardSpherePair_link_of_locallyFlatAt`).
No subdivision invariance of links is needed.

* A PL map is affine along the segments from a point, close to it (Tau Ceti
  `IsPLWithinAt.eventually_apply_lineMap`, the conical germ of Rourke–Sanderson 1.4).  The cone
  points of the link form a set star-shaped about `vertex z`, so for some `t₀ > 0` the chart `φ`
  sends `(1 - τ t₀) • vertex z + τ t₀ • y` to `τ • Λ y` for `τ ∈ [0, 1]`, where
  `Λ y = φ ((1 - t₀) • vertex z + t₀ • y)`.
* `Λ` is PL on the link, nonzero, and meets every ray once: the chart is injective, and the points
  of the open cube close to `0` come from cone points with `t < t₀`.
* So the link chart from cones (`standardSpherePair_of_cone`) applies.

This is the necessity half of Wei's Prop 3.12 at a vertex (W `SimplexPairNecessity`,
`FlatVertexLink`, statements only).  Only `TauCeti` and Mathlib are imported (with the sibling
`FCT.Geometry.StarChart`).
-/

@[expose] public section

open Set Topology Metric Filter TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P] [DecidableEq P] {z : P}

open OrdReal

local notation "vz" => AbstractSimplicialComplex.vertex (orderComplex P) z

/-! ### Cone points -/

section ConePoint

lemma face_conePt {y : OrdReal P} (hy : y ∈ spanned (Iio z ∪ Ioi z)) :
    (vz).val.support ∪ y.val.support ∈ orderComplex P := by
  have hvz : (vz).val.support ⊆ {z} := by
    rw [AbstractSimplicialComplex.vertex_val]
    exact Finsupp.support_single_subset
  rw [mem_orderComplex_iff]
  refine ⟨⟨leastVertex y, Finset.mem_union_right _ (leastVertex_mem y)⟩, ?_⟩
  refine IsChain.mono ?_ ((support_isChain y).insert (a := z) fun q hq _ => ?_)
  · rw [Finset.coe_union]
    exact union_subset ((Finset.coe_subset.2 hvz).trans (by simp)) (subset_insert _ _)
  · rcases hy hq with h | h
    · exact Or.inr (le_of_lt h)
    · exact Or.inl (le_of_lt h)

/-- The **cone point** `(1 - t) • vertex z + t • y` of a point `y` of the link of `z`. -/
noncomputable def conePt {y : OrdReal P} (hy : y ∈ spanned (Iio z ∪ Ioi z)) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) : OrdReal P :=
  ⟨AffineMap.lineMap (vz).val y.val t,
    AbstractSimplicialComplex.lineMap_mem_realization (face_conePt hy) ⟨t, ht⟩⟩

variable {y : OrdReal P} (hy : y ∈ spanned (Iio z ∪ Ioi z)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)

lemma coords_conePt : coords (conePt hy t ht) = (1 - t) • coords vz + t • coords y := by
  change ⇑(AffineMap.lineMap (vz).val y.val t) = _
  rw [AffineMap.lineMap_apply_module]
  rfl

lemma coords_vertex_self : coords vz z = 1 := by
  simp [coords_vertex_apply]

omit [DecidableEq P] in
include hy in
lemma coords_apply_self_of_mem_link : coords y z = 0 :=
  Finsupp.notMem_support_iff.1 fun h => by
    rcases hy h with h' | h'
    · exact lt_irrefl z h'
    · exact lt_irrefl z h'

lemma coords_conePt_apply_self : coords (conePt hy t ht) z = 1 - t := by
  rw [coords_conePt]
  simp [coords_vertex_apply, coords_apply_self_of_mem_link hy]

lemma coords_conePt_apply_of_ne {p : P} (hp : p ≠ z) :
    coords (conePt hy t ht) p = t * coords y p := by
  rw [coords_conePt]
  simp [coords_vertex_apply, hp]

lemma conePt_mem_openStar_of_lt (ht1 : t < 1) : conePt hy t ht ∈ openStar z := by
  change 0 < coords (conePt hy t ht) z
  rw [coords_conePt_apply_self]
  linarith

lemma conePt_mem_spanned {M : Set P} (hzM : z ∈ M) (hyM : y ∈ spanned M) :
    conePt hy t ht ∈ spanned M := by
  intro p hp
  by_cases hpz : p = z
  · exact hpz ▸ hzM
  · have h : coords (conePt hy t ht) p ≠ 0 := Finsupp.mem_support_iff.1 hp
    rw [coords_conePt_apply_of_ne hy ht hpz] at h
    exact hyM (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h))

lemma mem_support_conePt (ht0 : 0 < t) (ht1 : t < 1) {p : P} :
    p ∈ (conePt hy t ht).val.support ↔ p = z ∨ p ∈ y.val.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  change coords (conePt hy t ht) p ≠ 0 ↔ p = z ∨ coords y p ≠ 0
  by_cases hpz : p = z
  · subst hpz
    rw [coords_conePt_apply_self]
    exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
  · rw [coords_conePt_apply_of_ne hy ht hpz]
    simp [hpz, ht0.ne']

variable [Fintype P]

omit [DecidableEq P] in
lemma norm_coords_sub_le (x x' : OrdReal P) : ‖coords x - coords x'‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [coords_nonneg x p, coords_le_one x p, coords_nonneg x' p,
    coords_le_one x' p]

lemma norm_coords_conePt_sub_le : ‖coords (conePt hy t ht) - coords vz‖ ≤ t := by
  have h : coords (conePt hy t ht) - coords vz = t • (coords y - coords vz) := by
    rw [coords_conePt]
    module
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right ht.1 (norm_coords_sub_le _ _)

lemma mem_openStar_of_norm_lt {x : OrdReal P} (hx : ‖coords x - coords vz‖ < 1) :
    x ∈ openStar z := by
  have h := (norm_le_pi_norm (coords x - coords vz) z).trans_lt hx
  rw [Pi.sub_apply, coords_vertex_self, Real.norm_eq_abs, abs_lt] at h
  change 0 < coords x z
  linarith [h.1]

/-- **Points of the open star are cone points** over the normalised restriction away from `z`. -/
lemma exists_eq_conePt {x : OrdReal P} (hx : x ∈ openStar z) (hne : x ≠ vz) :
    ∃ y, ∃ hy : y ∈ spanned (Iio z ∪ Ioi z), y.val.support ⊆ x.val.support ∧
      0 < 1 - coords x z ∧ ∃ ht : 1 - coords x z ∈ Icc (0 : ℝ) 1, x = conePt hy _ ht := by
  have hm : mass (restr ({z}ᶜ : Set P) (coords x)) = 1 - coords x z := by
    rw [mass_apply, ← sum_coords x, ← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ z), restr_apply_of_notMem _ (by simp)]
    rw [zero_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun p hp => restr_apply_of_mem _ ?_
    exact Finset.ne_of_mem_erase hp
  have hpos : 0 < mass (restr ({z}ᶜ : Set P) (coords x)) := by
    rcases (mass_restr_nonneg ({z}ᶜ : Set P) x).eq_or_lt with h | h
    · exfalso
      apply hne
      apply coords_injective
      funext p
      rw [coords_vertex_apply]
      split_ifs with hp
      · subst hp; linarith
      · have := congrFun (restr_eq_zero_of_mass_eq_zero h.symm) p
        rwa [restr_apply_of_mem _ (show p ∈ ({z}ᶜ : Set P) from hp)] at this
    · exact h
  set y := normRestr x ({z}ᶜ : Set P) hpos
  have hy : y ∈ spanned (Iio z ∪ Ioi z) := by
    intro p hp
    obtain ⟨hpz, hpx⟩ := (mem_support_normRestr (h := hpos)).1 hp
    have hpz' : p ≠ z := hpz
    rcases le_total_of_mem_openStar hx hpx with h | h
    · exact Or.inl (lt_of_le_of_ne h hpz')
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm hpz'))
  rw [hm] at hpos
  have ht : 1 - coords x z ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, by linarith [coords_nonneg x z]⟩
  refine ⟨y, hy, fun p hp => ((mem_support_normRestr (h := _)).1 hp).2, hpos, ht,
    coords_injective (funext fun p => ?_)⟩
  by_cases hpz : p = z
  · subst hpz
    rw [coords_conePt_apply_self]
    ring
  · rw [coords_conePt_apply_of_ne hy ht hpz, coords_normRestr, hm, Pi.smul_apply, smul_eq_mul,
      restr_apply_of_mem _ (show p ∈ ({z}ᶜ : Set P) from hpz)]
    field_simp

end ConePoint

/-! ### Links at flat vertices -/

section Flat

variable [Fintype P]

/-- **The link of a flat vertex is standard** (Wei Prop 3.12, necessity, at a vertex).  Let
`(X, A)` be locally flat in dimensions `(r, s)` at `vertex z`, where `X` agrees with the span of a
set `M ∋ z` on the open star of `z`.  If the cone points over a point `y` of the link lie in `A`
exactly when `y ∈ B`, then the link of `z` in `M` with the marked set `B` is a standard `(r, s)`
sphere pair. -/
theorem standardSpherePair_link_of_locallyFlatAt {M : Set P} (hzM : z ∈ M)
    {X A B : Set (OrdReal P)} (hX : X ∩ openStar z = spanned M ∩ openStar z)
    (hA : ∀ y (hy : y ∈ spanned (Iio z ∪ Ioi z)), y ∈ spanned M → ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      0 < t → t < 1 → (conePt hy t ht ∈ A ↔ y ∈ B))
    {r s : ℕ} (h : LocallyFlatAt X A vz r s) :
    StandardSpherePair (spanned (M ∩ (Iio z ∪ Ioi z))) B r s := by
  classical
  obtain ⟨U, hU, hpU, φ, ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩, hφ0, hm⟩ := h
  set e := coords vz with he
  have hLk : spanned (M ∩ (Iio z ∪ Ioi z)) ⊆ spanned (Iio z ∪ Ioi z) :=
    spanned_mono inter_subset_right
  have hLkM : spanned (M ∩ (Iio z ∪ Ioi z)) ⊆ spanned M := spanned_mono inter_subset_left
  -- a coordinate ball around the vertex inside `U`
  obtain ⟨ε₁, hε₁, hU'⟩ : ∃ ε > 0, ∀ x : OrdReal P, ‖coords x - e‖ < ε → x ∈ U := by
    have hemb : IsEmbedding (coords : OrdReal P → P → ℝ) :=
      (continuous_coords.isClosedEmbedding coords_injective).isEmbedding
    obtain ⟨W, hW, hWU⟩ := hemb.isInducing.isOpen_iff.1 hU
    have heW : e ∈ W := by
      have := hpU.2
      rw [← hWU] at this
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW e heW
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [← hWU]
    exact hball (by rw [mem_ball, dist_eq_norm]; exact hx)
  have hXU {x : OrdReal P} (hxM : x ∈ spanned M) (hx : ‖coords x - e‖ < min ε₁ 1) :
      x ∈ X ∩ U := by
    have hxs : x ∈ openStar z := mem_openStar_of_norm_lt (hx.trans_le (min_le_right _ _))
    have h' : x ∈ X ∩ openStar z := by rw [hX]; exact ⟨hxM, hxs⟩
    exact ⟨h'.1, hU' x (hx.trans_le (min_le_left _ _))⟩
  -- the cone points of the link, a set star-shaped about the vertex
  let C : Set (P → ℝ) := {w | ∃ y, ∃ hy : y ∈ spanned (M ∩ (Iio z ∪ Ioi z)), ∃ t,
    ∃ ht : t ∈ Icc (0 : ℝ) 1, w = coords (conePt (hLk hy) t ht)}
  have hCstar : StarConvex ℝ e C := by
    rintro _ ⟨y, hy, t, ht, rfl⟩ a b ha hb hab
    have hbt : b * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hb ht.1, (mul_le_of_le_one_right hb ht.2).trans (by linarith)⟩
    refine ⟨y, hy, b * t, hbt, ?_⟩
    obtain rfl : a = 1 - b := by linarith
    rw [coords_conePt, coords_conePt]
    module
  have hfe : f e = 0 := (hfφ ⟨vz, hpU⟩).trans hφ0
  have hfC : TauCeti.IsPLWithinAt f C e := by
    have h1 : TauCeti.IsPLWithinAt f (coords '' (X ∩ U)) e := hf.isPLWithinAt ⟨vz, hpU, rfl⟩
    have h2 : C ∩ ball e (min ε₁ 1) ⊆ coords '' (X ∩ U) := by
      rintro _ ⟨⟨y, hy, t, ht, rfl⟩, hw⟩
      refine ⟨_, hXU (conePt_mem_spanned _ ht hzM (hLkM hy)) ?_, rfl⟩
      rwa [mem_ball, dist_eq_norm] at hw
    exact (TauCeti.isPLWithinAt_inter (ball_mem_nhds e (lt_min hε₁ one_pos))).1 (h1.mono h2)
  obtain ⟨δ, hδ, hδC⟩ := Metric.mem_nhdsWithin_iff.1 (hfC.eventually_apply_lineMap hCstar)
  -- the radius of the cone
  set t₀ := min (min ε₁ 1) δ / 2 with ht₀def
  have ht₀ : 0 < t₀ := by positivity
  have ht₀m : t₀ < min ε₁ 1 :=
    (half_lt_self (by positivity)).trans_le (min_le_left _ _)
  have ht₀1 : t₀ < 1 := ht₀m.trans_le (min_le_right _ _)
  have ht₀δ : t₀ < δ := (half_lt_self (by positivity)).trans_le (min_le_right _ _)
  have hτI {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : τ * t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hτ.1 ht₀.le, (mul_le_of_le_one_left ht₀.le hτ.2).trans ht₀1.le⟩
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.le, ht₀1.le⟩
  have hmemτ {y : OrdReal P} (hy : y ∈ spanned (M ∩ (Iio z ∪ Ioi z))) {τ : ℝ}
      (hτ : τ ∈ Icc (0 : ℝ) 1) : conePt (hLk hy) (τ * t₀) (hτI hτ) ∈ X ∩ U :=
    hXU (conePt_mem_spanned _ _ hzM (hLkM hy))
      ((norm_coords_conePt_sub_le _ _).trans_lt
        ((mul_le_of_le_one_left ht₀.le hτ.2).trans_lt ht₀m))
  have hmem₀ {y : OrdReal P} (hy : y ∈ spanned (M ∩ (Iio z ∪ Ioi z))) :
      conePt (hLk hy) t₀ ht₀I ∈ X ∩ U :=
    hXU (conePt_mem_spanned _ _ hzM (hLkM hy))
      ((norm_coords_conePt_sub_le _ _).trans_lt ht₀m)
  -- the cone map
  set Λ : (P → ℝ) → (Fin r → ℝ) := fun w => f ((1 - t₀) • e + t₀ • w) with hΛdef
  have hΛpt {y : OrdReal P} (hy : y ∈ spanned (M ∩ (Iio z ∪ Ioi z))) :
      Λ (coords y) = (φ ⟨_, hmem₀ hy⟩ : Fin r → ℝ) := by
    have h' := hfφ ⟨_, hmem₀ hy⟩
    simp only at h'
    rw [← h']
    simp only [Λ, coords_conePt, ← he]
  have hray {y : OrdReal P} (hy : y ∈ spanned (M ∩ (Iio z ∪ Ioi z))) {τ : ℝ}
      (hτ : τ ∈ Icc (0 : ℝ) 1) : (φ ⟨_, hmemτ hy hτ⟩ : Fin r → ℝ) = τ • Λ (coords y) := by
    have h' := hfφ ⟨_, hmemτ hy hτ⟩
    simp only at h'
    rw [← h']
    have hw : (1 - t₀) • e + t₀ • coords y ∈ ball e δ ∩ C := by
      refine ⟨?_, y, hy, t₀, ht₀I, by rw [coords_conePt]⟩
      rw [mem_ball, dist_eq_norm, ← coords_conePt (hLk hy) ht₀I]
      exact (norm_coords_conePt_sub_le _ _).trans_lt ht₀δ
    have hl := hδC hw τ hτ
    rw [hfe, AffineMap.lineMap_apply_module (0 : Fin r → ℝ), smul_zero, zero_add] at hl
    rw [show τ • Λ (coords y) = τ • f ((1 - t₀) • e + t₀ • coords y) from rfl, ← hl,
      AffineMap.lineMap_apply_module, coords_conePt, ← he]
    congr 1
    module
  refine standardSpherePair_of_cone (Λ := Λ) ?_ ?_ ?_ ?_ ?_
  · -- `Λ` is PL
    have haff : TauCeti.IsPLOn (fun w : P → ℝ => (1 - t₀) • e + t₀ • w) univ :=
      (TauCeti.isPLOn_continuousAffineMap
        ((t₀ • ContinuousLinearMap.id ℝ (P → ℝ)).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ (P → ℝ) ((1 - t₀) • e)) univ).congr fun w _ => by
        simp [add_comm]
    refine (hf.comp (haff.mono (subset_univ _)) ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hmem₀ hy, by rw [coords_conePt]⟩
  · -- `Λ` does not vanish
    intro y hy h0
    rw [hΛpt hy] at h0
    have hinj := φ.injective (Subtype.ext (h0.trans hφ0.symm) :
      φ ⟨_, hmem₀ hy⟩ = φ ⟨vz, hpU⟩)
    have hz := congrArg (fun x : ↥(X ∩ U) => coords (x : OrdReal P) z) hinj
    simp only [coords_conePt_apply_self, coords_vertex_self] at hz
    linarith
  · -- every ray is met at most once
    have key : ∀ y (hy : y ∈ spanned (M ∩ (Iio z ∪ Ioi z))) y'
        (hy' : y' ∈ spanned (M ∩ (Iio z ∪ Ioi z))) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1),
        0 < c → Λ (coords y) = c • Λ (coords y') → y = y' := by
      intro y hy y' hy' c hc hc0 h
      have hφe : φ ⟨_, hmem₀ hy⟩ = φ ⟨_, hmemτ hy' hc⟩ :=
        Subtype.ext ((hΛpt hy).symm.trans (h.trans (hray hy' hc).symm))
      have he' := congrArg (fun x : ↥(X ∩ U) => coords (x : OrdReal P)) (φ.injective hφe)
      simp only [coords_conePt] at he'
      have hz := congrFun he' z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coords_vertex_self,
        coords_apply_self_of_mem_link (hLk hy), coords_apply_self_of_mem_link (hLk hy')] at hz
      have hc1 : c = 1 := by
        have : (1 - c) * t₀ = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h ht₀.ne'
      subst hc1
      rw [one_mul] at he'
      exact coords_injective (smul_right_injective _ ht₀.ne' (add_left_cancel he'))
    intro y hy y' hy' c hc h
    rcases le_total c 1 with hc1 | hc1
    · exact key y hy y' hy' c ⟨hc.le, hc1⟩ hc h
    · refine (key y' hy' y hy c⁻¹ ⟨(inv_pos.2 hc).le, inv_le_one_of_one_le₀ hc1⟩
        (inv_pos.2 hc) ?_).symm
      rw [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · -- every ray is met
    intro q hq
    have h0D : (0 : Fin r → ℝ) ∈ openDisk r := zero_mem_openDisk r
    have hφs0 : φ.symm ⟨0, h0D⟩ = ⟨vz, hpU⟩ := by
      rw [Homeomorph.symm_apply_eq]; exact Subtype.ext hφ0.symm
    have hg0 : g 0 = e := by
      rw [hgφ ⟨0, h0D⟩]
      change coords ((φ.symm ⟨0, h0D⟩ : ↥(X ∩ U)) : OrdReal P) = e
      rw [hφs0]
    obtain ⟨η, hη, hgη⟩ := Metric.continuousOn_iff.1 hg.continuousOn 0 h0D t₀ ht₀
    have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hq
    set c := min η 1 / (2 * ‖q‖) with hcdef
    have hc : 0 < c := by positivity
    have hcq : ‖c • q‖ = min η 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hcdef]
      field_simp
    have hcq1 : ‖c • q‖ < 1 := by
      rw [hcq]; linarith [min_le_right η 1]
    have hcqη : ‖c • q‖ < η := by
      rw [hcq]; linarith [min_le_left η 1, lt_min hη one_pos]
    have hvD : c • q ∈ openDisk r := by rw [openDisk, mem_ball_zero_iff]; exact hcq1
    set x : ↥(X ∩ U) := φ.symm ⟨c • q, hvD⟩ with hxdef
    have hx : ‖coords (x : OrdReal P) - e‖ < t₀ := by
      have := hgη (c • q) hvD (by rw [dist_zero_right]; exact hcqη)
      rwa [hg0, hgφ ⟨c • q, hvD⟩, dist_eq_norm] at this
    have hxs : (x : OrdReal P) ∈ openStar z := mem_openStar_of_norm_lt (hx.trans ht₀1)
    have hxM : (x : OrdReal P) ∈ spanned M := by
      have h' : (x : OrdReal P) ∈ X ∩ openStar z := ⟨x.2.1, hxs⟩
      rw [hX] at h'
      exact h'.1
    have hne : (x : OrdReal P) ≠ vz := by
      intro hxv
      have h1 : φ x = φ ⟨vz, hpU⟩ := congrArg φ (Subtype.ext hxv)
      rw [hxdef, Homeomorph.apply_symm_apply] at h1
      have h2 : c • q = 0 := (congrArg Subtype.val h1).trans hφ0
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact hc.ne' h3
      · exact hq h3
    obtain ⟨y, hy, hsupp, htpos, ht, hxy⟩ := exists_eq_conePt hxs hne
    have hyLk : y ∈ spanned (M ∩ (Iio z ∪ Ioi z)) := fun p hp => ⟨hxM (hsupp hp), hy hp⟩
    set t := 1 - coords (x : OrdReal P) z with htdef
    have htt : t ≤ t₀ := by
      have h1 := (norm_le_pi_norm (coords (x : OrdReal P) - e) z).trans_lt hx
      rw [Pi.sub_apply, he, coords_vertex_self, Real.norm_eq_abs, abs_lt] at h1
      linarith [h1.1]
    have hτ : t / t₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg htpos.le ht₀.le, (div_le_one ht₀).2 htt⟩
    have hxe : (⟨_, hmemτ hyLk hτ⟩ : ↥(X ∩ U)) = x := by
      apply Subtype.ext
      apply coords_injective
      change coords (conePt (hLk hyLk) (t / t₀ * t₀) (hτI hτ)) = coords (x : OrdReal P)
      rw [hxy, coords_conePt, coords_conePt, div_mul_cancel₀ _ ht₀.ne']
    have hv := hray hyLk hτ
    rw [hxe, hxdef, Homeomorph.apply_symm_apply] at hv
    refine ⟨y, hyLk, t₀ / t * c, by positivity, ?_⟩
    have hv' : c • q = (t / t₀) • Λ (coords y) := hv
    rw [mul_smul, hv', smul_smul, show t₀ / t * (t / t₀) = 1 by field_simp, one_smul]
  · -- the marked set
    intro y hy
    rw [← hA y (hLk hy) (hLkM hy) t₀ ht₀I ht₀ ht₀1, hΛpt hy]
    exact hm ⟨_, hmem₀ hy⟩

end Flat

end FCT.Geometry
