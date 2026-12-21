module

public import FCT.Geometry.StarChart

/-!
# Open stars with the same lower link and spherical upper links

Let `z ∈ P` and `z' ∈ P'` be vertices of finite order complexes whose lower links are the same
poset `S` (order embeddings `ι : S ↪o P`, `ι' : S ↪o P'` onto `Iio z`, `Iio z'`) and whose upper
links are both PL `(d-1)`-spheres.  Then the open stars of `z` and `z'` are PL homeomorphic,
carrying the dual cells, and the cells of sets `K ∋ z`, `K' ∋ z'` that are upward closed below
`z`, `z'` and agree on `S`.  So local flatness along the dual cell of `z` and along the dual cell
of `z'` are equivalent (`locallyFlatAt_dualCell_iff`).

Both open stars are identified with the same set of pairs `(v, u)`, where `v` is the cone
coordinate of the upper part (coning a chart of the upper link onto `∂[−1,1]ᵈ`, as in
`FCT.Geometry.StarChart`) and `u` is the lower part, read on `S` (`relHomeo`).  Local flatness is
carried by PL homeomorphisms of open sets (`LocallyFlatAt.of_homeomorph`).

Likewise the spans of two order embeddings of one poset are linearly homeomorphic, so standard
sphere pairs on them depend only on the poset (`standardSpherePair_spanned_range_iff`).

Only `TauCeti` and Mathlib are imported (with the sibling `FCT.Geometry.StarChart`).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

open OrdReal

/-! ### Local flatness along PL homeomorphisms of open sets -/

section Transfer

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- **Charts are carried by PL homeomorphisms of open sets.**  A homeomorphism `h : X ≃ₜ X'`
of open subsets of two realisations, PL both ways in ambient coordinates and carrying `A ∩ X` onto
`A' ∩ X'`, carries charts of `(X, A)` at `p` onto a model `Z` to charts of `(X', A')` at `h p`. -/
theorem ChartAt.of_homeomorph {X A : Set (OrdReal P)} {X' A' : Set (OrdReal Q)}
    (hX' : IsOpen X') (h : X ≃ₜ X')
    (hh : ∃ f : (P → ℝ) → (Q → ℝ), TauCeti.IsPLOn f (coords '' X) ∧
      ∀ x : X, f (coords (x : OrdReal P)) = coords (h x : OrdReal Q))
    (hh' : ∃ g : (Q → ℝ) → (P → ℝ), TauCeti.IsPLOn g (coords '' X') ∧
      ∀ y : X', g (coords (y : OrdReal Q)) = coords (h.symm y : OrdReal P))
    (hA : ∀ x : X, (x : OrdReal P) ∈ A ↔ (h x : OrdReal Q) ∈ A') {p : X} {r s : ℕ}
    {Z : Set (Fin r → ℝ)} (hp : ChartAt X A p Z s) : ChartAt X' A' (h p) Z s := by
  obtain ⟨fh, hfh, hfhe⟩ := hh
  obtain ⟨gh, hgh, hghe⟩ := hh'
  obtain ⟨U, hU, hpXU, φ, ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩, h0, hm⟩ := hp
  -- the image of `X ∩ U`, an open subset of `X'`
  let D : Set X' := {y | (h.symm y : OrdReal P) ∈ U}
  have hD : IsOpen D := hU.preimage (continuous_subtypeVal.comp h.symm.continuous)
  let U' : Set (OrdReal Q) := Subtype.val '' D
  have hU' : IsOpen U' := hX'.isOpenMap_subtypeVal _ hD
  have hU'X : U' ⊆ X' := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hmemD (y : ↥(X' ∩ U')) : (⟨y, y.2.1⟩ : X') ∈ D := by
    obtain ⟨y', hy', hyy⟩ := y.2.2
    have : y' = ⟨y, y.2.1⟩ := Subtype.ext hyy
    rw [← this]; exact hy'
  let i : ↥(X' ∩ U') → ↥(X ∩ U) := fun y =>
    ⟨h.symm ⟨y, y.2.1⟩, (h.symm ⟨y, y.2.1⟩).2, hmemD y⟩
  have hi : Continuous i := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtypeVal.comp (h.symm.continuous.comp
      (continuous_subtypeVal.subtype_mk _))
  let j : ↥(X ∩ U) → ↥(X' ∩ U') := fun x =>
    ⟨h ⟨x, x.2.1⟩, (h ⟨x, x.2.1⟩).2, ⟨h ⟨x, x.2.1⟩, by
      change ((h.symm (h ⟨x, x.2.1⟩) : X) : OrdReal P) ∈ U
      rw [h.symm_apply_apply]; exact x.2.2, rfl⟩⟩
  have hj : Continuous j := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtypeVal.comp (h.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have hij (y : ↥(X' ∩ U')) : j (i y) = y := by
    apply Subtype.ext
    change ((h (h.symm ⟨y, y.2.1⟩) : X') : OrdReal Q) = y
    rw [h.apply_symm_apply]
  have hji (x : ↥(X ∩ U)) : i (j x) = x := by
    apply Subtype.ext
    change ((h.symm (h ⟨x, x.2.1⟩) : X) : OrdReal P) = x
    rw [h.symm_apply_apply]
  let e : ↥(X' ∩ U') ≃ₜ ↥(X ∩ U) :=
    { toFun := i, invFun := j, left_inv := hij, right_inv := hji, continuous_toFun := hi,
      continuous_invFun := hj }
  have hpU' : (h p : OrdReal Q) ∈ X' ∩ U' := ⟨(h p).2, h p, by
    change ((h.symm (h p) : X) : OrdReal P) ∈ U
    rw [h.symm_apply_apply]; exact hpXU.2, rfl⟩
  refine ⟨U', hU', hpU', e.trans φ, ⟨⟨f ∘ gh, ?_, fun y => ?_⟩, ⟨fh ∘ g, ?_, fun z => ?_⟩⟩,
    ?_, fun y => ?_⟩
  · refine hf.comp (hgh.mono (image_mono inter_subset_left)) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨h.symm ⟨y, hy.1⟩, ⟨(h.symm ⟨y, hy.1⟩).2, ?_⟩, (hghe ⟨y, hy.1⟩).symm⟩
    exact hmemD ⟨y, hy⟩
  · change f (gh (coords (y : OrdReal Q))) = (φ (i y) : Fin r → ℝ)
    rw [hghe ⟨y, y.2.1⟩]
    exact hfφ (i y)
  · refine hfh.comp hg ?_
    intro z hz
    exact ⟨_, (φ.symm ⟨z, hz⟩).2.1, (hgφ ⟨z, hz⟩).symm⟩
  · change fh (g z) = coords (((j (φ.symm z)) : ↥(X' ∩ U')) : OrdReal Q)
    rw [hgφ z]
    exact hfhe ⟨_, (φ.symm z).2.1⟩
  · have : i ⟨h p, hpU'⟩ = ⟨p, hpXU⟩ := by
      apply Subtype.ext
      change ((h.symm ⟨h p, (h p).2⟩ : X) : OrdReal P) = p
      rw [show (⟨h p, (h p).2⟩ : X') = h p from rfl, h.symm_apply_apply]
    change (φ (i ⟨h p, hpU'⟩) : Fin r → ℝ) = 0
    rw [this]; exact h0
  · change (y : OrdReal Q) ∈ A' ↔ (φ (i y) : Fin r → ℝ) ∈ coordinatePlane r s
    rw [← hm (i y)]
    have := hA (h.symm ⟨y, y.2.1⟩)
    rw [h.apply_symm_apply] at this
    exact this.symm

/-- **Local flatness is carried by PL homeomorphisms of open sets** (`ChartAt.of_homeomorph` for
the open cube). -/
theorem LocallyFlatAt.of_homeomorph {X A : Set (OrdReal P)} {X' A' : Set (OrdReal Q)}
    (hX' : IsOpen X') (h : X ≃ₜ X')
    (hh : ∃ f : (P → ℝ) → (Q → ℝ), TauCeti.IsPLOn f (coords '' X) ∧
      ∀ x : X, f (coords (x : OrdReal P)) = coords (h x : OrdReal Q))
    (hh' : ∃ g : (Q → ℝ) → (P → ℝ), TauCeti.IsPLOn g (coords '' X') ∧
      ∀ y : X', g (coords (y : OrdReal Q)) = coords (h.symm y : OrdReal P))
    (hA : ∀ x : X, (x : OrdReal P) ∈ A ↔ (h x : OrdReal Q) ∈ A') {p : X} {r s : ℕ}
    (hp : LocallyFlatAt X A p r s) : LocallyFlatAt X' A' (h p) r s :=
  ChartAt.of_homeomorph hX' h hh hh' hA hp

end Transfer

/-! ### Open stars read on their lower link -/

section Relabel

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {z : P}
  {S : Type*} [PartialOrder S] [Fintype S] {ι : S ↪o P}

/-- Coordinates on the lower link, read on `S`. -/
noncomputable def lowRead (ι : S ↪o P) : (P → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (ι s)

omit [Fintype P] [DecidableEq P] [Fintype S] in
@[simp] lemma lowRead_apply (w : P → ℝ) (s : S) : lowRead ι w s = w (ι s) := rfl

omit [Fintype P] in
lemma pushCoords_apply_self (u : S → ℝ) (s : S) :
    pushCoords ι.toOrderHom u (ι s) = u s := by
  classical
  rw [pushCoords_apply, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    exact ite_eq_right_iff.2 fun h => absurd (ι.injective h) hts
  · simp

omit [Fintype P] in
lemma pushCoords_apply_of_notMem {u : S → ℝ} {p : P} (hp : p ∉ range ι) :
    pushCoords ι.toOrderHom u p = 0 := by
  classical
  rw [pushCoords_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  exact ite_eq_right_iff.2 fun h => absurd ⟨t, h⟩ hp

variable {d : ℕ} {ψ : spanned (Ioi z) ≃ₜ diskBoundary d}
  {fψ : (P → ℝ) → (Fin d → ℝ)} {gψ : (Fin d → ℝ) → (P → ℝ)}

variable (z) in
/-- The open star read on its upper cone coordinate and its lower link. -/
noncomputable def relFwd (ι : S ↪o P) (fψ : (P → ℝ) → (Fin d → ℝ)) (w : P → ℝ) :
    (Fin d → ℝ) × (S → ℝ) :=
  (coneFwd (Ioi z) fψ w, lowRead ι w)

variable (z) in
/-- The ambient inverse of `relFwd`. -/
noncomputable def relInv (ι : S ↪o P) (gψ : (Fin d → ℝ) → (P → ℝ))
    (y : (Fin d → ℝ) × (S → ℝ)) : P → ℝ :=
  coneInv gψ y.1 + (1 - (‖y.1‖ + ∑ s, y.2 s)) • Pi.single z 1 + pushCoords ι.toOrderHom y.2

/-- The model of an open star with lower link `S`: pairs `(v, u)` with `u` a nonnegative weight
on a chain of `S` and `‖v‖ + Σ u < 1`. -/
def relW (d : ℕ) (S : Type*) [PartialOrder S] [Fintype S] : Set ((Fin d → ℝ) × (S → ℝ)) :=
  {y | (∀ s, 0 ≤ y.2 s) ∧ IsChain (· ≤ ·) {s | y.2 s ≠ 0} ∧ ‖y.1‖ + ∑ s, y.2 s < 1}

section Facts

variable (hι : ∀ p, p ∈ range ι ↔ p < z)
  (hfψe : ∀ y : spanned (Ioi z), fψ (coords (y : OrdReal P)) = ψ y)
  (hgψe : ∀ y : diskBoundary d, gψ y = coords (ψ.symm y : OrdReal P))

omit [Fintype P] [DecidableEq P] [Fintype S] in
include hι in
lemma mem_range_iff_lt {p : P} : p ∈ range ι ↔ p < z := hι p

omit [Fintype P] [DecidableEq P] [Fintype S] in
include hι in
lemma lt_of_ι (s : S) : ι s < z := (hι _).1 ⟨s, rfl⟩

omit [Fintype P] in
include hι in
lemma relInv_apply_of_lt {y : (Fin d → ℝ) × (S → ℝ)} {p : P} (hp : z < p) :
    relInv z ι gψ y p = coneInv gψ y.1 p := by
  have hpr : p ∉ range ι := fun h => lt_asymm hp ((hι p).1 h)
  simp [relInv, hp.ne', pushCoords_apply_of_notMem hpr]

omit [Fintype P] in
include hι hgψe in
lemma relInv_apply_ι (y : (Fin d → ℝ) × (S → ℝ)) (s : S) : relInv z ι gψ y (ι s) = y.2 s := by
  have hs := lt_of_ι hι s
  simp [relInv, hs.ne, pushCoords_apply_self,
    coneInv_apply_of_notMem hgψe (show ι s ∉ Ioi z from not_lt_of_gt hs)]

omit [Fintype P] in
include hι hgψe in
lemma relInv_apply_self (y : (Fin d → ℝ) × (S → ℝ)) :
    relInv z ι gψ y z = 1 - (‖y.1‖ + ∑ s, y.2 s) := by
  have hz : z ∉ range ι := fun h => lt_irrefl z ((hι z).1 h)
  simp [relInv, pushCoords_apply_of_notMem hz,
    coneInv_apply_of_notMem hgψe (show z ∉ Ioi z from lt_irrefl z)]

omit [Fintype P] in
include hι hgψe in
lemma relInv_cases {y : (Fin d → ℝ) × (S → ℝ)} {p : P} (h : relInv z ι gψ y p ≠ 0) :
    p = z ∨ (z < p ∧ coneInv gψ y.1 p ≠ 0) ∨ ∃ s, ι s = p ∧ y.2 s ≠ 0 := by
  by_cases hpz : p = z
  · exact Or.inl hpz
  by_cases h1 : z < p
  · exact Or.inr (Or.inl ⟨h1, by rwa [relInv_apply_of_lt hι h1] at h⟩)
  by_cases h2 : p ∈ range ι
  · obtain ⟨s, rfl⟩ := h2
    exact Or.inr (Or.inr ⟨s, rfl, by rwa [relInv_apply_ι hι hgψe] at h⟩)
  refine (h ?_).elim
  simp [relInv, hpz, coneInv_apply_of_notMem hgψe (show p ∉ Ioi z from h1),
    pushCoords_apply_of_notMem h2]

omit [Fintype P] in
include hι hgψe in
lemma isChain_relInv {y : (Fin d → ℝ) × (S → ℝ)} (hy : IsChain (· ≤ ·) {s | y.2 s ≠ 0}) :
    IsChain (· ≤ ·) {p | relInv z ι gψ y p ≠ 0} := by
  intro p hp q hq hpq
  rcases relInv_cases hι hgψe hp with rfl | ⟨hp1, hp2⟩ | ⟨s, rfl, hs⟩ <;>
    rcases relInv_cases hι hgψe hq with rfl | ⟨hq1, hq2⟩ | ⟨t, rfl, ht⟩
  · exact Or.inl le_rfl
  · exact Or.inl hq1.le
  · exact Or.inr (lt_of_ι hι t).le
  · exact Or.inr hp1.le
  · obtain ⟨hu, hps⟩ := mem_support_of_coneInv_ne_zero hgψe hp2
    obtain ⟨hu', hqs⟩ := mem_support_of_coneInv_ne_zero hgψe hq2
    exact (support_isChain _).total (by exact_mod_cast hps) (by exact_mod_cast hqs)
  · exact Or.inr ((lt_of_ι hι t).trans hp1).le
  · exact Or.inl (lt_of_ι hι s).le
  · exact Or.inl ((lt_of_ι hι s).trans hq1).le
  · have hst : s ≠ t := fun h => hpq (h ▸ rfl)
    rcases hy hs ht hst with h | h
    · exact Or.inl (ι.monotone h)
    · exact Or.inr (ι.monotone h)

include hgψe in
lemma mass_relInv (y : (Fin d → ℝ) × (S → ℝ)) : mass (relInv z ι gψ y) = 1 := by
  have hpush : mass (pushCoords ι.toOrderHom y.2) = ∑ s, y.2 s := by
    rw [mass_apply]
    simp only [pushCoords_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  simp only [relInv, map_add, map_smul, mass_coneInv hgψe, mass_single, hpush, smul_eq_mul,
    mul_one]
  ring

include hι hgψe in
/-- The point of the open star with coordinates `relInv z ι gψ y`. -/
noncomputable def relPt (y : (Fin d → ℝ) × (S → ℝ)) (hy : y ∈ relW d S) : OrdReal P :=
  ofWeights (Finsupp.equivFunOnFinite.symm (relInv z ι gψ y))
    (fun p => by
      have hz := hy.2.2
      simp only [Finsupp.coe_equivFunOnFinite_symm, relInv, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      refine add_nonneg (add_nonneg (coneInv_nonneg hgψe _ p) (mul_nonneg (by linarith) ?_)) ?_
      · rw [Pi.single_apply]; split_ifs <;> norm_num
      · rw [pushCoords_apply]
        exact Finset.sum_nonneg fun s _ => by split_ifs; exacts [hy.1 s, le_rfl])
    (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [← mass_apply]
      exact mass_relInv hgψe y)
    ((isChain_relInv hι hgψe hy.2.1).mono fun p hp => by simpa using hp)

lemma coords_relPt (y : (Fin d → ℝ) × (S → ℝ)) (hy : y ∈ relW d S) :
    coords (relPt hι hgψe y hy) = relInv z ι gψ y := by
  funext p
  change (Finsupp.equivFunOnFinite.symm _ : P →₀ ℝ) p = _
  simp

lemma relPt_mem_openStar (y : (Fin d → ℝ) × (S → ℝ)) (hy : y ∈ relW d S) :
    relPt hι hgψe y hy ∈ openStar z := by
  change 0 < coords _ z
  rw [coords_relPt, relInv_apply_self hι hgψe]
  linarith [hy.2.2]

omit [DecidableEq P] in
include hι in
lemma mass_restr_Iio_eq (w : P → ℝ) : mass (restr (Iio z) w) = ∑ s, lowRead ι w s := by
  rw [mass_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι.toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    change restr (Iio z) w (ι s) = _
    rw [restr_apply_of_mem _ (show ι s ∈ Iio z from lt_of_ι hι s)]
    rfl
  · intro p _ hp
    have : p ∉ range ι := by
      rintro ⟨s, rfl⟩
      exact hp (Finset.mem_map_of_mem _ (Finset.mem_univ s))
    rw [restr_apply_of_notMem _ (show p ∉ Iio z from fun h => this ((hι p).2 h))]

include hι hfψe hgψe in
lemma relInv_relFwd {x : OrdReal P} (hx : x ∈ openStar z) :
    relInv z ι gψ (relFwd z ι fψ (coords x)) = coords x := by
  have happ := coords_apex hx
  have hm := mass_restr_Iio_eq hι (coords x)
  funext p
  have hdec := congrFun (coords_eq_of_mem_openStar hx) p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdec
  simp only [relInv, relFwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [coneInv_coneFwd hfψe hgψe, norm_coneFwd hfψe, ← hm, ← happ, hdec]
  congr 1
  by_cases hp : p ∈ range ι
  · obtain ⟨s, rfl⟩ := hp
    rw [pushCoords_apply_self, lowRead_apply,
      restr_apply_of_mem _ (show ι s ∈ Iio z from lt_of_ι hι s)]
  · rw [pushCoords_apply_of_notMem hp,
      restr_apply_of_notMem _ (show p ∉ Iio z from fun h => hp ((hι p).2 h))]

include hι hfψe hgψe in
lemma relFwd_relInv (y : (Fin d → ℝ) × (S → ℝ)) : relFwd z ι fψ (relInv z ι gψ y) = y := by
  refine Prod.ext (coneFwd_coneInv hfψe hgψe ?_) (funext fun s => relInv_apply_ι hι hgψe y s)
  funext p
  by_cases hp : z < p
  · rw [restr_apply_of_mem _ (show p ∈ Ioi z from hp), relInv_apply_of_lt hι hp]
  · rw [restr_apply_of_notMem _ (show p ∉ Ioi z from hp),
      coneInv_apply_of_notMem hgψe (show p ∉ Ioi z from hp)]

include hι hfψe in
lemma relFwd_mem_relW {x : OrdReal P} (hx : x ∈ openStar z) :
    relFwd z ι fψ (coords x) ∈ relW d S := by
  refine ⟨fun s => coords_nonneg x _, fun s hs t ht hst => ?_, ?_⟩
  · rcases (support_isChain x).total (by exact_mod_cast Finsupp.mem_support_iff.2 hs)
        (by exact_mod_cast Finsupp.mem_support_iff.2 ht) with h | h
    · exact Or.inl (ι.le_iff_le.1 h)
    · exact Or.inr (ι.le_iff_le.1 h)
  · change ‖coneFwd (Ioi z) fψ (coords x)‖ + ∑ s, lowRead ι (coords x) s < 1
    rw [norm_coneFwd hfψe, ← mass_restr_Iio_eq hι]
    have := coords_apex hx
    have : 0 < coords x z := hx
    linarith

omit [DecidableEq P] [Fintype S] in
lemma isPLOn_relFwd (hfψ : TauCeti.IsPLOn fψ (coords '' spanned (Ioi z))) :
    TauCeti.IsPLOn (relFwd z ι fψ) (range coords) :=
  (isPLOn_coneFwd hfψ).prodMk
    (TauCeti.isPLOn_continuousAffineMap (lowRead ι).toContinuousAffineMap _)

omit [Fintype P] in
lemma isPLOn_relInv (hgψ : TauCeti.IsPLOn gψ (diskBoundary d))
    (t : Set ((Fin d → ℝ) × (S → ℝ))) : TauCeti.IsPLOn (relInv z ι gψ) t := by
  have hfst := TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (S → ℝ)).toContinuousAffineMap t
  have hsnd := TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (S → ℝ)).toContinuousAffineMap t
  have h1 : TauCeti.IsPLOn (fun y : (Fin d → ℝ) × (S → ℝ) => coneInv gψ y.1) t :=
    (isPLOn_coneInv hgψ univ).comp hfst fun _ _ => mem_univ _
  have h3 : TauCeti.IsPLOn
      (fun y : (Fin d → ℝ) × (S → ℝ) => pushCoords ι.toOrderHom y.2) t :=
    TauCeti.isPLOn_continuousAffineMap
      ((pushCoords ι.toOrderHom).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (S → ℝ))).toContinuousAffineMap t
  have hn : TauCeti.IsPLOn (fun y : (Fin d → ℝ) × (S → ℝ) => ‖y.1‖ + ∑ s, y.2 s) t :=
    ((isPLOn_norm univ).comp hfst fun _ _ => mem_univ _).add'
      (TauCeti.isPLOn_continuousAffineMap
        ((∑ s, ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (S → ℝ))).toContinuousAffineMap t |>.congr
            fun y _ => by simp)
  let aff : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1 +
    (-(ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap
  have haff (t : ℝ) : aff t = 1 - t := by
    change 1 + -t = 1 - t
    ring
  have h2 : TauCeti.IsPLOn
      (fun y : (Fin d → ℝ) × (S → ℝ) => 1 - (‖y.1‖ + ∑ s, y.2 s)) t := by
    refine ((TauCeti.isPLOn_continuousAffineMap aff univ).comp hn fun _ _ => mem_univ _).congr ?_
    intro y _
    exact (haff _).symm
  exact (h1.add' (h2.smul_const' _)).add' h3

/-- **The open star read on its lower link**: a homeomorphism of `openStar z` onto the model
`relW d S`. -/
noncomputable def relHomeo (hfψ : TauCeti.IsPLOn fψ (coords '' spanned (Ioi z)))
    (hgψ : TauCeti.IsPLOn gψ (diskBoundary d)) : openStar z ≃ₜ relW d S where
  toFun x := ⟨relFwd z ι fψ (coords (x : OrdReal P)), relFwd_mem_relW hι hfψe x.2⟩
  invFun y := ⟨relPt hι hgψe y y.2, relPt_mem_openStar hι hgψe y y.2⟩
  left_inv x := by
    apply Subtype.ext
    apply coords_injective
    dsimp only
    rw [coords_relPt, relInv_relFwd hι hfψe hgψe x.2]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    rw [coords_relPt, relFwd_relInv hι hfψe hgψe]
  continuous_toFun := ((isPLOn_relFwd hfψ).continuousOn.comp_continuous
    (continuous_coords.comp continuous_subtypeVal) fun x => mem_range_self _).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (OrdReal.isClosedEmbedding_comp_coords (ContinuousLinearMap.id ℝ (P → ℝ))
      coords_injective).isEmbedding.continuous_iff.2 ?_
    refine ((continuousOn_univ.1 (isPLOn_relInv (z := z) (ι := ι) hgψ univ).continuousOn).comp
      continuous_subtypeVal).congr fun y => ?_
    exact (coords_relPt hι hgψe y y.2).symm

lemma relHomeo_apply (hfψ) (hgψ) (x : openStar z) :
    (relHomeo hι hfψe hgψe hfψ hgψ x : (Fin d → ℝ) × (S → ℝ)) =
      relFwd z ι fψ (coords (x : OrdReal P)) := rfl

lemma coords_relHomeo_symm (hfψ) (hgψ) (y : relW d S) :
    coords ((relHomeo hι hfψe hgψe hfψ hgψ).symm y : OrdReal P) = relInv z ι gψ y :=
  coords_relPt hι hgψe y y.2

end Facts

omit [Fintype P] [DecidableEq P] [Fintype S] in
/-- In the open star, a point lies in the dual cell of `z` exactly when its lower part vanishes. -/
lemma mem_dualCell_iff_lowRead (hι : ∀ p, p ∈ range ι ↔ p < z) {x : OrdReal P}
    (hx : x ∈ openStar z) : x ∈ dualCell z ↔ lowRead ι (coords x) = 0 := by
  constructor
  · intro h
    funext s
    have := congrFun (restr_Iio_eq_zero_of_mem_dualCell h) (ι s)
    rwa [restr_apply_of_mem _ (show ι s ∈ Iio z from lt_of_ι hι s)] at this
  · intro h
    have hle := leastVertex_le x (mem_openStar_iff.1 hx)
    by_contra hne
    have hlt : leastVertex x < z := lt_of_le_of_ne hle hne
    obtain ⟨s, hs⟩ := (hι _).2 hlt
    have := congrFun h s
    rw [lowRead_apply, hs] at this
    exact Finsupp.mem_support_iff.1 (leastVertex_mem x) this

omit [Fintype P] [Fintype S] in
/-- In the open star, the least vertex lies in a set `K ∋ z`, upward closed below `z`, exactly
when the lower part is supported in `ι⁻¹ K`. -/
lemma leastVertex_mem_iff_lowRead (hι : ∀ p, p ∈ range ι ↔ p < z) {K : Set P} (hzK : z ∈ K)
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K) {x : OrdReal P} (hx : x ∈ openStar z) :
    leastVertex x ∈ K ↔ ∀ s, lowRead ι (coords x) s ≠ 0 → ι s ∈ K := by
  constructor
  · intro hl s hs
    exact hK _ _ (leastVertex_le x (Finsupp.mem_support_iff.2 hs)) (lt_of_ι hι s) hl
  · intro h
    have hle := leastVertex_le x (mem_openStar_iff.1 hx)
    by_cases hlz : leastVertex x = z
    · rw [hlz]; exact hzK
    obtain ⟨s, hs⟩ := (hι _).2 (lt_of_le_of_ne hle hlz)
    rw [← hs]
    refine h s ?_
    rw [lowRead_apply, hs]
    exact Finsupp.mem_support_iff.1 (leastVertex_mem x)

end Relabel

/-! ### Spanned images of order embeddings -/

section Spanned

variable {S P P' : Type*} [PartialOrder S] [Fintype S] [PartialOrder P] [Fintype P]
  [DecidableEq P] [PartialOrder P'] [Fintype P'] [DecidableEq P'] (ι : S ↪o P) (ι' : S ↪o P')

omit [Fintype P] in
lemma lowRead_pushCoords (u : S → ℝ) : lowRead ι (pushCoords ι.toOrderHom u) = u :=
  funext fun s => pushCoords_apply_self u s

variable {ι} in
omit [Fintype S] [Fintype P] [DecidableEq P] in
/-- A point spanned by the image of `ι` is determined by its coordinates on `S`. -/
lemma mem_spanned_range_iff_coords {x : OrdReal P} (hx : x ∈ spanned (range ι)) {p : P}
    (hp : p ∉ range ι) : coords x p = 0 :=
  Finsupp.notMem_support_iff.1 fun h => hp (hx h)

variable {ι} in
omit [Fintype P] in
lemma pushCoords_lowRead {x : OrdReal P} (hx : x ∈ spanned (range ι)) :
    pushCoords ι.toOrderHom (lowRead ι (coords x)) = coords x := by
  funext p
  by_cases hp : p ∈ range ι
  · obtain ⟨s, rfl⟩ := hp
    rw [pushCoords_apply_self, lowRead_apply]
  · rw [pushCoords_apply_of_notMem hp, mem_spanned_range_iff_coords hx hp]

variable {ι} in
omit [Fintype S] [Fintype P] [DecidableEq P] in
lemma mem_spanned_inter_range_iff {x : OrdReal P} (hx : x ∈ spanned (range ι)) (K : Set P) :
    x ∈ spanned (K ∩ range ι) ↔ ∀ s, coords x (ι s) ≠ 0 → ι s ∈ K := by
  constructor
  · intro h s hs
    exact (h (Finsupp.mem_support_iff.2 hs)).1
  · intro h p hp
    obtain ⟨s, rfl⟩ := hx hp
    exact ⟨h s (Finsupp.mem_support_iff.1 hp), s, rfl⟩

variable {ι} in
omit [Fintype P] [DecidableEq P] [Fintype P'] in
lemma pushCoords_lowRead_nonneg (x : OrdReal P) (p' : P') :
    0 ≤ pushCoords ι'.toOrderHom (lowRead ι (coords x)) p' := by
  by_cases hp : p' ∈ range ι'
  · obtain ⟨s, rfl⟩ := hp
    rw [pushCoords_apply_self]
    exact coords_nonneg x _
  · rw [pushCoords_apply_of_notMem hp]

variable {ι} in
omit [DecidableEq P] in
lemma sum_pushCoords_lowRead {x : OrdReal P} (hx : x ∈ spanned (range ι)) :
    ∑ p', pushCoords ι'.toOrderHom (lowRead ι (coords x)) p' = 1 := by
  classical
  simp only [pushCoords_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, lowRead_apply]
  rw [← sum_coords x]
  have hmap : ∑ s, coords x (ι s) = ∑ p ∈ Finset.univ.map ι.toEmbedding, coords x p := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
  refine mem_spanned_range_iff_coords hx fun ⟨s, hs⟩ => hp ?_
  exact Finset.mem_map.2 ⟨s, Finset.mem_univ _, hs⟩

variable {ι} in
omit [Fintype P] [DecidableEq P] [Fintype P'] in
lemma isChain_pushCoords_lowRead (x : OrdReal P) :
    IsChain (· ≤ ·) {p' | pushCoords ι'.toOrderHom (lowRead ι (coords x)) p' ≠ 0} := by
  have key : ∀ p', pushCoords ι'.toOrderHom (lowRead ι (coords x)) p' ≠ 0 →
      ∃ s, ι' s = p' ∧ coords x (ι s) ≠ 0 := by
    intro p' hp
    by_cases hr : p' ∈ range ι'
    · obtain ⟨s, rfl⟩ := hr
      rw [pushCoords_apply_self] at hp
      exact ⟨s, rfl, hp⟩
    · exact absurd (pushCoords_apply_of_notMem hr) hp
  intro p hp q hq hne
  obtain ⟨s, rfl, hs⟩ := key p hp
  obtain ⟨t, rfl, ht⟩ := key q hq
  have hst : ι s ≠ ι t := fun h => hne (congrArg ι' (ι.injective h))
  rcases support_isChain x (Finsupp.mem_support_iff.2 hs) (Finsupp.mem_support_iff.2 ht) hst
    with h | h
  · exact Or.inl (ι'.le_iff_le.2 (ι.le_iff_le.1 h))
  · exact Or.inr (ι'.le_iff_le.2 (ι.le_iff_le.1 h))

variable {ι} in
/-- The point of `|Δ P'|` with the coordinates of `x` moved from `ι` to `ι'`. -/
noncomputable def spanPt {x : OrdReal P} (hx : x ∈ spanned (range ι)) : OrdReal P' :=
  ofWeights (Finsupp.equivFunOnFinite.symm (pushCoords ι'.toOrderHom (lowRead ι (coords x))))
    (pushCoords_lowRead_nonneg (ι := ι) ι' x)
    (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      exact sum_pushCoords_lowRead ι' hx)
    ((isChain_pushCoords_lowRead (ι := ι) ι' x).mono fun p hp => by simpa using hp)

variable {ι} in
omit [DecidableEq P] in
lemma coords_spanPt {x : OrdReal P} (hx : x ∈ spanned (range ι)) :
    coords (spanPt ι' hx) = pushCoords ι'.toOrderHom (lowRead ι (coords x)) := by
  funext p
  change (Finsupp.equivFunOnFinite.symm _ : P' →₀ ℝ) p = _
  simp

variable {ι} in
omit [DecidableEq P] in
lemma spanPt_mem {x : OrdReal P} (hx : x ∈ spanned (range ι)) :
    spanPt ι' hx ∈ spanned (range ι') := by
  intro p hp
  by_contra hr
  apply Finsupp.mem_support_iff.1 hp
  change coords (spanPt ι' hx) p = 0
  rw [coords_spanPt, pushCoords_apply_of_notMem hr]

/-- **The spans of two embeddings of one poset are homeomorphic**, by moving coordinates. -/
noncomputable def spanHomeo : spanned (range ι) ≃ₜ spanned (range ι') where
  toFun x := ⟨spanPt ι' x.2, spanPt_mem ι' x.2⟩
  invFun y := ⟨spanPt ι y.2, spanPt_mem ι y.2⟩
  left_inv x := by
    apply Subtype.ext
    apply coords_injective
    dsimp only
    rw [coords_spanPt, coords_spanPt, lowRead_pushCoords, pushCoords_lowRead x.2]
  right_inv y := by
    apply Subtype.ext
    apply coords_injective
    dsimp only
    rw [coords_spanPt, coords_spanPt, lowRead_pushCoords, pushCoords_lowRead y.2]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (OrdReal.isClosedEmbedding_comp_coords (ContinuousLinearMap.id ℝ (P' → ℝ))
      coords_injective).isEmbedding.continuous_iff.2 ?_
    refine (((pushCoords ι'.toOrderHom).comp (lowRead ι)).continuous.comp
      (continuous_coords.comp continuous_subtypeVal)).congr fun x => ?_
    exact (coords_spanPt ι' x.2).symm
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (OrdReal.isClosedEmbedding_comp_coords (ContinuousLinearMap.id ℝ (P → ℝ))
      coords_injective).isEmbedding.continuous_iff.2 ?_
    refine (((pushCoords ι.toOrderHom).comp (lowRead ι')).continuous.comp
      (continuous_coords.comp continuous_subtypeVal)).congr fun y => ?_
    exact (coords_spanPt ι y.2).symm

lemma coords_spanHomeo (x : spanned (range ι)) :
    coords (spanHomeo ι ι' x : OrdReal P') = pushCoords ι'.toOrderHom (lowRead ι (coords x.1)) :=
  coords_spanPt ι' x.2

lemma coords_spanHomeo_symm (y : spanned (range ι')) :
    coords ((spanHomeo ι ι').symm y : OrdReal P) =
      pushCoords ι.toOrderHom (lowRead ι' (coords y.1)) :=
  coords_spanPt ι y.2

/-- **Standard sphere pairs on spans of order embeddings depend only on the poset**: if `ι` and
`ι'` embed the same poset `S`, and `K`, `K'` cut out the same subset of `S`, then the spans of
their images with the cells of `K`, `K'` are standard `(r, s)` sphere pairs together. -/
theorem StandardSpherePair.of_spanned_range {K : Set P} {K' : Set P'}
    (hKK : ι ⁻¹' K = ι' ⁻¹' K') {r s : ℕ}
    (h : StandardSpherePair (spanned (range ι)) (spanned (K ∩ range ι)) r s) :
    StandardSpherePair (spanned (range ι')) (spanned (K' ∩ range ι')) r s := by
  obtain ⟨φ, ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩, hm⟩ := h
  set G := spanHomeo ι' ι
  refine ⟨G.trans φ, ⟨⟨f ∘ ((pushCoords ι.toOrderHom).comp (lowRead ι')), ?_, fun y => ?_⟩,
    ⟨(pushCoords ι'.toOrderHom).comp (lowRead ι) ∘ g, ?_, fun v => ?_⟩⟩, fun y => ?_⟩
  · refine hf.comp (TauCeti.isPLOn_continuousAffineMap
      ((pushCoords ι.toOrderHom).comp (lowRead ι')).toContinuousAffineMap _) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨G ⟨y, hy⟩, (G ⟨y, hy⟩).2, ?_⟩
    exact coords_spanHomeo ι' ι ⟨y, hy⟩
  · change f (((pushCoords ι.toOrderHom).comp (lowRead ι')) (coords (y : OrdReal P'))) = _
    rw [ContinuousLinearMap.comp_apply, ← coords_spanHomeo ι' ι y]
    exact hfφ (G y)
  · exact (TauCeti.isPLOn_continuousAffineMap
      ((pushCoords ι'.toOrderHom).comp (lowRead ι)).toContinuousAffineMap univ).comp hg
      fun _ _ => mem_univ _
  · change ((pushCoords ι'.toOrderHom).comp (lowRead ι)) (g v) =
      coords ((G.symm (φ.symm v)) : OrdReal P')
    rw [hgφ v, coords_spanHomeo_symm]
    rfl
  · change (y : OrdReal P') ∈ spanned (K' ∩ range ι') ↔ (φ (G y) : Fin r → ℝ) ∈ _
    rw [← hm (G y), mem_spanned_inter_range_iff y.2, mem_spanned_inter_range_iff (G y).2]
    refine forall_congr' fun t => ?_
    have hc : coords (G y : OrdReal P) (ι t) = coords (y : OrdReal P') (ι' t) := by
      rw [coords_spanHomeo, pushCoords_apply_self, lowRead_apply]
    rw [hc]
    exact imp_congr Iff.rfl (Set.ext_iff.1 hKK t).symm

/-- The same, as an equivalence. -/
theorem standardSpherePair_spanned_range_iff {K : Set P} {K' : Set P'}
    (hKK : ι ⁻¹' K = ι' ⁻¹' K') {r s : ℕ} :
    StandardSpherePair (spanned (range ι)) (spanned (K ∩ range ι)) r s ↔
      StandardSpherePair (spanned (range ι')) (spanned (K' ∩ range ι')) r s :=
  ⟨StandardSpherePair.of_spanned_range ι ι' hKK,
    StandardSpherePair.of_spanned_range ι' ι hKK.symm⟩

end Spanned

/-! ### Open stars with the same lower link -/

section Same

variable {P P' : Type*} [PartialOrder P] [Fintype P] [PartialOrder P'] [Fintype P']
  {S : Type*} [PartialOrder S] [Fintype S] {z : P} {z' : P'} {ι : S ↪o P} {ι' : S ↪o P'}

theorem locallyFlatAt_dualCell_of {L K : Set P} {L' K' : Set P'} (hι : ∀ p, p ∈ range ι ↔ p < z)
    (hι' : ∀ p, p ∈ range ι' ↔ p < z') (hL : IsLowerSet L) (hzL : z ∈ L) (hL' : IsLowerSet L')
    (hzL' : z' ∈ L') (hzK : z ∈ K) (hzK' : z' ∈ K')
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K)
    (hK' : ∀ y y', y ≤ y' → y' < z' → y ∈ K' → y' ∈ K') (hKK : ι ⁻¹' K = ι' ⁻¹' K') {d : ℕ}
    (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0)
    (hup' : StandardSpherePair (spanned (Ioi z')) ∅ d 0) {r s : ℕ}
    (h : ∀ p ∈ dualCell z, LocallyFlatAt (cellsOf L) (cellsOf K) p r s) :
    ∀ p' ∈ dualCell z', LocallyFlatAt (cellsOf L') (cellsOf K') p' r s := by
  classical
  obtain ⟨ψ, ⟨⟨fψ, hfψ, hfψe⟩, ⟨gψ, hgψ, hgψe⟩⟩, -⟩ := hup
  obtain ⟨ψ', ⟨⟨fψ', hfψ', hfψe'⟩, ⟨gψ', hgψ', hgψe'⟩⟩, -⟩ := hup'
  let R := relHomeo (ι := ι) hι hfψe hgψe hfψ hgψ
  let R' := relHomeo (ι := ι') hι' hfψe' hgψe' hfψ' hgψ'
  let H : openStar z ≃ₜ openStar z' := R.trans R'.symm
  have hcoordsH (x : openStar z) : coords (H x : OrdReal P') =
      relInv z' ι' gψ' (relFwd z ι fψ (coords (x : OrdReal P))) :=
    coords_relHomeo_symm hι' hfψe' hgψe' hfψ' hgψ' (R x)
  have hlowH (x : openStar z) : lowRead ι' (coords (H x : OrdReal P')) =
      lowRead ι (coords (x : OrdReal P)) := by
    rw [hcoordsH]
    exact congrArg Prod.snd (relFwd_relInv hι' hfψe' hgψe' _)
  intro p' hp'
  have hp'O : p' ∈ openStar z' := dualCell_subset_openStar z' hp'
  set p : openStar z := H.symm ⟨p', hp'O⟩ with hpdef
  have hHp : H p = ⟨p', hp'O⟩ := H.apply_symm_apply _
  have hpd : (p : OrdReal P) ∈ dualCell z := by
    rw [mem_dualCell_iff_lowRead hι p.2, ← hlowH, hHp]
    exact (mem_dualCell_iff_lowRead hι' hp'O).1 hp'
  have hO := isOpen_openStar z
  have hO' := isOpen_openStar z'
  have hXO : cellsOf L ∩ openStar z = openStar z :=
    inter_eq_right.2 (openStar_subset_cellsOf hL hzL)
  have hXO' : cellsOf L' ∩ openStar z' = openStar z' :=
    inter_eq_right.2 (openStar_subset_cellsOf hL' hzL')
  have h1 := (h p hpd).inter_isOpen hO p.2
  rw [hXO] at h1
  have h2 : LocallyFlatAt (openStar z') (cellsOf K') (H p) r s := by
    refine LocallyFlatAt.of_homeomorph (p := p) hO' H ⟨fun w => relInv z' ι' gψ' (relFwd z ι fψ w),
      ?_, fun x => (hcoordsH x).symm⟩ ⟨fun w => relInv z ι gψ (relFwd z' ι' fψ' w), ?_,
      fun y => (coords_relHomeo_symm hι hfψe hgψe hfψ hgψ (R' y)).symm⟩ (fun x => ?_) h1
    · exact (isPLOn_relInv hgψ' univ).comp ((isPLOn_relFwd hfψ).mono (image_subset_range _ _))
        fun _ _ => mem_univ _
    · exact (isPLOn_relInv hgψ univ).comp ((isPLOn_relFwd hfψ').mono (image_subset_range _ _))
        fun _ _ => mem_univ _
    · change leastVertex (x : OrdReal P) ∈ K ↔ leastVertex (H x : OrdReal P') ∈ K'
      rw [leastVertex_mem_iff_lowRead hι hzK hK x.2,
        leastVertex_mem_iff_lowRead hι' hzK' hK' (H x).2, hlowH]
      refine forall_congr' fun t => imp_congr Iff.rfl ?_
      change t ∈ ι ⁻¹' K ↔ t ∈ ι' ⁻¹' K'
      rw [hKK]
  rw [hHp] at h2
  have h3 : LocallyFlatAt (cellsOf L' ∩ openStar z') (cellsOf K') p' r s := by
    rw [hXO']; exact h2
  exact h3.of_inter_isOpen hO'

/-- **Open stars with the same lower link and spherical upper links of the same dimension**
are equally flat along their dual cells. -/
theorem locallyFlatAt_dualCell_iff {L K : Set P} {L' K' : Set P'}
    (hι : ∀ p, p ∈ range ι ↔ p < z) (hι' : ∀ p, p ∈ range ι' ↔ p < z') (hL : IsLowerSet L)
    (hzL : z ∈ L) (hL' : IsLowerSet L') (hzL' : z' ∈ L') (hzK : z ∈ K) (hzK' : z' ∈ K')
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K)
    (hK' : ∀ y y', y ≤ y' → y' < z' → y ∈ K' → y' ∈ K') (hKK : ι ⁻¹' K = ι' ⁻¹' K') {d : ℕ}
    (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0)
    (hup' : StandardSpherePair (spanned (Ioi z')) ∅ d 0) {r s : ℕ} :
    (∀ p ∈ dualCell z, LocallyFlatAt (cellsOf L) (cellsOf K) p r s) ↔
      ∀ p' ∈ dualCell z', LocallyFlatAt (cellsOf L') (cellsOf K') p' r s :=
  ⟨locallyFlatAt_dualCell_of hι hι' hL hzL hL' hzL' hzK hzK' hK hK' hKK hup hup',
    locallyFlatAt_dualCell_of hι' hι hL' hzL' hL hzL hzK' hzK hK' hK hKK.symm hup' hup⟩

end Same

end FCT.Geometry
