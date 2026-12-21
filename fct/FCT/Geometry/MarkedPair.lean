module

public import FCT.Geometry.OrderMap

/-!
# Marked pairs, standard pairs and flat charts in order-complex realisations

A *marked pair* is a subset `X` of a realisation `|Δ P|` together with a marked subset `A`.  This
file fixes the PL vocabulary of Wei's Definition 3.11 for such pairs, with charts read in the
ambient barycentric coordinates `coords : |Δ P| → (P → ℝ)`, as `IsPLOnCells` does.

The standard models live in `Fin r → ℝ` with the sup norm, so the disks are cubes:
`openDisk r`, `closedDisk r`, `diskBoundary r`, the half disk `halfDisk r` (first coordinate
nonnegative) and the coordinate plane `coordinatePlane r s` (coordinates from index `s` on
vanish).

* `IsPLChart S Z φ`: a homeomorphism `φ : S ≃ₜ Z` from a subset of `|Δ P|` to a subset of a real
  vector space, PL both ways (each direction agrees with an ambient map that is Tau Ceti
  `IsPLOn` on the coordinate image of its domain).
* `ChartAt X A p Z s`: a chart of the pair `(X, A)` at `p` onto the model `Z`, defined on
  `X ∩ U` for an open `U ∋ p`, sending `p` to `0` and `A` exactly onto `coordinatePlane r s`.
* `LocallyFlatAt X A p r s`: a chart onto the open `r`-cube.
* `ProperFlatCharts X A ∂X ∂A r s`: properness `A ∩ ∂X = ∂A`, flat charts at the interior points
  of `A` and half-cube charts at `∂A`.
* `StandardSpherePair X A r s`: a bi-PL homeomorphism of `X` with the boundary of the `r`-cube
  carrying `A` onto its intersection with `ℝˢ`.

A chart of `(X ∩ O, A)` with `O` open is a chart of `(X, A)` (`ChartAt.of_inter_isOpen`), and
flat charts shrink into every open neighbourhood, by restricting to a small cube and rescaling, so
local flatness is a local property (`locallyFlatAt_inter_isOpen_iff`).
Every notion is invariant under a homeomorphism `H : |Δ P| ≃ₜ |Δ Q|` that is PL both ways on the
sets involved and carries the marked sets (`ChartAt.of_preimage`, `chartAt_iff_of_preimage`,
`locallyFlatAt_iff_of_preimage`, `properFlatCharts_iff_of_preimage`,
`standardSpherePair_iff_of_preimage`).  With the cell-carrying bi-PL homeomorphisms of Lemma 3.10
this makes local flatness of a realised marked set invariant under coarsening.

Only `TauCeti` is imported (with the sibling `FCT.Geometry.OrderMap`).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

/-! ### Standard models -/

/-- The coordinate plane `ℝˢ ⊆ ℝʳ`: the points whose coordinates from index `s` on vanish. -/
def coordinatePlane (r s : ℕ) : Set (Fin r → ℝ) := {x | ∀ i : Fin r, s ≤ i.val → x i = 0}

/-- The open unit cube (the open sup-norm ball) of `ℝʳ`. -/
def openDisk (r : ℕ) : Set (Fin r → ℝ) := ball 0 1

/-- The closed unit cube of `ℝʳ`. -/
def closedDisk (r : ℕ) : Set (Fin r → ℝ) := closedBall 0 1

/-- The boundary of the unit cube of `ℝʳ`. -/
def diskBoundary (r : ℕ) : Set (Fin r → ℝ) := sphere 0 1

/-- The half cube: points of the open cube whose first coordinate is nonnegative. -/
def halfDisk (r : ℕ) : Set (Fin r → ℝ) := {x ∈ openDisk r | ∀ i : Fin r, i.val = 0 → 0 ≤ x i}

lemma zero_mem_coordinatePlane (r s : ℕ) : (0 : Fin r → ℝ) ∈ coordinatePlane r s :=
  fun _ _ => rfl

lemma coordinatePlane_of_le {r s : ℕ} (h : r ≤ s) : coordinatePlane r s = univ :=
  eq_univ_of_forall fun _ i hi => absurd (i.isLt.trans_le h) (not_lt.mpr hi)

lemma zero_mem_openDisk (r : ℕ) : (0 : Fin r → ℝ) ∈ openDisk r := mem_ball_self one_pos

lemma zero_mem_halfDisk (r : ℕ) : (0 : Fin r → ℝ) ∈ halfDisk r :=
  ⟨zero_mem_openDisk r, fun _ _ => le_rfl⟩

lemma isOpen_openDisk (r : ℕ) : IsOpen (openDisk r) := isOpen_ball

/-! ### PL charts -/

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A map from a subset `S` of `|Δ P|` to a real vector space is **PL**: it agrees with an
ambient map `(P → ℝ) → V` that is PL on the coordinate image of `S`. -/
def IsPLFrom (S : Set (OrdReal P)) (φ : S → V) : Prop :=
  ∃ f : (P → ℝ) → V, TauCeti.IsPLOn f (coords '' S) ∧ ∀ x : S, f (coords (x : OrdReal P)) = φ x

/-- A map from a subset `Z` of a real vector space to `|Δ P|` is **PL**: in coordinates it agrees
with an ambient map `V → (P → ℝ)` that is PL on `Z`. -/
def IsPLInto (Z : Set V) (ψ : Z → OrdReal P) : Prop :=
  ∃ g : V → (P → ℝ), TauCeti.IsPLOn g Z ∧ ∀ y : Z, g y = coords (ψ y)

/-- A **PL chart** `φ : S ≃ₜ Z` from a subset of `|Δ P|` onto a subset of a real vector space:
PL in both directions. -/
structure IsPLChart (S : Set (OrdReal P)) (Z : Set V) (φ : S ≃ₜ Z) : Prop where
  pl : IsPLFrom S fun x => (φ x : V)
  pl_symm : IsPLInto Z fun y => (φ.symm y : OrdReal P)

/-- A PL chart pulls back along a homeomorphism `H` that is PL both ways on the domains. -/
theorem IsPLChart.of_preimage {S : Set (OrdReal P)} {S' : Set (OrdReal Q)} (H : OrdReal P ≃ₜ OrdReal Q)
    (hS : S = H ⁻¹' S') (hH : IsPLOnCells H S) (hH' : IsPLOnCells H.symm S') {Z : Set V}
    {φ : S ≃ₜ Z} (hφ : IsPLChart S Z φ) : IsPLChart S' Z ((H.sets hS).symm.trans φ) := by
  obtain ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩ := hφ
  obtain ⟨h, hh, hhH⟩ := hH
  obtain ⟨k, hk, hkH⟩ := hH'
  have hmem (y : S') : H.symm y ∈ S := by
    rw [hS, mem_preimage, H.apply_symm_apply]; exact y.2
  refine ⟨⟨f ∘ k, hf.comp (hk.mono le_rfl) ?_, fun y => ?_⟩, ⟨h ∘ g, hh.comp hg ?_, fun z => ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨H.symm y, hmem ⟨y, hy⟩, (hkH y hy).symm⟩
  · simp only [Function.comp_apply, hkH y y.2, Homeomorph.trans_apply]
    exact hfφ ⟨H.symm y, hmem y⟩
  · intro z hz
    refine ⟨φ.symm ⟨z, hz⟩, (φ.symm ⟨z, hz⟩).2, ?_⟩
    exact (hgφ ⟨z, hz⟩).symm
  · simp only [Function.comp_apply, hgφ z, Homeomorph.symm_trans_apply]
    exact hhH _ (φ.symm z).2

/-! ### Charts of marked pairs -/

/-- A **chart of the pair `(X, A)` at `p` onto the model `Z ⊆ ℝʳ`**, with marked plane `ℝˢ`:
an open `U ∋ p` and a PL chart `X ∩ U ≃ₜ Z` sending `p` to `0` and the points of `A` exactly to
the points of `coordinatePlane r s`. -/
def ChartAt (X A : Set (OrdReal P)) (p : OrdReal P) {r : ℕ} (Z : Set (Fin r → ℝ)) (s : ℕ) :
    Prop :=
  ∃ U : Set (OrdReal P), IsOpen U ∧ ∃ hp : p ∈ X ∩ U, ∃ φ : ↥(X ∩ U) ≃ₜ Z,
    IsPLChart (X ∩ U) Z φ ∧ (φ ⟨p, hp⟩ : Fin r → ℝ) = 0 ∧
      ∀ x : ↥(X ∩ U), (x : OrdReal P) ∈ A ↔ (φ x : Fin r → ℝ) ∈ coordinatePlane r s

/-- **Local flatness** of `A` in `X` at `p`, in dimensions `(r, s)`: a chart onto the open
`r`-cube carrying `A` onto `ℝˢ`. -/
def LocallyFlatAt (X A : Set (OrdReal P)) (p : OrdReal P) (r s : ℕ) : Prop :=
  ChartAt X A p (openDisk r) s

/-- **Proper flat charts** (Definition 3.11): `A ⊆ X` with boundary `∂A = A ∩ ∂X`, flat charts at
the interior points of `A` and half-cube charts at the points of `∂A`, in dimensions `s < r`. -/
def ProperFlatCharts (X A bX bA : Set (OrdReal P)) (r s : ℕ) : Prop :=
  s < r ∧ A ⊆ X ∧ A ∩ bX = bA ∧ (bA.Nonempty → 0 < s) ∧
    (∀ p ∈ A \ bA, LocallyFlatAt X A p r s) ∧ (∀ p ∈ bA, ChartAt X A p (halfDisk r) s)

/-- A **standard sphere pair** of dimensions `(r, s)`: a PL chart of all of `X` onto the boundary
of the `r`-cube, carrying `A` onto its intersection with `ℝˢ`. -/
def StandardSpherePair (X A : Set (OrdReal P)) (r s : ℕ) : Prop :=
  ∃ φ : X ≃ₜ diskBoundary r, IsPLChart X (diskBoundary r) φ ∧
    ∀ x : X, (x : OrdReal P) ∈ A ↔ (φ x : Fin r → ℝ) ∈ coordinatePlane r s

/-- A chart of the pair `(X ∩ O, A)` with `O` open is a chart of `(X, A)`. -/
theorem ChartAt.of_inter_isOpen {X A O : Set (OrdReal P)} (hO : IsOpen O) {p : OrdReal P}
    {r s : ℕ} {Z : Set (Fin r → ℝ)} (h : ChartAt (X ∩ O) A p Z s) : ChartAt X A p Z s := by
  obtain ⟨U, hU, hp, φ, ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩, h0, hm⟩ := h
  have he : X ∩ (O ∩ U) = X ∩ O ∩ U := (inter_assoc _ _ _).symm
  refine ⟨O ∩ U, hO.inter hU, he ▸ hp, (Homeomorph.setCongr he).trans φ,
    ⟨⟨f, he ▸ hf, fun x => hfφ ⟨x, he ▸ x.2⟩⟩, ⟨g, hg, fun z => hgφ z⟩⟩, h0,
    fun x => hm ⟨x, he ▸ x.2⟩⟩

/-- Local flatness of `A` in `X ∩ O` with `O` open gives local flatness in `X`. -/
theorem LocallyFlatAt.of_inter_isOpen {X A O : Set (OrdReal P)} (hO : IsOpen O) {p : OrdReal P}
    {r s : ℕ} (h : LocallyFlatAt (X ∩ O) A p r s) : LocallyFlatAt X A p r s :=
  ChartAt.of_inter_isOpen hO h

lemma smul_mem_coordinatePlane_iff {r s : ℕ} {c : ℝ} (hc : c ≠ 0) {x : Fin r → ℝ} :
    c • x ∈ coordinatePlane r s ↔ x ∈ coordinatePlane r s := by
  simp only [coordinatePlane, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc,
    false_or]

/-- **Flat charts shrink**: local flatness of `A` in `X` at `p` gives local flatness in `X ∩ O`
for every open `O ∋ p`.  The chart is restricted to a small cube around `0` and rescaled. -/
theorem LocallyFlatAt.inter_isOpen {X A O : Set (OrdReal P)} (hO : IsOpen O) {p : OrdReal P}
    (hpO : p ∈ O) {r s : ℕ} (h : LocallyFlatAt X A p r s) : LocallyFlatAt (X ∩ O) A p r s := by
  obtain ⟨U, hU, hp, φ, ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩, h0, hm⟩ := h
  have hφ0 : φ.symm ⟨0, zero_mem_openDisk r⟩ = ⟨p, hp⟩ := by
    rw [Homeomorph.symm_apply_eq]; exact Subtype.ext h0.symm
  -- the points of the cube whose chart preimage lies in `O` form an open set containing `0`
  let G : Set (Fin r → ℝ) := Subtype.val ''
    ((fun y : openDisk r => ((φ.symm y : ↥(X ∩ U)) : OrdReal P)) ⁻¹' O)
  have hGo : IsOpen G := (isOpen_openDisk r).isOpenMap_subtypeVal _
    (hO.preimage (continuous_subtypeVal.comp φ.symm.continuous))
  have hG0 : (0 : Fin r → ℝ) ∈ G :=
    ⟨⟨0, zero_mem_openDisk r⟩, by simp only [mem_preimage, hφ0]; exact hpO, rfl⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hGo 0 hG0
  set ε := min ε₀ 1 with hεdef
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hballG : ball (0 : Fin r → ℝ) ε ⊆ G := (ball_subset_ball (min_le_left _ _)).trans hball
  have hballD : ball (0 : Fin r → ℝ) ε ⊆ openDisk r := ball_subset_ball hε1
  have hmemO {y : openDisk r} (hy : (y : Fin r → ℝ) ∈ ball 0 ε) :
      ((φ.symm y : ↥(X ∩ U)) : OrdReal P) ∈ O := by
    obtain ⟨y', hy', hyy⟩ := hballG hy
    rwa [← Subtype.ext hyy]
  -- the part of the chart domain sent into the small cube is relatively open
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.mp
    (isOpen_ball.preimage (continuous_subtypeVal.comp φ.continuous) :
      IsOpen ((fun x : ↥(X ∩ U) => (φ x : Fin r → ℝ)) ⁻¹' ball 0 ε))
  have hWm (x : ↥(X ∩ U)) : (x : OrdReal P) ∈ W ↔ (φ x : Fin r → ℝ) ∈ ball 0 ε :=
    Set.ext_iff.mp hWe x
  let D := X ∩ O ∩ (U ∩ W)
  let i : D → ↥(X ∩ U) := fun x => ⟨x, x.2.1.1, x.2.2.1⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hiW (x : D) : (φ (i x) : Fin r → ℝ) ∈ ball 0 ε := (hWm (i x)).mp x.2.2.2
  have hsmul (v : Fin r → ℝ) (hv : v ∈ ball 0 ε) : ε⁻¹ • v ∈ openDisk r := by
    rw [openDisk, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    rw [mem_ball_zero_iff] at hv
    exact (inv_mul_lt_one₀ hε).mpr hv
  have hsmul' (y : Fin r → ℝ) (hy : y ∈ openDisk r) : ε • y ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    rw [openDisk, mem_ball_zero_iff] at hy
    exact mul_lt_of_lt_one_right hε hy
  let j : openDisk r → D := fun y =>
    let z := φ.symm ⟨ε • (y : Fin r → ℝ), hballD (hsmul' y y.2)⟩
    ⟨z, ⟨z.2.1, hmemO (hsmul' y y.2)⟩, z.2.2, (hWm z).mpr (by simpa [z] using hsmul' y y.2)⟩
  let ψ : D ≃ₜ openDisk r :=
    { toFun := fun x => ⟨ε⁻¹ • (φ (i x) : Fin r → ℝ), hsmul _ (hiW x)⟩
      invFun := j
      left_inv := fun x => by
        apply Subtype.ext
        have e : (⟨ε • ε⁻¹ • (φ (i x) : Fin r → ℝ), hballD (hsmul' _ (hsmul _ (hiW x)))⟩ :
            openDisk r) = φ (i x) := Subtype.ext (smul_inv_smul₀ hε.ne' _)
        change ((φ.symm ⟨ε • ε⁻¹ • (φ (i x) : Fin r → ℝ), hballD (hsmul' _ (hsmul _ (hiW x)))⟩ :
          ↥(X ∩ U)) : OrdReal P) = x
        rw [e, Homeomorph.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change ε⁻¹ • (φ (φ.symm _) : Fin r → ℝ) = y
        rw [Homeomorph.apply_symm_apply]
        exact inv_smul_smul₀ hε.ne' _
      continuous_toFun := ((continuous_subtypeVal.comp (φ.continuous.comp hi)).const_smul
        ε⁻¹).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtypeVal.comp (φ.symm.continuous.comp
          ((continuous_subtypeVal.const_smul ε).subtype_mk _)) }
  let Aε : (Fin r → ℝ) →ᴬ[ℝ] (Fin r → ℝ) :=
    (ε⁻¹ • ContinuousLinearMap.id ℝ (Fin r → ℝ)).toContinuousAffineMap
  let Bε : (Fin r → ℝ) →ᴬ[ℝ] (Fin r → ℝ) :=
    (ε • ContinuousLinearMap.id ℝ (Fin r → ℝ)).toContinuousAffineMap
  have hpD : p ∈ D ∩ univ := by
    refine ⟨⟨⟨hp.1, hpO⟩, hp.2, (hWm ⟨p, hp⟩).mpr (by rw [h0]; exact mem_ball_self hε)⟩, trivial⟩
  refine ⟨U ∩ W, hU.inter hW, ⟨hpD.1.1, hpD.1.2⟩, ψ, ⟨⟨⇑Aε ∘ f, ?_, fun x => ?_⟩,
    ⟨g ∘ ⇑Bε, ?_, fun y => ?_⟩⟩, ?_, fun x => ?_⟩
  · refine (TauCeti.isPLOn_continuousAffineMap Aε univ).comp (hf.mono ?_) (subset_univ _)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1.1, hx.2.1⟩, rfl⟩
  · change Aε (f (coords (i x : OrdReal P))) = ε⁻¹ • (φ (i x) : Fin r → ℝ)
    rw [hfφ (i x)]; rfl
  · refine hg.comp (TauCeti.isPLOn_continuousAffineMap Bε _) fun y hy => ?_
    exact hballD (hsmul' y hy)
  · change g (Bε y) = coords ((φ.symm _ : ↥(X ∩ U)) : OrdReal P)
    exact hgφ ⟨_, _⟩
  · change ε⁻¹ • (φ (i ⟨p, _⟩) : Fin r → ℝ) = 0
    have : i ⟨p, hpD.1⟩ = ⟨p, hp⟩ := rfl
    rw [this, h0, smul_zero]
  · change (x : OrdReal P) ∈ A ↔ ε⁻¹ • (φ (i x) : Fin r → ℝ) ∈ coordinatePlane r s
    rw [smul_mem_coordinatePlane_iff (inv_ne_zero hε.ne')]
    exact hm (i x)

/-- Local flatness is local: for an open `O ∋ p` it holds in `X ∩ O` exactly when it holds in
`X`. -/
theorem locallyFlatAt_inter_isOpen_iff {X A O : Set (OrdReal P)} (hO : IsOpen O) {p : OrdReal P}
    (hpO : p ∈ O) {r s : ℕ} : LocallyFlatAt (X ∩ O) A p r s ↔ LocallyFlatAt X A p r s :=
  ⟨LocallyFlatAt.of_inter_isOpen hO, LocallyFlatAt.inter_isOpen hO hpO⟩

/-! ### Invariance under PL homeomorphisms -/

section Invariance

variable {X A : Set (OrdReal P)} {X' A' : Set (OrdReal Q)} (H : OrdReal P ≃ₜ OrdReal Q)

/-- Charts of marked pairs are carried by a homeomorphism `H` that is PL both ways on the pairs
and carries `X` onto `X'` and `A` onto `A'`. -/
theorem ChartAt.of_preimage (hX : X = H ⁻¹' X') (hA : A = H ⁻¹' A') (hH : IsPLOnCells H X)
    (hH' : IsPLOnCells H.symm X') {p : OrdReal P} {r s : ℕ} {Z : Set (Fin r → ℝ)}
    (h : ChartAt X A p Z s) : ChartAt X' A' (H p) Z s := by
  obtain ⟨U, hU, hp, φ, hφ, h0, hm⟩ := h
  have hS : X ∩ U = H ⁻¹' (X' ∩ H.symm ⁻¹' U) := by
    ext x; simp [hX]
  refine ⟨H.symm ⁻¹' U, hU.preimage H.symm.continuous, ?_, (H.sets hS).symm.trans φ,
    hφ.of_preimage H hS (hH.mono inter_subset_left) (hH'.mono inter_subset_left), ?_, ?_⟩
  · have h1 := hp.1
    rw [hX] at h1
    exact ⟨h1, by simpa using hp.2⟩
  · rw [Homeomorph.trans_apply]
    convert h0 using 3
    exact Subtype.ext (H.symm_apply_apply p)
  · intro y
    rw [Homeomorph.trans_apply, ← hm]
    change (y : OrdReal Q) ∈ A' ↔ H.symm y ∈ A
    rw [hA, mem_preimage, H.apply_symm_apply]

lemma preimage_symm_of_preimage {X : Set (OrdReal P)} {X' : Set (OrdReal Q)}
    (hX : X = H ⁻¹' X') : X' = H.symm ⁻¹' X := by
  rw [hX, ← preimage_comp, Homeomorph.self_comp_symm, preimage_id]

/-- Charts of marked pairs are invariant under a homeomorphism PL both ways on the pairs. -/
theorem chartAt_iff_of_preimage (hX : X = H ⁻¹' X') (hA : A = H ⁻¹' A') (hH : IsPLOnCells H X)
    (hH' : IsPLOnCells H.symm X') {p : OrdReal P} {r s : ℕ} {Z : Set (Fin r → ℝ)} :
    ChartAt X A p Z s ↔ ChartAt X' A' (H p) Z s := by
  refine ⟨ChartAt.of_preimage H hX hA hH hH', fun h => ?_⟩
  have h' := ChartAt.of_preimage H.symm (preimage_symm_of_preimage H hX)
    (preimage_symm_of_preimage H hA) hH' (by simpa using hH) h
  simpa using h'

/-- Local flatness is invariant under a homeomorphism PL both ways on the pairs. -/
theorem locallyFlatAt_iff_of_preimage (hX : X = H ⁻¹' X') (hA : A = H ⁻¹' A')
    (hH : IsPLOnCells H X) (hH' : IsPLOnCells H.symm X') {p : OrdReal P} {r s : ℕ} :
    LocallyFlatAt X A p r s ↔ LocallyFlatAt X' A' (H p) r s :=
  chartAt_iff_of_preimage H hX hA hH hH'

/-- Proper flat charts are invariant under a homeomorphism PL both ways on the pairs. -/
theorem properFlatCharts_iff_of_preimage {bX bA : Set (OrdReal P)} {bX' bA' : Set (OrdReal Q)}
    (hX : X = H ⁻¹' X') (hA : A = H ⁻¹' A') (hbX : bX = H ⁻¹' bX') (hbA : bA = H ⁻¹' bA')
    (hH : IsPLOnCells H X) (hH' : IsPLOnCells H.symm X') {r s : ℕ} :
    ProperFlatCharts X A bX bA r s ↔ ProperFlatCharts X' A' bX' bA' r s := by
  have hX' := preimage_symm_of_preimage H hX
  have hA' := preimage_symm_of_preimage H hA
  have hbX' := preimage_symm_of_preimage H hbX
  have hbA' := preimage_symm_of_preimage H hbA
  have hc {Z : Set (Fin r → ℝ)} (q : OrdReal Q) :
      ChartAt X A (H.symm q) Z s ↔ ChartAt X' A' q Z s := by
    rw [chartAt_iff_of_preimage H hX hA hH hH', H.apply_symm_apply]
  unfold ProperFlatCharts LocallyFlatAt
  subst hX hA hbX hbA
  refine and_congr Iff.rfl (and_congr ⟨fun h => ?_, fun h => preimage_mono h⟩ (and_congr ?_
    (and_congr ?_ (and_congr ?_ ?_))))
  · intro q hq
    simpa using h (show H.symm q ∈ H ⁻¹' A' by simpa using hq)
  · rw [← preimage_inter]
    exact H.surjective.preimage_injective.eq_iff
  · refine imp_congr ?_ Iff.rfl
    exact ⟨fun ⟨x, hx⟩ => ⟨H x, hx⟩, fun ⟨y, hy⟩ => ⟨H.symm y, by simpa using hy⟩⟩
  · refine ⟨fun h q hq => (hc q).mp (h _ (by simpa using hq)), fun h x hx => ?_⟩
    simpa using (hc (H x)).mpr (h _ hx)
  · refine ⟨fun h q hq => (hc q).mp (h _ (by simpa using hq)), fun h x hx => ?_⟩
    simpa using (hc (H x)).mpr (h _ hx)

/-- Standard sphere pairs are invariant under a homeomorphism PL both ways on the pairs. -/
theorem StandardSpherePair.of_preimage (hX : X = H ⁻¹' X') (hA : A = H ⁻¹' A')
    (hH : IsPLOnCells H X) (hH' : IsPLOnCells H.symm X') {r s : ℕ}
    (h : StandardSpherePair X A r s) : StandardSpherePair X' A' r s := by
  obtain ⟨φ, hφ, hm⟩ := h
  refine ⟨(H.sets hX).symm.trans φ, hφ.of_preimage H hX hH hH', fun y => ?_⟩
  rw [Homeomorph.trans_apply, ← hm]
  change (y : OrdReal Q) ∈ A' ↔ H.symm y ∈ A
  rw [hA, mem_preimage, H.apply_symm_apply]

theorem standardSpherePair_iff_of_preimage (hX : X = H ⁻¹' X') (hA : A = H ⁻¹' A')
    (hH : IsPLOnCells H X) (hH' : IsPLOnCells H.symm X') {r s : ℕ} :
    StandardSpherePair X A r s ↔ StandardSpherePair X' A' r s :=
  ⟨StandardSpherePair.of_preimage H hX hA hH hH',
    StandardSpherePair.of_preimage H.symm (preimage_symm_of_preimage H hX)
      (preimage_symm_of_preimage H hA) hH' (by simpa using hH)⟩

end Invariance

end FCT.Geometry
