module

public import FCT.Geometry.MarkedPair
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Marked sets with proper flat charts are topological manifolds with boundary

Wei's transfer thesis, Prop 3.34 (the Mathlib clause, `marked_manifold`, statement only);
`docs/ReferenceResults.md` row GE10.  If a marked pair `(X, A)` in a realisation `|Δ P|` has proper
flat charts in dimensions `(r, s)` with boundary `∂A` (`ProperFlatCharts X A ∂X ∂A r s`), then
`A`, with the subspace topology, is a Mathlib topological manifold with boundary modelled on
`EuclideanHalfSpace s`, whose manifold interior and boundary are `A \ ∂A` and `∂A`
(`ProperFlatCharts.exists_isManifold`).

A chart of `(X, A)` onto a model `Z ⊆ ℝʳ` carrying `A` onto the coordinate plane `ℝˢ` restricts
to a homeomorphism of an open neighbourhood in `A` with the part of `Z` in `ℝˢ`, read in `ℝˢ`
through the inclusion `planeIncl : ℝˢ → ℝʳ` (`ChartAt.exists_homeomorph_planeIncl`).  The open cube
and the half cube of `ℝˢ` are open in `EuclideanHalfSpace s`: the half cube as it is, and the open
cube after the translation by `2` in every coordinate, which moves it into the interior
(`isOpenEmbedding_halfDiskToHalfSpace`, `isOpenEmbedding_openDiskToHalfSpace`).  An open
embedding of an open neighbourhood of every point into the model is an atlas
(`chartedSpaceOfIsOpenEmbedding`), and every charted space is a `C⁰` manifold.  The preferred
chart at a point of `∂A` sends it to `0`, on the frontier of the half-space, and the preferred chart
at a point of `A \ ∂A` sends it to the constant `2`, in its interior.

Only Mathlib is imported (with the sibling `FCT.Geometry.MarkedPair`).  Upstream, the atlas
constructions would live in Mathlib's namespaces, as `IsOpenEmbedding.toOpenPartialHomeomorph`
for an open source and `ChartedSpace.ofIsOpenEmbedding`.
-/

@[expose] public section

open Set Topology Metric
open scoped Manifold

namespace FCT.Geometry

/-! ### Atlases from open embeddings -/

section Atlas

variable {S H : Type*} [TopologicalSpace S] [TopologicalSpace H]

/-- The open partial homeomorphism of `S` with source the open set `W`, given by an open embedding
`g` of `W` into `H`.  The point `x ∈ W` only witnesses that `W` is nonempty. -/
noncomputable def openPartialHomeomorphOfIsOpen {W : Set S}
    (hW : IsOpen W) (x : W) {g : W → H} (hg : IsOpenEmbedding g) : OpenPartialHomeomorph S H :=
  haveI : Nonempty W := ⟨x⟩
  (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨W, hW⟩ ⟨x⟩).symm.trans
    (hg.toOpenPartialHomeomorph g)

section

variable {W : Set S} (hW : IsOpen W) (x : W) {g : W → H} (hg : IsOpenEmbedding g)

@[simp]
theorem openPartialHomeomorphOfIsOpen_source :
    (openPartialHomeomorphOfIsOpen hW x hg).source = W := by
  simp [openPartialHomeomorphOfIsOpen]

theorem openPartialHomeomorphOfIsOpen_apply (y : W) :
    openPartialHomeomorphOfIsOpen hW x hg y = g y := by
  have : Nonempty W := ⟨x⟩
  change hg.toOpenPartialHomeomorph g
    ((TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨W, hW⟩ ⟨x⟩).symm (y : S)) = g y
  have : (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨W, hW⟩ ⟨x⟩).symm (y : S) = y :=
    (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨W, hW⟩ ⟨x⟩).left_inv (mem_univ y)
  rw [this, IsOpenEmbedding.toOpenPartialHomeomorph_apply]

end

/-- **An atlas from open embeddings**: if every point `x` of `S` has an open neighbourhood `W x`
with an open embedding `g x : W x → H`, these give a charted space on `S` modelled on `H`, whose
preferred chart at `x` is `g x` on `W x`. -/
@[instance_reducible]
noncomputable def chartedSpaceOfIsOpenEmbedding (W : S → Set S) (hW : ∀ x, IsOpen (W x))
    (hxW : ∀ x, x ∈ W x) (g : ∀ x, W x → H) (hg : ∀ x, IsOpenEmbedding (g x)) :
    ChartedSpace H S where
  atlas := range fun x => openPartialHomeomorphOfIsOpen (hW x) ⟨x, hxW x⟩ (hg x)
  chartAt x := openPartialHomeomorphOfIsOpen (hW x) ⟨x, hxW x⟩ (hg x)
  mem_chart_source x := by simpa using hxW x
  chart_mem_atlas x := mem_range_self x

/-- The preferred chart of `chartedSpaceOfIsOpenEmbedding` at `x` sends `x` to `g x x`. -/
theorem chartedSpaceOfIsOpenEmbedding_chartAt_self (W : S → Set S) (hW : ∀ x, IsOpen (W x))
    (hxW : ∀ x, x ∈ W x) (g : ∀ x, W x → H) (hg : ∀ x, IsOpenEmbedding (g x)) (x : S) :
    @chartAt H _ S _ (chartedSpaceOfIsOpenEmbedding W hW hxW g hg) x x = g x ⟨x, hxW x⟩ :=
  openPartialHomeomorphOfIsOpen_apply (hW x) ⟨x, hxW x⟩ (hg x) ⟨x, hxW x⟩

end Atlas

/-! ### The coordinate plane as `ℝˢ` -/

section Plane

variable {r s : ℕ}

/-- The inclusion `ℝˢ → ℝʳ` of the first `s` coordinates, extending by zero, for `s ≤ r`. Its
range is `coordinatePlane r s`. -/
def planeIncl (x : Fin s → ℝ) : Fin r → ℝ :=
  fun i => if hi : i.val < s then x ⟨i, hi⟩ else 0

/-- The projection `ℝʳ → ℝˢ` onto the first `s` coordinates, for `s ≤ r`. -/
def planeProj (h : s ≤ r) (y : Fin r → ℝ) : Fin s → ℝ :=
  fun j => y (Fin.castLE h j)

theorem continuous_planeIncl : Continuous (planeIncl : (Fin s → ℝ) → Fin r → ℝ) :=
  continuous_pi fun i => by
    unfold planeIncl
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

theorem continuous_planeProj (h : s ≤ r) : Continuous (planeProj h) :=
  continuous_pi fun _ => continuous_apply _

theorem planeIncl_mem_coordinatePlane (x : Fin s → ℝ) :
    planeIncl x ∈ coordinatePlane r s := fun i hi => by
  simp [planeIncl, not_lt.mpr hi]

@[simp]
theorem planeProj_planeIncl (h : s ≤ r) (x : Fin s → ℝ) : planeProj h (planeIncl x) = x := by
  ext j
  simp [planeProj, planeIncl]

theorem planeIncl_planeProj (h : s ≤ r) {y : Fin r → ℝ} (hy : y ∈ coordinatePlane r s) :
    planeIncl (planeProj h y) = y := by
  ext i
  by_cases hi : i.val < s
  · simp [planeIncl, planeProj, hi]
  · simp [planeIncl, hi, hy i (not_lt.mp hi)]

theorem planeIncl_mem_openDisk_iff (h : s ≤ r) {x : Fin s → ℝ} :
    planeIncl x ∈ openDisk r ↔ x ∈ openDisk s := by
  simp only [openDisk, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  refine ⟨fun hx j => by simpa [planeIncl] using hx (Fin.castLE h j), fun hx i => ?_⟩
  by_cases hi : i.val < s
  · simpa [planeIncl, hi] using hx ⟨i, hi⟩
  · simp [planeIncl, hi]

theorem planeIncl_mem_halfDisk_iff (h : s ≤ r) (hs : 0 < s) {x : Fin s → ℝ} :
    planeIncl x ∈ halfDisk r ↔ x ∈ halfDisk s := by
  refine and_congr (planeIncl_mem_openDisk_iff h) ⟨fun hx j hj => ?_, fun hx i hi => ?_⟩
  · obtain rfl : j = ⟨0, hs⟩ := Fin.ext hj
    simpa [planeIncl, hs] using hx (Fin.castLE h ⟨0, hs⟩) rfl
  · simpa [planeIncl, hi, hs] using hx ⟨0, hs⟩ rfl

end Plane

/-! ### Charts of the marked set -/

section Restrict

variable {P : Type*} [PartialOrder P]

/-- **A chart of `(X, A)` restricts to `A`.**  A chart of the pair `(X, A)` at `p ∈ A ⊆ X` onto
`Z ⊆ ℝʳ`, carrying `A` onto `ℝˢ`, gives a homeomorphism of an open neighbourhood of `p` in `A`
with the part of `Z` in `ℝˢ`, read in `ℝˢ` through `planeIncl`, sending `p` to `0`. -/
theorem ChartAt.exists_homeomorph_planeIncl {X A : Set (OrdReal P)} (hAX : A ⊆ X)
    {p : OrdReal P} (hp : p ∈ A) {r s : ℕ} {Z : Set (Fin r → ℝ)} (h : ChartAt X A p Z s)
    (hsr : s ≤ r) :
    ∃ W : Set A, IsOpen W ∧ ∃ hpW : (⟨p, hp⟩ : A) ∈ W,
      ∃ f : W ≃ₜ (planeIncl (s := s) ⁻¹' Z), (f ⟨⟨p, hp⟩, hpW⟩ : Fin s → ℝ) = 0 := by
  obtain ⟨U, hU, hpXU, φ, -, hp0, hm⟩ := h
  let i : (Subtype.val ⁻¹' U : Set A) → ↥(X ∩ U) := fun w => ⟨w.1.1, hAX w.1.2, w.2⟩
  have hi : Continuous i :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk fun w => ⟨hAX w.1.2, w.2⟩
  have hplane (w : (Subtype.val ⁻¹' U : Set A)) : (φ (i w) : Fin r → ℝ) ∈ coordinatePlane r s :=
    (hm (i w)).1 w.1.2
  have hZ (z : planeIncl (s := s) ⁻¹' Z) : planeIncl (z : Fin s → ℝ) ∈ Z := z.2
  have hA (z : planeIncl (s := s) ⁻¹' Z) : (φ.symm ⟨_, hZ z⟩ : OrdReal P) ∈ A := by
    rw [hm, φ.apply_symm_apply]
    exact planeIncl_mem_coordinatePlane (r := r) (z : Fin s → ℝ)
  have hF (w : (Subtype.val ⁻¹' U : Set A)) :
      planeProj hsr (φ (i w) : Fin r → ℝ) ∈ planeIncl (s := s) ⁻¹' Z := by
    change planeIncl _ ∈ Z
    rw [planeIncl_planeProj hsr (hplane w)]
    exact (φ (i w)).2
  have hG : Continuous fun z : planeIncl (s := s) ⁻¹' Z => (φ.symm ⟨_, hZ z⟩ : OrdReal P) :=
    continuous_subtypeVal.comp (φ.symm.continuous.comp
      ((continuous_planeIncl.comp continuous_subtypeVal).subtype_mk hZ))
  let f : (Subtype.val ⁻¹' U : Set A) ≃ₜ (planeIncl (s := s) ⁻¹' Z) :=
    { toFun := fun w => ⟨_, hF w⟩
      invFun := fun z => ⟨⟨φ.symm ⟨_, hZ z⟩, hA z⟩, (φ.symm ⟨_, hZ z⟩).2.2⟩
      left_inv := fun w => by
        have key (y : Fin r → ℝ) (hy : y ∈ Z) (e : y = φ (i w)) :
            (φ.symm ⟨y, hy⟩ : OrdReal P) = w.1.1 := by
          rw [show (⟨y, hy⟩ : Z) = φ (i w) from Subtype.ext e, Homeomorph.symm_apply_apply]
        exact Subtype.ext (Subtype.ext (key _ _ (planeIncl_planeProj hsr (hplane w))))
      right_inv := fun z => by
        apply Subtype.ext
        change planeProj hsr (φ (φ.symm ⟨_, hZ z⟩) : Fin r → ℝ) = z
        rw [φ.apply_symm_apply, planeProj_planeIncl]
      continuous_toFun := ((continuous_planeProj hsr).comp
        (continuous_subtypeVal.comp (φ.continuous.comp hi))).subtype_mk hF
      continuous_invFun := (hG.subtype_mk hA).subtype_mk fun z => (φ.symm ⟨_, hZ z⟩).2.2 }
  refine ⟨_, hU.preimage continuous_subtypeVal, hpXU.2, f, ?_⟩
  change planeProj hsr (φ ⟨p, hpXU⟩ : Fin r → ℝ) = 0
  rw [hp0]
  rfl

end Restrict

/-! ### The cubes in the Euclidean half-space -/

section Model

variable {s : ℕ} [NeZero s]

/-- The half cube of `ℝˢ`, read in Mathlib's `EuclideanHalfSpace s`. -/
noncomputable def halfDiskToHalfSpace (y : halfDisk s) : EuclideanHalfSpace s :=
  ⟨WithLp.toLp 2 y.1, y.2.2 0 rfl⟩

/-- The translate of the open cube of `ℝˢ` by `2` in every coordinate, read in Mathlib's
`EuclideanHalfSpace s`; it lies in the interior `{x | 0 < x 0}`. -/
noncomputable def openDiskToHalfSpace (y : openDisk s) : EuclideanHalfSpace s :=
  ⟨WithLp.toLp 2 (y.1 + fun _ => 2), by
    have h := (norm_le_pi_norm y.1 0).trans_lt (mem_ball_zero_iff.1 y.2)
    rw [Real.norm_eq_abs] at h
    change 0 ≤ y.1 0 + 2
    linarith [(abs_lt.1 h).1]⟩

theorem openDiskToHalfSpace_pos (y : openDisk s) : 0 < (openDiskToHalfSpace y).1 0 := by
  have h := (norm_le_pi_norm y.1 0).trans_lt (mem_ball_zero_iff.1 y.2)
  rw [Real.norm_eq_abs] at h
  change 0 < y.1 0 + 2
  linarith [(abs_lt.1 h).1]

/-- A map into `EuclideanHalfSpace s` whose composite with the inclusion is an embedding is an
embedding. -/
private theorem isEmbedding_of_val {Y : Type*} [TopologicalSpace Y] {g : Y → EuclideanHalfSpace s}
    (hg : IsEmbedding (Subtype.val ∘ g)) : IsEmbedding g :=
  IsEmbedding.of_comp (continuous_induced_rng.2 hg.continuous) continuous_subtypeVal hg

theorem isOpenEmbedding_halfDiskToHalfSpace :
    IsOpenEmbedding (halfDiskToHalfSpace (s := s)) := by
  refine ⟨isEmbedding_of_val ((PiLp.homeomorph 2 _).symm.isEmbedding.comp IsEmbedding.subtypeVal),
    ?_⟩
  have : range (halfDiskToHalfSpace (s := s)) =
      (fun z : EuclideanHalfSpace s => WithLp.ofLp z.1) ⁻¹' openDisk s := by
    ext z
    refine ⟨?_, fun hz => ⟨⟨WithLp.ofLp z.1, hz, fun i hi => ?_⟩, rfl⟩⟩
    · rintro ⟨y, rfl⟩
      exact y.2.1
    · obtain rfl : i = 0 := Fin.ext hi
      exact z.2
  rw [this]
  exact (isOpen_openDisk s).preimage
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)

theorem isOpenEmbedding_openDiskToHalfSpace :
    IsOpenEmbedding (openDiskToHalfSpace (s := s)) := by
  refine ⟨isEmbedding_of_val (((PiLp.homeomorph 2 _).symm.isEmbedding.comp
    (Homeomorph.addRight fun _ => (2 : ℝ)).isEmbedding).comp IsEmbedding.subtypeVal), ?_⟩
  have : range (openDiskToHalfSpace (s := s)) =
      (fun z : EuclideanHalfSpace s => WithLp.ofLp z.1 - fun _ => 2) ⁻¹' openDisk s := by
    ext z
    refine ⟨?_, fun hz => ⟨⟨_, hz⟩, Subtype.ext ?_⟩⟩
    · rintro ⟨y, rfl⟩
      change (y.1 + fun _ => 2) - (fun _ => 2) ∈ openDisk s
      rw [add_sub_cancel_right]
      exact y.2
    · change WithLp.toLp 2 ((WithLp.ofLp z.1 - fun _ => 2) + fun _ => 2) = z.1
      rw [sub_add_cancel, WithLp.toLp_ofLp]
  rw [this]
  exact (isOpen_openDisk s).preimage
    (((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal).sub continuous_const)

end Model

/-! ### The manifold structure -/

section Manifold

variable {P : Type*} [PartialOrder P] {X A bX bA : Set (OrdReal P)} {r s : ℕ} [NeZero s]

/-- Every point of the marked set has an open neighbourhood in it with an open embedding into the
half-space, sending the point onto the boundary hyperplane exactly when it lies in `∂A`. -/
theorem ProperFlatCharts.exists_isOpenEmbedding (h : ProperFlatCharts X A bX bA r s) (p : A) :
    ∃ W : Set A, IsOpen W ∧ ∃ hpW : p ∈ W, ∃ g : W → EuclideanHalfSpace s,
      IsOpenEmbedding g ∧ ((g ⟨p, hpW⟩).1 0 = 0 ↔ (p : OrdReal P) ∈ bA) := by
  obtain ⟨hsr, hAX, -, -, hint, hbd⟩ := h
  by_cases hp : (p : OrdReal P) ∈ bA
  · obtain ⟨W, hW, hpW, f, hf0⟩ :=
      (hbd p hp).exists_homeomorph_planeIncl hAX p.2 hsr.le
    have he : planeIncl ⁻¹' halfDisk r = halfDisk s :=
      ext fun _ => planeIncl_mem_halfDisk_iff hsr.le (Nat.pos_of_ne_zero (NeZero.ne s))
    let f' := f.trans (Homeomorph.setCongr he)
    refine ⟨W, hW, hpW, halfDiskToHalfSpace ∘ f',
      isOpenEmbedding_halfDiskToHalfSpace.comp f'.isOpenEmbedding, iff_of_true ?_ hp⟩
    change (f ⟨p, hpW⟩ : Fin s → ℝ) 0 = 0
    rw [hf0]
    rfl
  · obtain ⟨W, hW, hpW, f, -⟩ :=
      (hint p ⟨p.2, hp⟩).exists_homeomorph_planeIncl hAX p.2 hsr.le
    have he : planeIncl ⁻¹' openDisk r = openDisk s :=
      ext fun _ => planeIncl_mem_openDisk_iff hsr.le
    let f' := f.trans (Homeomorph.setCongr he)
    exact ⟨W, hW, hpW, openDiskToHalfSpace ∘ f',
      isOpenEmbedding_openDiskToHalfSpace.comp f'.isOpenEmbedding,
      iff_of_false (openDiskToHalfSpace_pos _).ne' hp⟩

/-- **Marked sets with proper flat charts are manifolds with boundary** (the Mathlib clause of
Wei's Prop 3.34, `marked_manifold`): if `(X, A)` has proper flat charts in dimensions `(r, s)` with
boundary `∂A`, then `A` carries a charted space on `EuclideanHalfSpace s` making it a topological
manifold with boundary whose manifold interior is `A \ ∂A` and whose manifold boundary is `∂A`. -/
theorem ProperFlatCharts.exists_isManifold (h : ProperFlatCharts X A bX bA r s) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace s) A,
      IsManifold (𝓡∂ s) 0 A ∧ (𝓡∂ s).interior A = Subtype.val ⁻¹' (A \ bA) ∧
        (𝓡∂ s).boundary A = Subtype.val ⁻¹' bA := by
  choose W hW hpW g hg hbd using h.exists_isOpenEmbedding
  let c := chartedSpaceOfIsOpenEmbedding W hW hpW g hg
  have hb : (𝓡∂ s).boundary A = Subtype.val ⁻¹' bA := by
    ext p
    change (𝓡∂ s).IsBoundaryPoint p ↔ _
    rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_coe, Function.comp_apply,
      chartedSpaceOfIsOpenEmbedding_chartAt_self, frontier_range_modelWithCornersEuclideanHalfSpace,
      mem_ofPred_eq, modelWithCornersEuclideanHalfSpace_apply, eq_comm, hbd]
    rfl
  refine ⟨c, inferInstance, ?_, hb⟩
  rw [← ModelWithCorners.compl_boundary, hb]
  ext p
  simp

end Manifold

end FCT.Geometry
