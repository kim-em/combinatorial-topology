module

public import FCT.Geometry.ApexCertificate
public import FCT.Geometry.CubeHomogeneity
public import FCT.Geometry.StarChart
public import FCT.Tangle.LowDimSingularities

/-!
# Zero-dimensional tangles over a point

A `0`-CMD over a one-point base is a `0`-tangle as soon as its tower is fibrewise open, and its
realised marked set is the finite set of vertices of its marked cells (the tower half of W's
`FramingExistence.zero_dimensional`, compare W `PointTangleFraming.point_tangle_framing`).

* A cell of total dimension `0` has nothing above it in the completion
  (`STower.Ioi_completion_incl_eq_empty`).  So for a set `Q` of such cells the retraction pulls
  `Q` back to its image, which is an antichain, and the realised marked set of `Q` is the set of
  vertices of the image (`STower.extMarkedImage_eq_image_vertex`).  It equals the marked image,
  lies in the old part, and has as many points as `Q` (`STower.ncard_extMarkedImage`).
* **A finite subset of the open part of a closed cube chart is flat in dimension `0`**
  (`FCT.Geometry.locallyFlatAt_zero_of_finite`): a cube move takes the point to the centre, and the
  restriction of the chart to the complement of the other points is a chart onto an open set
  (`FCT.Geometry.restrictChart`) carrying the finite set onto the origin, which is the marked plane
  `ℝ⁰` (`LocallyFlatAt.of_isOpen`).  With the ambient cube of Prop 3.34 (`STower.exists_closedDisk`)
  this makes such a `Q` flat (`STower.isFlatMarked_zero`).
* **Every `0`-CMD of a fibrewise open tower over a one-point base is a `0`-tangle**
  (`LSTower.isTangle_zero_of_isCMDmn`), because marked cells of a `0`-CMD have dimension
  signature zero (`LSTower.IsCMDmn.totalDim_dimSig_eq_zero`).  Its realised marked set is finite,
  lies in the old part and has as many points as there are marked cells
  (`LSTower.IsCMDmn.extMarkedImage_marked`).

Row GE19 of `docs/ReferenceResults.md`.
-/

@[expose] public section

open Set Topology FCT.Geometry TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P] {V : Type*} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V]

/-- The image of a subset `Y` of a realisation under a chart of the whole realisation. -/
def chartImage {Z : Set V} (φ : (univ : Set (OrdReal P)) ≃ₜ Z) (Y : Set (OrdReal P)) : Set V :=
  {v | ∃ h : v ∈ Z, (φ.symm ⟨v, h⟩ : OrdReal P) ∈ Y}

/-- **The restriction of a chart of the whole realisation** to a subset, onto its image. -/
noncomputable def restrictChart {Z : Set V} (φ : (univ : Set (OrdReal P)) ≃ₜ Z)
    (Y : Set (OrdReal P)) : Y ≃ₜ chartImage φ Y where
  toFun y := ⟨φ ⟨y, mem_univ _⟩, (φ _).2, by simp⟩
  invFun w := ⟨φ.symm ⟨w, w.2.1⟩, w.2.2⟩
  left_inv y := by simp
  right_inv w := by simp
  continuous_toFun := (continuous_subtypeVal.comp
    (φ.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp
    (φ.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _

omit [AddCommGroup V] [Module ℝ V] in
lemma restrictChart_apply {Z : Set V} (φ : (univ : Set (OrdReal P)) ≃ₜ Z) (Y : Set (OrdReal P))
    (y : Y) : (restrictChart φ Y y : V) = φ ⟨y, mem_univ _⟩ := rfl

/-- The restriction of a PL chart is a PL chart. -/
theorem isPLChart_restrictChart {Z : Set V} {φ : (univ : Set (OrdReal P)) ≃ₜ Z}
    (hφ : IsPLChart univ Z φ) (Y : Set (OrdReal P)) :
    IsPLChart Y (chartImage φ Y) (restrictChart φ Y) := by
  obtain ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩ := hφ
  exact ⟨⟨f, hf.mono (image_mono (subset_univ _)), fun y => hfφ ⟨y, mem_univ _⟩⟩,
    ⟨g, hg.mono fun _ hv => hv.1, fun w => hgφ ⟨w, w.2.1⟩⟩⟩

variable {n : ℕ}

lemma coordinatePlane_zero : coordinatePlane n 0 = {0} := by
  ext v
  simp only [coordinatePlane, zero_le, true_implies, mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- **Finite subsets of the open part of a closed cube chart are flat in dimension `0`.**  Let
`φ` chart the whole realisation onto the closed cube, carrying `X` onto the open cube.  A cube
move takes `φ p` to the centre, and the restriction of the chart to the complement of the other
points of `S` is a chart onto an open set carrying `S` onto the origin. -/
theorem locallyFlatAt_zero_of_finite (hn : 0 < n) {X S : Set (OrdReal P)}
    {φ : (univ : Set (OrdReal P)) ≃ₜ closedDisk n} (hφ : IsPLChart univ (closedDisk n) φ)
    (hX : ∀ x : (univ : Set (OrdReal P)), (x : OrdReal P) ∈ X ↔ (φ x : Fin n → ℝ) ∈ openDisk n)
    (hS : S.Finite) (hSX : S ⊆ X) {p : OrdReal P} (hp : p ∈ S) : LocallyFlatAt X S p n 0 := by
  obtain ⟨e, he, hep⟩ := exists_cubeMove_of_ncard_eq hn (finite_singleton
    (φ ⟨p, mem_univ _⟩ : Fin n → ℝ)) (finite_singleton 0)
    (singleton_subset_iff.2 ((hX ⟨p, mem_univ _⟩).1 (hSX hp)))
    (singleton_subset_iff.2 (zero_mem_openDisk n)) (by simp)
  set ψ := φ.trans he.homeomorph with hψdef
  have hψ : IsPLChart univ (closedDisk n) ψ := hφ.trans_isPLEquiv he.isPLEquiv_homeomorph
  have hψv (x : (univ : Set (OrdReal P))) : (ψ x : Fin n → ℝ) = e (φ x) :=
    he.homeomorph_apply _
  have hψX (x : (univ : Set (OrdReal P))) :
      (x : OrdReal P) ∈ X ↔ (ψ x : Fin n → ℝ) ∈ openDisk n := by
    rw [hX, hψv]
    simp only [openDisk, Metric.mem_ball, dist_zero_right]
    exact (he.norm_lt_one_iff _).symm
  have hψp : (ψ ⟨p, mem_univ _⟩ : Fin n → ℝ) = 0 := by
    rw [hψv]; exact (hep _).1 rfl
  set U : Set (OrdReal P) := (S \ {p})ᶜ with hUdef
  have hU : IsOpen U := (hS.sdiff.isClosed).isOpen_compl
  have hpU : p ∈ X ∩ U := ⟨hSX hp, fun h => h.2 rfl⟩
  -- the image of `X ∩ U` is the open cube minus the images of the other points
  have hW : chartImage ψ (X ∩ U) = openDisk n \
      ((fun x : OrdReal P => (ψ ⟨x, mem_univ _⟩ : Fin n → ℝ)) '' (S \ {p})) := by
    ext v
    constructor
    · rintro ⟨hv, hvX, hvU⟩
      have hψs : (ψ ⟨(ψ.symm ⟨v, hv⟩ : OrdReal P), mem_univ _⟩ : Fin n → ℝ) = v := by
        simp
      refine ⟨hψs ▸ (hψX _).1 hvX, ?_⟩
      rintro ⟨x, hx, hxv⟩
      refine hvU ?_
      have : (⟨x, mem_univ _⟩ : (univ : Set (OrdReal P))) = ψ.symm ⟨v, hv⟩ := by
        rw [Homeomorph.eq_symm_apply]; exact Subtype.ext hxv
      rw [← this]; exact hx
    · rintro ⟨hvD, hvS⟩
      have hv : v ∈ closedDisk n := Metric.ball_subset_closedBall hvD
      refine ⟨hv, (hψX _).2 (by simpa using hvD), fun hS' => hvS ⟨_, hS', by simp⟩⟩
  have hWo : IsOpen (chartImage ψ (X ∩ U)) := by
    rw [hW]
    exact (isOpen_openDisk n).sdiff ((hS.sdiff.image _).isClosed)
  refine LocallyFlatAt.of_isOpen hU hpU hWo (restrictChart ψ (X ∩ U))
    (isPLChart_restrictChart hψ _) ?_ fun x => ?_
  · rw [restrictChart_apply, coordinatePlane_zero, mem_singleton_iff]
    exact hψp
  · rw [restrictChart_apply, coordinatePlane_zero, mem_singleton_iff, ← hψp]
    constructor
    · intro hxS
      have : (x : OrdReal P) = p := by
        by_contra hne
        exact x.2.2 ⟨hxS, hne⟩
      simp only [this]
    · intro h
      have := congrArg Subtype.val (ψ.injective (Subtype.ext h))
      simp only at this
      rw [this]; exact hp

end FCT.Geometry

namespace FCT.Truss.STower

open STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{u}}
  (T : STower B n F)

/-- For cells of total dimension `0`, **the retraction pulls a set back to its image**: such a
cell has nothing above it in the completion. -/
theorem retr_preimage_eq_image {Q : Set F} (hQ : ∀ x ∈ Q, totalDim (T.dimSig x) = 0) :
    T.completion.retr ⁻¹' Q = T.completion.incl '' Q := by
  ext w
  constructor
  · intro hw
    refine ⟨_, hw, ?_⟩
    by_contra hne
    have h : w ∈ Ioi (T.completion.incl (T.completion.retr w)) :=
      lt_of_le_of_ne (T.completion.incl_retr_le w) hne
    rw [Ioi_completion_incl_eq_empty T (hQ _ hw)] at h
    exact h
  · rintro ⟨x, hx, rfl⟩
    simpa [mem_preimage, T.completion.retr_incl] using hx

/-- Cells of total dimension `0` form an antichain in the completion. -/
theorem isAntichain_image_incl {Q : Set F} (hQ : ∀ x ∈ Q, totalDim (T.dimSig x) = 0) :
    IsAntichain (· ≤ ·) (T.completion.incl '' Q) := by
  rintro _ ⟨x, hx, rfl⟩ b - hne hle
  have h : b ∈ Ioi (T.completion.incl x) := lt_of_le_of_ne hle hne
  rw [Ioi_completion_incl_eq_empty T (hQ x hx)] at h
  exact h

lemma isUpperSet_image_incl {Q : Set F} (hQ : ∀ x ∈ Q, totalDim (T.dimSig x) = 0) :
    IsUpperSet (T.completion.incl '' Q) := by
  rintro _ b hle ⟨x, hx, rfl⟩
  by_cases hne : T.completion.incl x = b
  · exact ⟨x, hx, hne⟩
  · have h : b ∈ Ioi (T.completion.incl x) := lt_of_le_of_ne hle hne
    rw [Ioi_completion_incl_eq_empty T (hQ x hx)] at h
    exact h.elim

/-- **The realised marked set of cells of total dimension `0` is their set of vertices.** -/
theorem extMarkedImage_eq_image_vertex {Q : Set F} (hQ : ∀ x ∈ Q, totalDim (T.dimSig x) = 0) :
    T.completion.extMarkedImage Q = vertex _ '' (T.completion.incl '' Q) := by
  rw [extMarkedImage, retr_preimage_eq_image T hQ, cellsOf_eq_spanned (isUpperSet_image_incl T hQ),
    spanned_eq_image_vertex (isAntichain_image_incl T hQ)]

/-- The realised marked set of cells of total dimension `0` is their marked image. -/
theorem extMarkedImage_eq_markedImage {Q : Set F} (hQ : ∀ x ∈ Q, totalDim (T.dimSig x) = 0) :
    T.completion.extMarkedImage Q = T.completion.markedImage Q := by
  rw [extMarkedImage, retr_preimage_eq_image T hQ, markedImage]

/-- The realised marked set of cells of total dimension `0` is finite. -/
theorem finite_extMarkedImage {Q : Set F} (hQ : ∀ x ∈ Q, totalDim (T.dimSig x) = 0) :
    (T.completion.extMarkedImage Q).Finite := by
  have := T.finite_top
  rw [extMarkedImage_eq_image_vertex T hQ]
  exact ((toFinite Q).image _).image _

/-- **The realised marked set of cells of total dimension `0` has one point per cell.** -/
theorem ncard_extMarkedImage {Q : Set F} (hQ : ∀ x ∈ Q, totalDim (T.dimSig x) = 0) :
    (T.completion.extMarkedImage Q).ncard = Q.ncard := by
  rw [extMarkedImage, retr_preimage_eq_image T hQ, cellsOf_eq_spanned (isUpperSet_image_incl T hQ),
    ncard_spanned (isAntichain_image_incl T hQ),
    ncard_image_of_injective _ T.completion.incl_injective]

/-- **Cells of total dimension `0` of a fibrewise open tower over a one-point base are flat in
dimension `0`.** -/
theorem isFlatMarked_zero [Nonempty B] (hT : T.IsFibOpen) (hn : 0 < n) {Q : Set F}
    (hQ : ∀ x ∈ Q, totalDim (T.dimSig x) = 0) : T.completion.IsFlatMarked Q n 0 := by
  obtain ⟨φ, hφ, hφo⟩ := exists_closedDisk T hT
  intro p hp
  refine locallyFlatAt_zero_of_finite hn hφ hφo ?_ (T.completion.markedImage_subset_oldPart Q) hp
  rw [← extMarkedImage_eq_markedImage T hQ]
  exact finite_extMarkedImage T hQ

end FCT.Truss.STower

namespace FCT.Truss.LSTower

open STower STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ}

/-- **The marked cells of a `0`-CMD have dimension signature zero.** -/
theorem IsCMDmn.totalDim_dimSig_eq_zero {A : LSTower B n Bool} (h : A.IsCMDmn 0) {x : A.top}
    (hx : A.label.obj x = true) : totalDim (A.tower.dimSig x) = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [h.dimSig_eq_zero hx i (Nat.zero_le _)]; rfl

/-- **Every `0`-CMD of a fibrewise open tower over a one-point base is a `0`-tangle.** -/
theorem isTangle_zero_of_isCMDmn [Finite B] [Subsingleton B] [Nonempty B] {A : LSTower B n Bool}
    (hA : A.tower.IsFibOpen) (h : A.IsCMDmn 0) : A.IsTangle 0 :=
  ⟨h, isFlatMarked_zero A.tower hA h.1 fun _ hx => h.totalDim_dimSig_eq_zero hx⟩

/-- **The realised marked set of a `0`-CMD over a one-point base** is finite, lies in the old part,
and has one point per marked cell. -/
theorem IsCMDmn.extMarkedImage_marked [Finite B] [Subsingleton B] {A : LSTower B n Bool}
    (h : A.IsCMDmn 0) :
    (A.tower.completion.extMarkedImage (marked A.label)).Finite ∧
      A.tower.completion.extMarkedImage (marked A.label) ⊆ A.tower.completion.oldPart ∧
      (A.tower.completion.extMarkedImage (marked A.label)).ncard = (marked A.label).ncard := by
  have hQ : ∀ x ∈ marked A.label, totalDim (A.tower.dimSig x) = 0 :=
    fun _ hx => h.totalDim_dimSig_eq_zero hx
  refine ⟨finite_extMarkedImage A.tower hQ, ?_, ncard_extMarkedImage A.tower hQ⟩
  rw [extMarkedImage_eq_markedImage A.tower hQ]
  exact A.tower.completion.markedImage_subset_oldPart _

end FCT.Truss.LSTower
