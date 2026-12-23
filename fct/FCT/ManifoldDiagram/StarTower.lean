module

public import FCT.ManifoldDiagram.StarFibre
public import FCT.ManifoldDiagram.ProductMesh
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# The shrunk-star tower (MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2, Thm. 2.3.3)

MD's proof of Thm. 2.3.3 uses the classifying submesh of the local brace `T^{≤x} ↪ T`.  The open
star of `x` is not a submesh in general (its band bounds are only semicontinuous, see
`FCT/ManifoldDiagram/StarFibre.lean`), so each level is shrunk.  This file assembles the shrunk
stars of all levels into a mesh tower, and uses it to show that framed conicality at a point
depends only on the labelled local brace of its cell.

* `StarBase σ x σ'`: a stratified open embedding `ι : B' → B` over a label map `ψ`, whose induced
  map of entrance path posets is an isomorphism `α : FPos σ' ≃o Set.Iic x`.  This is the shape of
  the inclusion of the shrunk stars of the lower levels into the original tower.
* `starLevel`: one level.  The shrunk open star of `x'` (`MeshFamily.shrink`) for given shrinking
  data, pulled back along `ι`; `ShrinkAt` (shrinking data with a given point of the open star
  between the bounds) and `nonempty_shrinkAt`.  **`isOpenBundle_starLevel`**: an open
  1-mesh bundle with singular limits.  **`starLevelIsoOver`**: its entrance path bundle is
  `(entrBundleGen F).restrict x'` over `α` (from `entrIso_shrink` and the pullback isomorphisms).
  **`starLevelBase`**: the inclusion of its total space into the total space of `F` is again a
  `StarBase`, over `x'` (**`isOpenEmbedding_starLevelIncl`**).
* `MeshTower.baseMap`, `MeshTower.braceAt` (the local brace of `ETrsGen T` at the cell of a top
  point, in cons form, the levels of `STower.localBraceOver`), `braceTopIso`.
* `MeshTower.ShrinkChoice`: shrinking data at every level around the projections of `z`;
  `defaultChoice`.
* **`MeshTower.starTower`**: the shrunk-star tower through a top point `z`, level by level, for a
  `ShrinkChoice`.
  **`isOpenTower_starTower`**, **`starTowerIso`**: `ETrsGen (starTower …) ≅ braceAt T z` over
  `α`.  **`starTopBase`**, **`starTopBase_starPt`**: the inclusion of top total spaces is an open
  embedding through `z`; **`mem_starTower`**, **`rel_starTower`**, **`topFlat_starTop`**: it is
  the identity in flattened coordinates.
* For an open `n`-mesh `M`: the class `NMesh.StarChoice` of shrinking data (a global instance, the
  default choice; others, such as product boxes, are local instances), **`NMesh.starMesh`**, **`starMeshIso`**, the supports `starSupp`
  (open in those of `M`, **`isOpen_starSupp`**), **`refines_starMesh`**, and
  **`framedConicalAt_starSupp_iff`**: framed conicality at `z` is framed conicality in the
  shrunk-star submesh.
* `cellStrat`, **`exists_framedHomeo_of_etrsIso`**: open `n`-meshes with isomorphic entrance path
  trusses have framed homeomorphic supports carrying cells along the isomorphism.
* **`exists_framedConicalAt_iff_of_braceIso`**, **`framedConicalAt_of_braceIso`**,
  **`exists_framedConicalAt_of_braceIso`**: if the labelled local braces at `z₁` and `z₂` are
  isomorphic, then `z₁` is framed conical iff some point of the cell of `z₂` is.
-/

@[expose] public section

noncomputable section

open Set Topology Filter
open scoped Set.Notation

universe u v

namespace FCT.Mesh

/-! ### Star bases -/

/-- **A star base over `x`**: a stratified open embedding `ι : B' → B` over a label map `ψ`, whose
induced map of entrance path posets is an isomorphism onto `Set.Iic x`. -/
structure StarBase {B : Type u} [TopologicalSpace B] {S : Type v} (σ : B → S)
    [Fact (IsEntrAntisymm σ)] (x : FPos σ) {B' : Type u} [TopologicalSpace B'] {S' : Type v}
    (σ' : B' → S') [Fact (IsEntrAntisymm σ')] where
  /-- The embedding. -/
  ι : B' → B
  isOpenEmbedding : IsOpenEmbedding ι
  /-- The label map. -/
  ψ : S' → S
  strat : ∀ b', σ (ι b') = ψ (σ' b')
  /-- The isomorphism of entrance path posets. -/
  α : FPos σ' ≃o Set.Iic x
  α_val : ∀ t, (α t).1.1 = ψ t.1

namespace StarBase

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {x : FPos σ} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ')] (Q : StarBase σ x σ')

lemma continuous : Continuous Q.ι := Q.isOpenEmbedding.continuous

lemma fpos_of (b' : B') : FPos.of σ (Q.ι b') = (Q.α (FPos.of σ' b')).1 :=
  Subtype.ext ((Q.strat b').trans (Q.α_val (FPos.of σ' b')).symm)

lemma mem_starSet (b' : B') : Q.ι b' ∈ starSet x := by
  change FPos.of σ (Q.ι b') ≤ x
  rw [Q.fpos_of]
  exact (Q.α _).2

/-- The embedding, into the open star of `x`. -/
def toStar (b' : B') : starSet x := ⟨Q.ι b', Q.mem_starSet b'⟩

lemma continuous_toStar : Continuous Q.toStar := Q.continuous.subtype_mk _

lemma strat_toStar (b' : B') : restrStrat σ (starSet x) (Q.toStar b') = Q.ψ (σ' b') := Q.strat b'

/-- The induced map of entrance path posets into the open star, as an isomorphism. -/
def starIso (hfin : (range σ).Finite) : FPos σ' ≃o FPos (restrStrat σ (starSet x)) :=
  Q.α.trans (starFPosIso hfin x).symm

lemma starIso_eq_fmap (hfin : (range σ).Finite) (t : FPos σ') :
    OrderHom.id (Q.starIso hfin t) = MeshFamily.fmap Q.continuous_toStar Q.strat_toStar t :=
  Subtype.ext (Q.α_val t)

end StarBase

/-! ### One level of the shrunk-star tower -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v}
  {σ : B → S} [Fact (IsEntrAntisymm σ)] {F : MeshFamily σ}
  (hO : F.IsOpenBundle) (hE : F.IsEntrBundle) (hL : F.HasSingularLimits)
  (hfinσ : (range σ).Finite) (x' : FPos F.tot)
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]
  (Q : StarBase σ (F.fproj x') σ') (b₀ : B') (p₀ : F.total) (hp₀ : FPos.of F.tot p₀ ≤ x')
  (hb₀ : Q.ι b₀ = p₀.1.1)

include hO hE hp₀ in
lemma mem_starSet_fproj : p₀.1.1 ∈ starSet (F.fproj x') :=
  ((fpos_le_iff_band hO.2 hE x' p₀).1 hp₀).1

include hO hE hp₀ in
lemma mem_band_of_le' :
    p₀.1.2 ∈ Ioo (bandLo (starBand hO.2 hE x') p₀.1.1) (bandHi (starBand hO.2 hE x') p₀.1.1) :=
  ((fpos_le_iff_band hO.2 hE x' p₀).1 hp₀).2

include hb₀ in
lemma toStar_eq_of_eq : Q.toStar b₀ = ⟨p₀.1.1, mem_starSet_fproj hO hE x' p₀ hp₀⟩ :=
  Subtype.ext hb₀

/-- **Shrinking data around a point** `p₀` of the open star of `x'`: shrinking data of the open
star whose bounds over the base point of `p₀` lie on either side of `p₀`. -/
def ShrinkAt : Type u :=
  {E : ShrinkData (starBand hO.2 hE x') (starSet (F.fproj x')) //
    E.lo ⟨p₀.1.1, mem_starSet_fproj hO hE x' p₀ hp₀⟩ < p₀.1.2 ∧
      p₀.1.2 < E.hi ⟨p₀.1.1, mem_starSet_fproj hO hE x' p₀ hp₀⟩}

include hL hfinσ in
/-- **Shrinking data around a point exist** (metrizable base). -/
lemma nonempty_shrinkAt [TopologicalSpace.MetrizableSpace B] :
    Nonempty (ShrinkAt hO hE x' p₀ hp₀) := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (starSet (F.fproj x'))
  obtain ⟨E, h⟩ := exists_shrinkData hO.2 hE x' hO.1 hL (F.finite_range_tot hfinσ) hfinσ
    ⟨p₀.1.1, mem_starSet_fproj hO hE x' p₀ hp₀⟩ (mem_band_of_le' hO hE x' p₀ hp₀)
  exact ⟨⟨E, h⟩⟩

include hb₀ in
lemma shrinkAt_spec (E : ShrinkAt hO hE x' p₀ hp₀) :
    E.1.lo (Q.toStar b₀) < p₀.1.2 ∧ p₀.1.2 < E.1.hi (Q.toStar b₀) := by
  rw [toStar_eq_of_eq hO hE x' Q b₀ p₀ hp₀ hb₀]
  exact E.2

variable (E : ShrinkData (starBand hO.2 hE x') (starSet (F.fproj x')))

/-- **One level of the shrunk-star tower**: the shrunk open star of `x'`, with shrinking data
`E`, pulled back along the star base `ι`. -/
def starLevel : MeshFamily σ' :=
  (shrink E).pullback Q.continuous_toStar Q.strat_toStar

include hL in
lemma isOpenBundle_shrink' (E : ShrinkData (starBand hO.2 hE x') (starSet (F.fproj x'))) :
    (shrink E).IsOpenBundle ∧ (shrink E).HasSingularLimits :=
  ⟨isOpenBundle_shrink hO.2 hE x' hO.1 hL E, hasSingularLimits_shrink hO.2 hE x' hO.1 hL E⟩

include hL in
theorem isOpenBundle_starLevel : (starLevel hO hE x' Q E).IsOpenBundle ∧
    (starLevel hO hE x' Q E).HasSingularLimits := by
  have h := isOpenBundle_shrink' hO hE hL x' E
  have h' := IsBundle.pullback _ Q.continuous_toStar Q.strat_toStar h.1.1 h.2
  exact ⟨⟨h'.1, fun _ => ⟨id, id⟩⟩, h'.2⟩

include hL in
theorem isEntrBundle_starLevel : (starLevel hO hE x' Q E).IsEntrBundle :=
  isEntrBundle_of_isOpenBundle (isOpenBundle_starLevel hO hE hL x' Q E).1
    (isOpenBundle_starLevel hO hE hL x' Q E).2

/-- **One level of the local brace**: the entrance path bundle of a level of the shrunk-star tower
is the restriction of the entrance path bundle of `F` to `Set.Iic x'`, over `α`. -/
def starLevelIsoOver :
    ((starLevel hO hE x' Q E).entrBundleGen
      (isEntrBundle_starLevel hO hE hL x' Q E)).IsoOver
      ((F.entrBundleGen hE).restrict x') Q.α :=
  have hS := isOpenBundle_shrink' hO hE hL x' E
  have hSE : (shrink E).IsEntrBundle := isEntrBundle_of_isOpenBundle hS.1 hS.2
  let c₁ := (shrink E).pullIsoOverGen hSE Q.continuous_toStar Q.strat_toStar
    (isEntrBundle_starLevel hO hE hL x' Q E)
    (B₂ := PartOrd.of (FPos (restrStrat σ (starSet (F.fproj x'))))) OrderHom.id
    (Q.starIso hfinσ) (Q.starIso_eq_fmap hfinσ)
  let c₂ := ((shrink E).entrBundleGen hSE).pullIsoOver OrderHom.id (OrderIso.refl _) fun _ => rfl
  let c₃ := (entrIso_shrink hO.2 hE E hO.1 hL hfinσ).isoOver
  (c₁.trans (c₂.trans c₃)).cast (by
    ext t
    change ((starFPosIso hfinσ (F.fproj x')) ((starFPosIso hfinσ (F.fproj x')).symm (Q.α t))).1 =
      (Q.α t).1
    rw [OrderIso.apply_symm_apply])

/-- The inclusion of a level of the shrunk-star tower into the total space of `F`. -/
def starLevelIncl (p : (starLevel hO hE x' Q E).total) : F.total :=
  shrinkIncl E hO.2 (pullbackMap p)

lemma starLevelIncl_val (p : (starLevel hO hE x' Q E).total) :
    (starLevelIncl hO hE x' Q E p).1 = (Q.ι p.1.1, p.1.2) := rfl

/-- **The fibres of a level are the intervals of the shrinking data.** -/
lemma mem_starLevel_total {b : B'} {y : ℝ} :
    (b, y) ∈ (starLevel hO hE x' Q E).total ↔ y ∈ Ioo (E.lo (Q.toStar b)) (E.hi (Q.toStar b)) :=
  mem_supp_shrink E

lemma isOpen_total_of_isOpenBundle {B₁ : Type*} [TopologicalSpace B₁] {S₁ : Type*}
    {σ₁ : B₁ → S₁} {F₁ : MeshFamily σ₁} (h : F₁.IsOpenBundle) : IsOpen F₁.total :=
  isOpen_total (F := F₁) h.2 h.1.continuous_lo h.1.continuous_hi

include hL in
/-- **The inclusion of a level is an open embedding.** -/
theorem isOpenEmbedding_starLevelIncl :
    IsOpenEmbedding (starLevelIncl hO hE x' Q E) := by
  refine IsOpenEmbedding.of_comp _ (isOpen_total_of_isOpenBundle hO).isOpenEmbedding_subtypeVal ?_
  have h₁ := (isOpen_total_of_isOpenBundle
    (isOpenBundle_starLevel hO hE hL x' Q E).1).isOpenEmbedding_subtypeVal
  exact (Q.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp h₁

/-- The label map of the inclusion of a level: heights shift by `2 a`. -/
def starLevelLab (t : S' × ℕ) : S × ℕ :=
  (Q.ψ t.1, t.2 + 2 * (starBand hO.2 hE x').a (Q.ψ t.1))

lemma strat_starLevelIncl (p : (starLevel hO hE x' Q E).total) :
    F.tot (starLevelIncl hO hE x' Q E p) =
      starLevelLab hO hE x' Q ((starLevel hO hE x' Q E).tot p) := by
  have h := tot_pullbackMap (F := shrink E) (hG := Q.continuous_toStar) (hσ := Q.strat_toStar) p
  rw [starLevelIncl, tot_shrinkIncl, h]
  rfl

/-- **The inclusion of a level is a star base over `x'`.** -/
def starLevelBase : StarBase F.tot x' (starLevel hO hE x' Q E).tot where
  ι := starLevelIncl hO hE x' Q E
  isOpenEmbedding := isOpenEmbedding_starLevelIncl hO hE hL x' Q E
  ψ := starLevelLab hO hE x' Q
  strat := strat_starLevelIncl hO hE x' Q E
  α := (starLevelIsoOver hO hE hL hfinσ x' Q E).toOrderIso
  α_val t := by
    simp only [starLevelIsoOver]
    rfl

@[simp] lemma starLevelBase_α :
    (starLevelBase hO hE hL hfinσ x' Q E).α =
      (starLevelIsoOver hO hE hL hfinσ x' Q E).toOrderIso := rfl

variable (hE₀ : E.lo (Q.toStar b₀) < p₀.1.2 ∧ p₀.1.2 < E.hi (Q.toStar b₀))

/-- The point `p₀` in the level. -/
def starLevelPt : (starLevel hO hE x' Q E).total :=
  ⟨(b₀, p₀.1.2), by
    change p₀.1.2 ∈ (shrink _).supp (Q.toStar b₀)
    rw [mem_supp_shrink]
    exact hE₀⟩

include hb₀ in
lemma starLevelIncl_pt :
    starLevelIncl hO hE x' Q E (starLevelPt hO hE x' Q b₀ p₀ E hE₀) = p₀ :=
  Subtype.ext (Prod.ext hb₀ rfl)

end MeshFamily

/-! ### The shrunk-star tower -/

namespace MeshTower

open MeshFamily

/-- The projection of the top total space of a mesh tower to its base. -/
def baseMap : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    (T : MeshTower n σ) → T.TopSp → B
  | 0, _, _, _, _, _ => id
  | _ + 1, _, _, _, _, ⟨_, T⟩ => fun z => (baseMap T z).1.1

/-- **The local brace of `ETrsGen T` at the cell of a top point `z`**, in cons form: at every
level the restriction of the entrance path bundle to the cells below the cell of the projection
of `z`. -/
def braceAt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.HasEntrBundles → (z : T.TopSp) →
    Truss.Tower n (PartOrd.of (Set.Iic (FPos.of σ (T.baseMap z))))
  | 0, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, z =>
    ⟨PartOrd.of (Set.Iic (FPos.of F.tot (T.baseMap z))),
      (F.entrBundleGen hF).restrict (FPos.of F.tot (T.baseMap z)), braceAt T hT z⟩

/-- **Choices of shrinking data along a tower**, around the projections of a top point `z`: at
every level, shrinking data of the open star of the cell of the projection of `z` (`ShrinkAt`). -/
def ShrinkChoice : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.IsOpenTower → T.HasEntrBundles →
    T.TopSp → Type u
  | 0, _, _, _, _, _, _, _, _, _ => PUnit
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hE, hTE⟩, z =>
    ShrinkAt hO hE (FPos.of F.tot (T.baseMap z)) (T.baseMap z) le_rfl × ShrinkChoice T hTO hTE z

/-- **The default choice of shrinking data** (by `nonempty_shrinkAt`, on metrizable bases). -/
def defaultChoice : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    T.HasSingularLimits → (hT : T.HasEntrBundles) → (range σ).Finite → (z : T.TopSp) →
    ShrinkChoice T hTO hT z
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z =>
    (Classical.choice (nonempty_shrinkAt hO hE hL hfin _ _ le_rfl),
      defaultChoice T hTO hTL hTE (F.finite_range_tot hfin) z)

/-- **The shrunk-star tower through a top point `z`**: at every level the shrunk open star of
the cell of the projection of `z`, around that projection, pulled back along the inclusion of the
levels below (`starLevel`).  It lives over the source of a star base `Q` of the cell of the base
point of `z`. -/
def starTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    T.HasSingularLimits → (hT : T.HasEntrBundles) → (range σ).Finite → (z : T.TopSp) →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    Q.ι b₀ = T.baseMap z → ShrinkChoice T hTO hT z → MeshTower n σ'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    ⟨starLevel hO hE (FPos.of F.tot (T.baseMap z)) Q C.1.1,
      starTower T hTO hTL hTE (F.finite_range_tot hfin) z
        (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
        (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
        (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2⟩

/-- **The shrunk-star tower is open, with singular limits and entrance path truss bundles.** -/
theorem isOpenTower_starTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) →
    (starTower T hTO hTL hT hfin z Q b₀ h₀ C).IsOpenTower ∧
      (starTower T hTO hTL hT hfin z Q b₀ h₀ C).HasSingularLimits ∧
      (starTower T hTO hTL hT hfin z Q b₀ h₀ C).HasEntrBundles
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial, trivial⟩
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    have h := isOpenBundle_starLevel hO hE hL (FPos.of F.tot (T.baseMap z)) Q C.1.1
    have ih := isOpenTower_starTower T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2
    ⟨⟨h.1, ih.1⟩, ⟨h.2, ih.2.1⟩, ⟨isEntrBundle_of_isOpenBundle h.1 h.2, ih.2.2⟩⟩

/-- **`ETrsGen` of the shrunk-star tower is the local brace** (MD arXiv:2208.13758, Lemma 2.3.1,
Obs. 2.3.2): the entrance path truss tower of the shrunk-star tower through `z` is isomorphic to
the local brace of `ETrsGen T` at the cell of `z`, over the isomorphism `α` of the star base. -/
def starTowerIso : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) → (hN : (starTower T hTO hTL hT hfin z Q b₀ h₀ C).HasEntrBundles) →
    Truss.Tower.Iso (ETrsGen (starTower T hTO hTL hT hfin z Q b₀ h₀ C) hN) (braceAt T hT z) Q.α
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C, hN =>
    ⟨starLevelIsoOver hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1,
      starTowerIso T hTO hTL hTE (F.finite_range_tot hfin) z
        (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
        (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
        (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2 hN.2⟩

/-- **The top star base** of the shrunk-star tower: the inclusion of its top total space into the
top total space of `T`, an open embedding over a label map, inducing `FPos ≃o Iic (cell of z)`. -/
def starTopBase : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) →
    StarBase T.topStrat (FPos.of T.topStrat z) (starTower T hTO hTL hT hfin z Q b₀ h₀ C).topStrat
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, Q, _, _, _ => Q
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    starTopBase T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2

/-- The point of the shrunk-star tower over `z`. -/
def starPt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) → (starTower T hTO hTL hT hfin z Q b₀ h₀ C).TopSp
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b₀, _, _ => b₀
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    starPt T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2

/-- **The shrunk-star tower passes through `z`**: the top inclusion carries its point to `z`. -/
theorem starTopBase_starPt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) →
    (starTopBase T hTO hTL hT hfin z Q b₀ h₀ C).ι (starPt T hTO hTL hT hfin z Q b₀ h₀ C) = z
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₀, _ => h₀
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    starTopBase_starPt T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2

/-- **The stages of the shrunk-star tower lie in those of `T`**, along `ι` on the base and the
identity on the fibre coordinates. -/
theorem mem_starTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) →
    ∀ (k : ℕ) (b : B') (v : Fin k → ℝ), (starTower T hTO hTL hT hfin z Q b₀ h₀ C).Mem k (b, v) →
      T.Mem k (Q.ι b, v)
  | _, _, _, _, _, _, _, T, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0, _, _, _ => T.mem_zero _
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, _, _, h => h.elim
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C, k + 1, b, v, ⟨hv, h⟩ =>
    ⟨(starLevelIncl hO hE (FPos.of F.tot (T.baseMap z)) Q C.1.1
      ⟨(b, v 0), hv⟩).2, mem_starTower T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2 k _ _ h⟩

/-- **Strata of the stages of the shrunk-star tower lie in strata of `T`.** -/
theorem rel_starTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) →
    ∀ (k : ℕ) (b b' : B') (v v' : Fin k → ℝ),
      (starTower T hTO hTL hT hfin z Q b₀ h₀ C).Rel k (b, v) (b', v') → T.Rel k (Q.ι b, v) (Q.ι b', v')
  | _, _, _, _, _, σ, _, T, _, _, _, _, _, _, _, _, _, _, Q, _, _, _, 0, b, b', _, _, h => by
    rw [rel_zero] at h ⊢
    change σ (Q.ι b) = σ (Q.ι b')
    rw [Q.strat, Q.strat, h]
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, _, _, _, _, h => h.elim
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C, k + 1, b, b', v, v', ⟨hv, hv', h⟩ =>
    ⟨(starLevelIncl hO hE (FPos.of F.tot (T.baseMap z)) Q C.1.1
      ⟨(b, v 0), hv⟩).2,
      (starLevelIncl hO hE (FPos.of F.tot (T.baseMap z)) Q C.1.1
        ⟨(b', v' 0), hv'⟩).2, rel_starTower T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2 k _ _ _ _ h⟩

/-- **The top inclusion is the identity in flattened coordinates** (and `ι` on the base). -/
theorem topFlat_starTop : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) →
    ∀ w, (T.topFlat ((starTopBase T hTO hTL hT hfin z Q b₀ h₀ C).ι w)).1 =
      (Q.ι ((starTower T hTO hTL hT hfin z Q b₀ h₀ C).topFlat w).1.1,
        ((starTower T hTO hTL hT hfin z Q b₀ h₀ C).topFlat w).1.2)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => rfl
  | n + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C => fun w => by
    have ih := topFlat_starTop T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2 w
    change (consHomeo F T n (T.topFlat ((starTopBase T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2).ι w))).1 = (Q.ι (consHomeo _ _ _ (topFlat _ w)).1.1,
      (consHomeo _ _ _ (topFlat _ w)).1.2)
    rw [consHomeo_val, consHomeo_val, ih]
    rfl

end MeshTower

end FCT.Mesh

/-! ### The shrunk-star submesh of an open `n`-mesh -/

namespace FCT.Mesh

namespace NMesh

open MeshTower MeshFamily

variable {n : ℕ}

/-- The trivial star base of the point. -/
def pointStarBase (x : FPos pointStrat.{0, 0}) :
    StarBase pointStrat.{0, 0} x pointStrat.{0, 0} where
  ι := id
  isOpenEmbedding := IsOpenEmbedding.id
  ψ := id
  strat _ := rfl
  α :=
    { toFun := fun t => ⟨t, (fpos_pointStrat_subsingleton t x).le⟩
      invFun := fun t => t.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  α_val _ := rfl

lemma finite_range_pointStrat : (range pointStrat.{0, 0}).Finite :=
  (Set.finite_singleton PUnit.unit).subset (by rintro _ ⟨b, rfl⟩; rfl)

/-- **A choice of shrinking data for the shrunk-star submesh through `z`.**  There is a global
instance, the default choice (`defaultChoice`); other choices (for instance product boxes) are
supplied as local instances, and the whole API of `starMesh` applies to them. -/
class StarChoice (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp) where
  /-- The shrinking data. -/
  choice : ShrinkChoice M hO
    (hasEntrBundles_of_isOpenTower hO (hasSingularLimits_of_isOpenTower M hO)) z

instance (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp) : StarChoice M hO z :=
  ⟨defaultChoice M hO (hasSingularLimits_of_isOpenTower M hO) _ finite_range_pointStrat z⟩

variable (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp) [StarChoice M hO z]

/-- **The shrunk-star submesh through `z`** of an open `n`-mesh: the shrunk open star of the cell of
`z`, level by level (`MeshTower.starTower`), with the shrinking data of the `StarChoice`
instance. -/
def starMesh : NMesh n :=
  M.starTower hO (hasSingularLimits_of_isOpenTower M hO)
    (hasEntrBundles_of_isOpenTower hO (hasSingularLimits_of_isOpenTower M hO))
    finite_range_pointStrat z (pointStarBase _) PUnit.unit rfl (StarChoice.choice)

theorem isOpenTower_starMesh : (M.starMesh hO z).IsOpenTower :=
  (isOpenTower_starTower M hO _ _ _ z _ _ _ _).1

theorem hasEntrBundles_starMesh : (M.starMesh hO z).HasEntrBundles :=
  (isOpenTower_starTower M hO _ _ _ z _ _ _ _).2.2

/-- **`ETrsGen` of the shrunk-star submesh is the local brace** of `ETrsGen M` at the cell of `z`
(MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2). -/
def starMeshIso (hN : (M.starMesh hO z).HasEntrBundles) :
    Truss.Tower.Iso (ETrsGen (M.starMesh hO z) hN)
      (braceAt M (hasEntrBundles_of_isOpenTower hO (hasSingularLimits_of_isOpenTower M hO)) z)
      (pointStarBase _).α :=
  starTowerIso M hO _ _ _ z _ _ _ _ hN

/-- The top inclusion of the shrunk-star submesh, an open embedding. -/
def starIncl : StarBase M.topStrat (FPos.of M.topStrat z) (M.starMesh hO z).topStrat :=
  starTopBase M hO _ _ _ z _ _ _ _

/-- The point of the shrunk-star submesh over `z`. -/
def starPoint : (M.starMesh hO z).TopSp := starPt M hO _ _ _ z _ _ _ _

lemma starIncl_starPoint : (M.starIncl hO z).ι (M.starPoint hO z) = z :=
  starTopBase_starPt M hO _ _ _ z _ _ _ _

lemma topFlat_starIncl (w : (M.starMesh hO z).TopSp) :
    (M.topFlat ((M.starIncl hO z).ι w)).1.2 = ((M.starMesh hO z).topFlat w).1.2 :=
  congrArg Prod.snd (topFlat_starTop M hO _ _ _ z _ _ _ _ w)

/-- **The supports of the shrunk-star submesh**: its flattened stages. -/
def starSupp : ∀ k : Fin (n + 1), Set (Fin k → ℝ) :=
  fun k => {v | (M.starMesh hO z).Mem k (PUnit.unit, v)}

lemma starSupp_mem (k : Fin (n + 1)) (v : Fin k → ℝ) :
    (M.starMesh hO z).Mem k (PUnit.unit, v) ↔ v ∈ M.starSupp hO z k := Iff.rfl

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

lemma starSupp_subset (hR : M.Refines Z f) (k : Fin (n + 1)) : M.starSupp hO z k ⊆ Z k :=
  fun v hv => (hR.supp k v).1 (mem_starTower M hO _ _ _ z _ _ _ _ k PUnit.unit v hv)

lemma projClosed_starSupp : FramedHomeo.ProjClosed (M.starSupp hO z) :=
  projClosed_of_mem fun _ _ => Iff.rfl

/-- The point `z` in the supports of the shrunk-star submesh. -/
def starSuppPt : M.starSupp hO z (Fin.last n) :=
  ⟨((M.starMesh hO z).topFlat (M.starPoint hO z)).1.2,
    ((M.starMesh hO z).topFlat (M.starPoint hO z)).2⟩

lemma inclusion_starSuppPt (hR : M.Refines Z f) :
    inclusion (M.starSupp_subset hO z hR _) (M.starSuppPt hO z) = M.zHomeo hR.supp z := by
  apply Subtype.ext
  change ((M.starMesh hO z).topFlat (M.starPoint hO z)).1.2 = (M.topFlat z).1.2
  rw [← topFlat_starIncl, starIncl_starPoint]

/-- **The supports of the shrunk-star submesh are open in the supports of `M`**: they are the image
of the open embedding of top total spaces. -/
theorem isOpen_starSupp (hR : M.Refines Z f) :
    IsOpen (Z (Fin.last n) ↓∩ M.starSupp hO z (Fin.last n)) := by
  have e : Z (Fin.last n) ↓∩ M.starSupp hO z (Fin.last n) =
      (M.zHomeo hR.supp).symm ⁻¹' range (M.starIncl hO z).ι := by
    ext v
    simp only [mem_preimage, mem_range]
    constructor
    · intro hv
      refine ⟨((M.starMesh hO z).topFlat).symm ⟨(PUnit.unit, v.1), hv⟩, ?_⟩
      rw [Homeomorph.eq_symm_apply]
      apply Subtype.ext
      change (M.topFlat _).1.2 = v.1
      rw [topFlat_starIncl, Homeomorph.apply_symm_apply]
    · rintro ⟨w, hw⟩
      rw [Homeomorph.eq_symm_apply] at hw
      have hv : v.1 = ((M.starMesh hO z).topFlat w).1.2 := by
        rw [← hw, ← topFlat_starIncl]
        rfl
      change (M.starMesh hO z).Mem n (PUnit.unit, v.1)
      rw [hv]
      exact ((M.starMesh hO z).topFlat w).2
  rw [e]
  exact (M.starIncl hO z).isOpenEmbedding.isOpen_range.preimage (M.zHomeo hR.supp).symm.continuous

/-- The stratification `f` restricted to the supports of the shrunk-star submesh. -/
def starStrat (hR : M.Refines Z f) (w : M.starSupp hO z (Fin.last n)) : I :=
  f (inclusion (M.starSupp_subset hO z hR _) w)

/-- **The shrunk-star submesh refines `f` restricted to its supports.** -/
theorem refines_starMesh (hR : M.Refines Z f) :
    (M.starMesh hO z).Refines (M.starSupp hO z) (M.starStrat hO z hR) where
  supp _ _ := Iff.rfl
  le x y h := by
    rcases h with rfl | h
    · rfl
    · have h' := rel_starTower M hO _ _ _ z _ _ _ _ n PUnit.unit PUnit.unit x.1 y.1 h
      exact hR.le (x := inclusion (M.starSupp_subset hO z hR _) x)
        (y := inclusion (M.starSupp_subset hO z hR _) y) (Or.inr h')

/-- **Framed conicality at `z` is framed conicality in the shrunk-star submesh** (MD arXiv:2208.13758,
proof of Thm. 2.3.3: framed conicality is local, and the classifying submesh of the local brace is
an open framed neighbourhood of `z`). -/
theorem framedConicalAt_starSupp_iff (hR : M.Refines Z f) :
    FramedConicalAt (M.starSupp hO z) (M.starStrat hO z hR) (M.starSuppPt hO z) ↔
      FramedConicalAt Z f (M.zHomeo hR.supp z) := by
  rw [← M.inclusion_starSuppPt hO z hR]
  exact framedConicalAt_iff_of_subset (M.starSupp_subset hO z hR) (M.projClosed_starSupp hO z)
    (M.isOpen_starSupp hO z hR) (fun _ _ => Iff.rfl) _

end NMesh

end FCT.Mesh

/-! ### Framed homeomorphisms from isomorphisms of entrance path trusses -/

namespace FCT.Mesh

namespace NMesh

open MeshTower MeshFamily Truss

variable {n : ℕ}

section CellStrat

variable (N : NMesh n) {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
  (hZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ Z k)

/-- The stratification of the supports of `N` by its cells. -/
def cellStrat (v : Z (Fin.last n)) : N.TopLab := N.topStrat ((N.zHomeo hZ).symm v)

lemma entr_cellStrat_iff {r s : N.TopLab} :
    Entr (N.cellStrat hZ) r s ↔ Entr N.topStrat r s :=
  ⟨fun h => Entr.map (τ := N.cellStrat hZ) (τ' := N.topStrat) (ψ := id)
      (N.zHomeo hZ).symm.continuous (fun _ => rfl) h,
    fun h => Entr.map (τ := N.topStrat) (τ' := N.cellStrat hZ) (ψ := id) (N.zHomeo hZ).continuous
      (fun p => by simp only [cellStrat, Homeomorph.symm_apply_apply, id]) h⟩

instance : Fact (IsEntrAntisymm (N.cellStrat hZ)) :=
  ⟨fun _ _ h h' => isEntrAntisymm_topStrat N ((N.entr_cellStrat_iff hZ).1 h)
    ((N.entr_cellStrat_iff hZ).1 h')⟩

/-- The entrance path poset of the cell stratification is that of the top stratification. -/
def cellFPosIso : FPos (N.cellStrat hZ) ≃o FPos N.topStrat where
  toFun t := ⟨t.1, let ⟨v, hv⟩ := t.2; ⟨(N.zHomeo hZ).symm v, hv⟩⟩
  invFun t := ⟨t.1, let ⟨p, hp⟩ := t.2; ⟨N.zHomeo hZ p, by
    change N.topStrat ((N.zHomeo hZ).symm (N.zHomeo hZ p)) = t.1
    rw [Homeomorph.symm_apply_apply]
    exact hp⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := (N.entr_cellStrat_iff hZ).symm

lemma topFlat_zHomeo_symm (v : Z (Fin.last n)) :
    (N.topFlat ((N.zHomeo hZ).symm v)).1 = ((), v.1) := by
  change (N.topFlat (N.topFlat.symm ((N.supHomeo hZ).symm v))).1 = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- **A mesh refines the stratification of its supports by its cells.** -/
theorem refines_cellStrat : N.Refines Z (N.cellStrat hZ) where
  supp := hZ
  le x y h := by
    rcases h with rfl | h
    · rfl
    · refine (rel_topFlat N _ _).1 ?_
      rw [topFlat_zHomeo_symm, topFlat_zHomeo_symm]
      exact h

lemma strLabel_cellStrat (hΦ : N.HasEntrBundles) (e : (ETrsGen N hΦ).top) :
    N.strLabel hΦ (N.refines_cellStrat hZ) e = (N.cellFPosIso hZ).symm (topIso N hΦ e) := by
  apply Subtype.ext
  refine (refineMap_val (hc := (N.zHomeo hZ).continuous)
    (hr := (N.refines_cellStrat hZ).strat) (topIso N hΦ e) (FPos.strat_rep _)).trans ?_
  change N.topStrat ((N.zHomeo hZ).symm (N.zHomeo hZ _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact (FPos.strat_rep (topIso N hΦ e)).trans rfl

end CellStrat

variable {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Open meshes with isomorphic entrance path trusses have framed homeomorphic supports**,
carrying cells to cells along the isomorphism (DD arXiv:2112.14700, Prop 4.83 and Thm 5.4, via
`exists_framedHomeo_of_coarsenings` for the cell stratifications). -/
theorem exists_framedHomeo_of_etrsIso (N₁ N₂ : NMesh n) (hO₁ : N₁.IsOpenTower)
    (hO₂ : N₂.IsOpenTower) (hZ₁ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N₁.Mem k ((), v) ↔ v ∈ Z k)
    (hZ₂ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N₂.Mem k ((), v) ↔ v ∈ W k)
    (hΦ₁ : N₁.HasEntrBundles) (hΦ₂ : N₂.HasEntrBundles)
    (J : Tower.Iso (ETrsGen N₁ hΦ₁) (ETrsGen N₂ hΦ₂) (OrderIso.refl _)) :
    ∃ E : FramedHomeo Z W, ∀ v, FPos.of N₂.topStrat ((N₂.zHomeo hZ₂).symm (E.e _ v)) =
      topIso N₂ hΦ₂ (J.topIso ((topIso N₁ hΦ₁).symm
        (FPos.of N₁.topStrat ((N₁.zHomeo hZ₁).symm v)))) := by
  let ψ : FPos (N₁.cellStrat hZ₁) ≃o FPos (N₂.cellStrat hZ₂) :=
    (N₁.cellFPosIso hZ₁).trans ((topIso N₁ hΦ₁).symm.trans
      (J.topIso.trans ((topIso N₂ hΦ₂).trans (N₂.cellFPosIso hZ₂).symm)))
  have key : ∀ e : (ETrsGen N₁ hΦ₁).top,
      N₂.strLabel hΦ₂ (N₂.refines_cellStrat hZ₂) (J.topIso e) =
        ψ (N₁.strLabel hΦ₁ (N₁.refines_cellStrat hZ₁) e) := fun e => by
    rw [strLabel_cellStrat, strLabel_cellStrat]
    simp only [ψ, OrderIso.trans_apply, OrderIso.apply_symm_apply, OrderIso.symm_apply_apply]
  let c₁ : LSTower.Coarsening ((N₁.strTruss hΦ₁ (N₁.refines_cellStrat hZ₁)).mapLabel
      ψ.monotone.functor) (N₂.strTruss hΦ₂ (N₂.refines_cellStrat hZ₂)) :=
    { toFun := J.toHom.top
      isCoarsening := (Tower.Hom.isEPCoarsening_toSnoc J.toHom (Tower.Iso.isCoarsening_toHom _)
        (Tower.Iso.isEndPres_toHom _)).isCoarsening
      label := CategoryTheory.Functor.ext (fun e => by
        change N₂.strLabel hΦ₂ (N₂.refines_cellStrat hZ₂) (J.toHom.top e) =
          ψ (N₁.strLabel hΦ₁ (N₁.refines_cellStrat hZ₁) e)
        rw [show J.toHom.top e = J.topIso e from Tower.Iso.top_toHom J e]
        exact key e)
        fun _ _ _ => Subsingleton.elim _ _ }
  have hE₁ := Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen N₁ hO₁ hΦ₁)
  have hE₂ := Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen N₂ hO₂ hΦ₂)
  have hN : (N₂.strTruss hΦ₂ (N₂.refines_cellStrat hZ₂)).tower.toTower.RegEndsMono := by
    change (ETrsGen N₂ hΦ₂).toSnoc.toTower.RegEndsMono
    rw [Tower.toSnoc_toTower]
    exact hE₂
  obtain ⟨E, hE⟩ := exists_framedHomeo_of_coarsenings (isBundleTower_of_isOpenTower hO₁)
    (hasSingularLimits_of_isOpenTower N₁ hO₁) hΦ₁ (N₁.refines_cellStrat hZ₁) hE₁
    (isBundleTower_of_isOpenTower hO₂) (hasSingularLimits_of_isOpenTower N₂ hO₂) hΦ₂
    (N₂.refines_cellStrat hZ₂) hE₂ hN ψ c₁
    (LSTower.Coarsening.isEP_of_isFibOpen _ (Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen _ hO₁ hΦ₁)))
    (LSTower.Coarsening.id _)
    (LSTower.Coarsening.isEP_of_isFibOpen _ (Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen _ hO₂ hΦ₂)))
  refine ⟨E, fun v => ?_⟩
  have h := congrArg (N₂.cellFPosIso hZ₂) (hE v)
  simp only [ψ, OrderIso.trans_apply, OrderIso.apply_symm_apply] at h
  exact h

end NMesh

end FCT.Mesh

/-! ### Top cells of the local brace -/

namespace FCT.Truss

theorem Tower.Iso.topIso_symm : {n : ℕ} → {B B' : PartOrd.{u}} → {t : Tower n B} →
    {t' : Tower n B'} → {α : B ≃o B'} → (I : Tower.Iso t t' α) →
    ∀ e, I.symm.topIso e = I.topIso.symm e
  | 0, _, _, _, _, _, _ => fun _ => rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨_, I⟩ => fun e => Tower.Iso.topIso_symm I e

end FCT.Truss

namespace FCT.Mesh

namespace MeshTower

open MeshFamily

/-- **The top of the local brace at `z` is the down-set of the cell of `z`.** -/
def braceTopIso : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.HasEntrBundles) → (z : T.TopSp) →
    (braceAt T hT z).top ≃o Set.Iic (FPos.of T.topStrat z)
  | 0, _, _, _, _, _, _, _, _ => OrderIso.refl _
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨_, hT⟩, z => braceTopIso T hT z

/-- **The top isomorphism of `ETrsGen (starTower …) ≅ braceAt T z` is the top star base.** -/
theorem braceTopIso_starTowerIso : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : ShrinkChoice T hTO hT z) → (hN : (starTower T hTO hTL hT hfin z Q b₀ h₀ C).HasEntrBundles) →
    ∀ e, braceTopIso T hT z ((starTowerIso T hTO hTL hT hfin z Q b₀ h₀ C hN).topIso e) =
      (starTopBase T hTO hTL hT hfin z Q b₀ h₀ C).α (topIso _ hN e)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => rfl
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C, hN => fun e =>
    braceTopIso_starTowerIso T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (starLevelPt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (starLevelIncl_pt hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (shrinkAt_spec hO hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2
      hN.2 e

end MeshTower

end FCT.Mesh

/-! ### Framed conicality depends only on the local brace -/

namespace FCT.Mesh

namespace NMesh

open MeshTower MeshFamily Truss

variable {n : ℕ}

/-- The entrance path truss bundles of an open `n`-mesh. -/
abbrev hasEntrBundlesOpen (M : NMesh n) (hO : M.IsOpenTower) : M.HasEntrBundles :=
  hasEntrBundles_of_isOpenTower hO (hasSingularLimits_of_isOpenTower M hO)

section Cells

variable (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp) [StarChoice M hO z]
  {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
  {I : Type*} {f : Z (Fin.last n) → I} (hR : M.Refines Z f)

/-- The cell of a point of the shrunk-star supports, as a cell of `M` below the cell of `z`. -/
def starCell (v : M.starSupp hO z (Fin.last n)) : Set.Iic (FPos.of M.topStrat z) :=
  (M.starIncl hO z).α (FPos.of (M.starMesh hO z).topStrat
    (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm v))

lemma inclusion_starSupp (v : M.starSupp hO z (Fin.last n)) :
    inclusion (M.starSupp_subset hO z hR _) v = M.zHomeo hR.supp ((M.starIncl hO z).ι
      (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm v)) := by
  apply Subtype.ext
  change v.1 = (M.topFlat _).1.2
  rw [topFlat_starIncl, topFlat_zHomeo_symm]

/-- **The restricted stratification is read off the cell in `M`.** -/
lemma starStrat_eq (v : M.starSupp hO z (Fin.last n)) :
    M.starStrat hO z hR v = f (M.zHomeo hR.supp (M.starCell hO z v).1.rep) := by
  change f (inclusion (M.starSupp_subset hO z hR _) v) = _
  rw [M.inclusion_starSupp hO z hR]
  refine hR.strat _ _ ?_
  have h := FPos.strat_rep (M.starCell hO z v).1
  rw [h, starCell, ← StarBase.fpos_of]
  rfl

lemma starCell_starSuppPt : M.starCell hO z (M.starSuppPt hO z) = ⟨FPos.of M.topStrat z, Set.mem_Iic.2 le_rfl⟩ := by
  have e : ((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm (M.starSuppPt hO z) =
      M.starPoint hO z := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  apply Subtype.ext
  rw [starCell, e, ← StarBase.fpos_of, starIncl_starPoint]

end Cells

variable {Z₁ Z₂ : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I₁ I₂ : Type*}
  {f₁ : Z₁ (Fin.last n) → I₁} {f₂ : Z₂ (Fin.last n) → I₂}

/-- **Framed conicality depends only on the labelled local brace** (MD arXiv:2208.13758, proof of
Thm. 2.3.3; via DD arXiv:2112.14700, Thm 5.4).  Let `M₁`, `M₂` be open `n`-meshes refining `f₁`
and `f₂`, and let the local braces of their entrance path trusses at the cells of `z₁` and `z₂`
be isomorphic, compatibly with the strata of `f₁` and `f₂`.  Then `z₁` is framed conical iff some
point `z₂'` in the cell of `z₂` is.  The shrunk-star submeshes through `z₁` and `z₂` have
isomorphic entrance path trusses, hence framed homeomorphic supports matching strata, and they are
open framed neighbourhoods of `z₁` and `z₂'`. -/
theorem exists_framedConicalAt_iff_of_braceIso (M₁ M₂ : NMesh n) (hO₁ : M₁.IsOpenTower)
    (hO₂ : M₂.IsOpenTower) (hR₁ : M₁.Refines Z₁ f₁) (hR₂ : M₂.Refines Z₂ f₂) (z₁ : M₁.TopSp)
    (z₂ : M₂.TopSp) {β : _ ≃o _}
    (I : Tower.Iso (braceAt M₁ (M₁.hasEntrBundlesOpen hO₁) z₁)
      (braceAt M₂ (M₂.hasEntrBundlesOpen hO₂) z₂) β)
    (hlab : ∀ c c' : (braceAt M₁ (M₁.hasEntrBundlesOpen hO₁) z₁).top,
      f₁ (M₁.zHomeo hR₁.supp (braceTopIso M₁ _ z₁ c).1.rep) =
          f₁ (M₁.zHomeo hR₁.supp (braceTopIso M₁ _ z₁ c').1.rep) ↔
        f₂ (M₂.zHomeo hR₂.supp (braceTopIso M₂ _ z₂ (I.topIso c)).1.rep) =
          f₂ (M₂.zHomeo hR₂.supp (braceTopIso M₂ _ z₂ (I.topIso c')).1.rep)) :
    ∃ z₂' : M₂.TopSp, FPos.of M₂.topStrat z₂' = FPos.of M₂.topStrat z₂ ∧
      (FramedConicalAt Z₁ f₁ (M₁.zHomeo hR₁.supp z₁) ↔
        FramedConicalAt Z₂ f₂ (M₂.zHomeo hR₂.supp z₂')) := by
  set N₁ := M₁.starMesh hO₁ z₁
  set N₂ := M₂.starMesh hO₂ z₂
  have hN₁ := M₁.hasEntrBundles_starMesh hO₁ z₁
  have hN₂ := M₂.hasEntrBundles_starMesh hO₂ z₂
  let I₁ := M₁.starMeshIso hO₁ z₁ hN₁
  let I₂ := M₂.starMeshIso hO₂ z₂ hN₂
  let J : Tower.Iso (ETrsGen N₁ hN₁) (ETrsGen N₂ hN₂) (OrderIso.refl _) :=
    (I₁.trans (I.trans I₂.symm)).cast (DFunLike.ext _ _ fun _ => fpos_pointStrat_subsingleton _ _)
  obtain ⟨E, hE⟩ := exists_framedHomeo_of_etrsIso N₁ N₂ (M₁.isOpenTower_starMesh hO₁ z₁)
    (M₂.isOpenTower_starMesh hO₂ z₂) (M₁.starSupp_mem hO₁ z₁) (M₂.starSupp_mem hO₂ z₂) hN₁ hN₂ J
  let θ : Set.Iic (FPos.of M₁.topStrat z₁) ≃o Set.Iic (FPos.of M₂.topStrat z₂) :=
    (braceTopIso M₁ _ z₁).symm.trans (I.topIso.trans (braceTopIso M₂ _ z₂))
  -- the framed homeomorphism acts on cells by `θ`
  have hcell : ∀ v, M₂.starCell hO₂ z₂ (E.e _ v) = θ (M₁.starCell hO₁ z₁ v) := by
    intro v
    have h₁ : ∀ e, braceTopIso M₁ _ z₁ (I₁.topIso e) = (M₁.starIncl hO₁ z₁).α (topIso N₁ hN₁ e) :=
      braceTopIso_starTowerIso M₁ hO₁ _ _ _ z₁ _ _ _ _ hN₁
    have h₂ : ∀ e, braceTopIso M₂ _ z₂ (I₂.topIso e) = (M₂.starIncl hO₂ z₂).α (topIso N₂ hN₂ e) :=
      braceTopIso_starTowerIso M₂ hO₂ _ _ _ z₂ _ _ _ _ hN₂
    rw [starCell, hE v]
    rw [show J.topIso = (I₁.trans (I.trans I₂.symm)).topIso from
      DFunLike.ext _ _ (Tower.Iso.topIso_cast _ _)]
    rw [Tower.Iso.topIso_trans, Tower.Iso.topIso_trans, Tower.Iso.topIso_symm, ← h₂,
      OrderIso.apply_symm_apply]
    simp only [θ, OrderIso.trans_apply]
    congr 2
    rw [OrderIso.eq_symm_apply, h₁, OrderIso.apply_symm_apply]
    rfl
  have hfg : ∀ v v', M₁.starStrat hO₁ z₁ hR₁ v = M₁.starStrat hO₁ z₁ hR₁ v' ↔
      M₂.starStrat hO₂ z₂ hR₂ (E.e _ v) = M₂.starStrat hO₂ z₂ hR₂ (E.e _ v') := by
    intro v v'
    rw [starStrat_eq, starStrat_eq, starStrat_eq, starStrat_eq, hcell, hcell]
    have h := hlab ((braceTopIso M₁ _ z₁).symm (M₁.starCell hO₁ z₁ v))
      ((braceTopIso M₁ _ z₁).symm (M₁.starCell hO₁ z₁ v'))
    simp only [OrderIso.apply_symm_apply] at h
    exact h
  -- the image of the point
  set w := E.e _ (M₁.starSuppPt hO₁ z₁)
  set q := ((M₂.starMesh hO₂ z₂).zHomeo (M₂.starSupp_mem hO₂ z₂)).symm w
  have htop : θ ⟨FPos.of M₁.topStrat z₁, Set.mem_Iic.2 le_rfl⟩ = ⟨FPos.of M₂.topStrat z₂, Set.mem_Iic.2 le_rfl⟩ := by
    apply le_antisymm (θ _).2
    rw [← θ.symm_apply_le]
    exact (θ.symm _).2
  refine ⟨(M₂.starIncl hO₂ z₂).ι q, ?_, ?_⟩
  · rw [StarBase.fpos_of]
    have h := hcell (M₁.starSuppPt hO₁ z₁)
    rw [starCell_starSuppPt, htop] at h
    exact congrArg Subtype.val h
  · rw [← M₁.framedConicalAt_starSupp_iff hO₁ z₁ hR₁,
      ← framedConicalAt_iff (M₁.projClosed_starSupp hO₁ z₁) E hfg,
      framedConicalAt_iff_of_subset (M₂.starSupp_subset hO₂ z₂ hR₂) (M₂.projClosed_starSupp hO₂ z₂)
        (M₂.isOpen_starSupp hO₂ z₂ hR₂) (f' := M₂.starStrat hO₂ z₂ hR₂) (fun _ _ => Iff.rfl),
      M₂.inclusion_starSupp hO₂ z₂ hR₂]

/-- **Framed conicality from a framed conical cell with the same local brace** (MD
arXiv:2208.13758, Thm. 2.3.3, the step "combinatorially conical ⇒ framed conical" once the local
brace is that of a framed conical model): if every point in the cell of `z₂` is framed conical and
the labelled local braces at `z₁` and `z₂` are isomorphic, then `z₁` is framed conical. -/
theorem framedConicalAt_of_braceIso (M₁ M₂ : NMesh n) (hO₁ : M₁.IsOpenTower)
    (hO₂ : M₂.IsOpenTower) (hR₁ : M₁.Refines Z₁ f₁) (hR₂ : M₂.Refines Z₂ f₂) (z₁ : M₁.TopSp)
    (z₂ : M₂.TopSp) {β : _ ≃o _}
    (I : Tower.Iso (braceAt M₁ (M₁.hasEntrBundlesOpen hO₁) z₁)
      (braceAt M₂ (M₂.hasEntrBundlesOpen hO₂) z₂) β)
    (hlab : ∀ c c' : (braceAt M₁ (M₁.hasEntrBundlesOpen hO₁) z₁).top,
      f₁ (M₁.zHomeo hR₁.supp (braceTopIso M₁ _ z₁ c).1.rep) =
          f₁ (M₁.zHomeo hR₁.supp (braceTopIso M₁ _ z₁ c').1.rep) ↔
        f₂ (M₂.zHomeo hR₂.supp (braceTopIso M₂ _ z₂ (I.topIso c)).1.rep) =
          f₂ (M₂.zHomeo hR₂.supp (braceTopIso M₂ _ z₂ (I.topIso c')).1.rep))
    (h₂ : ∀ w : M₂.TopSp, FPos.of M₂.topStrat w = FPos.of M₂.topStrat z₂ →
      FramedConicalAt Z₂ f₂ (M₂.zHomeo hR₂.supp w)) :
    FramedConicalAt Z₁ f₁ (M₁.zHomeo hR₁.supp z₁) := by
  obtain ⟨w, hw, h⟩ := exists_framedConicalAt_iff_of_braceIso M₁ M₂ hO₁ hO₂ hR₁ hR₂ z₁ z₂ I hlab
  exact h.2 (h₂ w hw)

/-- **Framed conical points give framed conical points with the same local brace** (MD
arXiv:2208.13758, Thm. 2.3.3, the transport step of "framed conical ⇒ combinatorially conical"):
if `z₁` is framed conical and the labelled local braces at `z₁` and `z₂` are isomorphic, then some
point in the cell of `z₂` is framed conical. -/
theorem exists_framedConicalAt_of_braceIso (M₁ M₂ : NMesh n) (hO₁ : M₁.IsOpenTower)
    (hO₂ : M₂.IsOpenTower) (hR₁ : M₁.Refines Z₁ f₁) (hR₂ : M₂.Refines Z₂ f₂) (z₁ : M₁.TopSp)
    (z₂ : M₂.TopSp) {β : _ ≃o _}
    (I : Tower.Iso (braceAt M₁ (M₁.hasEntrBundlesOpen hO₁) z₁)
      (braceAt M₂ (M₂.hasEntrBundlesOpen hO₂) z₂) β)
    (hlab : ∀ c c' : (braceAt M₁ (M₁.hasEntrBundlesOpen hO₁) z₁).top,
      f₁ (M₁.zHomeo hR₁.supp (braceTopIso M₁ _ z₁ c).1.rep) =
          f₁ (M₁.zHomeo hR₁.supp (braceTopIso M₁ _ z₁ c').1.rep) ↔
        f₂ (M₂.zHomeo hR₂.supp (braceTopIso M₂ _ z₂ (I.topIso c)).1.rep) =
          f₂ (M₂.zHomeo hR₂.supp (braceTopIso M₂ _ z₂ (I.topIso c')).1.rep))
    (h₁ : FramedConicalAt Z₁ f₁ (M₁.zHomeo hR₁.supp z₁)) :
    ∃ w : M₂.TopSp, FPos.of M₂.topStrat w = FPos.of M₂.topStrat z₂ ∧
      FramedConicalAt Z₂ f₂ (M₂.zHomeo hR₂.supp w) := by
  obtain ⟨w, hw, h⟩ := exists_framedConicalAt_iff_of_braceIso M₁ M₂ hO₁ hO₂ hR₁ hR₂ z₁ z₂ I hlab
  exact ⟨w, hw, h.1 h₁⟩

end NMesh

end FCT.Mesh
