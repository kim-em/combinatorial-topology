module

public import FCT.ManifoldDiagram.StarFibre
public import FCT.ManifoldDiagram.ProductMesh
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# The shrunk-star tower (MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2)

MD's proof of Thm. 2.3.3 uses the classifying submesh of the local brace `T^{≤x} ↪ T`.  The open
star of `x` is not a submesh in general (its band bounds are only semicontinuous, see
`FCT/ManifoldDiagram/StarFibre.lean`), so each level is shrunk.  This file assembles the shrunk
stars of all levels into a mesh tower.

* `StarBase σ x σ'`: a stratified open embedding `ι : B' → B` over a label map `ψ`, whose induced
  map of entrance path posets is an isomorphism `α : FPos σ' ≃o Set.Iic x`.  This is the shape of
  the inclusion of the shrunk star of the levels below into the original tower.
* `starLevel`: one level.  The shrunk open star of `x'` (`MeshFamily.shrink`), chosen to contain a
  given point of the open star, pulled back along `ι`.  **`isOpenBundle_starLevel`**,
  **`hasSingularLimits_starLevel`**.  **`starLevelIsoOver`**: its entrance path bundle is
  `(entrBundleGen F).restrict x'` over `α` (from `entrIso_shrink` and the pullback isomorphisms).
  **`starLevelBase`**: the inclusion of its total space into the total space of `F` is again a
  `StarBase`, now over `x'`.
* `MeshTower.baseMap`, `MeshTower.braceAt` (the local brace of `ETrsGen T` at the cell of a top
  point, in cons form).
* **`MeshTower.starTower`**: the shrunk-star tower through a top point `z`, level by level.
  **`isOpenTower_starTower`**, **`hasSingularLimits_starTower`**, and **`starTowerIso`**:
  `ETrsGen (starTower …) ≅ braceAt T z` over `α`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace FCT.Mesh

universe u v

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

variable {B : Type u} [TopologicalSpace B] [TopologicalSpace.MetrizableSpace B] {S : Type v}
  {σ : B → S} [Fact (IsEntrAntisymm σ)] {F : MeshFamily σ}
  (hO : F.IsOpenBundle) (hE : F.IsEntrBundle) (hL : F.HasSingularLimits)
  (hfinσ : (range σ).Finite) (x' : FPos F.tot)
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]
  (Q : StarBase σ (F.fproj x') σ') (b₀ : B') (p₀ : F.total) (hp₀ : FPos.of F.tot p₀ ≤ x')
  (hb₀ : Q.ι b₀ = p₀.1.1)

omit [TopologicalSpace.MetrizableSpace B] in
include hp₀ hb₀ in
lemma mem_band_of_le :
    p₀.1.2 ∈ Ioo (bandLo (starBand hO.2 hE x') (Q.toStar b₀ : B))
      (bandHi (starBand hO.2 hE x') (Q.toStar b₀ : B)) := by
  have h := ((fpos_le_iff_band hO.2 hE x' p₀).1 hp₀).2
  change p₀.1.2 ∈ Ioo (bandLo _ (Q.ι b₀)) (bandHi _ (Q.ι b₀))
  rw [hb₀]
  exact h

include hL hfinσ hp₀ hb₀ in
lemma exists_starShrink :
    ∃ E : ShrinkData (starBand hO.2 hE x') (starSet (F.fproj x')),
      E.lo (Q.toStar b₀) < p₀.1.2 ∧ p₀.1.2 < E.hi (Q.toStar b₀) := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (starSet (F.fproj x'))
  exact exists_shrinkData hO.2 hE x' hO.1 hL (F.finite_range_tot hfinσ) hfinσ (Q.toStar b₀)
    (mem_band_of_le hO hE x' Q b₀ p₀ hp₀ hb₀)

/-- The shrinking data of a level, chosen around `p₀`. -/
def starShrink : ShrinkData (starBand hO.2 hE x') (starSet (F.fproj x')) :=
  Classical.choose (exists_starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀)

lemma starShrink_spec :
    (starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).lo (Q.toStar b₀) < p₀.1.2 ∧
      p₀.1.2 < (starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).hi (Q.toStar b₀) :=
  Classical.choose_spec (exists_starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀)

/-- **One level of the shrunk-star tower**: the shrunk open star of `x'` around `p₀`, pulled back
along the star base `ι`. -/
def starLevel : MeshFamily σ' :=
  (shrink (starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀)).pullback Q.continuous_toStar
    Q.strat_toStar

omit [TopologicalSpace.MetrizableSpace B] in
include hL in
lemma isOpenBundle_shrink' (E : ShrinkData (starBand hO.2 hE x') (starSet (F.fproj x'))) :
    (shrink E).IsOpenBundle ∧ (shrink E).HasSingularLimits :=
  ⟨isOpenBundle_shrink hO.2 hE x' hO.1 hL E, hasSingularLimits_shrink hO.2 hE x' hO.1 hL E⟩

theorem isOpenBundle_starLevel : (starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).IsOpenBundle ∧
    (starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).HasSingularLimits := by
  have h := isOpenBundle_shrink' hO hE hL x' (starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀)
  have h' := IsBundle.pullback _ Q.continuous_toStar Q.strat_toStar h.1.1 h.2
  exact ⟨⟨h'.1, fun _ => ⟨id, id⟩⟩, h'.2⟩

theorem isEntrBundle_starLevel : (starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).IsEntrBundle :=
  isEntrBundle_of_isOpenBundle (isOpenBundle_starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).1
    (isOpenBundle_starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).2

/-- **One level of the local brace**: the entrance path bundle of a level of the shrunk-star tower
is the restriction of the entrance path bundle of `F` to `Set.Iic x'`, over `α`. -/
def starLevelIsoOver :
    ((starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).entrBundleGen
      (isEntrBundle_starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀)).IsoOver
      ((F.entrBundleGen hE).restrict x') Q.α :=
  let E := starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀
  have hS := isOpenBundle_shrink' hO hE hL x' E
  have hSE : (shrink E).IsEntrBundle := isEntrBundle_of_isOpenBundle hS.1 hS.2
  let c₁ := (shrink E).pullIsoOverGen hSE Q.continuous_toStar Q.strat_toStar
    (isEntrBundle_starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀)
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
def starLevelIncl (p : (starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).total) : F.total :=
  shrinkIncl (starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀) hO.2 (pullbackMap p)

lemma starLevelIncl_val (p : (starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).total) :
    (starLevelIncl hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀ p).1 = (Q.ι p.1.1, p.1.2) := rfl

omit [TopologicalSpace.MetrizableSpace B] in
lemma isOpen_total_of_isOpenBundle {B₁ : Type*} [TopologicalSpace B₁] {S₁ : Type*}
    {σ₁ : B₁ → S₁} {F₁ : MeshFamily σ₁} (h : F₁.IsOpenBundle) : IsOpen F₁.total :=
  isOpen_total (F := F₁) h.2 h.1.continuous_lo h.1.continuous_hi

/-- **The inclusion of a level is an open embedding.** -/
theorem isOpenEmbedding_starLevelIncl :
    IsOpenEmbedding (starLevelIncl hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀) := by
  refine IsOpenEmbedding.of_comp _ (isOpen_total_of_isOpenBundle hO).isOpenEmbedding_subtypeVal ?_
  have h₁ := (isOpen_total_of_isOpenBundle
    (isOpenBundle_starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).1).isOpenEmbedding_subtypeVal
  exact (Q.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp h₁

/-- The label map of the inclusion of a level: heights shift by `2 a`. -/
def starLevelLab (t : S' × ℕ) : S × ℕ :=
  (Q.ψ t.1, t.2 + 2 * (starBand hO.2 hE x').a (Q.ψ t.1))

lemma strat_starLevelIncl (p : (starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).total) :
    F.tot (starLevelIncl hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀ p) =
      starLevelLab hO hE x' Q ((starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).tot p) := by
  have h := tot_pullbackMap (F := shrink (starShrink hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀))
    (hG := Q.continuous_toStar) (hσ := Q.strat_toStar) p
  rw [starLevelIncl, tot_shrinkIncl, h]
  rfl

/-- **The inclusion of a level is a star base over `x'`.** -/
def starLevelBase : StarBase F.tot x' (starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).tot where
  ι := starLevelIncl hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀
  isOpenEmbedding := isOpenEmbedding_starLevelIncl hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀
  ψ := starLevelLab hO hE x' Q
  strat := strat_starLevelIncl hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀
  α := (starLevelIsoOver hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).toOrderIso
  α_val t := by
    simp only [starLevelIsoOver]
    rfl

@[simp] lemma starLevelBase_α :
    (starLevelBase hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).α =
      (starLevelIsoOver hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).toOrderIso := rfl

/-- The point `p₀` in the level. -/
def starLevelPt : (starLevel hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀).total :=
  ⟨(b₀, p₀.1.2), by
    change p₀.1.2 ∈ (shrink _).supp (Q.toStar b₀)
    rw [mem_supp_shrink]
    exact starShrink_spec hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀⟩

lemma starLevelIncl_pt :
    starLevelIncl hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀ (starLevelPt hO hE hL hfinσ x' Q b₀ p₀ hp₀ hb₀)
      = p₀ :=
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

/-- **The shrunk-star tower through a top point `z`**: at every level the shrunk open star of
the cell of the projection of `z`, around that projection, pulled back along the inclusion of the
levels below (`starLevel`).  It lives over the source of a star base `Q` of the cell of the base
point of `z`. -/
def starTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.IsOpenTower → T.HasSingularLimits →
    T.HasEntrBundles → (range σ).Finite → (z : T.TopSp) → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') → Q.ι b₀ = T.baseMap z →
    MeshTower n σ'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀ =>
    ⟨starLevel hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀,
      starTower T hTO hTL hTE (F.finite_range_tot hfin) z
        (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀)
        (starLevelPt hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀)
        (starLevelIncl_pt hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl
          h₀)⟩

/-- **The shrunk-star tower is open, with singular limits and entrance path truss bundles.** -/
theorem isOpenTower_starTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) →
    (starTower T hTO hTL hT hfin z Q b₀ h₀).IsOpenTower ∧
      (starTower T hTO hTL hT hfin z Q b₀ h₀).HasSingularLimits ∧
      (starTower T hTO hTL hT hfin z Q b₀ h₀).HasEntrBundles
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial, trivial⟩
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀ =>
    have h := isOpenBundle_starLevel hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀
      (T.baseMap z) le_rfl h₀
    have ih := isOpenTower_starTower T hTO hTL hTE (F.finite_range_tot hfin) z
      (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀)
      (starLevelPt hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀)
      (starLevelIncl_pt hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀)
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
    (h₀ : Q.ι b₀ = T.baseMap z) → (hN : (starTower T hTO hTL hT hfin z Q b₀ h₀).HasEntrBundles) →
    Truss.Tower.Iso (ETrsGen (starTower T hTO hTL hT hfin z Q b₀ h₀) hN) (braceAt T hT z) Q.α
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, hN =>
    ⟨starLevelIsoOver hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀,
      starTowerIso T hTO hTL hTE (F.finite_range_tot hfin) z
        (starLevelBase hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀)
        (starLevelPt hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀)
        (starLevelIncl_pt hO hE hL hfin (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl
          h₀) hN.2⟩

end MeshTower

end FCT.Mesh
