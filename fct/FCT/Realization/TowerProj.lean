module

public import FCT.Coarsening.StratTruss
public import FCT.Realization.BundleIso
public import FCT.Realization.FibreGlue
public import FCT.Realization.CellMsh

/-!
# Projections of mesh towers to their base

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Def 4.46 and Term 4.50
(closed meshes). The projection of the top total space of a mesh tower to its base, and the facts
about it used to glue maps of meshes level by level (DD Cor 4.134, see
`FCT.Realization.TowerGlue`). A level `k` of a tower is the base of its upper part, so projecting
to the base is projecting to any level.

* `MeshFamily.proj` and **`MeshFamily.isPreconnected_proj_fibre`**: the fibres of a closed 1-mesh
  bundle are intervals.
* **`MeshTower.proj`**, `continuous_proj`, `surjective_proj` (from `MeshTower.ProjSurj`).
* `MeshTower.compactSpace_topSp`, `t2Space_topSp`: the top total space of a closed tower over a
  compact Hausdorff base is compact Hausdorff.
* **`MeshTower.isPreconnected_proj_fibre`**: over a compact Hausdorff base, the fibres of the
  projection of a closed tower are preconnected. Each stage has interval fibres, and preimages of
  preconnected sets under closed surjections with preconnected fibres are preconnected
  (`isPreconnected_preimage_of_isClosedMap`).
* **`MeshTower.Hom.proj_topMap`**: maps of towers commute with the projections.
* `MeshTower.labProj`, `MeshTower.strat_proj`: the label of the base point is read off the label
  of the top point; **`MeshTower.exists_lift_topStrat`**: two base points in one stratum have lifts in one
  top stratum (the numbers of cuts and end types depend only on the stratum).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace FCT.Mesh

universe u v

/-! ### One stage -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} (F : MeshFamily σ)

/-- The projection of the total space of a family of 1-meshes to its base. -/
def proj (z : F.total) : B := z.1.1

lemma continuous_proj : Continuous F.proj := continuous_fst.comp continuous_subtypeVal

/-- **The fibres of a closed 1-mesh bundle are intervals**, hence preconnected. -/
theorem isPreconnected_proj_fibre {F : MeshFamily σ} (hF : F.IsClosedBundle) (b : B) :
    IsPreconnected (F.proj ⁻¹' {b}) := by
  have h : Subtype.val '' (F.proj ⁻¹' {b}) = {b} ×ˢ Icc (F.lo b) (F.hi b) := by
    ext q
    simp only [mem_image, mem_preimage, mem_singleton_iff, mem_prod, proj]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hz, ?_⟩
      have := z.2
      change z.1.2 ∈ F.supp z.1.1 at this
      rwa [closedSupp hF, hz] at this
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨q, ?_⟩, h₁, rfl⟩
      change q.2 ∈ F.supp q.1
      rw [closedSupp hF, h₁]
      exact h₂
  exact Topology.IsInducing.subtypeVal.isPreconnected_image.1
    (h ▸ isPreconnected_singleton.prod isPreconnected_Icc)

/-- Over a point of a stratum, every stratum of the total space over that base stratum is met:
the end types and the number of cuts depend only on the base stratum. -/
theorem exists_tot_eq (z : F.total) {b : B} (hb : σ b = σ z.1.1) :
    ∃ z' : F.total, z'.1.1 = b ∧ F.tot z' = F.tot z := by
  obtain ⟨y, hy, hk⟩ := F.exists_height b (k := F.height z.1.1 z.1.2)
    (hb ▸ minH_le_height z.2) (hb ▸ height_le_maxH z.2)
  exact ⟨⟨(b, y), hy⟩, rfl, Prod.ext hb hk⟩

end MeshFamily

/-! ### Towers -/

namespace MeshTower

/-- **The projection of the top total space of a tower to its base.** -/
def proj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    (T : MeshTower n σ) → T.TopSp → B
  | 0, _, _, _, _, _ => fun p => p
  | _ + 1, _, _, _, _, ⟨F, T⟩ => fun p => F.proj (proj T p)

theorem continuous_proj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → Continuous T.proj
  | 0, _, _, _, _, _ => continuous_id
  | _ + 1, _, _, _, _, ⟨F, T⟩ => by
    change Continuous fun p : T.TopSp => F.proj (T.proj p)
    exact F.continuous_proj.comp (continuous_proj T)

theorem surjective_proj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → T.ProjSurj → Function.Surjective T.proj
  | 0, _, _, _, _, _, _ => Function.surjective_id
  | _ + 1, _, _, _, _, ⟨F, T⟩, ⟨hS, hT⟩ => fun b => by
    obtain ⟨z, hz⟩ := hS b
    obtain ⟨p, hp⟩ := surjective_proj T hT z
    exact ⟨p, by change F.proj (T.proj p) = b; rw [hp]; exact hz⟩

/-- The top total space of a tower over a Hausdorff base is Hausdorff. -/
theorem t2Space_topSp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [T2Space B] →
    {S : Type v} → {σ : B → S} → (T : MeshTower n σ) → T2Space T.TopSp
  | 0, _, _, h, _, _, _ => h
  | _ + 1, _, _, _, _, _, ⟨_, T⟩ => t2Space_topSp T

instance {n : ℕ} {B : Type u} [TopologicalSpace B] [T2Space B] {S : Type v} {σ : B → S}
    (T : MeshTower n σ) : T2Space T.TopSp := t2Space_topSp T

/-- **The top total space of a closed tower over a compact base is compact.** -/
theorem compactSpace_topSp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [CompactSpace B] →
    {S : Type v} → {σ : B → S} → (T : MeshTower n σ) → T.IsClosedTower → CompactSpace T.TopSp
  | 0, _, _, h, _, _, _, _ => h
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩ =>
    have := MeshFamily.compactSpace_total hF.2 hF.1
    compactSpace_topSp T hT

/-- **The fibres of the projection of a closed tower over a compact Hausdorff base are
preconnected.** -/
theorem isPreconnected_proj_fibre : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [CompactSpace B] → [T2Space B] → {S : Type v} → {σ : B → S} → (T : MeshTower n σ) →
    T.IsClosedTower → ∀ b, IsPreconnected (T.proj ⁻¹' {b})
  | 0, _, _, _, _, _, _, _, _, _ => isPreconnected_singleton
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, b => by
    have := MeshFamily.compactSpace_total hF.2 hF.1
    have := compactSpace_topSp T hT
    exact isPreconnected_preimage_of_isClosedMap (continuous_proj T).isClosedMap
      (surjective_proj T (projSurj_of_isClosedTower T hT)) (isPreconnected_proj_fibre T hT)
      (F.isPreconnected_proj_fibre hF b)

/-- **Maps of towers commute with the projections to the bases.** -/
theorem Hom.proj_topMap : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → (h : T.Hom T' f) →
    ∀ p, T'.proj (h.topMap.toFun p) = f.toFun (T.proj p)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, T⟩, ⟨_, T'⟩, _, ⟨c, h⟩, p => by
    change (T'.proj (h.topMap.toFun p)).1.1 = _
    rw [Hom.proj_topMap h p]
    exact c.fst _

/-- The label of the base stratum below a top stratum. -/
def labProj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    (T : MeshTower n σ) → T.TopLab → S
  | 0, _, _, _, _, _ => fun l => l
  | _ + 1, _, _, _, _, ⟨_, T⟩ => fun l => (labProj T l).1

/-- **The stratum of the projection is read off the top stratum.** -/
theorem strat_proj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → ∀ p, σ (T.proj p) = T.labProj (T.topStrat p)
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, ⟨_, T⟩, p => congrArg Prod.fst (strat_proj T p)

/-- **Lifts in one top stratum**: a base point in the stratum of the projection of `p` is the
projection of a point in the top stratum of `p`. -/
theorem exists_lift_topStrat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → ∀ (p : T.TopSp) (b : B), σ b = σ (T.proj p) →
    ∃ q, T.proj q = b ∧ T.topStrat q = T.topStrat p
  | 0, _, _, _, _, _, _, b, hb => ⟨b, rfl, hb⟩
  | _ + 1, _, _, _, _, ⟨F, T⟩, p, b, hb => by
    obtain ⟨z, hz, hzt⟩ := F.exists_tot_eq (T.proj p) hb
    obtain ⟨q, hq, hqt⟩ := exists_lift_topStrat T p z hzt
    exact ⟨q, by change F.proj (T.proj q) = b; rw [hq]; exact hz, hqt⟩

end MeshTower

end FCT.Mesh
