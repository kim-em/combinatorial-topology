module

public import FCT.Realization.CellSubdiv

/-!
# Towards DD Lemma 4.133: framed subdivisions are flat

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Lemma 4.133 (framed
subdivisions are flat), stated as `FramedSubdivFlat` in `FCT.Realization.CellSubdiv`. DD's outline
builds an `n`-mesh structure on `CStr Y` by refining the levels of `cellMsh X` along the cellwise
maps of meshes `cellMsh (Y^{≥ y}) → cellMsh X`. This file proves the case `n = 0` and the first
step of that construction: the levelwise stratification by images of cells is well defined.

* `FrCellComplex.eq_of_le_zero`, `OrdReal.subsingleton_of_subsingleton` and
  **`framedSubdivFlat_zero`**: DD Lemma 4.133 for `n = 0`. A `0`-framed regular cell complex has no
  two comparable cells (a `1`-simplex would need a frame `Fin 1 ↪ Fin 0`), so a `0`-framed regular
  cell is a point, and `Y`, whose realization is homeomorphic to it, is a point.
* `IsImgPartition f τ` (the images under maps `f i` of the strata of stratified spaces `(X i, τ i)`
  cover the target, and two of them that meet are equal, `IsImgPartition.image_eq`).
* `MeshTower.ImgPiece` (a tower with a map into `T'`), `ImgPiece.IsGood` (closed over a compact
  Hausdorff base, levelwise injective, injective base map), `ImgPiece.down` (the piece one level
  up) and `ImgPiece.LevelPartition` (the images of strata partition every level of `T'`).
* **`MeshFamily.isImgPartition_base`** (one level down): if the images of the total strata of
  closed 1-mesh bundles `F i → F'` over injective base maps partition the total space of `F'`,
  the images of the base strata partition the base. The fibre of `F'` over a point is
  preconnected and covered by the closed images, and the image of a base stratum is carried along
  it from piece to piece through common points (`MeshFamily.exists_tot_eq`).
* **`MeshTower.ImgPiece.levelPartition`**: if the images of the top strata partition the top total
  space of a closed tower, the images of strata partition every level.
* `OrdReal.exists_cellIncl_eq_of_le`, `cellImgPiece`, **`levelPartition_cellImgPiece`** and
  **`exists_levelPartition_of_isFramedSubdivInjGen`**: for a framed subdivision
  `F : CStr Y → CStr X` (`IsFramedSubdivInjGen`, `Y` any framed regular cell complex) the images
  of the strata of the cell meshes `cellMsh (Y^{≥ y})` partition every level of `cellMsh X`. On
  the top level these images are the images under `F` of the open cells of `Y`.

**Not yet done.** The remaining steps towards DD Lemma 4.133: each level of `cellMsh X`, stratified
by this partition, is the base of a closed 1-mesh bundle refining the corresponding stage of
`cellMsh X` (cuts: the images of the cuts of the cell meshes; the refined stages as families of
1-meshes are built in `FCT.Realization.SubdivRefine`); the cellwise maps become maps of meshes
into the refined tower; and the mesh complex of the refined tower is `Y` with its framing, so that
`Y` is flat (`NMesh.meshCplx`).
-/

@[expose] public section

noncomputable section

open Set FCT.Geometry

namespace FCT.Geometry.FrCellComplex

/-- **In a `0`-framed regular cell complex no two distinct cells are comparable**: the chain on
them would be a `1`-simplex, whose frame is an embedding `Fin 1 ↪ Fin 0`. -/
theorem eq_of_le_zero (C : FrCellComplex.{0} 0) {x y : C.X} (h : x ≤ y) : x = y := by
  by_contra hne
  have hf : C.K.IsFace {x, y} := (C.isFace_iff _).2
    ⟨insert_nonempty _ _, IsChain.pair h⟩
  obtain ⟨m, z, hz, hr⟩ := hf
  rcases m with _ | m
  · have hx : x ∈ range z := hr ▸ mem_insert _ _
    have hy : y ∈ range z := hr ▸ mem_insert_of_mem _ rfl
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact hne (congrArg z (Subsingleton.elim (α := Fin 1) i j))
  · exact (C.F.fr z hz 0).elim0

end FCT.Geometry.FrCellComplex

namespace FCT.Mesh

/-- The realization of the order complex of a poset with one element is a point. -/
theorem OrdReal.subsingleton_of_subsingleton {P : Type} [PartialOrder P] [Subsingleton P] :
    Subsingleton (OrdReal P) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : OrdReal P, z = AbstractSimplicialComplex.vertex _ (OrdReal.leastVertex x) :=
    fun z => AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ z (by
      obtain ⟨v, hv⟩ := z.val.support_nonempty_iff.2 (fun h0 => by
        have := AbstractSimplicialComplex.Realization.sum_eq_one _ z
        rw [h0] at this; simp at this)
      ext w
      simp only [Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim v w ▸ hv⟩)
  rw [h x, h y]

/-- **DD Lemma 4.133 for `n = 0`.** A `0`-framed regular cell is a point, so a framed regular
cell complex homeomorphic to it on classifying stratifications is a point, hence flat. -/
theorem framedSubdivFlat_zero : FramedSubdivFlat 0 := by
  intro Y X hX F _
  obtain ⟨x₀, hx₀⟩ := hX
  have hXs : Subsingleton X.obj.X := ⟨fun a b =>
    ((X.obj.eq_of_le_zero (hx₀ a)).symm).trans (X.obj.eq_of_le_zero (hx₀ b))⟩
  have hR := OrdReal.subsingleton_of_subsingleton (P := X.obj.X)
  have hYs : Subsingleton Y.X := ⟨fun a b => AbstractSimplicialComplex.vertex_injective _
    (F.toHomeomorph.injective (Subsingleton.elim _ _))⟩
  exact .point Y.F hYs
    ⟨OrdReal.leastVertex (F.toHomeomorph.symm (AbstractSimplicialComplex.vertex _ x₀))⟩


universe u v w

/-! ### Partitions by images of strata -/

/-- **The images of strata partition `Y`**: a finite family of stratified spaces `(X i, τ i)`
mapping to `Y` by `f i` covers `Y`, and two images of strata `f i (τ i ⁻¹ s)`, `f j (τ j ⁻¹ s')`
that meet are equal (`IsImgPartition.image_eq`). Stated pointwise: if `f i x = f j x'`, every
point of the stratum of `x` has the same image as a point of the stratum of `x'`. -/
def IsImgPartition {ι : Type w} {Y : Type u} {X : ι → Type u} {I : ι → Type v}
    (f : ∀ i, X i → Y) (τ : ∀ i, X i → I i) : Prop :=
  (∀ y, ∃ i x, f i x = y) ∧
    ∀ i j (x : X i) (x' : X j), f i x = f j x' → ∀ x₂, τ i x₂ = τ i x →
      ∃ x₂', τ j x₂' = τ j x' ∧ f i x₂ = f j x₂'

/-- In set form: **images of strata that meet are equal.** -/
theorem IsImgPartition.image_eq {ι : Type w} {Y : Type u} {X : ι → Type u} {I : ι → Type v}
    {f : ∀ i, X i → Y} {τ : ∀ i, X i → I i} (h : IsImgPartition f τ) {i j : ι} {s : I i}
    {s' : I j} (hm : (f i '' (τ i ⁻¹' {s}) ∩ f j '' (τ j ⁻¹' {s'})).Nonempty) :
    f i '' (τ i ⁻¹' {s}) = f j '' (τ j ⁻¹' {s'}) := by
  obtain ⟨y, ⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩ := hm
  have hx : τ i x = s := hx
  have hx' : τ j x' = s' := hx'
  apply Subset.antisymm
  · rintro _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨x₂', h₁, h₂⟩ := h.2 i j x x' hxx'.symm x₂ (hx₂.trans hx.symm)
    exact ⟨x₂', h₁.trans hx', h₂.symm⟩
  · rintro _ ⟨x₂', hx₂', rfl⟩
    obtain ⟨x₂, h₁, h₂⟩ := h.2 j i x' x hxx' x₂' (hx₂'.trans hx'.symm)
    exact ⟨x₂, h₁.trans hx, h₂.symm⟩

namespace MeshTower

/-- **An image piece** of a mesh tower `T'`: a tower `T₀` with a map `T₀ → T'`. -/
structure ImgPiece {n : ℕ} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
    (T' : MeshTower n σ') where
  /-- The base of the piece. -/
  {B₀ : Type u}
  [top₀ : TopologicalSpace B₀]
  /-- The labels of the base of the piece. -/
  {S₀ : Type v}
  /-- The stratification of the base of the piece. -/
  {σ₀ : B₀ → S₀}
  /-- The tower of the piece. -/
  T₀ : MeshTower n σ₀
  /-- The base map. -/
  β : StratMap σ₀ σ'
  /-- The map of towers. -/
  b : T₀.Hom T' β

attribute [instance] ImgPiece.top₀

variable {n : ℕ} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- **A piece is good**: its tower is closed over a compact Hausdorff base, its map is levelwise
injective and its base map is injective. -/
structure ImgPiece.IsGood {T' : MeshTower n σ'} (P : ImgPiece T') : Prop where
  closed : P.T₀.IsClosedTower
  compact : CompactSpace P.B₀
  t2 : T2Space P.B₀
  inj : P.b.IsLevelInj
  injβ : Function.Injective P.β.toFun

/-- **The piece one level up**: the upper parts of the tower and the map. -/
def ImgPiece.down {T' : MeshTower (n + 1) σ'} (P : ImgPiece T') : ImgPiece T'.2 :=
  ⟨P.T₀.2, P.b.1.toStratMap, P.b.2⟩

theorem ImgPiece.IsGood.down {T' : MeshTower (n + 1) σ'} {P : ImgPiece T'} (h : P.IsGood) :
    P.down.IsGood where
  closed := h.closed.2
  compact := by
    have := h.compact
    exact MeshFamily.compactSpace_total h.closed.1.2 h.closed.1.1
  t2 := by
    have := h.t2
    change T2Space P.T₀.1.total
    infer_instance
  inj := h.inj.2
  injβ := h.inj.1

/-- **The levelwise stratification by images of pieces is a partition**: on every level of `T'`,
from the base up to the top total space, the images of the strata of the pieces partition the
level (`IsImgPartition`). -/
def ImgPiece.LevelPartition {ι : Type w} :
    {n : ℕ} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T' : MeshTower n σ'} → (ι → ImgPiece T') → Prop
  | 0, _, _, _, _, _, P => IsImgPartition (fun i => (P i).β.toFun) (fun i => (P i).σ₀)
  | _ + 1, _, _, _, _, _, P => IsImgPartition (fun i => (P i).β.toFun) (fun i => (P i).σ₀) ∧
      ImgPiece.LevelPartition (fun i => (P i).down)

theorem ImgPiece.LevelPartition.base {ι : Type w} :
    {n : ℕ} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T' : MeshTower n σ'} → {P : ι → ImgPiece T'} → ImgPiece.LevelPartition P →
    IsImgPartition (fun i => (P i).β.toFun) (fun i => (P i).σ₀)
  | 0, _, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, _, _, h => h.1

/-- **One level down**: for a closed 1-mesh bundle `F'` and maps of closed 1-mesh bundles
`c i : F i → F'` over injective base maps, with closed images, if the images of the total strata
partition the total space of `F'`, then the images of the base strata partition the base. The
fibre of `F'` over a point is preconnected and covered by the closed images; walking along it
from piece to piece through common points carries the image of a base stratum along. -/
theorem _root_.FCT.Mesh.MeshFamily.isImgPartition_base {ι : Type w} [Finite ι] {F' : MeshFamily σ'}
    (hF' : F'.IsClosedBundle) {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
    {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} (hF : ∀ i, (F i).IsClosedBundle)
    {β : ∀ i, StratMap (σ i) σ'} (c : ∀ i, MeshFamily.Hom (F i) F' (β i))
    (hβ : ∀ i, Function.Injective (β i).toFun) (hcl : ∀ i, IsClosed (range (c i).toFun))
    (h : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot)) :
    IsImgPartition (fun i => (β i).toFun) σ := by
  have hlo : ∀ i (w : B i), ∃ z : (F i).total, z.1.1 = w := fun i w =>
    ⟨⟨(w, (F i).lo w), MeshFamily.lo_mem_supp (hF i).2 w⟩, rfl⟩
  refine ⟨fun b' => ?_, fun i j w w' hww' => ?_⟩
  · obtain ⟨i, z, hz⟩ := h.1 ⟨(b', F'.lo b'), MeshFamily.lo_mem_supp hF'.2 b'⟩
    exact ⟨i, z.1.1, by
      change (β i).toFun z.1.1 = b'
      rw [← (c i).fst]
      exact congrArg (fun p : F'.total => p.1.1) hz⟩
  set b := (β i).toFun w with hb
  let G : Set ι := {k | ∃ v, (β k).toFun v = b ∧ ∀ w₂, σ i w₂ = σ i w →
    ∃ v₂, σ k v₂ = σ k v ∧ (β i).toFun w₂ = (β k).toFun v₂}
  suffices hj : j ∈ G by
    obtain ⟨v, hv, hG⟩ := hj
    obtain rfl : v = w' := hβ j (hv.trans hww')
    exact hG
  have hiG : i ∈ G := ⟨w, rfl, fun w₂ hw₂ => ⟨w₂, hw₂, rfl⟩⟩
  by_contra hjG
  have hfin : ∀ A : Set ι, IsClosed (⋃ k ∈ A, range (c k).toFun) := fun A =>
    (Set.toFinite A).isClosed_biUnion fun k _ => hcl k
  have hmem : ∀ k (z : (F k).total), (β k).toFun z.1.1 = b →
      (c k).toFun z ∈ F'.proj ⁻¹' {b} := fun k z hz => by
    change ((c k).toFun z).1.1 = b
    rw [(c k).fst, hz]
  obtain ⟨z, hz⟩ := hlo i w
  obtain ⟨z', hz'⟩ := hlo j w'
  obtain ⟨p, hpΦ, hpG, hpG'⟩ := isPreconnected_closed_iff.1 (F'.isPreconnected_proj_fibre hF' b)
    _ _ (hfin G) (hfin Gᶜ)
    (fun p _ => by
      obtain ⟨k, x, hx⟩ := h.1 p
      by_cases hk : k ∈ G
      · exact Or.inl (mem_biUnion hk ⟨x, hx⟩)
      · exact Or.inr (mem_biUnion (show k ∈ Gᶜ from hk) ⟨x, hx⟩))
    ⟨_, hmem i z (by rw [hz]), mem_biUnion hiG ⟨z, rfl⟩⟩
    ⟨_, hmem j z' (by rw [hz']; exact hww'.symm), mem_biUnion (show j ∈ Gᶜ from hjG) ⟨z', rfl⟩⟩
  obtain ⟨k, hk, x, rfl⟩ := mem_iUnion₂.1 hpG
  obtain ⟨l, hl, x', hxx'⟩ := mem_iUnion₂.1 hpG'
  obtain ⟨v, hv, hG⟩ := hk
  have hpb : ((c k).toFun x).1.1 = b := hpΦ
  have hx1 : x.1.1 = v := hβ k (by rw [← (c k).fst, hpb, hv])
  refine hl ⟨x'.1.1, by rw [← (c l).fst, hxx', hpb], fun w₂ hw₂ => ?_⟩
  obtain ⟨v₂, hv₂, hv₂'⟩ := hG w₂ hw₂
  obtain ⟨z₂, hz₂, hz₂t⟩ := (F k).exists_tot_eq x (b := v₂) (by rw [hv₂, hx1])
  obtain ⟨z₂', h₁, h₂⟩ := h.2 k l x x' hxx'.symm z₂ hz₂t
  refine ⟨z₂'.1.1, congrArg Prod.fst h₁, ?_⟩
  rw [hv₂', ← hz₂, ← (c k).fst, ← (c l).fst]
  exact congrArg (fun p : F'.total => p.1.1) h₂

/-- **The levelwise stratification by images is a partition** (the first step of DD's outline for
Lemma 4.133). Let `T'` be a closed mesh tower over a compact Hausdorff base and `P` a finite family
of good pieces. If the images of the top strata of the pieces partition the top total space of
`T'`, then on every level of `T'` the images of the strata of the pieces partition the level. The
proof descends one level at a time by `MeshFamily.isImgPartition_base`. -/
theorem ImgPiece.levelPartition {ι : Type w} [Finite ι] :
    {n : ℕ} → {B' : Type u} → [TopologicalSpace B'] → [CompactSpace B'] → [T2Space B'] →
    {S' : Type v} → {σ' : B' → S'} → {T' : MeshTower n σ'} → T'.IsClosedTower →
    (P : ι → ImgPiece T') → (∀ i, (P i).IsGood) →
    IsImgPartition (fun i => (P i).b.topMap.toFun) (fun i => (P i).T₀.topStrat) →
    ImgPiece.LevelPartition P
  | 0, _, _, _, _, _, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, _, _, T', hT', P, hP, h => by
    have := MeshFamily.compactSpace_total hT'.1.2 hT'.1.1
    have hd := ImgPiece.levelPartition (T' := T'.2) hT'.2 (fun i => (P i).down)
      (fun i => (hP i).down) h
    refine ⟨MeshFamily.isImgPartition_base hT'.1 (fun i => (hP i).closed.1) (fun i => (P i).b.1)
      (fun i => (hP i).injβ) (fun i => ?_) hd.base, hd⟩
    have : CompactSpace (P i).T₀.1.total := ((hP i).down).compact
    exact (isCompact_range (P i).b.1.continuous).isClosed

end MeshTower


/-! ### The levelwise stratification of a framed subdivision -/

namespace OrdReal

variable {P : Type w} [PartialOrder P] [DecidableEq P]

/-- **A point of `|Δ P|` lies in the closed cell of every `y` below its least vertex**: it is the
image of a point of `|Δ (P^{≥ y})|` under the cell inclusion. -/
theorem exists_cellIncl_eq_of_le (x : OrdReal P) {y : P} (hy : y ≤ OrdReal.leastVertex x) :
    ∃ x' : OrdReal (Ici y), (OrdReal.cellIncl y).toFun x' = x := by
  have hsupp : ∀ q ∈ x.val.support, q ∈ Ici y := fun q hq =>
    hy.trans (OrdReal.leastVertex_le x hq)
  let w : Ici y →₀ ℝ := x.val.comapDomain Subtype.val Subtype.val_injective.injOn
  have hw : Finsupp.mapDomain Subtype.val w = x.val :=
    Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun q hq => ⟨⟨q, hsupp q hq⟩, rfl⟩
  have h0 : ∀ v, 0 ≤ w v := fun v => AbstractSimplicialComplex.Realization.nonneg _ x v.1
  have h1 : w.sum (fun _ r => r) = 1 := by
    rw [← Finsupp.sum_mapDomain_index (h := fun _ r => r) (fun _ => rfl) (fun _ _ _ => rfl), hw]
    exact AbstractSimplicialComplex.Realization.sum_eq_one _ x
  have hne : w.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
    rw [hne] at h1
    simp at h1
  have hch : IsChain (· ≤ ·) (w.support : Set (Ici y)) := by
    intro a ha b hb hab
    have ha' := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 ha)
    have hb' := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hb)
    rw [Finsupp.comapDomain_apply] at ha' hb'
    replace ha' := Finsupp.mem_support_iff.2 ha'
    replace hb' := Finsupp.mem_support_iff.2 hb'
    exact OrdReal.support_isChain x (by exact_mod_cast ha') (by exact_mod_cast hb')
      fun e => hab (Subtype.ext e)
  refine ⟨⟨w, AbstractSimplicialComplex.mem_realization_iff.2 ⟨w.support,
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.2 ⟨hne, hch⟩, ?_⟩⟩, ?_⟩
  · rw [@Finset.coe_image _ _ (_)]
    exact AbstractSimplicialComplex.mem_standardSimplex_iff.2 ⟨h0, h1, subset_rfl⟩
  · exact Subtype.ext (by rw [OrdReal.cellIncl, FCT.Geometry.OrdReal.map_val]; exact hw)

end OrdReal

variable {n : ℕ}

/-- **The pieces of a framed subdivision**: for each cell `y` of `Y`, the cell mesh of the closed
cell `Y^{≥ y}` with its cellwise map of meshes into `cellMsh X`. -/
def cellImgPiece (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (y : Y.X) : MeshTower.ImgPiece (cellMsh X) :=
  ⟨cellMsh (Y.flSubcell y), StratMap.id pointStrat, h y⟩

open Classical in
/-- **The levelwise stratification of a framed subdivision is a partition** (the first step of
DD's outline for Lemma 4.133). Let `F : CStr Y → CStr X` be a framed subdivision of a flat `X` by
any framed regular cell complex `Y`, with levelwise injective cellwise maps of meshes
`h y : cellMsh (Y^{≥ y}) → cellMsh X`. Then on every level of `cellMsh X` the images under the
`h y` of the strata of the cell meshes `cellMsh (Y^{≥ y})` cover the level, and two of them that
meet are equal. On the top level these images are the images under `F` of the open cells of `Y`;
the lower levels follow by `MeshTower.ImgPiece.levelPartition`. -/
theorem levelPartition_cellImgPiece (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) :
    MeshTower.ImgPiece.LevelPartition (cellImgPiece Y X h) := by
  refine MeshTower.ImgPiece.levelPartition (isClosedTower_cellMsh X) _ (fun y =>
    ⟨isClosedTower_cellMsh _, inferInstanceAs (CompactSpace PUnit),
      inferInstanceAs (T2Space PUnit), hinj y, fun a b _ => Subsingleton.elim (α := PUnit) a b⟩) ⟨?_, ?_⟩
  · intro p
    set x := F.toHomeomorph.symm ((cellModel X).φ p)
    obtain ⟨x', hx'⟩ := OrdReal.exists_cellIncl_eq_of_le x (le_refl (OrdReal.leastVertex x))
    refine ⟨OrdReal.leastVertex x, (cellModel (Y.flSubcell _)).φ.symm x',
      (cellModel X).φ.injective ?_⟩
    change (cellModel X).φ ((h _).topMap.toFun _) = _
    rw [htop]
    have e : (cellModel (Y.flSubcell _)).φ ((cellModel (Y.flSubcell _)).φ.symm x') = x' :=
      Homeomorph.apply_symm_apply _ x'
    refine (congrArg (fun z => F.toHomeomorph ((OrdReal.cellIncl _).toFun z)) e).trans ?_
    rw [hx']
    exact F.toHomeomorph.apply_symm_apply _
  · intro y y' (p : (cellMsh (Y.flSubcell y)).TopSp) (q : (cellMsh (Y.flSubcell y')).TopSp) hpq
      (p₂ : (cellMsh (Y.flSubcell y)).TopSp) hp₂
    change (h y).topMap.toFun p = (h y').topMap.toFun q at hpq
    change (cellMsh (Y.flSubcell y)).topStrat p₂ = (cellMsh (Y.flSubcell y)).topStrat p at hp₂
    have hφ : ∀ (z : Y.X) (r : (cellMsh (Y.flSubcell z)).TopSp),
        (cellModel X).φ ((h z).topMap.toFun r) =
          F.toHomeomorph ((OrdReal.cellIncl z).toFun ((cellModel (Y.flSubcell z)).φ r)) :=
      fun z r => htop z r
    have hPQ : (OrdReal.cellIncl y).toFun ((cellModel (Y.flSubcell y)).φ p) =
        (OrdReal.cellIncl y').toFun ((cellModel (Y.flSubcell y')).φ q) :=
      F.toHomeomorph.injective ((hφ y p).symm.trans ((congrArg _ hpq).trans (hφ y' q)))
    rw [(cellModel _).label, (cellModel _).label] at hp₂
    have hlv := (cellModel _).injective hp₂
    have hlvI : ∀ (z : Y.X) (r : OrdReal (Ici z)),
        OrdReal.leastVertex ((OrdReal.cellIncl z).toFun r) = (OrdReal.leastVertex r).1 :=
      fun z r => (OrdReal.cellIncl z).comm r
    set P₂ := (OrdReal.cellIncl y).toFun ((cellModel (Y.flSubcell y)).φ p₂)
    have key : OrdReal.leastVertex P₂ =
        (OrdReal.leastVertex ((cellModel (Y.flSubcell y')).φ q) : Ici y').1 :=
      (hlvI y _).trans ((congrArg (fun a : Ici y => a.1) hlv).trans
        ((hlvI y _).symm.trans ((congrArg OrdReal.leastVertex hPQ).trans (hlvI y' _))))
    have hle : y' ≤ OrdReal.leastVertex P₂ := by
      rw [key]
      exact (OrdReal.leastVertex ((cellModel (Y.flSubcell y')).φ q) : Ici y').2
    obtain ⟨Q₂, hQ₂⟩ := OrdReal.exists_cellIncl_eq_of_le P₂ hle
    have hQ₂' : (cellModel (Y.flSubcell y')).φ ((cellModel (Y.flSubcell y')).φ.symm Q₂) = Q₂ :=
      Homeomorph.apply_symm_apply _ Q₂
    refine ⟨(cellModel (Y.flSubcell y')).φ.symm Q₂, ?_, (cellModel X).φ.injective ?_⟩
    · change (cellMsh (Y.flSubcell y')).topStrat _ = (cellMsh (Y.flSubcell y')).topStrat q
      rw [(cellModel _).label, (cellModel _).label]
      refine congrArg _ ((congrArg OrdReal.leastVertex hQ₂').trans (Subtype.ext ?_))
      exact (hlvI y' Q₂).symm.trans ((congrArg OrdReal.leastVertex hQ₂).trans key)
    · change (cellModel X).φ ((h y).topMap.toFun p₂) = (cellModel X).φ ((h y').topMap.toFun _)
      refine (hφ y p₂).trans ((hφ y' _).trans ?_).symm
      exact congrArg (fun z => F.toHomeomorph ((OrdReal.cellIncl y').toFun z)) hQ₂' |>.trans
        (congrArg F.toHomeomorph hQ₂)

open Classical in
/-- **A framed subdivision has a levelwise partition by images of cells**: the cellwise maps of
meshes of a framed subdivision `CStr Y → CStr X` (with levelwise injective cellwise maps, `Y` any
framed regular cell complex) can be chosen so that their images of strata partition every level
of `cellMsh X` (`levelPartition_cellImgPiece`). -/
theorem exists_levelPartition_of_isFramedSubdivInjGen (Y : FrCellComplex.{0} n)
    (X : FlFrCellComplex.{0} n) (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) (hF : IsFramedSubdivInjGen Y X F) :
    ∃ h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat),
      (∀ y, (h y).IsLevelInj) ∧
      (∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
        (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) ∧
      MeshTower.ImgPiece.LevelPartition (cellImgPiece Y X h) := by
  choose h hinj htop using hF
  exact ⟨h, hinj, htop, levelPartition_cellImgPiece Y X F h hinj htop⟩

end FCT.Mesh
