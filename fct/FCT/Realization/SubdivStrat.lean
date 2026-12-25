module

public import FCT.Coarsening.StratTruss
public import FCT.Realization.CrsMsh
public import FCT.Realization.CMsh

/-!
# Mesh coarsenings as stratified coarsenings of classifying stratifications

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Term 4.130 (subdivisions of
regular cells, cell inclusions), Defn 4.131 (framed subdivisions) and Cor 4.134 (framed
subdivisions are mesh coarsenings): the first, stratified, pieces.

The classifying stratification of a poset `P` is `|Δ P|` stratified by least vertices,
`(OrdReal.leastVertex : OrdReal P → P)`, its own cellular model (`CellModel.ordReal`). A
subdivision of `X` by `Y` in DD's sense is a stratified coarsening `CStr Y → CStr X`, here a
`CrsMap` of these stratifications.

* **`MeshTower.Hom.IsCoarsening.exists_topHomeo`**: the top map of a mesh coarsening over a base
  homeomorphism is a homeomorphism; `MeshTower.Hom.IsCoarsening.exists_topCrsMap`: it is a
  stratified coarsening of the top total stratifications.
* **`CellModel.exists_crsMap_conj`**: a stratified coarsening of spaces with cellular models by `P`
  and `P'` is, conjugated by the models, a stratified coarsening `CStr P → CStr P'`.
* **`NMesh.exists_crsMap_ordReal_of_isCoarsening`**: hence a mesh coarsening of `n`-meshes whose top
  total spaces have cellular models by `P` and `P'` (for cell meshes: the cell complexes) is a
  subdivision `CStr P → CStr P'`. This is the stratified half of the "if" direction of DD
  Cor 4.134; the framed half needs the cell meshes of subcells (see below).
* **`OrdReal.cellIncl`**: the cell inclusion `CStr (P^{≥ y}) → CStr P` as a stratified map, and
  **`CrsMap.cellRestr`**: a subdivision restricted to the cell of `y` (DD Term 4.130).

**Not done.** DD Defn 4.131 asks each cell inclusion `CellMsh (Y^{≥ y}) → CellMsh X` to be the top
component of a framed map of meshes. Stating it needs the restriction of a flat framed regular cell
complex to the subcell `Y^{≥ y}` and its cell mesh with a cellular model of the top total space by
`Y^{≥ y}`, compatible with `OrdReal.cellIncl`; Cor 4.134 then also needs the restriction of a mesh
map to a subcell mesh and, conversely, the gluing of the lower components of the cellwise framed
maps.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Geometry

namespace FCT.Mesh

universe u v w

/-! ### The top map of a mesh coarsening -/

namespace MeshTower

/-- **The top map of a mesh coarsening over a base homeomorphism is a homeomorphism.** -/
theorem Hom.IsCoarsening.exists_topHomeo : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    (h : T.Hom T' f) → h.IsCoarsening → (∃ e : B ≃ₜ B', ∀ b, e b = f.toFun b) →
    ∃ e : T.TopSp ≃ₜ T'.TopSp, ∀ p, e p = h.topMap.toFun p
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, he => he
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, T⟩, ⟨_, T'⟩, _, ⟨_, h⟩, ⟨hc, hh⟩, _ =>
    Hom.IsCoarsening.exists_topHomeo (T := T) (T' := T') h hh hc

/-- **The top map of a mesh coarsening over a base homeomorphism is a stratified coarsening** of
the top total stratifications. -/
theorem Hom.IsCoarsening.exists_topCrsMap {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
    {T : MeshTower n σ} {T' : MeshTower n σ'} {f : StratMap σ σ'} (h : T.Hom T' f)
    (hc : h.IsCoarsening) (hf : ∃ e : B ≃ₜ B', ∀ b, e b = f.toFun b) :
    ∃ F : CrsMap T.topStrat T'.topStrat, ∀ p, F.toHomeomorph p = h.topMap.toFun p := by
  obtain ⟨e, he⟩ := hc.exists_topHomeo h hf
  exact ⟨⟨e, h.topMap.lab, fun p ↦ by rw [he]; exact h.topMap.comm p⟩, he⟩

end MeshTower

/-! ### Conjugation by cellular models -/

namespace CellModel

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {P P' : Type w} [PartialOrder P] [PartialOrder P']

/-- **A stratified coarsening of cellularly modelled spaces is a subdivision of the models**:
conjugated by the cellular models, a stratified coarsening `X → X'` is a stratified coarsening
`CStr P → CStr P'` of the classifying stratifications. -/
theorem exists_crsMap_conj (M : CellModel τ P) (M' : CellModel τ' P') (F : CrsMap τ τ') :
    ∃ G : CrsMap (OrdReal.leastVertex : OrdReal P → P)
        (OrdReal.leastVertex : OrdReal P' → P'),
      ∀ z, G.toHomeomorph z = M'.φ (F.toHomeomorph (M.φ.symm z)) := by
  classical
  by_cases hP' : Nonempty P'
  · let e : OrdReal P ≃ₜ OrdReal P' := (M.φ.symm.trans F.toHomeomorph).trans M'.φ
    refine ⟨⟨e, fun a ↦ Function.invFun M'.ι (F.lab (M.ι a)), fun z ↦ ?_⟩, fun _ ↦ rfl⟩
    have h1 := M'.label (F.toHomeomorph (M.φ.symm z))
    rw [F.comm, M.label, Homeomorph.apply_symm_apply] at h1
    change OrdReal.leastVertex (M'.φ (F.toHomeomorph (M.φ.symm z))) = _
    rw [h1, Function.leftInverse_invFun M'.injective]
  · have : IsEmpty (OrdReal P') := ⟨fun x ↦ hP' ⟨OrdReal.leastVertex x⟩⟩
    have : IsEmpty X' := ⟨fun x ↦ isEmptyElim (M'.φ x)⟩
    have : IsEmpty X := ⟨fun x ↦ isEmptyElim (F.toHomeomorph x)⟩
    have : IsEmpty (OrdReal P) := ⟨fun x ↦ isEmptyElim (M.φ.symm x)⟩
    exact ⟨⟨Homeomorph.empty, fun a ↦ isEmptyElim (M.φ.symm
      (AbstractSimplicialComplex.vertex _ a)), fun z ↦ isEmptyElim z⟩, fun z ↦ isEmptyElim z⟩

end CellModel

/-! ### Mesh coarsenings of cellularly modelled meshes -/

/-- **A mesh coarsening of `n`-meshes is a subdivision of the classifying stratifications of their
top cellular models** (the stratified half of the "if" direction of DD Cor 4.134). -/
theorem NMesh.exists_crsMap_ordReal_of_isCoarsening {n : ℕ} {M M' : NMesh n}
    {P P' : Type w} [PartialOrder P] [PartialOrder P'] (N : CellModel M.topStrat P)
    (N' : CellModel M'.topStrat P') (h : M.Hom M' (StratMap.id pointStrat))
    (hc : h.IsCoarsening) :
    ∃ G : CrsMap (OrdReal.leastVertex : OrdReal P → P)
        (OrdReal.leastVertex : OrdReal P' → P'),
      ∀ z, G.toHomeomorph z = N'.φ (h.topMap.toFun (N.φ.symm z)) := by
  obtain ⟨F, hF⟩ := hc.exists_topCrsMap h ⟨Homeomorph.refl _, fun _ ↦ rfl⟩
  obtain ⟨G, hG⟩ := N.exists_crsMap_conj N' F
  exact ⟨G, fun z ↦ by rw [hG, hF]⟩

/-! ### Cell inclusions -/

namespace OrdReal

variable {P : Type w} [PartialOrder P] [DecidableEq P]

/-- The **cell inclusion** `CStr (P^{≥ y}) → CStr P` (DD Term 4.130), a stratified map of
classifying stratifications: the realization of the inclusion of the up-set of `y`. -/
def cellIncl (y : P) :
    StratMap (OrdReal.leastVertex : OrdReal (Ici y) → Ici y)
      (OrdReal.leastVertex : OrdReal P → P) where
  toFun := OrdReal.map ⟨Subtype.val, fun _ _ h ↦ h⟩
  continuous := (OrdReal.map _).continuous
  lab := Subtype.val
  comm x := OrdReal.leastVertex_map _ x

end OrdReal

/-- A subdivision `CStr Y → CStr X` **restricted to the cell of `y`** (DD Term 4.130). -/
def CrsMap.cellRestr {P P' : Type w} [PartialOrder P] [DecidableEq P] [PartialOrder P']
    (F : CrsMap (OrdReal.leastVertex : OrdReal P → P) (OrdReal.leastVertex : OrdReal P' → P'))
    (y : P) :
    StratMap (OrdReal.leastVertex : OrdReal (Ici y) → Ici y)
      (OrdReal.leastVertex : OrdReal P' → P') :=
  (OrdReal.cellIncl y).comp F.toStratMap

end FCT.Mesh
