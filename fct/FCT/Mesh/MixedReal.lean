module

public import FCT.Mesh.MixedCells
public import FCT.Realization.GeneralBundle
public import FCT.Realization.Equivalence

/-!
# Mixed realizations are constructible restrictions of finite regular cell complexes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Lemma 4.1.64 and Obs 4.1.75
(`n`-meshes are cellular), Constr 4.2.52, 4.2.71 (mesh realizations of general trusses);
`docs/ReferenceResults.md` row DD5.

DD's proof of Lemma 4.1.64 over cellular bases extends the fundamental truss bundle over an
ambient regular cell complex, realizes it, compactifies fibrewise, and exhibits the original
total stratification as a constructible substratification of the result (Obs 4.1.65 makes the
compactified total stratification a regular cell complex).  For the mesh realizations of general
trusses this is literal, and we prove it here.

* `FCT.Mesh.IsRegCellPoset P`: the stratification of `|Δ P|` by dual cells is a regular-cell
  stratification.  The point is one (`isRegCellPoset_punit`), and the property passes from the
  base to the total poset of every closed 1-truss bundle (**`isRegCellPoset_of_closed`**): the
  realization of the bundle over `|Δ C|` is a closed 1-mesh bundle over a regular-cell base, so
  its total stratification is a regular-cell stratification (closed case of Lemma 4.1.64,
  `MeshFamily.IsClosedBundle.isRegularCellStrat`), and it is a cellular model of the total
  poset (`MeshFamily.realCellModel`).
* **`PCellModel.isConstructibleSub`**: a partial cellular model is a constructible
  substratification of `|Δ P|`; so over a regular-cell poset it is cellular
  (**`PCellModel.isCellular`**).
* **`forall_isCellular_CMshGenAux`**, **`forall_isCellular_CMshGen`**: every stage of the mesh
  realization of a general (mixed) truss tower is cellular.  Each stage is the restriction to the
  old elements of the closed realization of the completed stage (`MeshFamily.genStage`), and
  the completed total posets are regular-cell posets by induction.  The ambient `|Δ P|` is a
  finite regular cell complex: `P` is finite.

**Transfer along mesh isomorphisms.**  Cellularity of each stage passes along isomorphisms of mesh
towers (**`MeshTower.forall_isCellular_of_hom`**, **`NMesh.forall_isCellular_of_isomorphic`**).
So DD Obs 4.1.75 for every mixed `n`-mesh follows from essential injectivity of the fundamental
truss for general meshes (every `n`-mesh is isomorphic to a mesh realization,
**`NMesh.forall_isCellular_of_forall_isomorphic`**).  That essential injectivity is not proved
here (it is lane F3's open case of Thm 4.2.1), so the mixed case of Obs 4.1.75 is reduced to it,
not proved.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Geometry FCT.Truss FCT.Truss.Bundle

namespace FCT.Mesh

universe u v w

/-! ### Transport of regular-cell stratifications -/

section Transport

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- Regular cells go to regular cells under homeomorphisms. -/
theorem IsRegularCell.image_homeomorph {A : Set X} (h : IsRegularCell A) (e : X ≃ₜ Y) :
    IsRegularCell (e '' A) := by
  obtain ⟨m, f, hf, hinj, hrange, hball⟩ := h
  refine ⟨m, e ∘ f, e.continuous.comp hf, e.injective.comp hinj, ?_, fun x ↦ ?_⟩
  · rw [range_comp, hrange, e.image_closure]
  · rw [Function.comp_apply, e.injective.mem_set_image, hball]

/-- **Regular-cell stratifications are invariant under homeomorphisms and injective
relabellings.** -/
theorem IsRegularCellStrat.of_homeomorph {I J : Type*} {τ : X → I} {τ' : Y → J}
    (hτ : IsRegularCellStrat τ) (e : X ≃ₜ Y) (ι : J → I) (hι : Function.Injective ι)
    (h : ∀ x, τ x = ι (τ' (e x))) : IsRegularCellStrat τ' := by
  have hpre : ∀ j, τ' ⁻¹' {j} = e '' (τ ⁻¹' {ι j}) := by
    intro j
    ext y
    rw [e.image_eq_preimage_symm]
    simp only [mem_preimage, mem_singleton_iff]
    rw [h, e.apply_symm_apply, hι.eq_iff]
  refine ⟨fun j hj ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [hpre] at hj ⊢
    exact (hτ.isRegularCell _ (image_nonempty.1 hj)).image_homeomorph e
  · rw [hpre, hpre, ← e.image_closure]
    refine image_mono (hτ.frontier _ _ ?_)
    obtain ⟨y, hy₁, hy₂⟩ := hjk
    rw [hpre, ← e.image_closure] at hy₁
    rw [hpre] at hy₂
    obtain ⟨x, hx, rfl⟩ := hy₁
    exact ⟨x, hx, (e.injective.mem_set_image).1 hy₂⟩

end Transport

/-! ### Regular-cell posets -/

/-- The stratification of `|Δ P|` by dual cells is a **regular-cell stratification**. -/
def IsRegCellPoset (P : Type*) [PartialOrder P] : Prop :=
  IsRegularCellStrat (OrdReal.leastVertex : OrdReal P → P)

/-- A space with a regular-cell stratification and a cellular model by `P`: then `P` is a
regular-cell poset. -/
theorem CellModel.isRegCellPoset {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
    {P : Type w} [PartialOrder P] (M : CellModel τ P) (h : IsRegularCellStrat τ) :
    IsRegCellPoset P :=
  h.of_homeomorph M.φ M.ι M.injective M.label

instance : Subsingleton (OrdReal PUnit.{w + 1}) :=
  ⟨fun x y ↦ (ordReal_punit_eq x).trans (ordReal_punit_eq y).symm⟩

/-- The point is a regular-cell poset. -/
theorem isRegCellPoset_punit : IsRegCellPoset PUnit.{w + 1} :=
  isRegularCellStrat_of_subsingleton _

/-- **Regular-cell posets lift along closed 1-truss bundles**: the total poset of a closed
1-truss bundle over a finite regular-cell poset is a regular-cell poset. -/
theorem isRegCellPoset_of_closed {C D : Type w} [PartialOrder C] [PartialOrder D] [Fintype C]
    [DecidableEq C] [Fintype D] (q : Bundle C D) (hc : ∀ y, (q.fibre y).IsClosed)
    (hC : IsRegCellPoset C) : IsRegCellPoset D :=
  (MeshFamily.realCellModel q hc (CellModel.ordReal C)).isRegCellPoset
    ((MeshFamily.isClosedBundle_realStage (p := q) (hc := hc)
      (M := CellModel.ordReal C)).isRegularCellStrat hC)

/-! ### Partial cellular models are constructible substratifications -/

namespace PCellModel

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {P : Type w}
  [PartialOrder P] {A : Set P} (M : PCellModel τ P A)

/-- **A partial cellular model is a constructible substratification** of `|Δ P|` stratified by
dual cells. -/
theorem isConstructibleSub :
    IsConstructibleSub τ (OrdReal.leastVertex : OrdReal P → P) M.φ := by
  refine ⟨M.isEmbedding.isInducing, fun i hi ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := M.nonempty_iff.1 hi
  refine ⟨a, ?_⟩
  rw [M.preimage_label ha, image_preimage_eq_inter_range, M.range_eq]
  ext x
  simp only [mem_inter_iff, dualCell, mem_ofPred_eq, cellsOf, mem_preimage, mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ ha⟩⟩

/-- **A partial cellular model by a regular-cell poset is cellular.** -/
theorem isCellular {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {P : Type u}
    [PartialOrder P] {A : Set P} (M : PCellModel τ P A) (hP : IsRegCellPoset P) :
    IsCellular τ :=
  ⟨OrdReal P, inferInstance, inferInstance, P, OrdReal.leastVertex, M.φ, hP,
    M.isConstructibleSub⟩

end PCellModel

/-! ### Mesh realizations of general trusses are cellular -/

/-- **Every stage of the mesh realization of a general truss tower is cellular**, over a partial
cellular model of the base by a regular-cell poset: it is a constructible substratification of
the realization of the completed total poset, a finite regular cell complex. -/
theorem forall_isCellular_CMshGenAux : {n : ℕ} → {B : PartOrd.{w}} → (T : Truss.Tower n B) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) → {X : Type w} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (M : PCellModel τ C (range i)) → IsRegCellPoset C →
    (CMshGenAux T i r hri M).Forall IsCellular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, t⟩, _, _, _, _, i, r, hri, _, _, _, _, M, hC =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    have hD : IsRegCellPoset (p.pullback r).CplTot :=
      isRegCellPoset_of_closed (p.stage r) (fun c ↦ p.stage_fibre_isClosed c) hC
    ⟨(stageModel p r hri M).isCellular hD, forall_isCellular_CMshGenAux t (p.stageIncl r i hri)
      (p.stageRetr r) (stageRetr_stageIncl p hri) (stageModel p r hri M) hD⟩

/-- **Mixed mesh realizations are cellular** (DD Obs 4.1.75 for the mesh realizations of general
`n`-trusses): every stage of `CMsh T` is a constructible substratification of a finite regular
cell complex. -/
theorem forall_isCellular_CMshGen {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) :
    (CMshGen T).Forall IsCellular :=
  forall_isCellular_CMshGenAux (B := PartOrd.of PUnit.{1}) T _ _ _ _ isRegCellPoset_punit

/-- Over a regular-cell poset `B`, every stage of the realization of a general truss tower over
`B` is cellular. -/
theorem forall_isCellular_CMshGenOver {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B]
    (T : Truss.Tower n B) (hB : IsRegCellPoset B) : (CMshGenOver T).Forall IsCellular :=
  forall_isCellular_CMshGenAux T _ _ _ _ hB

/-! ### Transfer along isomorphisms of mesh towers -/

/-- Cellularity is invariant under relabellings that are injective on the labels in use. -/
theorem IsCellular.relabel {X : Type u} [TopologicalSpace X] {I : Type v} {J : Type v}
    {τ : X → I} (h : IsCellular τ) (g : I → J)
    (hg : ∀ x x', g (τ x) = g (τ x') → τ x = τ x') : IsCellular (g ∘ τ) := by
  obtain ⟨Y, _, _, K, τ', ι, hτ', hι⟩ := h
  refine ⟨Y, _, inferInstance, K, τ', ι, hτ', hι.isInducing, fun j ⟨x, hx⟩ ↦ ?_⟩
  have hj : g (τ x) = j := hx
  have he : (g ∘ τ) ⁻¹' {j} = τ ⁻¹' {τ x} := by
    ext x'
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff]
    exact ⟨fun h' ↦ hg _ _ (h'.trans hj.symm), fun h' ↦ h'.symm ▸ hj⟩
  rw [he]
  exact hι.exists_eq _ ⟨x, rfl⟩

/-- Cellularity passes back along a stratified map with a continuous inverse. -/
theorem IsCellular.of_stratMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {I J : Type v} {τ : X → I} {τ' : Y → J} (h : IsCellular τ') (f : StratMap τ τ')
    (g : StratMap τ' τ) (hfg : ∀ x, g.toFun (f.toFun x) = x)
    (hgf : ∀ y, f.toFun (g.toFun y) = y) : IsCellular τ := by
  let e : X ≃ₜ Y := ⟨⟨f.toFun, g.toFun, hfg, hgf⟩, f.continuous, g.continuous⟩
  have hτ : τ = (g.lab ∘ τ') ∘ e := by
    funext x
    simp only [Function.comp_apply]
    rw [← g.comm, show g.toFun (e x) = x from hfg x]
  have hinj : ∀ y y', g.lab (τ' y) = g.lab (τ' y') → τ' y = τ' y' := by
    intro y y' hyy
    rw [← hgf y, ← hgf y', f.comm, f.comm]
    rw [← g.comm, ← g.comm] at hyy
    rw [hyy]
  rw [hτ]
  exact (h.relabel g.lab hinj).comp_homeomorph e

namespace MeshTower

/-- **Cellularity of every stage passes back along isomorphisms of mesh towers**: maps of mesh
towers both ways whose composites agree with the identities on every level. -/
theorem forall_isCellular_of_hom : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    {g : StratMap σ' σ} → (h : T.Hom T' f) → (k : T'.Hom T g) →
    (h.comp k).Eqv (Hom.id T) → (k.comp h).Eqv (Hom.id T') → T'.Forall IsCellular →
    T.Forall IsCellular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, ⟨hcd, hhk⟩,
      ⟨hdc, hkh⟩, ⟨hF', hT'⟩ =>
    ⟨hF'.of_stratMap c.toStratMap d.toStratMap hcd hdc,
      forall_isCellular_of_hom h k hhk hkh hT'⟩

end MeshTower

namespace NMesh

/-- Cellularity of every stage is invariant under isomorphisms of `n`-meshes. -/
theorem forall_isCellular_of_isomorphic {n : ℕ} {M M' : NMesh n} (h : M.Isomorphic M')
    (hM' : M'.Forall IsCellular) : M.Forall IsCellular := by
  obtain ⟨h, k, hhk, hkh⟩ := h
  exact MeshTower.forall_isCellular_of_hom h k hhk hkh hM'

/-- **Reduction of DD Obs 4.1.75 to essential injectivity**: an `n`-mesh isomorphic to the mesh
realization of some general `n`-truss is cellular at every stage. -/
theorem forall_isCellular_of_isomorphic_CMshGen {n : ℕ} {M : NMesh n}
    {T : Truss.Tower n (PartOrd.of PUnit.{1})} (h : M.Isomorphic (CMshGen T)) :
    M.Forall IsCellular :=
  forall_isCellular_of_isomorphic h (forall_isCellular_CMshGen T)

/-- **DD Obs 4.1.75 (`n`-meshes are cellular), conditional on essential injectivity**: if every
`n`-mesh is isomorphic to a mesh realization of a general truss (DD Prop 4.2.22 together with
Obs 4.2.62, for general meshes), then every stage of every `n`-mesh is cellular. -/
theorem forall_isCellular_of_forall_isomorphic {n : ℕ}
    (hinj : ∀ M : NMesh n, M.IsBundleTower → ∃ T, M.Isomorphic (CMshGen T)) (M : NMesh n)
    (hM : M.IsBundleTower) : M.Forall IsCellular := by
  obtain ⟨T, hT⟩ := hinj M hM
  exact forall_isCellular_of_isomorphic_CMshGen hT

end NMesh

end FCT.Mesh
