module

public import FCT.Coarsening.ClassifyAll
public import FCT.ManifoldDiagram.RealVertex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Flat framed stratifications are piecewise linear

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Cor 5.5 (flat framed
stratifications are piecewise linear), with the definition of piecewise linear stratifications
from §5.2 (Polyhedrality); `docs/ReferenceResults.md` row DD21.

A stratification of `Z ⊆ ℝⁿ` is **piecewise linear** if some finite geometric simplicial complex
`K` in `ℝⁿ` has `Z` and each stratum a union of open simplices of `K` (`FCT.Mesh.IsPLStrat`; `K`
need not have `Z` as its underlying space).

The classifying mesh of a truss tower over the point is already linear: its flat coordinates are
`z ↦ Σ_d Φ(z)_d • H d` in the barycentric coordinates of a partial cellular model `Φ` in some
`|Δ D|` (`exists_linModel`, MD file `RealVertex`).  We add that the linear extension of `H` is
injective on **all** of `|Δ D|`, not only on the cells of the model
(**`exists_linModel_injective`**: at each level, a point of the completed stage is determined by
its base point and its height, `FCT.Truss.Bundle.eq_of_map_eq_of_height_eq`).  So the images of the
simplices of `Δ D` form a geometric simplicial complex in `ℝⁿ` (Tau Ceti's `imageComplex`), and the
strata of the classifying mesh, unions of dual cells, are unions of its open simplices.

* **`FCT.Mesh.IsPLStrat`**: piecewise linear stratifications; `IsPLStrat.finite_range` (they have
  finitely many strata).
* **`NMesh.isPLStrat_CMshGenAux`**: any stratification of the support of the classifying mesh of a
  truss tower over the point that is constant on its strata is piecewise linear.
* **`NMesh.exists_framedHomeo_isPLStrat`** (Cor 5.5): every flat framed stratification with
  preconnected strata is framed stratified homeomorphic to a piecewise linear one with a refining
  mesh, namely the stratification of the classifying mesh of its normalized stratified truss by the
  labels.
* **`NMesh.FlatFramedHauptvermutung`** (Cor 5.6, without the homotopy): a named Prop, not proved.
  The framed homeomorphisms of Cor 5.5 come from Thm 5.4, whose stage maps are built from Tietze
  extensions (`Interp.weakInterp`) and are not piecewise linear.
-/

@[expose] public section

noncomputable section

open Set Topology Function FCT.Geometry FCT.Truss FCT.Truss.Bundle
  TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

namespace FCT.Mesh

universe u v w

/-! ### Piecewise linear stratifications -/

/-- A **piecewise linear stratification** (DD arXiv:2112.14700, §5.2, Polyhedrality, definition
of piecewise linear stratifications): there is a finite geometric simplicial complex `K` in `ℝⁿ`
such that every point of `Z` lies in an open simplex of `K` contained in `Z` and in the stratum of
the point.
Equivalently, `Z` and each stratum are unions of open simplices of `K`. -/
def IsPLStrat {n : ℕ} {Z : Set (Fin n → ℝ)} {I : Type*} (f : Z → I) : Prop :=
  ∃ K : Geometry.SimplicialComplex ℝ (Fin n → ℝ), K.faces.Finite ∧
    ∀ z : Z, ∃ s ∈ K.faces, z.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ∧
      ∀ v ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))),
        ∃ hv : v ∈ Z, f ⟨v, hv⟩ = f z

/-- A piecewise linear stratification has finitely many strata: the stratum of a point is that of
any point of its open simplex, and the complex has finitely many faces. -/
theorem IsPLStrat.finite_range {n : ℕ} {Z : Set (Fin n → ℝ)} {I : Type*} {f : Z → I}
    (h : IsPLStrat f) : (range f).Finite := by
  classical
  obtain ⟨K, hK, hf⟩ := h
  choose s hs hz hv using hf
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · rw [range_eq_empty f]; exact finite_empty
  let F : Finset (Fin n → ℝ) → I := fun t ↦ if h : ∃ z, s z = t then f h.choose else f z₀
  refine (hK.image F).subset ?_
  rintro _ ⟨z, rfl⟩
  have he : ∃ z', s z' = s z := ⟨z, rfl⟩
  refine ⟨s z, hs z, ?_⟩
  simp only [F, he, dite_true]
  obtain ⟨hmem, heq⟩ := hv z _ (he.choose_spec ▸ hz he.choose)
  rw [← heq]

/-! ### Open simplices of an injective linear extension -/

section OpenSimplex

variable {D : Type*} [PartialOrder D] {m : ℕ} {H : D → Fin m → ℝ}

lemma linearExtension_eq_sum [Fintype D] (x : OrdReal D) :
    (orderComplex D).linearExtension H x = ∑ d, coords x d • H d := by
  rw [linearExtension_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_fintype _ _ fun _ ↦ zero_smul ℝ _

omit [PartialOrder D] in
lemma range_face_eq (σ : Finset D) :
    range (fun v : σ ↦ H v) = ((σ.image H : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
  ext y
  simp only [mem_range, Finset.coe_image, mem_image, Finset.mem_coe, Subtype.exists,
    exists_prop]

/-- **A point lies in the open simplex of its support.** -/
lemma linearExtension_mem_intrinsicInterior
    (hp : Injective ((orderComplex D).linearExtension H)) (x : OrdReal D) :
    (orderComplex D).linearExtension H x ∈
      intrinsicInterior ℝ
        (convexHull ℝ ((x.val.support.image H : Finset _) : Set (Fin m → ℝ))) := by
  set σ := x.val.support
  have hai := affineIndependent_of_injective_linearExtension hp (support_mem _ x)
  rw [← range_face_eq, hai.mem_intrinsicInterior_convexHull_iff]
  have hsum : ∑ v : σ, x.val v = 1 := by
    rw [Finset.sum_coe_sort σ (fun v ↦ x.val v)]
    exact Realization.sum_eq_one _ x
  refine ⟨fun v ↦ x.val v, fun v ↦ Realization.pos_of_mem_support _ x v.2, hsum, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    linearExtension_eq_sum_of_support_subset H (subset_refl σ)]

/-- **Every point of the open simplex of a face is the image of a point with that support.** -/
lemma exists_support_eq_of_mem_intrinsicInterior
    (hp : Injective ((orderComplex D).linearExtension H)) {σ : Finset D} (hσ : σ ∈ orderComplex D)
    {y : Fin m → ℝ}
    (hy : y ∈ intrinsicInterior ℝ (convexHull ℝ ((σ.image H : Finset _) : Set (Fin m → ℝ)))) :
    ∃ x : OrdReal D, x.val.support = σ ∧ (orderComplex D).linearExtension H x = y := by
  classical
  have hai := affineIndependent_of_injective_linearExtension hp hσ
  rw [← range_face_eq, hai.mem_intrinsicInterior_convexHull_iff] at hy
  obtain ⟨w, hw0, hw1, rfl⟩ := hy
  let wf : D → ℝ := fun d ↦ if h : d ∈ σ then w ⟨d, h⟩ else 0
  let xv : D →₀ ℝ := Finsupp.onFinset σ wf fun d hd ↦ by
    by_contra h
    exact hd (by simp only [wf, h, dite_false])
  have hxv : ∀ v : σ, xv v = w v := fun v ↦ by
    simp only [xv, Finsupp.onFinset_apply, wf, v.2, dite_true]
  have hsupp : xv.support = σ := by
    ext d
    rw [Finsupp.mem_support_iff]
    constructor
    · intro hd
      by_contra h
      exact hd (by simp only [xv, Finsupp.onFinset_apply, wf, h, dite_false])
    · intro hd
      rw [hxv ⟨d, hd⟩]
      exact (hw0 _).ne'
  have hmem : xv ∈ (standardGeometricComplex (orderComplex D)).space := by
    refine mem_realization_iff.2 ⟨σ, hσ, ?_⟩
    rw [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨fun d ↦ ?_, ?_, hsupp.le⟩
    · by_cases h : d ∈ σ
      · rw [hxv ⟨d, h⟩]; exact (hw0 _).le
      · simp only [xv, Finsupp.onFinset_apply, wf, h, dite_false, le_refl]
    · rw [Finsupp.sum, hsupp, ← Finset.sum_coe_sort σ, ← hw1]
      exact Finset.sum_congr rfl fun v _ ↦ hxv v
  refine ⟨⟨xv, hmem⟩, hsupp, ?_⟩
  rw [linearExtension_eq_sum_of_support_subset H (σ := σ) (x := ⟨xv, hmem⟩) hsupp.le,
    Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [show (⟨xv, hmem⟩ : OrdReal D).val v = w v from hxv v]

end OpenSimplex

/-! ### Classifying meshes are linear, injectively -/

open MeshTower MeshFamily

/-- **The flat coordinates of a classifying mesh are an injective linear extension**: as in
`exists_linModel`, the top total space has a partial cellular model `Φ` in some `|Δ D|` over a
monotone map `π` to the cellular model of the base, with flat coordinates `Σ_d Φ(z)_d • H d`;
moreover a point of `|Δ D|` is determined by its image under `π` and its coordinates
`Σ_d x_d • H d`. -/
theorem exists_linModel_injective : {n : ℕ} → {B : PartOrd.{w}} → (T : Truss.Tower n B) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (M : PCellModel τ C (range i)) →
    ∃ (D : Type w) (_ : PartialOrder D) (_ : Fintype D) (_ : DecidableEq D) (A : Set D)
      (Φ : PCellModel (CMshGenAux T i r hri M).topStrat D A) (π : D →o C) (H : D → Fin n → ℝ),
      (∀ z, M.φ ((CMshGenAux T i r hri M).topFlat z).1.1 = OrdReal.map π (Φ.φ z) ∧
        ((CMshGenAux T i r hri M).topFlat z).1.2 = ∑ d, coords (Φ.φ z) d • H d) ∧
      Injective (fun x : OrdReal D ↦ (OrdReal.map π x, ∑ d, coords x d • H d))
  | 0, _, _, C, _, _, _, i, _, _, _, _, _, _, M =>
    ⟨C, inferInstance, inferInstance, inferInstance, range i, M, OrderHom.id, 0, fun _ =>
      ⟨by rw [OrdReal.map_id]; rfl, funext fun j => j.elim0⟩, fun x y h ↦ by
        simpa only [OrdReal.map_id, ContinuousMap.id_apply] using congrArg Prod.fst h⟩
  | _ + 1, _, ⟨_, p, t⟩, _, _, _, _, i, r, hri, _, _, _, _, M => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    obtain ⟨D, _, _, _, A, Φ, π, H, hΦ, hinj⟩ := exists_linModel_injective t
      (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri) (stageModel p r hri M)
    refine ⟨D, inferInstance, inferInstance, inferInstance, A, Φ, (p.stage r).proj.comp π,
      fun d => Fin.cons ((p.stage r).fh (π d)) (H d), fun z => ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := hΦ z
      have hx : (stageModel p r hri M).φ = genPt (p.stage r) M (range (p.stageIncl r i hri))
          (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri) := rfl
      rw [hx] at h₁
      set x₁ := ((CMshGenAux t (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri)
        (stageModel p r hri M)).topFlat z).1.1 with hx₁
      have e : ((CMshGenAux (n := _ + 1) ⟨_, p, t⟩ i r hri M).topFlat z).1 =
          (x₁.1.1, Fin.cons x₁.1.2 ((CMshGenAux t (p.stageIncl r i hri) (p.stageRetr r)
            (stageRetr_stageIncl p hri) (stageModel p r hri M)).topFlat z).1.2) := rfl
      rw [e]
      refine ⟨?_, ?_⟩
      · change M.φ x₁.1.1 = _
        rw [φ_eq_map x₁, h₁, OrdReal.map_comp]
        rfl
      · rw [snd_eq_height x₁, h₁, height_map_eq_sum, h₂]
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        · simp only [Fin.cons_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨hb, hs⟩ := hxy
      have h0 := congrFun hs 0
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul] at h0
      have hπ : OrdReal.map π x = OrdReal.map π y := by
        refine eq_of_map_eq_of_height_eq (p := p.stage r) isHeight_fpos ?_ ?_
        · have := hb
          rw [OrdReal.map_comp] at this
          exact this
        · rw [height_map_eq_sum, height_map_eq_sum]
          exact h0
      refine hinj (Prod.ext hπ (funext fun j ↦ ?_))
      have := congrFun hs j.succ
      simpa only [Fin.cons_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this

namespace NMesh

variable {n : ℕ}

/-- **The classifying mesh of a truss tower over the point is piecewise linear** (DD
arXiv:2112.14700, proof of Cor 5.5): every stratification `g` of its support that is constant on
the strata of the mesh is a piecewise linear stratification.  The triangulating complex is the image
of `Δ D` under the injective linear extension of `exists_linModel_injective`. -/
theorem isPLStrat_CMshGenAux (T : Truss.Tower n (PartOrd.of (FPos pointStrat.{0, 0})))
    {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ),
      (CMshGenAux T ptI ptR ptR_ptI ptPCell : NMesh n).Mem k ((), v) ↔ v ∈ W k)
    {I : Type*} (g : W (Fin.last n) → I)
    (hg : ∀ q q' : (CMshGenAux T ptI ptR ptR_ptI ptPCell : NMesh n).TopSp,
      (CMshGenAux T ptI ptR ptR_ptI ptPCell : NMesh n).topStrat q =
        (CMshGenAux T ptI ptR ptR_ptI ptPCell : NMesh n).topStrat q' →
      g (zHomeo _ hW q) = g (zHomeo _ hW q')) :
    IsPLStrat g := by
  classical
  obtain ⟨D, _, _, _, A, Φ, π, H, hlin, hinj⟩ :=
    exists_linModel_injective T ptI ptR ptR_ptI ptPCell
  have hp : Injective ((orderComplex D).linearExtension H) := fun x y hxy ↦ by
    refine hinj (Prod.ext ((ordReal_punit_eq _).trans (ordReal_punit_eq _).symm) ?_)
    change ∑ d, coords x d • H d = ∑ d, coords y d • H d
    rw [← linearExtension_eq_sum, ← linearExtension_eq_sum]
    exact hxy
  have hflat : ∀ q : (CMshGenAux T ptI ptR ptR_ptI ptPCell : NMesh n).TopSp,
      (zHomeo _ hW q).1 = (orderComplex D).linearExtension H (Φ.φ q) := fun q ↦ by
    rw [linearExtension_eq_sum, ← (hlin q).2]
    rfl
  refine ⟨(orderComplex D).imageComplex H hp, finite_faces_imageComplex_iff.2 (toFinite _),
    fun z ↦ ?_⟩
  set q := (zHomeo _ hW).symm z
  have hzq : zHomeo _ hW q = z := (zHomeo _ hW).apply_symm_apply z
  set x := Φ.φ q
  refine ⟨x.val.support.image H, mem_imageComplex_faces.2 ⟨_, support_mem _ x, by
    rw [Finset.coe_image]⟩, ?_, fun y hy ↦ ?_⟩
  · rw [← hzq, hflat]
    exact linearExtension_mem_intrinsicInterior hp x
  · obtain ⟨x', hx', rfl⟩ := exists_support_eq_of_mem_intrinsicInterior hp (support_mem _ x) hy
    have hlv : OrdReal.leastVertex x' = OrdReal.leastVertex x := leastVertex_eq_of_support_eq hx'
    have hx'A : x' ∈ range Φ.φ := by
      rw [Φ.range_eq, mem_cellsOf, hlv]
      exact Φ.leastVertex_mem q
    obtain ⟨q', hq'⟩ := hx'A
    have hmem := (zHomeo _ hW q').2
    rw [hflat, hq'] at hmem
    refine ⟨hmem, ?_⟩
    have hst : (CMshGenAux T ptI ptR ptR_ptI ptPCell : NMesh n).topStrat q' =
        (CMshGenAux T ptI ptR ptR_ptI ptPCell : NMesh n).topStrat q := by
      rw [Φ.label, Φ.label, hq', hlv]
    have e : (⟨(orderComplex D).linearExtension H x', hmem⟩ : W (Fin.last n)) = zHomeo _ hW q' :=
      Subtype.ext (by rw [hflat, hq'])
    rw [e, hg q' q hst, hzq]

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
  [Fact (IsEntrAntisymm f)]

/-- The stratification of the support of the classifying mesh of a labelled truss tower by the
labels is piecewise linear. -/
theorem isPLStrat_realStrat {P : Type*} [PartialOrder P]
    (N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P) : IsPLStrat (realStrat N) :=
  isPLStrat_CMshGenAux N.tower.toTower (realSupp_iff N) (realStrat N)
    fun _ _ h ↦ realStrat_eq_of_strat N h

/-- **Flat framed stratifications are piecewise linear** (DD arXiv:2112.14700, Cor 5.5, any end
types, every `n`): a stratification `f` of `Z` with preconnected strata and a refining `n`-mesh
(open when `o` holds) is framed stratified homeomorphic to a piecewise linear stratification `g`
that has a refining `n`-mesh (open when `o` holds).  The homeomorphism carries the stratum of `f`
labelled `s` to the stratum of `g` labelled `s`.

Canonical choice: `g` is the stratification by the labels of the classifying mesh of the
normalized stratified truss of `f` (`isPLStrat_realStrat`); the homeomorphism is Thm 5.4. It is
not claimed to be piecewise linear (that is Cor 5.6, `FlatFramedHauptvermutung`). -/
theorem exists_framedHomeo_isPLStrat (o : Prop)
    (hconn : ∀ i, _root_.IsPreconnected (f ⁻¹' {i})) {M : NMesh n} (hMB : M.IsBundleTower)
    (hMo : o → M.IsOpenTower) (hR : M.Refines Z f) :
    ∃ (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (g : W (Fin.last n) → FPos f)
      (E : FramedHomeo Z W),
      (∀ z, g (E.e _ z) = FPos.of f z) ∧ IsPLStrat g ∧
        ∃ N : NMesh n, N.IsBundleTower ∧ (o → N.IsOpenTower) ∧ N.Refines W g := by
  obtain ⟨N, hN⟩ := exists_isNormalizedOf_anyEnds o hconn hMB hMo hR
  obtain ⟨hS, hEP, M', hM', hR', -, hM'o, c, hc⟩ := id hN
  have ho : o → N.tower.toTower.IsOpen := fun h ↦ isOpen_of_coarsening (hM'o h) hM' c hc
  set θ := realFPosIso hS
  have hN₂ := isNormalizedOf_realStrat o hS hEP ho
  obtain ⟨E, hE⟩ := hN.exists_framedHomeo_of_isEP hN₂ θ.symm (LSTower.Coarsening.id _)
    (LSTower.Coarsening.isEP_id _)
  obtain ⟨-, -, M₂, -, hR₂, hM₂B, hM₂o, -⟩ := hN₂
  refine ⟨realSupp N, realStrat N, E, fun z ↦ ?_, isPLStrat_realStrat N, M₂, hM₂B, hM₂o, hR₂⟩
  have := congrArg θ (hE z)
  rwa [OrderIso.apply_symm_apply] at this

/-! ### The flat framed Hauptvermutung (Cor 5.6): statement only -/

/-- A framed homeomorphism is **piecewise linear** if each of its stage maps is the restriction of
a map `ℝᵏ → ℝᵏ` that is piecewise linear on the stage (Tau Ceti `IsPLOn`). -/
def FramedHomeo.IsPL {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (E : FramedHomeo Z W) : Prop :=
  ∀ k : Fin (n + 1), ∃ F : (Fin k → ℝ) → (Fin k → ℝ), TauCeti.IsPLOn F (Z k) ∧
    ∀ z : Z k, F z.1 = (E.e k z).1

/-- **The flat framed Hauptvermutung** in dimension `n` (DD arXiv:2112.14700, Cor 5.6, without the
homotopy): if two piecewise linear stratifications with refining `n`-meshes are framed stratified
homeomorphic, then they are framed stratified homeomorphic by a piecewise linear framed
homeomorphism.  A named Prop; it is refuted for every `n ≥ 3` (below).

What a proof needs, following DD's proof of Cor 5.6:
1. linear refining meshes of piecewise linear stratifications (DD's intersection refinements and
   linear meshes in §5.2, Polyhedrality), so that a refining mesh `M` of `f` is identified with
   `CMshGenAux (ETrs M)` by a piecewise linear framed homeomorphism;
2. piecewise linear classifying mesh coarsenings (DD Constr 4.123 and its general form): vertex
   images chosen in the target strata in frame order, extended linearly over the simplices of the
   compactified realization.  `CrsMshGenAuxW` is the topological version; its stage maps use the
   Tietze interpolation `Interp.weakInterp` and are not piecewise linear;
3. the composite through the classifying mesh of the common coarsest truss (Thm 5.27 with
   `NMesh.exists_coarsest_nMesh`).

For `n = 1` it is proved directly, without meshes, as `NMesh.flatFramedHauptvermutung_one`
(FCT/Coarsening/HauptOne.lean).  The piecewise linearity of simplexwise linear maps between
injective linear realizations, needed in steps 1 and 2, is
`AbstractSimplicialComplex.exists_homeomorph_isPLOn` (FCT/Coarsening/PLTransfer.lean).  For
`n = 2`, two linear meshes with the same combinatorics (cuts affine over the strips of a common
subdivision of the bases) are related by a piecewise linear framed homeomorphism,
`PLMeshTwo.Geom.exists_framedHomeo` (FCT/Coarsening/PLMeshTwo.lean), built from the prism
interpolation of FCT/Coarsening/PLPrism.lean; for compact supports the Hauptvermutung follows from
the named Prop `PLMeshTwo.LinearMeshBridgeTwo` (`flatFramedHauptvermutung_two_of_bridge`), which is
proved in FCT/Coarsening/PLBridgeTwo.lean (`PLBridgeTwo.flatFramedHauptvermutung_two_compact`).
For compact supports in every dimension, the Hauptvermutung (`FlatFramedHauptvermutungCompact n`)
follows from the named Prop `PLTower.SectionBridge n`
(`PLTower.flatFramedHauptvermutungCompact_of_sectionBridge`, FCT/Coarsening/PLTower.lean): section
towers with tied coincidences are related by piecewise linear framed homeomorphisms in every
dimension.  `SectionBridge n` is proved for every `n` in FCT/Coarsening/PLMatch.lean, which gives
`NMesh.flatFramedHauptvermutungCompact`.  For supports that are not locally closed the statement
fails: `HauptCounter.not_flatFramedHauptvermutung_three` (FCT/Coarsening/HauptCounter.lean), and
in every dimension `n ≥ 3`, `NMesh.not_flatFramedHauptvermutung` (FCT/Coarsening/HauptPad.lean). -/
def FlatFramedHauptvermutung (n : ℕ) : Prop :=
  ∀ (Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (I : Type) (f : Z (Fin.last n) → I)
    (g : W (Fin.last n) → I),
    IsPLStrat f → IsPLStrat g →
    (∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f) →
    (∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g) →
    ∀ E : FramedHomeo Z W, (∀ z, g (E.e _ z) = f z) →
      ∃ E' : FramedHomeo Z W, E'.IsPL ∧ ∀ z, g (E'.e _ z) = f z

end NMesh

end FCT.Mesh
