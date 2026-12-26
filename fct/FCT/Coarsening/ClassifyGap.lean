module

public import FCT.Coarsening.ClassifyMixed
public import FCT.Coarsening.ClassifyRealize
public import FCT.Mesh.MixedTests
public import FCT.Realization.ConservativityMixed
public import FCT.Realization.InterpTietze

/-!
# Thm 5.4 without monotone regular ends: the obstruction and a reduction

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Thm 5.4 (classification of flat
framed stratifications by normalized stratified trusses), mixed end types.

The converse of Thm 5.4 (`NMesh.exists_framedHomeo_of_coarsenings`) identifies a refining mesh
with the classifying mesh of its entrance path truss (DD arXiv Prop 4.83) and realizes truss
coarsenings by mesh coarsenings (DD arXiv Constr 4.125).  Both steps are proved here only for
towers with monotone regular ends below the top (`Tower.RegEndsMono`), which they use to keep the
old cells of every completed stage downward closed.  This file shows that this hypothesis cannot
be weakened along those lines, that it fails for genuine meshes, and reduces Thm 5.4 for all
meshes with `n ≤ 3` to the two realization steps.

## Downward closed old cells are monotone regular ends

* `IsBordism.cplRel_lft_fmin`, `cplRel_rgt_fmax`: a new end of a completed fibre is related to the
  old frame end of a target fibre whose end is singular.
* `Bundle.lft_le_cplIncl_fmin`, `rgt_le_cplIncl_fmax`: a new end over `x` lies below an old
  element over `y ≥ x` when the fibre over `x` has a regular end and the fibre over `y` does not.
* **`Bundle.isLowerSet_range_cplIncl_iff`**, **`Bundle.isLowerSet_range_stageIncl_iff`**: the old
  total poset is downward closed in the fibrewise completion (in the completed stage over a lower
  set of old base cells) if and only if the bundle has monotone regular ends.  So "old base cells
  downward closed in every completed stage below the top" is equivalent to `Tower.RegEndsMono`.

## A mesh without monotone regular ends

* `MeshFamily.regEndsMono_of_entrBundleGen`, `regEndsMono_of_ETrsGen`,
  **`regEndsMono_ETrsGen_iff`**: a mesh tower has monotone open ends iff its entrance path truss
  has monotone regular ends.  `Tower.regEndsMono_of_iso`: the property is invariant under
  isomorphisms of truss towers.
* The successive-collapse 3-truss `Tests.Mixed.successive` (FCT/Mesh/MixedTests.lean): the fibre
  of its middle bundle over the regular element is `𝕋(2, 0)` (upper end open) and over the
  singular element the closed point `𝕋(1, 0)`.  **`Tests.Mixed.not_regEndsMono_successive`**.
  Its classifying mesh `CMshGen successive` is a 3-mesh (a bundle tower with singular limits and
  cellular stages, see MixedTests), and **`not_regEndsMono_ETrsGen_successive`**: its entrance path
  truss does not have monotone regular ends.  By `isLowerSet_range_stageIncl_iff` the old cells
  of the completed second stage are not downward closed.  Informally (not checked in Lean), the
  second stage is a triangle without its hypotenuse: the fibre `[0, h(x))` over `x > 0` shrinks to
  the closed point `{0}` over `x = 0`, and the stage is not locally compact at that corner, which
  is what the partial-base bundle isomorphism (FCT/Realization/BundleIsoPart.lean) uses.
* **`Tests.Mixed.not_regEndsMono_of_mem_iff`**: no 3-mesh on the support of `CMshGen successive`
  has an entrance path truss with monotone regular ends.  So on this support neither
  `classify_iff_of_regEndsMono` nor the existing realization steps apply to any refining mesh.

## The reduction

* `NMesh.ETrsRealizes M hΦ`: DD arXiv Prop 4.83 for one mesh, in the form the converse uses (a
  mesh coarsening `M → CMshGen (ETrs M)` with the natural square of entrance path trusses).
  `NMesh.etrsRealizes_of_regEndsMono`.
* `NMesh.CrsRealizes d`: DD arXiv Constr 4.125 for one coarsening `d` of truss towers over the
  point.  `NMesh.crsRealizes_of_regEndsMono`.
* **`NMesh.MixedRealization n`**: the two statements for all `n`-meshes with singular limits and all
  endpoint-preserving coarsenings.  This is the remaining gap; it is stated as a proposition and
  not assumed.  `mixedRealization_of_le_two`.
* **`NMesh.exists_framedHomeo_of_realizes`**: the converse of Thm 5.4 from realizations of the two
  meshes and of coarsenings into the target, without any condition on end types.
* **`NMesh.IsNormalizedOf.exists_framedHomeo_of_mixedRealization`** and
  **`NMesh.classify_iff_of_le_three_of_mixedRealization`**: Thm 5.4, both directions, all meshes,
  `n ≤ 3`, assuming `MixedRealization n`.  **`NMesh.classify_iff_of_le_two`**: both directions for
  all meshes with `n ≤ 2`, unconditionally.

## The reduction to the interpolation step

* **`NMesh.mixedRealization_of_weakInterp`**: `MixedRealization n` for every `n` from
  `Interp.WeakInterp` (FCT/Realization/InterpWeak.lean), the interpolation of weak cut pairs over
  bases that need not be open.  Via `etrsRealizes_of_weakInterp` and `crsRealizes_of_weakInterp`
  (FCT/Realization/ConservativityMixed.lean); local compactness is no longer used.
* **`NMesh.classify_iff_of_le_three_of_weakInterp`** (Thm 5.4 both ways, all meshes, `n ≤ 3`) and
  **`NMesh.IsNormalizedOf.exists_framedHomeo_of_weakInterp`** (the converse, all `n`).

## Unconditional results

`Interp.weakInterp` (FCT/Realization/InterpTietze.lean) proves the interpolation step, so:

* **`NMesh.mixedRealization`**: `MixedRealization n` for every `n`.
* **`NMesh.classify_iff_of_le_three`**: Thm 5.4, both directions, for all meshes with `n ≤ 3`
  (any end types).
* **`NMesh.IsNormalizedOf.exists_framedHomeo_anyEnds`**: the converse of Thm 5.4 for every `n` and
  any end types, given singular limits of the refining meshes (which hold for `n ≤ 3`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace FCT.Truss

universe u

/-! ### New ends below old elements -/

namespace IsBordism

variable {T : Type*} [PartialOrder T] {S : Type*} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

open OneTrussStr OneTrussStr.Cpl

/-- A new left end is related to the old frame-first element of a target whose left end is
singular. -/
theorem cplRel_lft_fmin (h : IsBordism X Y R) {hl} (hY : ¬ Y.LOpen) :
    h.cplRel (.lft hl : X.Cpl) (.old Y.fmin) := by
  refine (h.singMap.cpl_rel_sing (z := .lft hl) rfl _).2 ?_
  show _ = bot Y
  simp [bot, hY]

/-- A new right end is related to the old frame-last element of a target whose right end is
singular. -/
theorem cplRel_rgt_fmax (h : IsBordism X Y R) {hl} (hY : ¬ Y.ROpen) :
    h.cplRel (.rgt hl : X.Cpl) (.old Y.fmax) := by
  refine (h.singMap.cpl_rel_sing (z := .rgt hl) rfl _).2 ?_
  show _ = top Y
  simp [top, hY]

end IsBordism

namespace Bundle

variable {E : Type u} [PartialOrder E] {F : Type u} [PartialOrder F] {p : Bundle E F}

/-- **A new left end lies below an old element** over `y ≥ x` if the fibre over `x` is left open
and the fibre over `y` is not. -/
theorem lft_le_cplIncl_fmin {x y : E} (hxy : x ≤ y) (hx : (p.fibre x).LOpen)
    (hy : ¬ (p.fibre y).LOpen) :
    (show p.CplTot from ⟨(x, .lft), hx⟩) ≤ p.cplIncl ((p.fibre y).fmin).1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (p.fibre y).fmin := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨f, hf⟩ := m
  subst hf
  refine ⟨hxy, ?_⟩
  show (p.arrow hxy).cplRel (.lft hx) (.old ⟨f, rfl⟩)
  rw [hm]
  exact (p.arrow hxy).cplRel_lft_fmin hy

/-- **A new right end lies below an old element** over `y ≥ x` if the fibre over `x` is right
open and the fibre over `y` is not. -/
theorem rgt_le_cplIncl_fmax {x y : E} (hxy : x ≤ y) (hx : (p.fibre x).ROpen)
    (hy : ¬ (p.fibre y).ROpen) :
    (show p.CplTot from ⟨(x, .rgt), hx⟩) ≤ p.cplIncl ((p.fibre y).fmax).1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (p.fibre y).fmax := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨f, hf⟩ := m
  subst hf
  refine ⟨hxy, ?_⟩
  show (p.arrow hxy).cplRel (.rgt hx) (.old ⟨f, rfl⟩)
  rw [hm]
  exact (p.arrow hxy).cplRel_rgt_fmax hy

lemma lft_notMem_range_cplIncl {x : E} (hx : (p.fibre x).LOpen) :
    (show p.CplTot from ⟨(x, .lft), hx⟩) ∉ Set.range p.cplIncl := by
  rintro ⟨g, hg⟩
  exact absurd (congrArg (fun z : p.CplTot ↦ z.1.2) hg) (by simp [cplIncl])

lemma rgt_notMem_range_cplIncl {x : E} (hx : (p.fibre x).ROpen) :
    (show p.CplTot from ⟨(x, .rgt), hx⟩) ∉ Set.range p.cplIncl := by
  rintro ⟨g, hg⟩
  exact absurd (congrArg (fun z : p.CplTot ↦ z.1.2) hg) (by simp [cplIncl])

/-- If the old total poset is downward closed in the fibrewise completion, the bundle has
monotone regular ends. -/
theorem regEndsMono_of_isLowerSet_range_cplIncl (h : IsLowerSet (Set.range p.cplIncl)) :
    p.RegEndsMono := fun _ _ hxy ↦
  ⟨fun hx ↦ by_contra fun hy ↦
      lft_notMem_range_cplIncl hx (h (lft_le_cplIncl_fmin hxy hx hy) ⟨_, rfl⟩),
    fun hx ↦ by_contra fun hy ↦
      rgt_notMem_range_cplIncl hx (h (rgt_le_cplIncl_fmax hxy hx hy) ⟨_, rfl⟩)⟩

/-- **The old total poset is downward closed in the fibrewise completion iff the bundle has
monotone regular ends.** -/
theorem isLowerSet_range_cplIncl_iff : IsLowerSet (Set.range p.cplIncl) ↔ p.RegEndsMono :=
  ⟨regEndsMono_of_isLowerSet_range_cplIncl, isLowerSet_range_cplIncl_of_regEndsMono⟩

variable {C : Type u} [PartialOrder C] {r : C →o E}

/-- If the old total poset is downward closed in the completed stage, the bundle has monotone
regular ends. -/
theorem regEndsMono_of_isLowerSet_range_stageIncl {i : E →o C} (hri : ∀ x, r (i x) = x)
    (h : IsLowerSet (Set.range (p.stageIncl r i hri))) : p.RegEndsMono := by
  set q := p.pullback r
  have hsub : ∀ z : PullTotal p r, z.1.1 ∈ Set.range i →
      q.cplIncl z ∈ Set.range (p.stageIncl r i hri) := by
    rintro ⟨⟨c, f⟩, hz⟩ ⟨e, rfl⟩
    obtain rfl : e = p.proj f := (hri e).symm.trans hz
    exact ⟨f, rfl⟩
  have hold : Set.range (p.stageIncl r i hri) ⊆ Set.range q.cplIncl := by
    rintro _ ⟨f, rfl⟩; exact ⟨_, rfl⟩
  have hL : ∀ x, (q.fibre (i x)).LOpen ↔ (p.fibre x).LOpen := fun x ↦
    (OneTrussStr.lOpen_ofOrderIso _).trans (by rw [hri])
  have hR : ∀ x, (q.fibre (i x)).ROpen ↔ (p.fibre x).ROpen := fun x ↦
    (OneTrussStr.rOpen_ofOrderIso _).trans (by rw [hri])
  intro x y hxy
  refine ⟨fun hx ↦ by_contra fun hy ↦ ?_, fun hx ↦ by_contra fun hy ↦ ?_⟩
  · have hle := q.lft_le_cplIncl_fmin (i.monotone hxy) ((hL x).2 hx) (mt (hL y).1 hy)
    exact q.lft_notMem_range_cplIncl _
      (hold (h hle (hsub _ ⟨y, ((q.fibre (i y)).fmin).2.symm⟩)))
  · have hle := q.rgt_le_cplIncl_fmax (i.monotone hxy) ((hR x).2 hx) (mt (hR y).1 hy)
    exact q.rgt_notMem_range_cplIncl _
      (hold (h hle (hsub _ ⟨y, ((q.fibre (i y)).fmax).2.symm⟩)))

/-- **Old cells are downward closed in the completed stage iff the bundle has monotone regular
ends**, when the old base cells are downward closed.  This is the condition the realization
of mixed towers needs at each stage below the top (`isLowerSet_range_stageIncl_of_regEndsMono`),
so it cannot be weakened to downward closed old cells. -/
theorem isLowerSet_range_stageIncl_iff {i : E →o C} (hri : ∀ x, r (i x) = x)
    (hi : IsLowerSet (Set.range i)) :
    IsLowerSet (Set.range (p.stageIncl r i hri)) ↔ p.RegEndsMono :=
  ⟨regEndsMono_of_isLowerSet_range_stageIncl hri,
    isLowerSet_range_stageIncl_of_regEndsMono p hri hi⟩

end Bundle

end FCT.Truss

/-! ### Monotone ends of meshes and of their entrance path trusses -/

namespace FCT.Mesh

open FCT.Truss

universe u v

/-- A 1-mesh family has monotone open ends if its entrance path 1-truss bundle has monotone
regular ends. -/
lemma MeshFamily.regEndsMono_of_entrBundleGen {X : Type u} [TopologicalSpace X] {I : Type v}
    {τ : X → I} [Fact (IsEntrAntisymm τ)] {F : MeshFamily τ} (hF : F.IsEntrBundle)
    (h : (F.entrBundleGen hF).RegEndsMono) : F.RegEndsMono := fun x y hxy ↦
  ⟨fun hx ↦ (lOpen_fibStr y).1 ((h hxy).1 ((lOpen_fibStr x).2 hx)),
    fun hx ↦ (rOpen_fibStr y).1 ((h hxy).2 ((rOpen_fibStr x).2 hx))⟩

/-- A mesh tower has monotone open ends if its entrance path truss has monotone regular ends. -/
theorem regEndsMono_of_ETrsGen : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hΦ : T.HasEntrBundles) →
    (ETrsGen T hΦ).RegEndsMono → T.RegEndsMono
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨hΦ, hΦT⟩, ⟨hF, hT⟩ =>
    ⟨fun hn ↦ MeshFamily.regEndsMono_of_entrBundleGen hΦ (hF hn), regEndsMono_of_ETrsGen T hΦT hT⟩

/-- **A mesh tower has monotone open ends iff its entrance path truss has monotone regular
ends.** -/
theorem regEndsMono_ETrsGen_iff {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} [Fact (IsEntrAntisymm σ)] (T : MeshTower n σ) (hΦ : T.HasEntrBundles) :
    (ETrsGen T hΦ).RegEndsMono ↔ T.RegEndsMono :=
  ⟨regEndsMono_of_ETrsGen T hΦ, fun h ↦ regEndsMono_ETrsGen T h hΦ⟩

/-- Monotone regular ends travel along isomorphisms of truss towers. -/
theorem Tower.regEndsMono_of_iso {n : ℕ} {B B' : PartOrd.{u}} {T : Truss.Tower n B}
    {T' : Truss.Tower n B'} {α : B ≃o B'} (J : Truss.Tower.Iso T T' α) (h : T.RegEndsMono) :
    T'.RegEndsMono :=
  J.toHom.regEndsMono_of_isCoarsening J.isCoarsening_toHom J.isEndPres_toHom α.surjective
    (fun u v huv ↦ .single ⟨α.symm u, α.symm v, α.apply_symm_apply u, α.apply_symm_apply v,
      α.symm.monotone huv⟩) h

end FCT.Mesh

/-! ### The successive-collapse 3-mesh -/

namespace FCT.Mesh.Tests.Mixed

open FCT.Truss FCT.Truss.Coord

lemma rOpen_str_two_zero : (str 2 0).ROpen := by
  unfold OneTrussStr.ROpen; decide

lemma not_rOpen_str_one_zero : ¬ (str 1 0).ROpen := by
  unfold OneTrussStr.ROpen; decide

/-- **The varying-endpoint bundle does not have monotone regular ends**: along the arrow from the
regular to the singular element of the base, the open upper end of `𝕋(2, 0)` becomes the closed
point `𝕋(1, 0)`. -/
theorem not_regEndsMono_varyingBundle : ¬ varyingBundle.RegEndsMono := fun h ↦
  not_rOpen_str_one_zero
    ((OneTrussStr.rOpen_ofOrderIso (X := str 1 0) (Collage.fibreOne collapse)).1
      ((OneTrussStr.rOpen_ofOrderIso (X := (collageBundle collapse).fibre (toChain ⟨0⟩)) _).1
        ((h (show (⟨1⟩ : Coord 2 0) ≤ ⟨0⟩ by decide)).2
          ((OneTrussStr.rOpen_ofOrderIso (X := (collageBundle collapse).fibre (toChain ⟨1⟩))
            _).2 ((OneTrussStr.rOpen_ofOrderIso (X := str 2 0) (Collage.fibreZero collapse)).2
              rOpen_str_two_zero)))))

/-- **The successive-collapse 3-truss does not have monotone regular ends below the top.** -/
theorem not_regEndsMono_successive : ¬ successive.RegEndsMono := fun h ↦
  not_regEndsMono_varyingBundle (h.2.1 one_ne_zero)

/-- **A 3-mesh whose entrance path truss does not have monotone regular ends**: the classifying
mesh of the successive-collapse 3-truss, a 3-mesh with singular limits
(`isBundleTower_successive`, `hasSingularLimits_CMshGen`). -/
theorem not_regEndsMono_ETrsGen_successive (hΦ : (CMshGen successive).HasEntrBundles) :
    ¬ (ETrsGen (CMshGen successive) hΦ).RegEndsMono := fun h ↦
  not_regEndsMono_successive (Tower.regEndsMono_of_iso (etrsCMshGenIso successive) h)

/-- The successive-collapse 3-mesh does not have monotone open ends. -/
theorem not_regEndsMono_CMshGen_successive : ¬ (CMshGen successive).RegEndsMono := fun h ↦
  not_regEndsMono_ETrsGen_successive (hasEntrBundles_CMshGen _)
    (regEndsMono_ETrsGen _ h (hasEntrBundles_CMshGen _))

/-- **No 3-mesh on the support of the successive-collapse 3-mesh has an entrance path truss with
monotone regular ends**: monotone open ends only depend on the support
(`NMesh.regEndsMono_of_mem_iff`). -/
theorem not_regEndsMono_of_mem_iff {M : NMesh 3}
    (hM : ∀ k x, M.Mem k x ↔ (CMshGen successive).Mem k x) (hΦ : M.HasEntrBundles) :
    ¬ (ETrsGen M hΦ).RegEndsMono := fun h ↦
  not_regEndsMono_CMshGen_successive
    (NMesh.regEndsMono_of_mem_iff (regEndsMono_of_ETrsGen M hΦ h) fun k x ↦ (hM k x).symm)

end FCT.Mesh.Tests.Mixed

/-! ### Reduction of Thm 5.4 to the realization steps -/

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ}

/-- The two order isomorphisms from the base of an entrance path truss of an `n`-mesh to itself
agree. -/
theorem ptIso_eq {α β : FPos pointStrat.{0, 0} ≃o PartOrd.of (FPos pointStrat.{0, 0})} : α = β :=
  DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _

/-- The identification of the entrance path truss of an `n`-mesh with itself, over the base
isomorphism of its classifying mesh. -/
abbrev etrsSelfIso (M : NMesh n) (hΦ : M.HasEntrBundles) :
    Tower.Iso (ETrsGen M hΦ) (ETrsGen M hΦ)
      ((StratHomeo.refl pointStrat).fposIso.trans (baseIso ptR_ptI ptPCell)) :=
  (Tower.Iso.refl _).cast ptIso_eq

/-- **DD arXiv:2112.14700, Prop 4.83 for one mesh**, in the form the converse of Thm 5.4 uses: a
mesh coarsening from `M` to the classifying mesh of its entrance path truss, over the identity of
the point, whose entrance path truss map is the identification `ETrs (CMsh (ETrs M)) ≅ ETrs M`. -/
def ETrsRealizes (M : NMesh n) (hΦ : M.HasEntrBundles) : Prop :=
  ∃ k : M.Hom (CMshGenAux (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell)
      (StratHomeo.refl pointStrat).toStratMap,
    k.IsCoarsening ∧
      Tower.Hom.IsNatSq (ETrsGen.map hΦ (hasEntrBundles_CMshGenAux _ ptI ptR ptR_ptI ptPCell) k)
        (etrsSelfIso M hΦ) (etrsCMshGenAuxIso (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell)
        (Tower.Hom.id _)

/-- **DD arXiv:2112.14700, Constr 4.125 for one coarsening**: a coarsening `d` of truss towers over
the base of the entrance path truss of an `n`-mesh is realized by a mesh coarsening of classifying
meshes whose entrance path truss map is `d`. -/
def CrsRealizes {T T' : Truss.Tower n (PartOrd.of (FPos pointStrat.{0, 0}))}
    (d : T.Hom T' OrderHom.id) : Prop :=
  ∃ r : (CMshGenAux T ptI ptR ptR_ptI ptPCell).Hom (CMshGenAux T' ptI ptR ptR_ptI ptPCell)
      (CrsMap.refl pointStrat.{0, 0}).toStratMap,
    r.IsCoarsening ∧
      Tower.Hom.IsNatSq (ETrsGen.map (hasEntrBundles_CMshGenAux T ptI ptR ptR_ptI ptPCell)
        (hasEntrBundles_CMshGenAux T' ptI ptR ptR_ptI ptPCell) r)
        (etrsCMshGenAuxIso T ptI ptR ptR_ptI ptPCell) (etrsCMshGenAuxIso T' ptI ptR ptR_ptI ptPCell)
        d

/-- Prop 4.83 holds for meshes whose entrance path truss has monotone regular ends
(`exists_iso_CMshGenAux`). -/
theorem etrsRealizes_of_regEndsMono {M : NMesh n} (hB : M.IsBundleTower)
    (hL : M.HasSingularLimits) (hΦ : M.HasEntrBundles) (hE : (ETrsGen M hΦ).RegEndsMono) :
    M.ETrsRealizes hΦ := by
  obtain ⟨k, k', hk, hk', nk, -⟩ := exists_iso_CMshGenAux M hB hL hΦ (ETrsGen M hΦ) hE ptI ptR
    ptR_ptI (fun _ ↦ isLowerSet_range_ptI) ptPCell (StratHomeo.refl pointStrat) (etrsSelfIso M hΦ)
    (hasEntrBundles_CMshGenAux _ ptI ptR ptR_ptI ptPCell)
  exact ⟨k, Hom.isCoarsening_of_eqv k k' hk hk', nk⟩

/-- Constr 4.125 holds for endpoint-preserving coarsenings into towers with monotone regular ends
(`CrsMshGenAux`). -/
theorem crsRealizes_of_regEndsMono {T T' : Truss.Tower n (PartOrd.of (FPos pointStrat.{0, 0}))}
    (d : T.Hom T' OrderHom.id) (hd : d.IsCoarsening) (he : d.IsEndPres) (hT' : T'.RegEndsMono) :
    CrsRealizes d :=
  ⟨CrsMshGenAux d hd he hT' ptR_ptI ptR_ptI (β := OrderHom.id) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat,
    isCoarsening_CrsMshGenAux _ _ _ _ _ _ _ _ _ _ _,
    isNatSq_etrsCrsMshGenAux d hd he hT' ptR_ptI ptR_ptI (β := OrderHom.id) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat _ _⟩

/-- **The realization steps of the converse of Thm 5.4 for all `n`-meshes** (DD arXiv:2112.14700,
Prop 4.83 and Constr 4.125 without monotone regular ends): every `n`-mesh with singular limits is
realized by the classifying mesh of its entrance path truss, and every endpoint-preserving
coarsening of truss towers over the point is realized by a mesh coarsening of classifying meshes.

This is the remaining gap of Thm 5.4 for `n = 3` (and, with the existence of coarsest meshes and
singular limits, for `n ≥ 4`).  It is a proposition, not an assumption of this development; it
holds for `n ≤ 2` (`mixedRealization_of_le_two`), and its two parts hold for towers with monotone
regular ends (`etrsRealizes_of_regEndsMono`, `crsRealizes_of_regEndsMono`).  The 3-mesh
`CMshGen Tests.Mixed.successive` is not covered by these
(`Tests.Mixed.not_regEndsMono_of_mem_iff`). -/
def MixedRealization (n : ℕ) : Prop :=
  (∀ (M : NMesh n) (hΦ : M.HasEntrBundles), M.IsBundleTower → M.HasSingularLimits →
      M.ETrsRealizes hΦ) ∧
    ∀ (T T' : Truss.Tower n (PartOrd.of (FPos pointStrat.{0, 0}))) (d : T.Hom T' OrderHom.id),
      d.IsCoarsening → d.IsEndPres → CrsRealizes d

/-- The realization steps hold in dimension at most two, where every tower over the point has
monotone regular ends. -/
theorem mixedRealization_of_le_two (hn : n ≤ 2) : MixedRealization n :=
  ⟨fun _ hΦ hB hL ↦ etrsRealizes_of_regEndsMono hB hL hΦ (Tower.regEndsMono_of_le_two _ hn),
    fun _ _ d hd he ↦ crsRealizes_of_regEndsMono d hd he (Tower.regEndsMono_of_le_two _ hn)⟩

/-! ### The realization steps from the interpolation step -/

/-- **Prop 4.83 for all meshes from the interpolation step** (DD arXiv:2112.14700): every `n`-mesh
with singular limits realizes, given `Interp.WeakInterp` (`exists_iso_CMshGenAux_of_weakInterp`). -/
theorem etrsRealizes_of_weakInterp (hW : Interp.WeakInterp.{0}) {M : NMesh n}
    (hB : M.IsBundleTower) (hL : M.HasSingularLimits) (hΦ : M.HasEntrBundles) :
    M.ETrsRealizes hΦ := by
  obtain ⟨k, k', hk, hk', nk, -⟩ := exists_iso_CMshGenAux_of_weakInterp hW M hB hL hΦ
    (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell (StratHomeo.refl pointStrat) (etrsSelfIso M hΦ)
    (hasEntrBundles_CMshGenAux _ ptI ptR ptR_ptI ptPCell)
  exact ⟨k, Hom.isCoarsening_of_eqv k k' hk hk', nk⟩

/-- **Constr 4.125 for all endpoint-preserving coarsenings from the interpolation step** (DD
arXiv:2112.14700), given `Interp.WeakInterp` (`CrsMshGenAuxW`). -/
theorem crsRealizes_of_weakInterp (hW : Interp.WeakInterp.{0})
    {T T' : Truss.Tower n (PartOrd.of (FPos pointStrat.{0, 0}))} (d : T.Hom T' OrderHom.id)
    (hd : d.IsCoarsening) (he : d.IsEndPres) : CrsRealizes d :=
  ⟨CrsMshGenAuxW hW d hd he ptR_ptI ptR_ptI (β := OrderHom.id) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ h ↦ h) ptPCell_crsCompat,
    isCoarsening_CrsMshGenAuxW hW _ _ _ _ _ _ _ _ _,
    isNatSq_etrsCrsMshGenAuxW hW d hd he ptR_ptI ptR_ptI (β := OrderHom.id) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ h ↦ h) ptPCell_crsCompat _ _⟩

/-- **`MixedRealization` reduces to the interpolation step**: `Interp.WeakInterp` (interpolation of
weak cut pairs over bases that need not be open) gives the realization steps in every dimension.
Neither the monotone regular ends nor local compactness of the stages are needed for the rest. -/
theorem mixedRealization_of_weakInterp (hW : Interp.WeakInterp.{0}) : MixedRealization n :=
  ⟨fun _ hΦ hB hL ↦ etrsRealizes_of_weakInterp hW hB hL hΦ,
    fun _ _ d hd he ↦ crsRealizes_of_weakInterp hW d hd he⟩

variable {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
  {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)] {I' : Type*} {g : W (Fin.last n) → I'}
  [Fact (IsEntrAntisymm g)]

/-- **The converse of Thm 5.4 from realizations** (DD arXiv:2112.14700, Thm 5.4, from trusses to
stratifications, any end types): `exists_framedHomeo_of_coarsenings` with the two realization
steps as hypotheses, for the two refining meshes and for the coarsenings into the common
target `N`, in place of monotone regular ends. -/
theorem exists_framedHomeo_of_realizes {M₁ : NMesh n} (hΦ₁ : M₁.HasEntrBundles)
    (hR₁ : M₁.Refines Z f) (hK₁ : M₁.ETrsRealizes hΦ₁) {M₂ : NMesh n} (hΦ₂ : M₂.HasEntrBundles)
    (hR₂ : M₂.Refines W g) (hK₂ : M₂.ETrsRealizes hΦ₂)
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hC : ∀ {T : Truss.Tower n (PartOrd.of (FPos pointStrat.{0, 0}))}
      (d : T.Hom N.tower.toTower OrderHom.id), d.IsCoarsening → d.IsEndPres → CrsRealizes d)
    (ψ : FPos f ≃o FPos g)
    (c₁ : LSTower.Coarsening ((M₁.strTruss hΦ₁ hR₁).mapLabel ψ.monotone.functor) N)
    (hc₁ : c₁.IsEP) (c₂ : LSTower.Coarsening (M₂.strTruss hΦ₂ hR₂) N) (hc₂ : c₂.IsEP) :
    ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) := by
  obtain ⟨d₁, hd₁c, hd₁e, hd₁t⟩ :=
    Tower.exists_hom_of_isEPCoarsening (ETrsGen M₁ hΦ₁) N.tower c₁.toFun hc₁
  obtain ⟨d₂, hd₂c, hd₂e, hd₂t⟩ :=
    Tower.exists_hom_of_isEPCoarsening (ETrsGen M₂ hΦ₂) N.tower c₂.toFun hc₂
  have hΦV := hasEntrBundles_realMsh N
  obtain ⟨k₁, hk₁, nk₁⟩ := hK₁
  obtain ⟨k₂, hk₂, nk₂⟩ := hK₂
  obtain ⟨r₁, hr₁, nr₁⟩ := hC d₁ hd₁c hd₁e
  obtain ⟨r₂, hr₂, nr₂⟩ := hC d₂ hd₂c hd₂e
  have hh₁ : (k₁.comp r₁).IsCoarsening := Hom.isCoarsening_comp _ _ hk₁ hr₁
  have hh₂ : (k₂.comp r₂).IsCoarsening := Hom.isCoarsening_comp _ _ hk₂ hr₂
  have hV := realSupp_iff N
  set E₁ := (stageMapOfHom (Homeomorph.refl _) (fun _ ↦ rfl) _ hh₁).toFramed hR₁.supp hV
  set E₂ := (stageMapOfHom (Homeomorph.refl _) (fun _ ↦ rfl) _ hh₂).toFramed hR₂.supp hV
  refine ⟨FramedHomeo.trans (projClosed_of_mem hR₁.supp) E₁
    (E₂.symm (projClosed_of_mem hR₂.supp)), fun z ↦ ?_⟩
  set w := (E₂.e (Fin.last n)).symm (E₁.e (Fin.last n) z)
  change FPos.of g w = _
  set p₁ := (M₁.zHomeo hR₁.supp).symm z
  set p₂ := (M₂.zHomeo hR₂.supp).symm w
  have hz := toFramed_stageMapOfHom_top _ hh₁ hR₁.supp hV p₁
  have hw := toFramed_stageMapOfHom_top _ hh₂ hR₂.supp hV p₂
  have hpp : (k₁.comp r₁).topMap.toFun p₁ = (k₂.comp r₂).topMap.toFun p₂ := by
    have h1 : E₁.e _ (M₁.zHomeo hR₁.supp p₁) = E₂.e _ (M₂.zHomeo hR₂.supp p₂) := by
      simp only [p₁, p₂, w, Homeomorph.apply_symm_apply]
    exact (NMesh.zHomeo _ hV).injective (hz.symm.trans (h1.trans hw))
  set G := etrsCMshGenAuxIso N.tower.toTower ptI ptR ptR_ptI ptPCell
  have key : ∀ {M : NMesh n} (hΦ : M.HasEntrBundles)
      (k : M.Hom _ (StratHomeo.refl pointStrat).toStratMap)
      (r : (CMshGenAux (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell).Hom (realMsh N)
        (CrsMap.refl pointStrat.{0, 0}).toStratMap)
      (d : (ETrsGen M hΦ).Hom N.tower.toTower OrderHom.id),
      Tower.Hom.IsNatSq (ETrsGen.map hΦ (hasEntrBundles_CMshGenAux _ ptI ptR ptR_ptI ptPCell) k)
        (etrsSelfIso M hΦ) (etrsCMshGenAuxIso (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell)
        (Tower.Hom.id _) →
      Tower.Hom.IsNatSq (ETrsGen.map (hasEntrBundles_CMshGenAux _ ptI ptR ptR_ptI ptPCell) hΦV r)
        (etrsCMshGenAuxIso (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell) G d →
      ∀ p, G.topIso (cellOf (realMsh N) hΦV ((k.comp r).topMap.toFun p)) =
        d.top (cellOf M hΦ p) := by
    intro M hΦ k r d nk nr p
    have hΦ' := hasEntrBundles_CMshGenAux (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell
    rw [← map_top_cellOf hΦ hΦV]
    have e1 : (ETrsGen.map hΦ hΦV (k.comp r)).top (cellOf M hΦ p) =
        (ETrsGen.map hΦ' hΦV r).top ((ETrsGen.map hΦ hΦ' k).top (cellOf M hΦ p)) :=
      (congrArg (fun h ↦ Tower.Hom.top h (cellOf M hΦ p))
        (ETrsGen.map_comp hΦ hΦ' hΦV k r)).trans (Tower.Hom.top_comp_apply _ _ _)
    rw [e1, Tower.Hom.IsNatSq.top (fun _ ↦ Subsingleton.elim (α := FPos pointStrat.{0, 0}) _ _) nr,
      Tower.Hom.IsNatSq.top (fun _ ↦ Subsingleton.elim (α := FPos pointStrat.{0, 0}) _ _) nk,
      Tower.Hom.top_id_apply, Tower.Iso.topIso_cast, Tower.Iso.topIso_refl]
  have hdd : d₁.top (cellOf M₁ hΦ₁ p₁) = d₂.top (cellOf M₂ hΦ₂ p₂) := by
    rw [← key hΦ₁ k₁ r₁ d₁ nk₁ nr₁, ← key hΦ₂ k₂ r₂ d₂ nk₂ nr₂, hpp]
  have hcc : c₁.toFun (cellOf M₁ hΦ₁ p₁) = c₂.toFun (cellOf M₂ hΦ₂ p₂) :=
    eq_of_heq (((hd₁t _).symm.trans (heq_of_eq hdd)).trans (hd₂t _))
  have l₁ := Functor.congr_obj c₁.label (cellOf M₁ hΦ₁ p₁)
  have l₂ := Functor.congr_obj c₂.label (cellOf M₂ hΦ₂ p₂)
  change N.label.obj (c₁.toFun _) = ψ (M₁.strLabel hΦ₁ hR₁ _) at l₁
  change N.label.obj (c₂.toFun _) = M₂.strLabel hΦ₂ hR₂ _ at l₂
  rw [← strLabel_cellOf M₂ hΦ₂ hR₂ w, ← strLabel_cellOf M₁ hΦ₁ hR₁ z, ← l₂, ← l₁, hcc]

/-- **The converse of Thm 5.4 for all meshes, from the realization steps** (DD arXiv:2112.14700,
Thm 5.4, from trusses to stratifications, any end types, every `n`): assuming
`MixedRealization n` and singular limits of the refining meshes, relabelled normalized stratified
trusses related by an endpoint-preserving coarsening come from framed stratified homeomorphic
stratifications. -/
theorem IsNormalizedOf.exists_framedHomeo_of_mixedRealization (hP : MixedRealization n)
    {o : Prop} {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂)
    (hL : ∀ M : NMesh n, M.IsBundleTower → (o → M.IsOpenTower) → M.HasSingularLimits)
    (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂)
    (hI : I.IsEP) : ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) := by
  obtain ⟨-, -, M₁, hΦ₁, hR₁, hB₁, hO₁, c₁, hc₁⟩ := hN₁
  obtain ⟨-, -, M₂, hΦ₂, hR₂, hB₂, hO₂, c₂, hc₂⟩ := hN₂
  exact exists_framedHomeo_of_realizes hΦ₁ hR₁ (hP.1 M₁ hΦ₁ hB₁ (hL M₁ hB₁ hO₁)) hΦ₂ hR₂
    (hP.1 M₂ hΦ₂ hB₂ (hL M₂ hB₂ hO₂)) (fun d hd he ↦ hP.2 _ _ d hd he) ψ
    ((c₁.mapLabel _).comp I) ((show (c₁.mapLabel ψ.monotone.functor).IsEP from hc₁).comp hI) c₂
    hc₂

/-- **Thm 5.4 for all meshes with `n ≤ 3`, from the realization steps** (DD arXiv:2112.14700,
Thm 5.4, both directions, any end types, `n ≤ 3`): assuming `MixedRealization n`, for normalized
stratified trusses `N₁` of `f` and `N₂` of `g` there is a framed homeomorphism `Z ≅ W` carrying the
strata of `f` to the strata of `g` if and only if `N₁` and `N₂` are isomorphic after relabelling
along an isomorphism of entrance path posets.  For `n = 3` the hypothesis is the only gap; for
`n ≤ 2` it holds (`classify_iff_of_le_two`). -/
theorem classify_iff_of_le_three_of_mixedRealization (hn : n ≤ 3) (hP : MixedRealization n)
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf False Z f N₁) (hN₂ : IsNormalizedOf False W g N₂) :
    (∃ E : FramedHomeo Z W, ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) ↔
      ∃ (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂),
        I.IsIso := by
  constructor
  · rintro ⟨E, hfg⟩
    obtain ⟨I, hI, -⟩ := classify_iso_of_le_three hn hN₁ hN₂ E hfg
    exact ⟨_, I, hI⟩
  · rintro ⟨ψ, I, hI⟩
    obtain ⟨E, hE⟩ := IsNormalizedOf.exists_framedHomeo_of_mixedRealization hP hN₁ hN₂
      (fun M hB _ ↦ hasSingularLimits_of_le_three M hn hB) ψ I hI.isEP
    exact ⟨E, eq_iff_of_fpos E ψ hE⟩

/-- **Thm 5.4 for all meshes with `n ≤ 3`, from the interpolation step** (DD arXiv:2112.14700,
Thm 5.4, both directions, any end types, `n ≤ 3`): `classify_iff_of_le_three_of_mixedRealization`
with `mixedRealization_of_weakInterp`.  The only remaining hypothesis is `Interp.WeakInterp`. -/
theorem classify_iff_of_le_three_of_weakInterp (hn : n ≤ 3) (hW : Interp.WeakInterp.{0})
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf False Z f N₁) (hN₂ : IsNormalizedOf False W g N₂) :
    (∃ E : FramedHomeo Z W, ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) ↔
      ∃ (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂),
        I.IsIso :=
  classify_iff_of_le_three_of_mixedRealization hn (mixedRealization_of_weakInterp hW) hN₁ hN₂

/-- **The converse of Thm 5.4 for all meshes and every `n`, from the interpolation step** (DD
arXiv:2112.14700, Thm 5.4, from trusses to stratifications, any end types): with
`Interp.WeakInterp` and singular limits of the refining meshes. -/
theorem IsNormalizedOf.exists_framedHomeo_of_weakInterp (hW : Interp.WeakInterp.{0})
    {o : Prop} {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂)
    (hL : ∀ M : NMesh n, M.IsBundleTower → (o → M.IsOpenTower) → M.HasSingularLimits)
    (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂)
    (hI : I.IsEP) : ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) :=
  IsNormalizedOf.exists_framedHomeo_of_mixedRealization (mixedRealization_of_weakInterp hW) hN₁
    hN₂ hL ψ I hI

/-- **Normalized stratified trusses classify flat framed stratifications in dimension at most
two** (DD arXiv:2112.14700, Thm 5.4, both directions, any end types, `n ≤ 2`). -/
theorem classify_iff_of_le_two (hn : n ≤ 2)
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf False Z f N₁) (hN₂ : IsNormalizedOf False W g N₂) :
    (∃ E : FramedHomeo Z W, ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) ↔
      ∃ (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂),
        I.IsIso :=
  classify_iff_of_le_three_of_mixedRealization (by omega) (mixedRealization_of_le_two hn) hN₁ hN₂

/-! ### Unconditional results -/

/-- **The realization steps hold in every dimension** (DD arXiv:2112.14700, Prop 4.83 and
Constr 4.125, any end types): `mixedRealization_of_weakInterp` with `Interp.weakInterp`. -/
theorem mixedRealization : MixedRealization n :=
  mixedRealization_of_weakInterp Interp.weakInterp

/-- **Normalized stratified trusses classify flat framed stratifications in dimension at most
three** (DD arXiv:2112.14700, Thm 5.4, both directions, any end types, `n ≤ 3`): for normalized
stratified trusses `N₁` of `f` and `N₂` of `g` there is a framed homeomorphism `Z ≅ W` carrying the
strata of `f` to the strata of `g` if and only if `N₁` and `N₂` are isomorphic after relabelling
along an isomorphism of entrance path posets. -/
theorem classify_iff_of_le_three (hn : n ≤ 3)
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf False Z f N₁) (hN₂ : IsNormalizedOf False W g N₂) :
    (∃ E : FramedHomeo Z W, ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) ↔
      ∃ (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂),
        I.IsIso :=
  classify_iff_of_le_three_of_mixedRealization hn mixedRealization hN₁ hN₂

/-- **The converse of Thm 5.4 for every `n` and any end types** (DD arXiv:2112.14700, Thm 5.4, from
trusses to stratifications): normalized stratified trusses related by an endpoint-preserving
coarsening come from framed stratified homeomorphic stratifications, given singular limits of the
refining meshes.  Unlike `IsNormalizedOf.exists_framedHomeo`, no condition on the end types. -/
theorem IsNormalizedOf.exists_framedHomeo_anyEnds
    {o : Prop} {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂)
    (hL : ∀ M : NMesh n, M.IsBundleTower → (o → M.IsOpenTower) → M.HasSingularLimits)
    (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂)
    (hI : I.IsEP) : ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) :=
  IsNormalizedOf.exists_framedHomeo_of_mixedRealization mixedRealization hN₁ hN₂ hL ψ I hI

end NMesh

end FCT.Mesh
