module

public import FCT.Coarsening.ClassifyGap
public import FCT.Coarsening.UnibranchStages

/-!
# Thm 5.4 for all meshes

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Thm 5.4 (classification of flat
framed stratifications by normalized stratified trusses) for meshes of any end types and every
`n`; `docs/ReferenceResults.md` row DD20.

The forward direction of Thm 5.4 (`NMesh.classify_iso`) needs a coarsest refining mesh of the
target (DD arXiv Thm 5.27) and singular limits of the refining meshes; the converse
(`NMesh.IsNormalizedOf.exists_framedHomeo_anyEnds`) needs the singular limits.  Both now hold for
all meshes (`NMesh.exists_coarsest_nMesh`, `NMesh.hasSingularLimits_of_isBundleTower`, from
unibranch stages), so the earlier hypotheses on the end types or the dimension drop out.

## Main declarations

* `NMesh.exists_isNormalizedOf_anyEnds`: existence of normalized stratified trusses.
* `NMesh.IsNormalizedOf.unique_anyEnds`: uniqueness up to unique isomorphism.
* **`NMesh.classify_iso_anyEnds`**: from stratifications to trusses.
* **`NMesh.IsNormalizedOf.exists_framedHomeo_of_isEP`**: from trusses to stratifications.
* **`NMesh.classify_iff_anyEnds`**: Thm 5.4, both directions, any end types, every `n`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
  {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)] {I' : Type*} {g : W (Fin.last n) → I'}
  [Fact (IsEntrAntisymm g)]

/-- **Existence of normalized stratified trusses** (DD arXiv:2112.14700, Thm 5.4, existence, any
end types, every `n`): a stratification with preconnected strata and a refining `n`-mesh (open
when `o` holds) has a normalized stratified truss. -/
theorem exists_isNormalizedOf_anyEnds (o : Prop)
    (hconn : ∀ i, _root_.IsPreconnected (f ⁻¹' {i})) {M : NMesh n} (hMB : M.IsBundleTower)
    (hMo : o → M.IsOpenTower) (hR : M.Refines Z f) : ∃ N, IsNormalizedOf o Z f N :=
  exists_isNormalizedOf o hconn hMB hMo
    (hasEntrBundles_of_isBundleTower M hMB (hasSingularLimits_of_isBundleTower M hMB)) hR

/-- **Uniqueness of normalized stratified trusses** (DD arXiv:2112.14700, Thm 5.4, uniqueness,
any end types, every `n`): two normalized stratified trusses of `f` are related by exactly one
coarsening, and it is an isomorphism. -/
theorem IsNormalizedOf.unique_anyEnds {o : Prop}
    {N N' : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (hN : IsNormalizedOf o Z f N) (hN' : IsNormalizedOf o Z f N') :
    ∃ h : LSTower.Coarsening N N', h.IsIso ∧ ∀ h' : LSTower.Coarsening N N', h' = h := by
  obtain ⟨-, -, M, -, hR, hMB, hMo, -⟩ := id hN
  obtain ⟨m, hm, -⟩ := exists_coarsest_meshIf o (joinStable o n) f
    ⟨_, IsNormalizedOf.mem_refining hMB hMo hR⟩
  exact hN.unique hN' ⟨m, hm⟩ fun C hCB _ _ ↦ hasSingularLimits_of_isBundleTower C hCB

/-- **Normalized stratified trusses of framed stratified homeomorphic stratifications are
isomorphic** (DD arXiv:2112.14700, Thm 5.4, from stratifications to trusses, any end types,
every `n`): if `E : Z ≅ W` is a framed homeomorphism carrying the strata of `f` to those of `g`,
then any normalized stratified truss of `f`, relabelled along the induced isomorphism of entrance
path posets, and any normalized stratified truss of `g` are related by exactly one coarsening,
and it is an isomorphism. -/
theorem classify_iso_anyEnds {o : Prop}
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN : IsNormalizedOf o Z f N) (hN₂ : IsNormalizedOf o W g N₂) (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) :
    ∃ h : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
      h.IsIso ∧ ∀ h' : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
        h' = h := by
  obtain ⟨-, -, M₂, -, hR₂, hM₂B, hM₂o, -⟩ := id hN₂
  obtain ⟨m, hm, -⟩ := exists_coarsest_meshIf o (joinStable o n) g
    ⟨_, IsNormalizedOf.mem_refining hM₂B hM₂o hR₂⟩
  exact classify_iso hN hN₂ E hfg ⟨m, hm⟩ fun C hCB _ _ ↦ hasSingularLimits_of_isBundleTower C hCB

/-- **Endpoint-preserving coarsenings of normalized stratified trusses come from framed
stratified homeomorphisms** (DD arXiv:2112.14700, Thm 5.4, from trusses to stratifications, any
end types, every `n`): `IsNormalizedOf.exists_framedHomeo_anyEnds` without its singular-limits
hypothesis. -/
theorem IsNormalizedOf.exists_framedHomeo_of_isEP {o : Prop}
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂)
    (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂)
    (hI : I.IsEP) : ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) :=
  hN₁.exists_framedHomeo_anyEnds hN₂ (fun M hB _ ↦ hasSingularLimits_of_isBundleTower M hB) ψ I hI

/-- **Normalized stratified trusses classify flat framed stratifications** (DD arXiv:2112.14700,
Thm 5.4, both directions, any end types, every `n`): for normalized stratified trusses `N₁` of `f`
and `N₂` of `g` (with respect to refining meshes that are open when `o` holds), there is a framed
homeomorphism `Z ≅ W` carrying the strata of `f` to the strata of `g` if and only if `N₁` and `N₂`
are isomorphic after relabelling along an isomorphism of entrance path posets. -/
theorem classify_iff_anyEnds {o : Prop}
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂) :
    (∃ E : FramedHomeo Z W, ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) ↔
      ∃ (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂),
        I.IsIso := by
  constructor
  · rintro ⟨E, hfg⟩
    obtain ⟨I, hI, -⟩ := classify_iso_anyEnds hN₁ hN₂ E hfg
    exact ⟨_, I, hI⟩
  · rintro ⟨ψ, I, hI⟩
    obtain ⟨E, hE⟩ := hN₁.exists_framedHomeo_of_isEP hN₂ ψ I hI.isEP
    exact ⟨E, eq_iff_of_fpos E ψ hE⟩

end NMesh

end FCT.Mesh
