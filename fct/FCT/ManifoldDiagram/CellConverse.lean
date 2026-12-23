module

public import FCT.ManifoldDiagram.CellConical

/-!
# Framed conical with a cube neighbourhood ⇒ combinatorially conical

MD arXiv:2208.13758, Thm. 2.3.3, direction "framed conical ⇒ combinatorially conical", in the
case of a framed neighbourhood `𝕀ⁿ × cone(∅)` (cube dimension `k = n`, empty link): near `z` the
stratification is constant.

* `MeshTower.isBoundaryConstructible_topStrat`: the top stratification of a bundle tower with
  singular limits over a boundary-constructible base is boundary-constructible (closures of strata
  are unions of strata), by `MeshFamily.IsBundle.isBoundaryConstructible` at each level.
* `subset_closure_of_entr`: in a boundary-constructible stratification, an entrance path `r ⇝ s`
  puts the stratum `s` in the closure of the stratum `r`.
* `LSTower.coneCrit_of_forall_le`: over a subsingleton base, if every cell below `x` carries the
  label of `x`, the cone criterion holds at `x` (the local brace collapses onto its base).
* **`NMesh.coneCrit_of_eventually_eq`**: if `f` is constant near a point `z` of an open mesh `M`
  refining `f`, then `ETrs (M, f)` satisfies the cone criterion at the cell of `z`.
* **`NMesh.coneCrit_of_framedCube`**: the same from a framed open embedding of the open `n`-cube
  through `z` on which `f` is constant (framed conicality with `k = n`), and
  `isCombConicalAt_of_framedCube`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter CategoryTheory FCT.Truss

namespace FCT.Mesh

universe u v

/-- In a boundary-constructible stratification, **the target stratum of an entrance path lies in
the closure of its source stratum**. -/
lemma subset_closure_of_entr {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
    (hB : IsBoundaryConstructible τ) {r s : I} (h : Entr τ r s) :
    τ ⁻¹' {s} ⊆ closure (τ ⁻¹' {r}) := by
  induction h with
  | refl => exact subset_closure
  | tail _ hbc ih =>
    exact (hB _ _ hbc).trans (closure_minimal ih isClosed_closure)

lemma isBoundaryConstructible_pointStrat : IsBoundaryConstructible pointStrat.{u, v} := by
  rintro r s ⟨x, hx, -⟩ y -
  rwa [Subsingleton.elim y x]

namespace MeshTower

/-- **The top stratification of a bundle tower with singular limits is boundary-constructible**
over a boundary-constructible base (DD App. B, compare DD Obs 4.34). -/
theorem isBoundaryConstructible_topStrat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (T : MeshTower n σ) → T.IsBundleTower → T.HasSingularLimits →
    IsBoundaryConstructible σ → IsBoundaryConstructible T.topStrat
  | 0, _, _, _, _, _, _, _, hB => hB
  | _ + 1, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩, ⟨hL, hTL⟩, hB =>
    isBoundaryConstructible_topStrat T hT hTL (hF.isBoundaryConstructible hL hB)

end MeshTower

end FCT.Mesh

namespace FCT.Truss.LSTower

universe u u₁

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P]

/-- **A cell whose local brace carries a single label satisfies the cone criterion** (over a
subsingleton base): the local brace collapses onto its base, a unit tower with a single cell,
regular at every level. -/
theorem coneCrit_of_forall_le [Subsingleton B] (A : LSTower B n P) (x : A.top)
    (h : ∀ y, y ≤ x → A.label.obj y = A.label.obj x) : A.ConeCrit x := by
  set L := A.localBraceOver x _ rfl
  let K : PartOrd.of (Set.Iic (A.tower.proj x)) ⥤ P :=
    (OrderHom.const _ (A.label.obj x)).monotone.functor
  have hK : L.tower.proj.monotone.functor ⋙ K = L.label :=
    StratCoarsening.functor_ext fun s => (h s.1 s.2).symm
  rw [coneCrit_iff_of_isTop A x (isTop_collapse L K hK)]
  refine ⟨?_, fun y _ => Subsingleton.elim (α := Set.Iic _) _ _⟩
  convert isTransversal_one n using 1
  exact STower.dimSig_unit n _

end FCT.Truss.LSTower

namespace FCT.Mesh

namespace NMesh

open MeshTower

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
  [Fact (IsEntrAntisymm f)]

instance : Subsingleton (FPos pointStrat.{0, 0}) := ⟨MeshFamily.fpos_pointStrat_subsingleton⟩

/-- **Framed conical with a cube neighbourhood ⇒ combinatorially conical**, in the form: if `f` is
constant near the point `z` of an open mesh `M` refining `f`, then the stratified entrance path
truss `ETrs (M, f)` satisfies the cone criterion at the cell of `z` (MD arXiv:2208.13758,
Thm. 2.3.3, the case `k = n`).  Every cell of the local brace has the cell of `z` in its closure
(the top stratification is boundary-constructible), so it meets the neighbourhood and carries the
label of `z`. -/
theorem coneCrit_of_eventually_eq (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp)
    (hR : M.Refines Z f)
    (hc : ∀ᶠ w in 𝓝 (M.zHomeo hR.supp z), f w = f (M.zHomeo hR.supp z)) :
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit (cellOf M _ z) := by
  set hΦ := M.hasEntrBundlesOpen hO
  set A := M.strTruss hΦ hR
  have hB : IsBoundaryConstructible M.topStrat :=
    M.isBoundaryConstructible_topStrat hO.isBundleTower
      (hasSingularLimits_of_isOpenTower M hO) isBoundaryConstructible_pointStrat
  have hx : topIso M hΦ (cellOf M hΦ z) = FPos.of M.topStrat z := OrderIso.apply_symm_apply _ _
  refine A.coneCrit_of_forall_le _ fun y hy => ?_
  set t := topIso M hΦ y
  have hle : t ≤ FPos.of M.topStrat z := hx ▸ (topIso M hΦ).monotone hy
  have hz : z ∈ closure (M.topStrat ⁻¹' {t.1}) := subset_closure_of_entr hB hle rfl
  have hnb : M.zHomeo hR.supp ⁻¹' {w | f w = f (M.zHomeo hR.supp z)} ∈ 𝓝 z :=
    (M.zHomeo hR.supp).continuous.continuousAt.preimage_mem_nhds hc
  obtain ⟨p, hpf, hpt⟩ := mem_closure_iff_nhds.1 hz _ hnb
  apply Subtype.ext
  change (refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat t).1 =
    (refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat
      (topIso M hΦ (cellOf M hΦ z))).1
  rw [hx, refineMap_val t hpt, refineMap_of]
  exact hpf

/-- **Framed conical with a cube neighbourhood ⇒ combinatorially conical** (MD arXiv:2208.13758,
Thm. 2.3.3, "framed conical ⇒ combinatorially conical", for the framed neighbourhoods
`𝕀ⁿ × cone(∅)`): if a framed open embedding `U` of the open `n`-cube passes through `z` and `f`
is constant on its image, then `ETrs (M, f)` satisfies the cone criterion at the cell of `z`. -/
theorem coneCrit_of_framedCube (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp)
    (hR : M.Refines Z f) (U : FramedEmb Z) (hU : ∀ p q, f (U.φ _ p) = f (U.φ _ q))
    (p : openCube n) (hp : U.φ _ p = M.zHomeo hR.supp z) :
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit (cellOf M _ z) := by
  refine M.coneCrit_of_eventually_eq hO z hR ?_
  rw [← hp]
  filter_upwards [U.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p)]
  rintro _ ⟨q, rfl⟩
  exact hU q p

/-- **The same, as combinatorial conicality** (MD Defn. 2.2.9). -/
theorem isCombConicalAt_of_framedCube (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp)
    (hR : M.Refines Z f) (U : FramedEmb Z) (hU : ∀ p q, f (U.φ _ p) = f (U.φ _ q))
    (p : openCube n) (hp : U.φ _ p = M.zHomeo hR.supp z) :
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).IsCombConicalAt (cellOf M _ z) :=
  ((M.strTruss _ hR).isCombConicalAt_iff (Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen M hO _)) _).2
    (M.coneCrit_of_framedCube hO z hR U hU p hp)

end NMesh

end FCT.Mesh
