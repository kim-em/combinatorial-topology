module

public import FCT.ManifoldDiagram.BraceBridge
public import FCT.ManifoldDiagram.Basic

/-!
# Combinatorially conical cells are framed conical

MD arXiv:2208.13758, Thm. 2.3.3, direction "combinatorially conical ⇒ framed conical", at every
cell of an open mesh.

Let `M` be an open `n`-mesh refining a stratification `f` of its supports `Z`, and `x` the cell of
a point `z` in the stratified entrance path truss `A = ETrs (M, f)`.  Assume the cone criterion at
`x` (equivalently, `A` is combinatorially conical at `x`, `LSTower.isCombConicalAt_iff`).  The
normal form of the local brace of `x` is a cube times a cone (`LSTower.isCubeCone_iff`).

* Point-cone case (`k = n`): the base of an `n`-mesh is a point, so all cells of the brace carry
  the label of `x`; the stratification is constant on the shrunk-star supports
  (`NMesh.framedConicalAt_of_const`).
* Cone case: the normal form is `O𝕋ᵏ × U` for a stratified open cone `U`.  The entrance path truss
  of the shrunk-star submesh is the local brace (`NMesh.starMeshIso`, `MeshTower.braceIsoT`), whose
  normal form coarsening is a levelwise coarsening of truss towers onto `U` with `k` unit bundles
  underneath (`Tower.toSnoc_braceT`, `STower.toTower_shift`); `NMesh.framedConicalAt_of_hom_cone`
  gives framed conicality.

Framed conicality at `z` is framed conicality in the shrunk-star submesh
(`NMesh.framedConicalAt_starSupp_iff`).

* **`NMesh.exists_coneHom_of_coarsening`**: in the cone case, the coarsening of the entrance path
  truss of the shrunk star onto `O𝕋ᵏ × U` that reads off the restricted stratification.
* **`NMesh.framedConicalAt_of_coneCrit`**, **`NMesh.framedConicalAt_of_isCombConicalAt`**.
* **`NMesh.framedConicalAt_of_isCombMDiag`**: if `ETrs (M, f)` is a combinatorial manifold
  diagram, every point of the supports is framed conical.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory

namespace FCT.Mesh

namespace NMesh

open MeshTower MeshFamily Truss

variable {n : ℕ}

section Cells

variable (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp) [StarChoice M hO z] {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
  {I : Type*} {f : Z (Fin.last n) → I}

/-- **The cell of a point of the shrunk-star supports, in the local brace** of the cell of `z` in
the entrance path truss of `M`. -/
def braceCell (v : M.starSupp hO z (Fin.last n)) :
    Set.Iic (cellAt M (M.hasEntrBundlesOpen hO) z) :=
  _root_.cast (Tower.braceTopEq (ETrsGen M _) (cellAt M (M.hasEntrBundlesOpen hO) z) _ rfl)
    ((braceIsoT M (M.hasEntrBundlesOpen hO) z _ rfl (proj_cellAt M _ z).symm).topIso
      ((M.starMeshIso hO z (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))).topIso
        (cellOf (M.starMesh hO z) _ (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm v))))

lemma topIso_braceCell (v : M.starSupp hO z (Fin.last n)) :
    topIso M (M.hasEntrBundlesOpen hO) (M.braceCell hO z v).1 = (M.starCell hO z v).1 := by
  rw [topIso_braceIsoT M (M.hasEntrBundlesOpen hO) z _ rfl (proj_cellAt M _ z).symm _
    (M.braceCell hO z v) (cast_heq _ _).symm]
  have h := braceTopIso_starTowerIso M hO (hasSingularLimits_of_isOpenTower M hO)
    (M.hasEntrBundlesOpen hO) finite_range_pointStrat z (pointStarBase _) PUnit.unit rfl
    StarChoice.choice (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))
    (cellOf (M.starMesh hO z) _ (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm v))
  refine (congrArg Subtype.val h).trans ?_
  rw [starCell]
  congr 2
  exact OrderIso.apply_symm_apply _ _

lemma braceCell_starSuppPt :
    M.braceCell hO z (M.starSuppPt hO z) = ⟨cellAt M (M.hasEntrBundlesOpen hO) z, le_rfl⟩ := by
  apply Subtype.ext
  apply (topIso M (M.hasEntrBundlesOpen hO)).injective
  rw [topIso_braceCell, starCell_starSuppPt]
  exact (OrderIso.apply_symm_apply _ _).symm

variable [Fact (IsEntrAntisymm f)] (hR : M.Refines Z f)

/-- **The restricted stratification is the label of the brace cell.** -/
lemma starStrat_eq_label (v : M.starSupp hO z (Fin.last n)) :
    M.starStrat hO z hR v =
      ((M.strTruss (M.hasEntrBundlesOpen hO) hR).label.obj (M.braceCell hO z v).1).1 := by
  rw [starStrat_eq, strTruss_label_obj]
  change _ = (refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat
    (topIso M (M.hasEntrBundlesOpen hO) (M.braceCell hO z v).1)).1
  rw [topIso_braceCell]
  exact (refineMap_val _ (FPos.strat_rep _)).symm

end Cells

section Cone

variable {m k : ℕ} (M : NMesh (m + k + 1)) (hO : M.IsOpenTower) (z : M.TopSp) [StarChoice M hO z]
  {Z : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)} {I : Type*} {f : Z (Fin.last (m + k + 1)) → I}
  [Fact (IsEntrAntisymm f)] (hR : M.Refines Z f)

/-- **The coarsening of the shrunk star onto `O𝕋ᵏ × cone`** (MD arXiv:2208.13758, Thm. 2.3.3,
"combinatorially conical ⇒ framed conical", the combinatorial half).  If the normal form of the
local brace of the cell of `z` coarsens onto the `k`-fold shift of a stratified open cone `U` with
top cell `u`, then the entrance path truss of the shrunk-star submesh has an endpoint-preserving
coarsening `D` onto `O𝕋ᵏ × U` (rebased to the point), reading the restricted stratification off
the labels of `U`, and sending the cell of `z` to the label of `u`. -/
theorem exists_coneHom_of_coarsening
    {U : LSTower (PartOrd.of (Set.Iic ((M.strTruss (M.hasEntrBundlesOpen hO) hR).tower.proj
      (cellAt M (M.hasEntrBundlesOpen hO) z)))) (m + 1) (FPos f)} {u : U.top} (hu : IsTop u)
    (c₁ : LSTower.Coarsening ((M.strTruss (M.hasEntrBundlesOpen hO) hR).localBraceOver
      (cellAt M (M.hasEntrBundlesOpen hO) z) _ rfl) (U.shift k)) :
    ∃ (γ : PartOrd.of (FPos pointStrat.{0, 0}) ≃o PartOrd.of (Set.Iic
        ((M.strTruss (M.hasEntrBundlesOpen hO) hR).tower.proj (cellAt M (M.hasEntrBundlesOpen hO) z))))
      (D : (ETrsGen (M.starMesh hO z) (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))).Hom
        ((coneTower γ U).unitsCons k) OrderHom.id),
      D.IsCoarsening ∧ D.IsEndPres ∧
      (∀ v v', M.starStrat hO z hR v = M.starStrat hO z hR v' ↔
        coneLabIter k (D.top (cellOf (M.starMesh hO z) _
          (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm v))) =
        coneLabIter k (D.top (cellOf (M.starMesh hO z) _
          (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm v')))) ∧
      coneLabIter k (D.top (cellOf (M.starMesh hO z) _
        (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm (M.starSuppPt hO z)))) =
        U.label.obj u := by
  let hΦ := M.hasEntrBundlesOpen hO
  let A := M.strTruss hΦ hR
  let x := cellAt M hΦ z
  let L := A.localBraceOver x _ rfl
  have hA : A.tower.IsFibOpen := Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen M hO hΦ)
  have hL : L.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have hc₁ : c₁.IsEP := c₁.isEP_of_isFibOpen hL
  obtain ⟨f₁, hf₁, hf₁e⟩ := STower.exists_isEPCoarsening_of_sigma
    (Tower.toSnoc_braceT (ETrsGen M hΦ) x _ rfl) (by exact hc₁)
  obtain ⟨d₀, hd₀c, hd₀e, hd₀t⟩ :=
    Tower.exists_hom_of_isEPCoarsening _ (U.shift k).tower f₁ hf₁
  obtain ⟨d₁, hd₁c, hd₁e, hd₁t⟩ :=
    Tower.Hom.exists_of_eq (STower.toTower_shift U.tower k) d₀ hd₀c hd₀e
  let N := M.starMesh hO z
  have hON : N.IsOpenTower := M.isOpenTower_starMesh hO z
  let hN := N.hasEntrBundlesOpen hON
  let I₁ := M.starMeshIso hO z hN
  let I₂ := braceIsoT M hΦ z _ rfl (proj_cellAt M hΦ z).symm
  let J := I₁.trans I₂
  let γ : PartOrd.of (FPos pointStrat.{0, 0}) ≃o PartOrd.of (Set.Iic (A.tower.proj x)) :=
    (pointStarBase _).α.trans (iicCongr (proj_cellAt M hΦ z).symm)
  let I₃ := Tower.Iso.unitsCons (Tower.reBaseIso U.tower.toTower γ).symm k
  have e₀ : (γ.symm.toHom'.comp (OrderHom.id.comp γ.toHom') :
      PartOrd.of (FPos pointStrat.{0, 0}) →o PartOrd.of (FPos pointStrat.{0, 0})) =
      OrderHom.id := OrderHom.ext _ _ (funext fun _ => fpos_pointStrat_subsingleton _ _)
  let D : (ETrsGen N hN).Hom ((coneTower γ U).unitsCons k) OrderHom.id :=
    (J.toHom.comp (d₁.comp I₃.toHom)).cast e₀
  have hDc : D.IsCoarsening := Tower.Hom.isCoarsening_cast _
    (Tower.Hom.IsCoarsening.comp (Tower.Iso.isCoarsening_toHom J)
      (Tower.Hom.IsCoarsening.comp hd₁c (Tower.Iso.isCoarsening_toHom I₃)))
  have hDe : D.IsEndPres := Tower.Hom.isEndPres_cast _
    (Tower.Hom.IsEndPres.comp (Tower.Iso.isCoarsening_toHom J) (Tower.Iso.isEndPres_toHom J)
      (Tower.Hom.IsEndPres.comp hd₁c hd₁e (Tower.Iso.isEndPres_toHom I₃)))
  -- the rebasing isomorphism is the identity on tops
  have hre : ∀ w, HEq ((Tower.reBaseIso U.tower.toTower γ).symm.topIso w) w := fun w => by
    rw [Tower.Iso.topIso_symm]
    have := Tower.heq_topIso_reBaseIso U.tower.toTower γ
      ((Tower.reBaseIso U.tower.toTower γ).topIso.symm w)
    rw [OrderIso.apply_symm_apply] at this
    exact this.symm
  have hD : ∀ e, D.top e = I₃.topIso (d₁.top (J.topIso e)) := fun e =>
    (Tower.Hom.top_cast _ e₀ e).trans <| (Tower.Hom.top_comp_apply _ _ e).trans <|
      (Tower.Hom.top_comp_apply d₁ I₃.toHom _).trans <| (Tower.Iso.top_toHom I₃ _).trans
        (congrArg I₃.topIso (congrArg d₁.top (Tower.Iso.top_toHom J e)))
  -- the labels read through `D` are the labels of the brace cells
  have hlab : ∀ v, coneLabIter k (D.top (cellOf N hN ((N.zHomeo (M.starSupp_mem hO z)).symm v)))
      = L.label.obj (M.braceCell hO z v) := by
    intro v
    refine Eq.trans (b := U.label.obj (c₁.toFun (M.braceCell hO z v))) ?_
      (LSTower.label_obj_eq c₁ (M.braceCell hO z v))
    unfold coneLabIter coneLab
    refine congrArg U.label.obj (eq_of_heq ?_)
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    refine (heq_of_eq (hD _)).trans ?_
    refine (cast_heq _ _).symm.trans ((heq_of_eq (Tower.Iso.topIso_unitsCons _ k _)).trans
      ((hre _).trans ((cast_heq _ _).trans ((hd₁t _).trans ((hd₀t _).trans
        (heq_of_eq (hf₁e _ _ ?_)))))))
    rw [Tower.Iso.topIso_trans]
    exact (cast_heq _ _).symm
  have hg : ∀ v v', M.starStrat hO z hR v = M.starStrat hO z hR v' ↔
      coneLabIter k (D.top (cellOf N hN ((N.zHomeo (M.starSupp_mem hO z)).symm v))) =
        coneLabIter k (D.top (cellOf N hN ((N.zHomeo (M.starSupp_mem hO z)).symm v'))) := by
    intro v v'
    rw [hlab, hlab, starStrat_eq_label, starStrat_eq_label]
    exact Subtype.ext_iff.symm
  have hu₁ : c₁.toFun (A.apex x) = u :=
    le_antisymm (hu _) (c₁.isTop_map (t := A.apex x) (fun e => e.2) u)
  refine ⟨γ, D, hDc, hDe, hg, ?_⟩
  rw [hlab, braceCell_starSuppPt, ← hu₁]
  exact (LSTower.label_obj_eq c₁ _).symm

end Cone

section Cells

variable (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp) [StarChoice M hO z] {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
  {I : Type*} {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)] (hR : M.Refines Z f)

/-- **Combinatorially conical cells are framed conical** (MD arXiv:2208.13758, Thm. 2.3.3,
"combinatorially conical ⇒ framed conical").  Let `M` be an open `n`-mesh refining `f`.  If the
stratified entrance path truss `ETrs (M, f)` satisfies the cone criterion at the cell of `z`, then
`f` is framed conical at `z`. -/
theorem framedConicalAt_of_coneCrit
    (h : (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit (cellOf M _ z)) :
    FramedConicalAt Z f (M.zHomeo hR.supp z) := by
  set hΦ := M.hasEntrBundlesOpen hO
  set A := M.strTruss hΦ hR
  set x := cellAt M hΦ z
  set L := A.localBraceOver x _ rfl
  set R := L.nf
  have hA : A.tower.IsFibOpen := Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen M hO hΦ)
  have hL : L.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have hRO : R.tgt.tower.IsFibOpen := R.map.isCoarsening.isFibOpen hL
  have htop : IsTop (R.map.toFun (A.apex x)) := R.map.isTop_map (t := A.apex x) fun e => e.2
  have hcube := (R.tgt.isCubeCone_iff (LSTower.isNormal_tgt_of_isTop (LSTower.isTop_nf _)) hRO htop).2
    ⟨h.1, h.2⟩
  rw [← M.framedConicalAt_starSupp_iff hO z hR]
  rcases hcube with ⟨K, -, c, -⟩ | ⟨m, k, hmk, U, ⟨-, u, hu, hu0, huo⟩, c, -⟩
  · -- the point cone: the base is a point, so every cell of the brace has the label of `x`
    have hconst : ∀ e : L.top, L.label.obj e = L.label.obj (A.apex x) := by
      intro e
      rw [← LSTower.label_obj_eq (R.map.comp c) e, ← LSTower.label_obj_eq (R.map.comp c) (A.apex x)]
      congr 1
      exact Subtype.ext (fpos_pointStrat_subsingleton _ _)
    refine framedConicalAt_of_const (M.projClosed_starSupp hO z)
      (isOpen_supp_last _ (M.isOpenTower_starMesh hO z) (M.starSupp_mem hO z))
      (fun v v' => ?_) _
    rw [starStrat_eq_label, starStrat_eq_label]
    exact congrArg Subtype.val ((hconst _).trans (hconst _).symm)
  · subst hmk
    obtain ⟨γ, D, hDc, hDe, hg, hv⟩ := M.exists_coneHom_of_coarsening hO z hR hu (R.map.comp c)
    exact framedConicalAt_of_hom_cone (β := γ) (U := U) u hu0 huo k _ (M.isOpenTower_starMesh hO z)
      (M.starSupp_mem hO z) _ D hDc hDe hg _ hv

/-- **Combinatorially conical cells are framed conical** (MD arXiv:2208.13758, Thm. 2.3.3). -/
theorem framedConicalAt_of_isCombConicalAt
    (h : (M.strTruss (M.hasEntrBundlesOpen hO) hR).IsCombConicalAt (cellOf M _ z)) :
    FramedConicalAt Z f (M.zHomeo hR.supp z) :=
  M.framedConicalAt_of_coneCrit hO z hR (((M.strTruss _ hR).isCombConicalAt_iff
    (Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen M hO _)) _).1 h)

end Cells

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
  [Fact (IsEntrAntisymm f)]

/-- **Combinatorial manifold diagrams are framed conical** (MD arXiv:2208.13758, Thm. 2.3.3,
"combinatorially conical ⇒ framed conical").  If the stratified entrance path truss of an open
`n`-mesh `M` refining `f` is a combinatorial manifold diagram, then `f` is framed conical at every
point of its supports. -/
theorem framedConicalAt_of_isCombMDiag (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (h : (M.strTruss (M.hasEntrBundlesOpen hO) hR).IsCombMDiag) (w : Z (Fin.last n)) :
    FramedConicalAt Z f w := by
  rw [← (M.zHomeo hR.supp).apply_symm_apply w]
  exact M.framedConicalAt_of_isCombConicalAt hO _ hR (h.2.2.2 _)

end NMesh

end FCT.Mesh

