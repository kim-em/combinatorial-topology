module

public import FCT.ManifoldDiagram.ClosedStarTower
public import FCT.ManifoldDiagram.CornerRebase

/-!
# Star meshes of closed meshes (MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2, Thm. 2.3.8)

The shrunk-star submesh of a closed `n`-mesh at a point `z` (`NMesh.cstarMesh`, the closed
shrunk-star tower `MeshTower.cstarTower` over the point) is a star mesh in the sense of
`NMesh.HasStarMesh`.  This discharges the hypothesis of
`IsClosedNormalizedOf.compactFramedConicalAt_of_hasStarMesh`, so compact combinatorial manifold
diagrams are compact framed conical (MD Thm. 2.3.8, "compact combinatorially conical ⇒ compact
framed conical") with no added hypothesis.

* `NMesh.cstarMesh`, `cstarMeshIso` (its entrance path truss is the local brace of the cell of
  `z`), `cstarIncl`, `cstarPoint`, `cstarSupp` and **`isOpen_cstarSupp`** (open in the supports of
  `M`), `cstarSuppPt`, `cstarCell`, `cbraceCell` and `topIso_cbraceCell`.
* **`NMesh.hasStarMesh_of_isClosedTower`**: closed meshes have star meshes at every point.
* **`IsClosedNormalizedOf.compactFramedConicalAt`**: if a closed normalized truss of `(Z, f)` is a
  compact combinatorial manifold diagram, then `f` is compact framed conical at every point.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped Set.Notation

namespace FCT.Mesh

namespace NMesh

open MeshTower MeshFamily Truss

variable {n : ℕ}

section CStar

variable (M : NMesh n) (hC : M.IsClosedTower) (hM : M.HasEntrBundles) (z : M.TopSp)

/-- **The shrunk-star submesh through `z`** of a closed `n`-mesh: the shrunk open star of the cell
of `z`, level by level (`MeshTower.cstarTower`), with the default shrinking data. -/
def cstarMesh : NMesh n :=
  M.cstarTower hC hM finite_range_pointStrat z (pointStarBase _) PUnit.unit rfl
    (cdefaultChoice M hC hM finite_range_pointStrat z)

theorem isBundleTower_cstarMesh :
    (M.cstarMesh hC hM z).IsBundleTower ∧ (M.cstarMesh hC hM z).HasSingularLimits ∧
      (M.cstarMesh hC hM z).HasEntrBundles ∧ (M.cstarMesh hC hM z).RegEndsMono :=
  isBundleTower_cstarTower M hC hM _ z _ _ _ _

/-- **`ETrsGen` of the closed shrunk-star submesh is the local brace** of `ETrsGen M` at the cell
of `z`. -/
def cstarMeshIso (hN : (M.cstarMesh hC hM z).HasEntrBundles) :
    Truss.Tower.Iso (ETrsGen (M.cstarMesh hC hM z) hN) (braceAt M hM z) (pointStarBase _).α :=
  cstarTowerIso M hC hM _ z _ _ _ _ hN

/-- The top inclusion of the closed shrunk-star submesh, an open embedding. -/
def cstarIncl : StarBase M.topStrat (FPos.of M.topStrat z) (M.cstarMesh hC hM z).topStrat :=
  cstarTopBase M hC hM _ z _ _ _ _

/-- The point of the closed shrunk-star submesh over `z`. -/
def cstarPoint : (M.cstarMesh hC hM z).TopSp := cstarPt M hC hM _ z _ _ _ _

lemma cstarIncl_cstarPoint : (M.cstarIncl hC hM z).ι (M.cstarPoint hC hM z) = z :=
  cstarTopBase_cstarPt M hC hM _ z _ _ _ _

lemma topFlat_cstarIncl (w : (M.cstarMesh hC hM z).TopSp) :
    (M.topFlat ((M.cstarIncl hC hM z).ι w)).1.2 = ((M.cstarMesh hC hM z).topFlat w).1.2 :=
  congrArg Prod.snd (topFlat_cstarTop M hC hM _ z _ _ _ _ w)

/-- **The supports of the closed shrunk-star submesh**: its flattened stages. -/
def cstarSupp : ∀ k : Fin (n + 1), Set (Fin k → ℝ) :=
  fun k => {v | (M.cstarMesh hC hM z).Mem k (PUnit.unit, v)}

lemma cstarSupp_mem (k : Fin (n + 1)) (v : Fin k → ℝ) :
    (M.cstarMesh hC hM z).Mem k (PUnit.unit, v) ↔ v ∈ M.cstarSupp hC hM z k := Iff.rfl

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

lemma cstarSupp_subset (hR : M.Refines Z f) (k : Fin (n + 1)) : M.cstarSupp hC hM z k ⊆ Z k :=
  fun v hv => (hR.supp k v).1 (mem_cstarTower M hC hM _ z _ _ _ _ k PUnit.unit v hv)

/-- The point `z` in the supports of the closed shrunk-star submesh. -/
def cstarSuppPt : M.cstarSupp hC hM z (Fin.last n) :=
  ⟨((M.cstarMesh hC hM z).topFlat (M.cstarPoint hC hM z)).1.2,
    ((M.cstarMesh hC hM z).topFlat (M.cstarPoint hC hM z)).2⟩

lemma inclusion_cstarSuppPt (hR : M.Refines Z f) :
    inclusion (M.cstarSupp_subset hC hM z hR _) (M.cstarSuppPt hC hM z) = M.zHomeo hR.supp z := by
  apply Subtype.ext
  change ((M.cstarMesh hC hM z).topFlat (M.cstarPoint hC hM z)).1.2 = (M.topFlat z).1.2
  rw [← topFlat_cstarIncl, cstarIncl_cstarPoint]

/-- **The supports of the closed shrunk-star submesh are open in the supports of `M`.** -/
theorem isOpen_cstarSupp (hR : M.Refines Z f) :
    IsOpen (Z (Fin.last n) ↓∩ M.cstarSupp hC hM z (Fin.last n)) := by
  have e : Z (Fin.last n) ↓∩ M.cstarSupp hC hM z (Fin.last n) =
      (M.zHomeo hR.supp).symm ⁻¹' range (M.cstarIncl hC hM z).ι := by
    ext v
    simp only [mem_preimage, mem_range]
    constructor
    · intro hv
      refine ⟨((M.cstarMesh hC hM z).topFlat).symm ⟨(PUnit.unit, v.1), hv⟩, ?_⟩
      rw [Homeomorph.eq_symm_apply]
      apply Subtype.ext
      change (M.topFlat _).1.2 = v.1
      rw [topFlat_cstarIncl, Homeomorph.apply_symm_apply]
    · rintro ⟨w, hw⟩
      rw [Homeomorph.eq_symm_apply] at hw
      have hv : v.1 = ((M.cstarMesh hC hM z).topFlat w).1.2 := by
        rw [← hw, ← topFlat_cstarIncl]
        rfl
      change (M.cstarMesh hC hM z).Mem n (PUnit.unit, v.1)
      rw [hv]
      exact ((M.cstarMesh hC hM z).topFlat w).2
  rw [e]
  exact (M.cstarIncl hC hM z).isOpenEmbedding.isOpen_range.preimage
    (M.zHomeo hR.supp).symm.continuous

/-- The cell of a point of the closed shrunk-star supports, as a cell of `M` below the cell of
`z`. -/
def cstarCell (v : M.cstarSupp hC hM z (Fin.last n)) : Set.Iic (FPos.of M.topStrat z) :=
  (M.cstarIncl hC hM z).α (FPos.of (M.cstarMesh hC hM z).topStrat
    (((M.cstarMesh hC hM z).zHomeo (M.cstarSupp_mem hC hM z)).symm v))

lemma inclusion_cstarSupp (hR : M.Refines Z f) (v : M.cstarSupp hC hM z (Fin.last n)) :
    inclusion (M.cstarSupp_subset hC hM z hR _) v = M.zHomeo hR.supp ((M.cstarIncl hC hM z).ι
      (((M.cstarMesh hC hM z).zHomeo (M.cstarSupp_mem hC hM z)).symm v)) := by
  apply Subtype.ext
  change v.1 = (M.topFlat _).1.2
  rw [topFlat_cstarIncl, topFlat_zHomeo_symm]

/-- **The cell of a point of the closed shrunk-star supports, in the local brace** of the cell of
`z` in the entrance path truss of `M`. -/
def cbraceCell (hN : (M.cstarMesh hC hM z).HasEntrBundles)
    (v : M.cstarSupp hC hM z (Fin.last n)) : Set.Iic (cellAt M hM z) :=
  _root_.cast (Tower.braceTopEq (ETrsGen M _) (cellAt M hM z) _ rfl)
    ((braceIsoT M hM z _ rfl (proj_cellAt M _ z).symm).topIso
      ((M.cstarMeshIso hC hM z hN).topIso
        (cellOf (M.cstarMesh hC hM z) hN
          (((M.cstarMesh hC hM z).zHomeo (M.cstarSupp_mem hC hM z)).symm v))))

lemma topIso_cbraceCell (hN : (M.cstarMesh hC hM z).HasEntrBundles)
    (v : M.cstarSupp hC hM z (Fin.last n)) :
    topIso M hM (M.cbraceCell hC hM z hN v).1 = (M.cstarCell hC hM z v).1 := by
  rw [topIso_braceIsoT M hM z _ rfl (proj_cellAt M _ z).symm _
    (M.cbraceCell hC hM z hN v) (cast_heq _ _).symm]
  have h := braceTopIso_cstarTowerIso M hC hM finite_range_pointStrat z (pointStarBase _)
    PUnit.unit rfl (cdefaultChoice M hC hM finite_range_pointStrat z) hN
    (cellOf (M.cstarMesh hC hM z) hN
      (((M.cstarMesh hC hM z).zHomeo (M.cstarSupp_mem hC hM z)).symm v))
  refine (congrArg Subtype.val h).trans ?_
  rw [cstarCell]
  congr 2
  exact OrderIso.apply_symm_apply _ _

end CStar

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

/-- **Closed meshes have star meshes at every point** (MD arXiv:2208.13758, Lemma 2.3.1,
Obs. 2.3.2, in the compact case): the closed shrunk-star submesh `cstarMesh`, with `cstarMeshIso`
and `braceIsoT`. -/
theorem hasStarMesh_of_isClosedTower (M : NMesh n) (hM : M.HasEntrBundles) (hC : M.IsClosedTower)
    (hR : M.Refines Z f) (w : Z (Fin.last n)) : M.HasStarMesh hM hR.supp w := by
  set z := (M.zHomeo hR.supp).symm w
  obtain ⟨hB, -, hN, hRE⟩ := M.isBundleTower_cstarMesh hC hM z
  refine ⟨M.cstarSupp hC hM z, M.cstarSupp_subset hC hM z hR, M.isOpen_cstarSupp hC hM z hR,
    M.cstarMesh hC hM z, hB, hRE, hN, M.cstarSupp_mem hC hM z, _, rfl, _,
    (M.cstarMeshIso hC hM z hN).trans (braceIsoT M hM z _ rfl (proj_cellAt M _ z).symm),
    fun v => ?_, M.cstarSuppPt hC hM z, ?_⟩
  · have h₁ : (PartOrd.orderHomOfEq (Tower.braceTopEq' _ _ _ rfl)
        (((M.cstarMeshIso hC hM z hN).trans (braceIsoT M hM z _ rfl
          (proj_cellAt M _ z).symm)).topIso (cellOf (M.cstarMesh hC hM z) hN
            (((M.cstarMesh hC hM z).zHomeo (M.cstarSupp_mem hC hM z)).symm v)))) =
          M.cbraceCell hC hM z hN v := by
      rw [Tower.Iso.topIso_trans, PartOrd.orderHomOfEq_apply]
      rfl
    refine (congrArg Subtype.val h₁).trans ?_
    apply (topIso M hM).injective
    rw [topIso_cbraceCell]
    unfold cellOf
    rw [OrderIso.apply_symm_apply, M.inclusion_cstarSupp hC hM z hR, Homeomorph.symm_apply_apply,
      StarBase.fpos_of]
    rfl
  · rw [M.inclusion_cstarSuppPt hC hM z hR]
    exact (M.zHomeo hR.supp).apply_symm_apply w

variable [Fact (IsEntrAntisymm f)]

/-- **Compact combinatorial manifold diagrams are compact framed conical** (MD arXiv:2208.13758,
Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical").  If a closed normalized
truss `N` of `(Z, f)` is a compact combinatorial manifold diagram, then `f` is compact framed
conical at every point.  The star meshes required by
`IsClosedNormalizedOf.compactFramedConicalAt_of_hasStarMesh` are the closed shrunk-star submeshes
(`hasStarMesh_of_isClosedTower`). -/
theorem IsClosedNormalizedOf.compactFramedConicalAt
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsClosedNormalizedOf Z f N)
    (hCD : N.IsCompactCombMDiag) (w : Z (Fin.last n)) : CompactFramedConicalAt Z f w :=
  hN.compactFramedConicalAt_of_hasStarMesh
    (fun M hM hR _ hC w => M.hasStarMesh_of_isClosedTower hM hC hR w) hCD w

end NMesh

end FCT.Mesh
