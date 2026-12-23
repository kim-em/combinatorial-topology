module

public import FCT.Mesh.MixedReal
public import FCT.Realization.ConservativityOpenTower

/-!
# Open meshes, and meshes with monotone open ends, are regular cell stratifications

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Obs 4.52 for open `n`-meshes
with singular limits: every stage is a regular cell stratification (`IsCellular`). Such a mesh is
isomorphic to the classifying mesh of its entrance path truss, rebased to the point
(`FCT.Mesh.exists_iso_CMshGen_open`, conservativity), and classifying meshes are regular cell at
every stage (`FCT.Mesh.forall_isCellular_CMshGen`).

The same argument applies to every mesh with singular limits whose entrance path truss has monotone
regular ends below the top (`FCT.Mesh.exists_iso_CMshGen_of_regEndsMono`), in particular to every
`n`-mesh with `n ≤ 2`, of any end types (compare DD arXiv:2112.14700, Rmk 4.53).

* **`FCT.Mesh.NMesh.forall_isCellular_of_isOpenTower`**.
* **`FCT.Mesh.NMesh.forall_isCellular_of_regEndsMono`**, `forall_isCellular_of_meshRegEndsMono`,
  **`forall_isCellular_of_le_two`**.
-/

@[expose] public section

namespace FCT.Mesh.NMesh

open FCT.Truss

/-- **Open meshes are regular cell stratifications** (DD Obs 4.52, open `n`-meshes with singular
limits). -/
theorem forall_isCellular_of_isOpenTower {n : ℕ} (M : NMesh n) (hM : M.IsOpenTower)
    (hL : M.HasSingularLimits) : M.Forall IsCellular := by
  have hB := MeshTower.isBundleTower_of_isOpenTower hM
  set U := (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).reBase
    (B' := PartOrd.of PUnit.{1}) pointModel.{0, 0, 0}.fposIso.symm
  have hU : U.IsOpen := Tower.isOpen_reBase _ _ (isOpen_ETrsGen M hM _)
  have e : ∀ {α β : FPos pointStrat.{0, 0} ≃o PUnit.{1}}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  obtain ⟨a, a', ha, ha', -⟩ := exists_iso_CMshGen_open M hB hL U hU
    ((Tower.reBaseIso _ _).symm.cast e)
  exact forall_isCellular_of_isomorphic_CMshGen ⟨a, a', ha, ha'⟩

/-- **Meshes with monotone open ends are regular cell**: every stage of an `n`-mesh with singular
limits whose entrance path truss has monotone regular ends below the top is regular cell (compare
DD arXiv:2112.14700, Rmk 4.53). -/
theorem forall_isCellular_of_regEndsMono {n : ℕ} (M : NMesh n) (hM : M.IsBundleTower)
    (hL : M.HasSingularLimits)
    (hE : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono) :
    M.Forall IsCellular :=
  forall_isCellular_of_isomorphic_CMshGen (isomorphic_CMshGen_etrsPoint M hM hL hE)

/-- **Mesh towers with monotone open ends are regular cell**, stated on the mesh. -/
theorem forall_isCellular_of_meshRegEndsMono {n : ℕ} (M : NMesh n) (hM : M.IsBundleTower)
    (hL : M.HasSingularLimits) (hE : M.RegEndsMono) : M.Forall IsCellular :=
  forall_isCellular_of_regEndsMono M hM hL (regEndsMono_ETrsGen M hE _)

/-- **`n`-meshes with singular limits are regular cell for `n ≤ 2`**, of any end types. -/
theorem forall_isCellular_of_le_two {n : ℕ} (hn : n ≤ 2) (M : NMesh n) (hM : M.IsBundleTower)
    (hL : M.HasSingularLimits) : M.Forall IsCellular :=
  forall_isCellular_of_regEndsMono M hM hL (Tower.regEndsMono_of_le_two _ hn)

end FCT.Mesh.NMesh
