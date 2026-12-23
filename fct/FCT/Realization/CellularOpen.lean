module

public import FCT.Mesh.MixedReal
public import FCT.Realization.EssInjOpenTower

/-!
# Open meshes are cellular

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Obs 4.1.75 for open `n`-meshes
with singular limits: every stage is cellular. Such a mesh is isomorphic to the mesh realization of
its fundamental truss, rebased to the point (`FCT.Mesh.exists_iso_CMshGen_open`, essential
injectivity), and mesh realizations are cellular at every stage
(`FCT.Mesh.forall_isCellular_CMshGen`).

The induction behind `exists_iso_CMshGen_open` needs the target truss to be open (the cells of the
next partial cellular model form a lower set only when the truss fibres are open), so this does not
yet give Obs 4.1.75 for meshes of mixed end types when `n ≥ 2`.

* **`FCT.Mesh.NMesh.forall_isCellular_of_isOpenTower`**.
-/

@[expose] public section

namespace FCT.Mesh.NMesh

open FCT.Truss

/-- **Open meshes are cellular** (DD Obs 4.1.75, open `n`-meshes with singular limits). -/
theorem forall_isCellular_of_isOpenTower {n : ℕ} (M : NMesh n) (hM : M.IsOpenTower)
    (hL : M.HasSingularLimits) : M.Forall IsCellular := by
  have hB := MeshTower.isBundleTower_of_isOpenTower hM
  set U := (ETrsGen M (MeshTower.hasFund_of_isOpenTower hM hL)).reBase
    (B' := PartOrd.of PUnit.{1}) pointModel.{0, 0, 0}.fposIso.symm
  have hU : U.IsOpen := Tower.isOpen_reBase _ _ (isOpen_ETrsGen M hM _)
  have e : ∀ {α β : FPos pointStrat.{0, 0} ≃o PUnit.{1}}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  obtain ⟨a, a', ha, ha', -⟩ := exists_iso_CMshGen_open M hB hL U hU
    ((Tower.reBaseIso _ _).symm.cast e)
  exact forall_isCellular_of_isomorphic_CMshGen ⟨a, a', ha, ha'⟩

end FCT.Mesh.NMesh
