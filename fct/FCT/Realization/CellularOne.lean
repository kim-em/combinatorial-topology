module

public import FCT.Mesh.MixedReal
public import FCT.Realization.BundleIsoMixed

/-!
# 1-meshes are regular cell stratifications

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Obs 4.52 and Rmk 4.53 at `n = 1`:
every stage of every 1-mesh (a 1-mesh bundle over the point, any end types) is a regular cell
stratification (`IsCellular`).  Every 1-mesh is
isomorphic to the classifying mesh of a general 1-truss (`FCT.Mesh.exists_isomorphic_CMshGen_one`,
conservativity at `n = 1`), and classifying meshes are cellular at every stage
(`FCT.Mesh.forall_isCellular_CMshGen`).  No hypothesis on singular limits is needed: they hold
automatically over the point.

* **`FCT.Mesh.NMesh.forall_isCellular_one`**.
-/

@[expose] public section

namespace FCT.Mesh.NMesh

/-- **1-meshes are regular cell stratifications** (DD Obs 4.52 and Rmk 4.53, `n = 1`). -/
theorem forall_isCellular_one (M : NMesh 1) (hM : M.IsBundleTower) : M.Forall IsCellular :=
  forall_isCellular_of_forall_isomorphic exists_isomorphic_CMshGen_one M hM

end FCT.Mesh.NMesh
