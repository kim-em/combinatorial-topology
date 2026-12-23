module

public import FCT.Mesh.MixedReal
public import FCT.Realization.BundleIsoMixed

/-!
# 1-meshes are cellular

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Obs 4.1.75 at `n = 1`: every stage
of every 1-mesh (a 1-mesh bundle over the point, any end types) is cellular.  Every 1-mesh is
isomorphic to the mesh realization of a general 1-truss (`FCT.Mesh.exists_isomorphic_CMshGen_one`,
essential injectivity at `n = 1`), and mesh realizations are cellular at every stage
(`FCT.Mesh.forall_isCellular_CMshGen`).  No hypothesis on singular limits is needed: they hold
automatically over the point.

* **`FCT.Mesh.NMesh.forall_isCellular_one`**.
-/

@[expose] public section

namespace FCT.Mesh.NMesh

/-- **1-meshes are cellular** (DD Obs 4.1.75, `n = 1`). -/
theorem forall_isCellular_one (M : NMesh 1) (hM : M.IsBundleTower) : M.Forall IsCellular :=
  forall_isCellular_of_forall_isomorphic exists_isomorphic_CMshGen_one M hM

end FCT.Mesh.NMesh
