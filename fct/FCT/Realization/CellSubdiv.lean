module

public import FCT.Realization.TowerGlue
public import FCT.Realization.MeshSubdiv

/-!
# Framed subdivisions of cell complexes up to homotopy

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Term 4.135 and Cor 4.137,
for cell meshes of combinatorially flat framed regular cell complexes.

* `cellSubDiv Y X` (DD Term 4.135): the space of framed subdivisions of `X` by `Y`, the space of
  mesh coarsenings `cellMsh Y → cellMsh X`. By `isFramedSubdivInj_iff` (DD Cor 4.134, corrected)
  the top components of these mesh coarsenings, read on the cellular models, are exactly the
  framed subdivisions `CStr Y → CStr X` with levelwise injective cellwise maps of meshes.
* **`cellSubDivWeakEquiv`** (DD Cor 4.137 for cell meshes): `ETrs` from `cellSubDiv Y X` to the
  discrete set of coarsenings of the entrance path trusses of the cell meshes is a homotopy
  equivalence and a bijection on path components, and all higher homotopy groups vanish. This is
  `meshSubdivWeakEquiv` for the closed meshes `cellMsh Y`, `cellMsh X`.

**Narrowing.** The target of `ETrs` is the set of coarsenings of the entrance path trusses
`ETrs (cellMsh Y) → ETrs (cellMsh X)`, not of DD's trusses `𝔗 Y → 𝔗 X`; the two are isomorphic
(`etrsCMshIso`, DD Obs 4.108, with `cellTower`), but the transport of coarsenings along these
isomorphisms is not done here.
-/

@[expose] public section

noncomputable section

open FCT.Geometry

namespace FCT.Mesh

variable {n : ℕ}

/-- **The space of framed subdivisions** of `X` by `Y` (DD Term 4.135): the space of mesh
coarsenings `cellMsh Y → cellMsh X`. -/
abbrev cellSubDiv (Y X : FlFrCellComplex.{0} n) : Set (MeshTower.MapData (cellMsh Y) (cellMsh X)) :=
  NMesh.SubDiv (cellMsh Y) (cellMsh X)

/-- **Framed subdivisions of cell complexes are up to homotopy truss coarsenings** (DD Cor 4.137
for cell meshes). -/
theorem cellSubDivWeakEquiv (Y X : FlFrCellComplex.{0} n) :
    (∃ g : C(NMesh.CrsTrussHom (cellMsh Y) (cellMsh X) (isClosedTower_cellMsh Y)
        (isClosedTower_cellMsh X), cellSubDiv Y X),
      (g.comp (NMesh.etrsCrsMshMap _ _ (isClosedTower_cellMsh Y)
        (isClosedTower_cellMsh X))).Homotopic (ContinuousMap.id _) ∧
      ((NMesh.etrsCrsMshMap _ _ (isClosedTower_cellMsh Y) (isClosedTower_cellMsh X)).comp
        g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (cellSubDiv Y X) ≃
        NMesh.CrsTrussHom (cellMsh Y) (cellMsh X) (isClosedTower_cellMsh Y)
          (isClosedTower_cellMsh X),
      ∀ e, E (ZerothHomotopy.mk e) =
        NMesh.etrsCrsMshMap _ _ (isClosedTower_cellMsh Y) (isClosedTower_cellMsh X) e) ∧
    ∀ (N : Type) [Nonempty N] (e : cellSubDiv Y X),
      Subsingleton (HomotopyGroup N (cellSubDiv Y X) e) :=
  ⟨NMesh.etrsCrsMshMap_homotopyEquiv _ _ _ _, ⟨NMesh.zerothHomotopyCrsEquiv _ _ _ _, fun _ => rfl⟩,
    fun N _ e => NMesh.subsingleton_homotopyGroup_crs _ _ (isClosedTower_cellMsh Y)
      (isClosedTower_cellMsh X) N e⟩

end FCT.Mesh
