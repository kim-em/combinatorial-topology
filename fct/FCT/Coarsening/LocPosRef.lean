module

public import FCT.Coarsening.LocFibPt

/-!
# Positions refining the coarsest mesh, from a piecewise linear refining mesh

Towards the flat framed Hauptvermutung for locally closed supports
(`NMesh.FlatFramedHauptvermutungLocClosedNE`; Dorn–Douglas, *Framed combinatorial topology*,
arXiv:2112.14700, Cor 5.6, Def 5.26, Thm 5.27): the hypothesis `PLTower.SecTowerOC.PosRefines` of
the partner construction (FCT/Coarsening/LocFibPt.lean), for the coarsest refining mesh, reduced
to the existence of one refining mesh whose top strata are piecewise linear.

The compact proof gets "positions refine the coarsest refining mesh" from the positions being the
strata of a refining mesh.  For open fibre ends this fails for towers built from triangulations
(a section can run into an open end over a point in the closure of a stratum of positions).  Here
the tower is built instead from a triangulation of the strata of the refining mesh itself: then
positions determine its top strata by construction, and by `PosRefines.of_top` its strata at
every stage.

* **`IsPLStrat.of_ker_le`**: a stratification coarser than a piecewise linear one is piecewise
  linear (the same complex works).
* **`PLTower.SecTowerOC.exists_posRefines`**: a refining mesh `m` whose top strata form a
  piecewise linear stratification carries a section tower with open or closed fibre ends, with
  sections in the same order and the same fibre end types over points of the same position,
  positions determining the labels, and positions refining `m`.
* **`PLTower.SecTowerOC.exists_posRefines_coarsest`**: the same for the coarsest refining mesh, as
  soon as some refining mesh has piecewise linear top strata.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter

namespace FCT.Mesh

/-- **Coarser stratifications of a piecewise linear stratification are piecewise linear**: if
points in one stratum of `g` lie in one stratum of `f`, and `g` is piecewise linear, so is `f`,
with the same complex. -/
theorem IsPLStrat.of_ker_le {n : ℕ} {Z : Set (Fin n → ℝ)} {I J : Type*} {g : Z → J} {f : Z → I}
    (hg : IsPLStrat g) (h : Setoid.ker g ≤ Setoid.ker f) : IsPLStrat f := by
  obtain ⟨K, hK, hKg⟩ := hg
  refine ⟨K, hK, fun z ↦ ?_⟩
  obtain ⟨s, hs, hzs, hv⟩ := hKg z
  refine ⟨s, hs, hzs, fun v hv' ↦ ?_⟩
  obtain ⟨hvZ, hgv⟩ := hv v hv'
  exact ⟨hvZ, h hgv⟩

namespace PLTower.SecTowerOC

open PLSecMesh PLMatch NMesh MeshTower

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Positions refining a refining mesh with piecewise linear strata**: if the top strata of a
refining mesh `m` of `f` form a piecewise linear stratification, there is a section tower with open
or closed fibre ends whose sections are in the same order and whose fibre ends have the same types
over points of the same position, whose positions determine the labels of `f`, and whose positions
refine `m` at every stage.  The tower is that of `PLCyl.exists_secTowerOC_of_isPLStrat` for the top
strata of `m`, and `PosRefines.of_top` passes from the top to all stages. -/
theorem exists_posRefines {I : Type*} {f : Z (Fin.last n) → I}
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : m ∈ refiningNMeshes Z f)
    (hpl : IsPLStrat (Quotient.mk (m (Fin.last n)))) :
    ∃ (N : ℕ → ℕ) (T : SecTowerOC n Z N), T.SameOrder ∧ T.SameEnds ∧
      (∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w) ∧
      T.PosRefines m := by
  obtain ⟨M, hM, -, hMZ, hmM, hmf⟩ := id hm
  have hR : M.Refines Z (Quotient.mk (m (Fin.last n))) := by
    refine ⟨hMZ, fun z w hzw ↦ ?_⟩
    change Quotient.mk (m (Fin.last n)) z = Quotient.mk (m (Fin.last n)) w
    rw [hmM]
    exact Quotient.sound hzw
  obtain ⟨N, T, hord, hflag, htop⟩ := PLCyl.exists_secTowerOC_of_isPLStrat hpl hM hR
  have htop' : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 →
      m (Fin.last n) z w := fun z w hzw ↦ Quotient.exact (htop z w hzw)
  exact ⟨N, T, hord, hflag, fun z w hzw ↦ hmf (htop' z w hzw),
    PosRefines.of_top hord hflag hm htop'⟩

/-- **Positions refining the coarsest refining mesh** (towards DD arXiv:2112.14700, Cor 5.6, for
locally closed supports): if some refining mesh `b` of `f` has piecewise linear top strata, so does
the coarsest refining mesh `m` (it is coarser than `b`, `IsPLStrat.of_ker_le`), and
`exists_posRefines` gives a section tower with open or closed fibre ends whose positions refine
`m`. -/
theorem exists_posRefines_coarsest {I : Type*} {f : Z (Fin.last n) → I}
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (refiningNMeshes Z f) m)
    {b : ∀ k : Fin (n + 1), Setoid (Z k)} (hb : b ∈ refiningNMeshes Z f)
    (hpl : IsPLStrat (Quotient.mk (b (Fin.last n)))) :
    ∃ (N : ℕ → ℕ) (T : SecTowerOC n Z N), T.SameOrder ∧ T.SameEnds ∧
      (∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w) ∧
      T.PosRefines m := by
  refine exists_posRefines hm.mem (hpl.of_ker_le fun z w hzw ↦ ?_)
  exact Quotient.sound (hm.le b hb (Fin.last n) (Quotient.exact hzw))

end PLTower.SecTowerOC

end FCT.Mesh
