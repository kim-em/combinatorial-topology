module

public import FCT.Coarsening.LocEscape

/-!
# The locally closed Hauptvermutung for meshes whose fibre points do not escape

Towards the flat framed Hauptvermutung for locally closed supports
(`NMesh.FlatFramedHauptvermutungLocClosed`; Dorn–Douglas, *Framed combinatorial topology*,
arXiv:2112.14700, Cor 5.6).  The continuity of partners for supports that need not be compact
(`PLMatch.continuousOn_partner_of_noEscape`, FCT/Coarsening/LocEscape.lean) needs `NoEscape` for
the target partitions; `PLMatch.NoEscape.map` reduces it to `NoEscape` for the coarsest refining
mesh of the source.  Here this is reduced to `NoEscape` for any refining mesh of the source.

* **`PLMatch.isFibPt_of_mem_fibLocus`**: for the partitions of a mesh, the fibre point locus
  consists of fibre points (isolation in the fibre is constant on strata, `PLSecMesh.isoPt_congr`).
* **`PLMatch.NoEscape.mono`**: `NoEscape` passes from a tower of partitions to any coarser
  refining mesh, since its fibre points are fibre points of the finer partitions.
  **`PLMatch.NoEscape.coarsest`** and **`PLMatch.NoEscape.coarsest_transport`**: `NoEscape` for
  some refining mesh of the source gives it for the coarsest refining mesh of the source and for
  its transport to the target.
* **`PLMatch.noEscape_of_isClosed`**: closed stages never let fibre points escape.
* **`NMesh.FlatFramedHauptvermutungLocClosedNE n`**: the locally closed Hauptvermutung for
  sources with a refining mesh whose fibre points do not escape (a closure consequence of DD's
  lifting of entrance paths, which DD's meshes have).  It follows from the locally closed form
  (`FlatFramedHauptvermutungLocClosed.ne`) and implies the compact form
  (`FlatFramedHauptvermutungLocClosedNE.compact`).
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter

namespace FCT.Mesh

namespace PLMatch

open PLTower MeshTower PLSecMesh NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- Fibre points of coarser partitions are fibre points of finer ones. -/
lemma IsFibPt.mono {r m : ∀ k : Fin (n + 1), Setoid (Z k)} (hrm : r ≤ m) {k : ℕ} {hk : k < n}
    {x : Fin k → ℝ} {t : ℝ} (ht : IsFibPt m k hk x t) : IsFibPt r k hk x t :=
  ⟨ht.1, fun t' h' hr ↦ ht.2 t' h' (hrm _ hr)⟩

/-- **The fibre point locus of a mesh consists of fibre points**: a point in the part of a fibre
point of the stage partitions of a mesh is itself a fibre point. -/
lemma isFibPt_of_mem_fibLocus {I : Type*} {f : Z (Fin.last n) → I}
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : m ∈ refiningNMeshes Z f) {k : ℕ} {hk : k < n}
    {u : Fin (k + 1) → ℝ} (hu : u ∈ fibLocus m k hk) :
    IsFibPt m k hk (Fin.init u) (u (Fin.last k)) := by
  obtain ⟨hu0, w, hf, hrel⟩ := hu
  obtain ⟨M, -, -, hMZ, hmM, -⟩ := hm
  obtain rfl : m = fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k) := funext hmM
  rw [isFibPt_iff_isoPt hMZ] at hf ⊢
  have hr : M.Rel (k + 1) ((), u) ((), w.1) := rel_of_stageSetoid hMZ hrel
  rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self w.1] at hr
  refine ⟨by rw [Fin.snoc_init_self]; exact hu0, ?_⟩
  exact (isoPt_congr M k ((), Fin.init u) ((), Fin.init w.1) _ _ hr).2 hf.2

/-- **No escape passes to coarser refining meshes**: if fibre points do not escape for the
partitions `r`, they do not for any refining mesh `m` coarser than `r`.  Its fibre point locus
consists of fibre points of `m`, hence of `r`. -/
theorem NoEscape.mono {I : Type*} {f : Z (Fin.last n) → I} {r m : ∀ k : Fin (n + 1), Setoid (Z k)}
    (hm : m ∈ refiningNMeshes Z f) (hrm : r ≤ m) (hr : NoEscape Z r) : NoEscape Z m := by
  intro k hk v hv hvk
  refine hr k hk v (closure_mono (fun u hu ↦ ?_) hv) hvk
  exact ⟨hu.1, ⟨u, hu.1⟩, IsFibPt.mono hrm (isFibPt_of_mem_fibLocus hm hu),
    Setoid.refl' (r ⟨k + 1, by omega⟩) _⟩

/-- A refining bundle mesh gives a member of `refiningNMeshes`. -/
lemma stageSetoid_mem_refiningNMeshes {I : Type*} {f : Z (Fin.last n) → I} {M : NMesh n}
    (hM : M.IsBundleTower) (hR : M.Refines Z f) :
    (fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k)) ∈ refiningNMeshes Z f :=
  ⟨M, hM, fun h ↦ h.elim, hR.supp, fun _ ↦ rfl, hR.le⟩

/-- **No escape for the coarsest refining mesh**: if the fibre points of some refining bundle mesh
of `f` do not escape, those of the coarsest refining mesh of `f` do not. -/
theorem NoEscape.coarsest {I : Type*} {f : Z (Fin.last n) → I} {M : NMesh n}
    (hM : M.IsBundleTower) (hR : M.Refines Z f)
    (hNE : NoEscape Z fun k ↦ M.stageSetoid k (Z k)) {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    (hm : IsCoarsest (refiningNMeshes Z f) m) : NoEscape Z m :=
  hNE.mono hm.mem (hm.le _ (stageSetoid_mem_refiningNMeshes hM hR))

/-- **No escape for the transported coarsest refining mesh**: if the fibre points of some refining
bundle mesh of `f` do not escape, those of the transport along a framed homeomorphism of the
coarsest refining mesh of `f` do not, when the target is the support of a mesh
(`NoEscape.coarsest` and `NoEscape.map`). -/
theorem NoEscape.coarsest_transport {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} {M : NMesh n} (hM : M.IsBundleTower) (hR : M.Refines Z f)
    (hNE : NoEscape Z fun k ↦ M.stageSetoid k (Z k)) {N : NMesh n} (hNR : N.Refines W g) {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    (hm : IsCoarsest (refiningNMeshes Z f) m) (E : FramedHomeo Z W) :
    NoEscape W (piSetoidCongr (fun k ↦ (E.e k).toEquiv) m) := by
  refine (hNE.coarsest hM hR hm).map E (projClosed_of_mem hR.supp) (projClosed_of_mem hNR.supp)
    (fibBdd_of_mem hM hR.supp) fun k a b ↦ ?_
  change m k ((E.e k).symm (E.e k a)) ((E.e k).symm (E.e k b)) ↔ m k a b
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- **Closed stages let no fibre points escape**: the fibre point locus lies in the stage. -/
theorem noEscape_of_isClosed (hZ : ∀ k, IsClosed (Z k)) (m : ∀ k : Fin (n + 1), Setoid (Z k)) :
    NoEscape Z m := fun k hk _ hv _ ↦
  closure_minimal (fun u (hu : u ∈ fibLocus m k hk) ↦ hu.1) (hZ ⟨k + 1, by omega⟩) hv

end PLMatch

namespace NMesh

/-- **The flat framed Hauptvermutung for locally closed supports, for meshes whose fibre points do
not escape** in dimension `n`: `FlatFramedHauptvermutungLocClosed` with the refining mesh of the
source also satisfying `PLMatch.NoEscape` (over points of a stage, limits of fibre points lie in the
next stage).  This is a closure consequence, at open fibre ends, of DD's lifting of entrance paths
in constructible bundles (DD arXiv:2112.14700, Def 4.30), so DD's meshes satisfy it; the poset
form of constructibility of the repo's meshes does not imply it.  A named Prop, not proved here.
It follows from `FlatFramedHauptvermutungLocClosed` (`FlatFramedHauptvermutungLocClosed.ne`) and
implies the compact form (`FlatFramedHauptvermutungLocClosedNE.compact`). -/
def FlatFramedHauptvermutungLocClosedNE (n : ℕ) : Prop :=
  ∀ (Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (I : Type) (f : Z (Fin.last n) → I)
    (g : W (Fin.last n) → I),
    IsPLStrat f → IsPLStrat g →
    (∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f ∧
      PLMatch.NoEscape Z fun k ↦ M.stageSetoid k (Z k)) →
    (∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g) →
    (∀ k, IsLocallyClosed (Z k)) →
    ∀ E : FramedHomeo Z W, (∀ z, g (E.e _ z) = f z) →
      ∃ E' : FramedHomeo Z W, E'.IsPL ∧ ∀ z, g (E'.e _ z) = f z

/-- The locally closed form implies the form for meshes whose fibre points do not escape. -/
theorem FlatFramedHauptvermutungLocClosed.ne {n : ℕ} (h : FlatFramedHauptvermutungLocClosed n) :
    FlatFramedHauptvermutungLocClosedNE n :=
  fun Z W I f g hf hg ⟨M, hM, hR, _⟩ hN hZ E hE ↦ h Z W I f g hf hg ⟨M, hM, hR⟩ hN hZ E hE

/-- The form for meshes whose fibre points do not escape implies the compact form: on closed
stages no fibre points escape (`PLMatch.noEscape_of_isClosed`). -/
theorem FlatFramedHauptvermutungLocClosedNE.compact {n : ℕ}
    (h : FlatFramedHauptvermutungLocClosedNE n) : FlatFramedHauptvermutungCompact n :=
  fun Z W I f g hf hg ⟨M, hM, hR⟩ hN hZ E hE ↦
    h Z W I f g hf hg ⟨M, hM, hR, PLMatch.noEscape_of_isClosed (fun k ↦ (hZ k).isClosed) _⟩ hN
      (fun k ↦ (hZ k).isClosed.isLocallyClosed) E hE

end NMesh

end FCT.Mesh
