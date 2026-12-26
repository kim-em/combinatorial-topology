module

public import FCT.ManifoldDiagram.PlainTame
public import FCT.ManifoldDiagram.TransverseStrata
public import FCT.ManifoldDiagram.CornerCone
public import FCT.ManifoldDiagram.TangleTruss
public import FCT.Tangle.Rebase

/-!
# Framed conicality of realized diagrams: cap, cup, torus

MD (arXiv:2208.13758) Thm. 2.3.3 (open case) says that a stratification of the open cube is framed
conical everywhere exactly when its normalized stratified truss is a combinatorial manifold
diagram.  Here the iff is applied to concrete geometric stratifications: the realizations (DD
arXiv:2112.14700, Thm. 5.4, surjectivity) of the cap, the cup and the torus movie of
`FCT.Tangle`, so that the combinatorial checks of `ApexSplit`, `Marked` and `TransverseStrata`
become statements about framed conical neighbourhoods in `ℝ²` and `ℝ³`.

* `LSTower.coneCrit_rebase_iff`, **`LSTower.isCombMDiag_rebase_iff`**: the cone criterion, and
  hence being a combinatorial manifold diagram, does not change under rebasing between bases.
  `LSTower.isCombMDiag_iff_coneCrit` reads `IsCombMDiag` of a stratified, fibrewise-open, normal
  tower as the cone criterion at every cell.
* **`NMesh.framedConicalAt_realStrat_iff`**: for a normal, fibrewise-open stratified truss `N`
  over `FPos pointStrat`, the label stratification `realStrat N` of the support `realSupp N` of
  its classifying mesh is framed conical at every point iff `N.IsCombMDiag`.  It uses
  `NMesh.isNormalizedOf_realStrat` (`N` is the normalized truss of its realization) and
  `IsNormalizedOf.isCombMDiag_iff_framedConicalAt` (MD Thm. 2.3.3 with plain framed conicality).
* `NMesh.pointFPosIso` identifies `pointPoset` (the base of the towers of `FCT.Tangle`) with
  `FPos pointStrat`; **`NMesh.framedConicalAt_realPt_iff`**: the same iff for towers over
  `pointPoset`, read through `LSTower.rebase NMesh.pointFPosIso`.
* Examples, all in `FCT.Truss.Torus`:
  - **`framedConicalAt_real_planar_cap_split`**, `…_cup_split`: the realized planar cap (and cup),
    with the apex as its own stratum, is framed conical at every point of the open square.
  - **`exists_not_framedConicalAt_real_planar_cap`**, `…_cup`: with the Boolean component
    splitting, where the apex shares its stratum with the arc, some point is not framed conical.
  - **`framedConicalAt_real_movie_tstr`**: the realized torus movie (its normal form, refined by
    transversal strata, as in MD §3.1) is framed conical at every point of the open 3-cube.
  - **`exists_not_framedConicalAt_real_birth`**, **`exists_not_framedConicalAt_real_movie`**: the
    Boolean component splittings of the birth of the torus and of the torus movie are not.

The compact case (MD Thm. 2.3.8) is in `ClosedRealize` (realizations of closed trusses) and
`CompactExamples` (the closed cube, and the closed normal forms of the cap, the cup and the torus).
-/

@[expose] public section

namespace FCT.Truss.LSTower

open CategoryTheory

universe u

variable {n : ℕ}

section ConeCrit

variable {B : PartOrd.{u}} {C : Type*} [Category C]

/-- The cone criterion can be read in a terminal coarsening of the local brace over any name `b`
of the base point of `x`. -/
theorem coneCrit_iff_of_isTop' (A : LSTower B n C) (x : A.top) {b : B} (hb : A.tower.proj x = b)
    {R : Out (A.localBraceOver x b hb)} (hR : IsTop R) :
    A.ConeCrit x ↔ IsTransversal (R.tgt.tower.dimSig (R.map.toFun (A.apex x))) ∧
      OwnLabel R (A.apex x) := by
  subst hb
  exact A.coneCrit_iff_of_isTop x hR

/-- A stratified, fibrewise-open, normal tower is a combinatorial manifold diagram iff it
satisfies the cone criterion at every cell. -/
theorem isCombMDiag_iff_coneCrit {P : Type*} [PartialOrder P] {A : LSTower B n P}
    (hS : A.IsStrat) (hO : A.tower.IsFibOpen) (hN : A.IsNormal) :
    A.IsCombMDiag ↔ ∀ x, A.ConeCrit x :=
  ⟨fun h x => (A.isCombConicalAt_iff hO x).1 (h.2.2.2 x),
    fun h => ⟨hS, hO, hN, fun x => (A.isCombConicalAt_iff hO x).2 (h x)⟩⟩

end ConeCrit

section Rebase

variable {E B : PartOrd.{u}} {C : Type*} [Category C]

/-- **Rebasing does not change the cone criterion.** -/
theorem coneCrit_rebase_iff (e : E ≃o B) (A : LSTower E (n + 1) C) (x : A.top) :
    (A.rebase e).ConeCrit x ↔ A.ConeCrit x := by
  set L := A.localBraceOver x _ rfl
  have hb' : (A.rebase e).tower.proj x = e (A.tower.proj x) := STower.proj_rebase e _ x
  let c : Coarsening ((A.rebase e).localBraceOver x _ hb') (L.rebase (e.iicMap _)) :=
    ⟨OrderHom.id, STower.isCoarsening_localBraceOver_rebase e _ x _ rfl hb', rfl⟩
  let R : Out ((A.rebase e).localBraceOver x _ hb') :=
    ⟨L.nf.tgt.rebase _, c.comp (L.nf.map.rebase _)⟩
  have hR : IsTop R := (isTop_iff_isNormal_tgt R).2 ((isNormal_tgt_of_isTop L.isTop_nf).rebase _)
  rw [(A.rebase e).coneCrit_iff_of_isTop' x hb' hR, A.coneCrit_iff_of_isTop x (isTop_nf L)]
  exact and_congr (Iff.of_eq (congrArg IsTransversal (STower.dimSig_rebase _ _ _))) Iff.rfl

/-- **Rebasing does not change being a combinatorial manifold diagram** (for fibrewise-open
towers). -/
theorem isCombMDiag_rebase_iff {P : Type*} [PartialOrder P] (e : E ≃o B)
    {A : LSTower E (n + 1) P} (hO : A.tower.IsFibOpen) :
    (A.rebase e).IsCombMDiag ↔ A.IsCombMDiag := by
  have hO' : (A.rebase e).tower.IsFibOpen := STower.IsFibOpen.rebase e hO
  refine ⟨fun h => ⟨h.1, hO, (isNormal_rebase_iff e).1 h.2.2.1, fun x => ?_⟩,
    fun h => ⟨h.1, hO', h.2.2.1.rebase e, fun x => ?_⟩⟩
  · exact (A.isCombConicalAt_iff hO x).2 ((coneCrit_rebase_iff e A x).1
      (((A.rebase e).isCombConicalAt_iff hO' x).1 (h.2.2.2 x)))
  · exact ((A.rebase e).isCombConicalAt_iff hO' x).2 ((coneCrit_rebase_iff e A x).2
      ((A.isCombConicalAt_iff hO x).1 (h.2.2.2 x)))

end Rebase

end FCT.Truss.LSTower

namespace FCT.Mesh.NMesh

open FCT.Truss

variable {n : ℕ}

/-- **MD Thm. 2.3.3 (open case) for realizations** (MD arXiv:2208.13758; the realization is DD
arXiv:2112.14700, Thm. 5.4): for a stratified, fibrewise-open, normal truss `N`, the stratification
`realStrat N` of the support `realSupp N` of the classifying mesh of `N` by the labels of the cells
is framed conical at every point iff `N` is a combinatorial manifold diagram. -/
theorem framedConicalAt_realStrat_iff {P : Type*} [PartialOrder P]
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P} (hS : N.IsStrat)
    (hO : N.tower.IsFibOpen) (hN : N.IsNormal) :
    (∀ z, FramedConicalAt (realSupp N) (realStrat N) z) ↔ N.IsCombMDiag := by
  have hEP : N.IsEPNormal := fun R _ => LSTower.isNormal_iff_forall_isIso.1 hN R
  have hZ := isNormalizedOf_realStrat True hS hEP fun _ => STower.isOpen_toTower _ hO
  rw [← hZ.isCombMDiag_iff_framedConicalAt]
  set θ := realFPosIso hS
  have hN' : (N.mapLabel θ.symm.monotone.functor).IsNormal :=
    LSTower.isNormal_iff_forall_isIso.2 fun R => hZ.2.1 R (R.map.isEP_of_isFibOpen hO)
  rw [LSTower.isCombMDiag_iff_coneCrit hZ.1 hO hN', LSTower.isCombMDiag_iff_coneCrit hS hO hN]
  exact forall_congr' fun x => LSTower.coneCrit_relabel_of_injective N
    (π := ⟨θ.symm, θ.symm.monotone⟩) θ.symm.injective x

/-- The base `pointPoset` of the towers of `FCT.Tangle` is the base `FPos pointStrat` of the
entrance path trusses of meshes. -/
def pointFPosIso : pointPoset.{0} ≃o PartOrd.of (FPos pointStrat.{0, 0}) where
  toFun _ := FPos.of pointStrat PUnit.unit
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv _ := MeshFamily.fpos_pointStrat_subsingleton _ _
  map_rel_iff' := ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- **MD Thm. 2.3.3 (open case) for realizations of towers over a point**: a stratified,
fibrewise-open, normal truss `A` over `pointPoset` is a combinatorial manifold diagram iff the
label stratification of its realization (after rebasing to `FPos pointStrat`) is framed conical
at every point. -/
theorem framedConicalAt_realPt_iff {P : Type*} [PartialOrder P]
    {A : LSTower pointPoset.{0} (n + 1) P} (hS : A.IsStrat) (hO : A.tower.IsFibOpen)
    (hN : A.IsNormal) :
    (∀ z, FramedConicalAt (realSupp (A.rebase pointFPosIso)) (realStrat (A.rebase pointFPosIso))
      z) ↔ A.IsCombMDiag :=
  (framedConicalAt_realStrat_iff hS (STower.IsFibOpen.rebase _ hO) (hN.rebase _)).trans
    (LSTower.isCombMDiag_rebase_iff _ hO)

/-- The realization of a combinatorial manifold diagram over a point is framed conical
everywhere. -/
theorem _root_.FCT.Truss.LSTower.IsCombMDiag.framedConicalAt_realPt {P : Type*} [PartialOrder P]
    {A : LSTower pointPoset.{0} (n + 1) P} (h : A.IsCombMDiag) (z) :
    FramedConicalAt (realSupp (A.rebase pointFPosIso)) (realStrat (A.rebase pointFPosIso)) z :=
  (framedConicalAt_realPt_iff h.1 h.2.1 h.2.2.1).2 h z

/-- The realization of the component splitting of a fibrewise-open normal tower over a point that
is not a combinatorial manifold diagram has a point where it is not framed conical. -/
theorem exists_not_framedConicalAt_realPt_ccs {P : Type*} [PartialOrder P]
    {A : LSTower pointPoset.{0} (n + 1) P} (hO : A.tower.IsFibOpen) (hN : A.IsNormal)
    (h : ¬ A.ccs.IsCombMDiag) :
    ∃ z, ¬ FramedConicalAt (realSupp (A.ccs.rebase pointFPosIso))
      (realStrat (A.ccs.rebase pointFPosIso)) z :=
  not_forall.1 fun hz => h ((framedConicalAt_realPt_iff A.isStrat_ccs hO
    ((LSTower.isNormal_ccs_iff A).2 hN)).1 hz)

end FCT.Mesh.NMesh

namespace FCT.Truss.Torus

open FCT.Mesh NMesh Coord Zig LSTower

/-- **The realized planar cap, with its apex as its own stratum, is framed conical at every
point** (MD Defn. 2.1.3, Thm. 2.3.3). -/
theorem framedConicalAt_real_planar_cap_split
    (z : realSupp (((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.rebase pointFPosIso)
      (Fin.last 2)) :
    FramedConicalAt (realSupp
      (((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.rebase pointFPosIso))
      (realStrat (((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.rebase pointFPosIso))
      z :=
  isCombMDiag_ccs_splitAt_planar_cap.framedConicalAt_realPt z

/-- **The realized planar cup, with its apex as its own stratum, is framed conical at every
point** (MD Defn. 2.1.3, Thm. 2.3.3). -/
theorem framedConicalAt_real_planar_cup_split
    (z : realSupp (((planar cupPiece).splitAt (apex_planarCone 0 2).1).ccs.rebase pointFPosIso)
      (Fin.last 2)) :
    FramedConicalAt (realSupp
      (((planar cupPiece).splitAt (apex_planarCone 0 2).1).ccs.rebase pointFPosIso))
      (realStrat (((planar cupPiece).splitAt (apex_planarCone 0 2).1).ccs.rebase pointFPosIso))
      z :=
  isCombMDiag_ccs_splitAt_planar_cup.framedConicalAt_realPt z

/-- The two realized caps live on the same support: splitting off the apex only changes the
labels, so `framedConicalAt_real_planar_cap_split` and `exists_not_framedConicalAt_real_planar_cap`
are about two stratifications of one subset of `ℝ²`. -/
theorem realSupp_planar_cap_split :
    realSupp (((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.rebase pointFPosIso) =
      realSupp ((planar capPiece).ccs.rebase pointFPosIso) :=
  rfl

/-- **The realized planar cap with its Boolean strata is not framed conical everywhere**: when the
apex shares its stratum with the arc, some point has no framed conical neighbourhood. -/
theorem exists_not_framedConicalAt_real_planar_cap :
    ∃ z, ¬ FramedConicalAt (realSupp ((planar capPiece).ccs.rebase pointFPosIso))
      (realStrat ((planar capPiece).ccs.rebase pointFPosIso)) z :=
  exists_not_framedConicalAt_realPt_ccs (Boundary.isFibOpen_tower (intervals 2 0) capPiece)
    (isNormal_planarCone rfl rfl) not_isCombMDiag_ccs_planar_cap.2

/-- **The realized planar cup with its Boolean strata is not framed conical everywhere.** -/
theorem exists_not_framedConicalAt_real_planar_cup :
    ∃ z, ¬ FramedConicalAt (realSupp ((planar cupPiece).ccs.rebase pointFPosIso))
      (realStrat ((planar cupPiece).ccs.rebase pointFPosIso)) z :=
  exists_not_framedConicalAt_realPt_ccs (Boundary.isFibOpen_tower (intervals 0 2) cupPiece)
    (isNormal_planarCone rfl rfl) not_isCombMDiag_ccs_planar_cup.2

/-- **The realized torus is framed conical at every point** of the open 3-cube, once the normal
form of the torus movie is refined by its transversal strata (MD §3.1, Thm. 2.3.3). -/
theorem framedConicalAt_real_movie_tstr
    (z : realSupp (movie.nf.tgt.tstr.rebase pointFPosIso) (Fin.last 3)) :
    FramedConicalAt (realSupp (movie.nf.tgt.tstr.rebase pointFPosIso))
      (realStrat (movie.nf.tgt.tstr.rebase pointFPosIso)) z :=
  isCombMDiag_tstr_nf_movie.framedConicalAt_realPt z

/-- **The realized birth of the torus with its Boolean strata is not framed conical
everywhere.** -/
theorem exists_not_framedConicalAt_real_birth :
    ∃ z, ¬ FramedConicalAt (realSupp (birth.ccs.rebase pointFPosIso))
      (realStrat (birth.ccs.rebase pointFPosIso)) z :=
  exists_not_framedConicalAt_realPt_ccs (Boundary.isFibOpen_tower (slabBoundary _ _) birthDiagram)
    isNormal_birth not_isCombMDiag_ccs_birth.2

/-- **The realized torus movie with its Boolean strata is not framed conical everywhere**: in the
normal form of the movie, the fold curves and critical points must be strata of their own (compare
`framedConicalAt_real_movie_tstr`). -/
theorem exists_not_framedConicalAt_real_movie :
    ∃ z, ¬ FramedConicalAt (realSupp (movie.nf.tgt.ccs.rebase pointFPosIso))
      (realStrat (movie.nf.tgt.ccs.rebase pointFPosIso)) z := by
  obtain ⟨-, ⟨x, -, hx⟩, -⟩ := not_isCombMDiag_ccs_movie
  have hO := movie.nf.map.isCoarsening.isFibOpen isFibOpen_movie
  have hN := isNormal_tgt_of_isTop movie.isTop_nf
  refine exists_not_framedConicalAt_realPt_ccs hO hN fun h => hx ?_
  exact (movie.nf.map.coneCrit_iff x).1 ((isCombMDiag_ccs_iff _ hO hN).1 h _)

end FCT.Truss.Torus
