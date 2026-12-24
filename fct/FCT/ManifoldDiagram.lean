module

public import FCT.ManifoldDiagram.Components
public import FCT.ManifoldDiagram.CoarseningFibres
public import FCT.ManifoldDiagram.Basic
public import FCT.ManifoldDiagram.Marked
public import FCT.ManifoldDiagram.ApexSplit
public import FCT.ManifoldDiagram.FramedConical
public import FCT.ManifoldDiagram.LinkCrit
public import FCT.ManifoldDiagram.FramedConicalOne
public import FCT.ManifoldDiagram.FramedLocal
public import FCT.ManifoldDiagram.TransverseStrata
public import FCT.ManifoldDiagram.CubeProduct
public import FCT.ManifoldDiagram.ProductMesh
public import FCT.ManifoldDiagram.OpenStar
public import FCT.ManifoldDiagram.StarFibre
public import FCT.ManifoldDiagram.StarTower
public import FCT.ManifoldDiagram.ConeModel
public import FCT.ManifoldDiagram.RealVertex
public import FCT.ManifoldDiagram.CubeCone
public import FCT.ManifoldDiagram.CellCoarsening
public import FCT.ManifoldDiagram.ConeShift
public import FCT.ManifoldDiagram.BraceBridge
public import FCT.ManifoldDiagram.CellConical
public import FCT.ManifoldDiagram.CellConverse
public import FCT.ManifoldDiagram.TangleTruss
public import FCT.ManifoldDiagram.ConeInvariance
public import FCT.ManifoldDiagram.TameConical
public import FCT.ManifoldDiagram.TameStar
public import FCT.ManifoldDiagram.TameOne
public import FCT.ManifoldDiagram.BoxStar
public import FCT.ManifoldDiagram.TameCone
public import FCT.ManifoldDiagram.CellDiagram
public import FCT.ManifoldDiagram.CapTangle
public import FCT.ManifoldDiagram.PlainTame
public import FCT.ManifoldDiagram.CompactComb
public import FCT.ManifoldDiagram.CornerSplit
public import FCT.ManifoldDiagram.MixedBand
public import FCT.ManifoldDiagram.CornerPull
public import FCT.ManifoldDiagram.CornerFramed
public import FCT.ManifoldDiagram.CornerMesh
public import FCT.ManifoldDiagram.CornerCone
public import FCT.ManifoldDiagram.CornerRebase
public import FCT.ManifoldDiagram.ClosedStar
public import FCT.ManifoldDiagram.ClosedStarTower
public import FCT.ManifoldDiagram.ClosedStarMesh
public import FCT.ManifoldDiagram.CompactInvariance
public import FCT.ManifoldDiagram.CompactConverse
public import FCT.ManifoldDiagram.CornerNormal
public import FCT.ManifoldDiagram.CornerModel
public import FCT.ManifoldDiagram.CornerTame
public import FCT.ManifoldDiagram.CornerBox
public import FCT.ManifoldDiagram.CornerChart
public import FCT.ManifoldDiagram.CornerIff
public import FCT.ManifoldDiagram.RealExamples
public import FCT.ManifoldDiagram.DegeneracyNormal
public import FCT.ManifoldDiagram.PosetDual
public import FCT.ManifoldDiagram.CombCell
public import FCT.ManifoldDiagram.CombCellDual
public import FCT.ManifoldDiagram.TangleSphere
public import FCT.ManifoldDiagram.TangleFlat
public import FCT.ManifoldDiagram.TangleFlatLow
public import FCT.ManifoldDiagram.TangleFlatCircle
public import FCT.ManifoldDiagram.TangleFlatPosetCircle
public import FCT.ManifoldDiagram.TorusTangleTruss
public import FCT.ManifoldDiagram.ClosedRealize
public import FCT.ManifoldDiagram.ClosedCube
public import FCT.ManifoldDiagram.CompactExamples
public import FCT.ManifoldDiagram.CompletionCons
public import FCT.ManifoldDiagram.CompletionBrace
public import FCT.ManifoldDiagram.CompletionLift
public import FCT.ManifoldDiagram.CompletionConical

/-!
# Manifold diagrams and tame tangles (MD arXiv:2208.13758)

Dorn–Douglas, *Manifold diagrams and tame tangles*, cited by its arXiv numbering.  Stratified
trusses are labelled snoc towers `LSTower B n P`, with faces ordered generic `≤` special.  Main
results and their exact scope:

* **MD Thm. 2.3.3 (open case), `IsNormalizedOf.isCombMDiag_iff`** (`TameCone`): for
  `f : Z (Fin.last n) → I` with `[Fact (IsEntrAntisymm f)]` and `N` a normalized stratified truss of
  `f` with respect to an *open* refining mesh (`IsNormalizedOf True Z f N`),
  `N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z`, in every dimension `n`.  Tame framed
  conicality (`TameConical`) is MD Defn. 2.1.3 restated with mesh data, the reading of MD
  Rmk. 2.1.9 used by the proof.
* **MD Rmk. 2.1.9 and Thm. 2.3.3 with plain framed conicality** (`PlainTame`): for posetal `f`
  with an open refining mesh, `FramedConicalAt Z f z ↔ IsTameFramedConicalAt Z f z`
  (`NMesh.framedConicalAt_iff_isTameFramedConicalAt`), hence
  `IsNormalizedOf.isCombMDiag_iff_framedConicalAt`: `N.IsCombMDiag ↔ ∀ z, FramedConicalAt Z f z`
  under the hypotheses above.
* **The compact case (MD Thm. 2.3.8), definitions and first steps** (`CompactComb`, `MixedBand`):
  compact combinatorial manifold diagrams `LSTower.IsCompactCombMDiag` (closed, DD-normalized,
  with corner cones `𝕋^σ × C_x` computed by the endpoint-preserving normal form), which agree
  with `IsCombConicalAt` on fibrewise-open towers (`isCompactCombConicalAt_iff_of_isFibOpen`);
  normalized trusses of closed meshes (`NMesh.IsClosedNormalizedOf`, fibrewise closed);
  compact framed conicality (`NMesh.CompactFramedConicalAt`); bands of mixed 1-mesh families
  (`MeshFamily.mband`).  Splitting off corners (`CornerSplit`): `LSTower.cornerSplits_iff`,
  `S ≅ 𝕋^σ × U` iff `S` splits off `𝕋^σ` level by level, with point-regular open levels and
  half-open levels along which the tower above is constant (an explicit condition, not implied
  by signatures).  Corner model meshes (`CornerMesh`, `CornerFramed`, `CornerPull`): the
  realization `𝕀^σ × M` of `𝕋^σ × ETrs M` for mixed meshes (`exists_isIso_etrsCornerMeshIter`),
  the chart `exists_framedHomeo_of_coarsening_cornerShift` (no openness assumed), and
  `compactFramedConicalAt_of_coarsening_cornerShift`: compact framed conicality from a coarsening
  onto `𝕋^σ × U`, given a compact framed conical base model.  The cone model (`CornerCone`):
  the base model is `coneMesh U` (`compactFramedConicalAt_of_coarsening_cornerShift_cone`), and
  `𝕀^σ` models corner trusses (`compactFramedConicalAt_of_coarsening_cornerUnit`), so an
  endpoint-preserving coarsening of the labelled truss of a mesh onto any corner cone makes it
  compact framed conical over the top label (`compactFramedConicalAt_of_coarsening_isCornerCone`).
  Corner star charts (`NMesh.HasCornerStarChart`) give compact framed conicality
  (`compactFramedConicalAt_of_hasCornerStarChart`), as do charts with labels only refining the
  diagram (`NMesh.HasRefinedCornerStarChart`, `CornerRebase`).  Direction "combinatorial ⇒
  framed" (`CornerRebase`, `ClosedStarMesh`): **`IsClosedNormalizedOf.compactFramedConicalAt`**
  proves `∀ w, CompactFramedConicalAt Z f w` from `N.IsCompactCombMDiag`, for `N` a normalized
  stratified truss of `f` with respect to closed meshes, with no added hypothesis.  Its star meshes
  (`NMesh.HasStarMesh`) are the closed shrunk-star submeshes (`ClosedStar`, `ClosedStarTower`:
  the band of the open star of a sheet of a closed family is closed below or above uniformly over
  the base star, exactly when the sheet is the lowest or highest one;
  `hasStarMesh_of_isClosedTower`).  Direction "framed ⇒ combinatorial"
  (`CompactInvariance`, `CompactConverse`): compact combinatorial conicality is invariant under
  endpoint-preserving coarsenings, labelled lower embeddings and component-refining relabellings,
  and does not depend on the refining bundle mesh
  (`NMesh.isCompactCombConicalAt_cellOf_iff`), so `N.IsCompactCombMDiag` can be read cellwise in
  any refining bundle mesh (`IsClosedNormalizedOf.isCompactCombMDiag_iff_cellOf`), and
  `IsClosedNormalizedOf.isCompactCombMDiag_of_charts` proves it from charts that descend to
  refining meshes of a model compact combinatorially conical at the chart point.  Corner
  products in normal form (`CornerNormal`): `LSTower.IsEPNormal.cornerCons` (corner levels keep
  DD-normality), `isCornerCone_epnf_cornerShift`, and **`isCompactCombConicalAt_cornerShift`**:
  `𝕋^σ × U` is compact combinatorially conical at corner cells over cells where `U` is (Lemma
  2.3.1 (1), compact case, in truss form).  The corner model on meshes (`CornerModel`):
  **`NMesh.isCompactCombConicalAt_model`**: for a tame link, every bundle mesh refining
  `𝕀^σ × cone(g)` on the corner cube is compact combinatorially conical at the corner cone points
  (cone coordinates zero, half-open corner coordinates at the closed ends).  Hence
  **`IsClosedNormalizedOf.isCompactCombMDiag_of_compactTame`** (compact tame framed conical
  everywhere ⇒ compact combinatorial manifold diagram, `NMesh.CompactTameFramedConicalAt`) and
  **`IsClosedNormalizedOf.isCompactCombMDiag_iff_of_compactTame`**: the iff of Thm. 2.3.8, given
  that compact framed conical points are compact tame framed conical.  Towards that hypothesis
  (the corner form of Rmk. 2.1.9, the open case being `PlainTame`), `CornerTame` proves the
  regularity of framed corner embeddings (stage maps injective; into closed supports also open,
  with closed corner ends sent to fibre ends), shrinks charts to corner points, and makes them
  radial and increasing (`CompactFramedConicalAt.exists_incrRadialChart`), so the iff holds given
  that increasing radial corner charts are tame
  (`IsClosedNormalizedOf.isCompactCombMDiag_iff_of_radialCornerTame`).  `CornerBox` builds
  closed box stars: closed shrunk-star submeshes whose open ends are given continuous bounds
  (**`NMesh.exists_cboxStar`**).  `CornerChart` cuts such a box star out by the chart itself and
  pushes it to a refining mesh on the corner cube (`NMesh.exists_cornerBoxChart`), and `CornerIff`
  slices that mesh to a tame link and proves `RadialCornerTame` for closed normalized
  stratifications (`IsClosedNormalizedOf.radialCornerTame`).
* **MD Thm. 2.3.8, `IsClosedNormalizedOf.isCompactCombMDiag_iff_compactFramedConicalAt`**
  (`CornerIff`): for posetal `f` and `N` a normalized stratified truss of `f` with respect to
  closed meshes (`IsClosedNormalizedOf Z f N`), `N.IsCompactCombMDiag ↔ ∀ z,
  CompactFramedConicalAt Z f z`, with MD's compact framed conicality (Defn. 2.1.11) and no added
  hypothesis.
* **Realized examples** (`RealExamples`): `NMesh.framedConicalAt_realStrat_iff` reads MD
  Thm. 2.3.3 on the realization (DD arXiv:2112.14700 Thm. 5.4) of a stratified truss, so the
  realized planar cap and cup with the apex as its own stratum, and the realized torus movie
  refined by transversal strata, are framed conical everywhere
  (`Torus.framedConicalAt_real_planar_cap_split`, `Torus.framedConicalAt_real_movie_tstr`), while
  their Boolean stratifications are not (`Torus.exists_not_framedConicalAt_real_planar_cap`,
  `Torus.exists_not_framedConicalAt_real_movie`).
* **Realized closed examples** (`ClosedRealize`, `ClosedCube`, `CompactExamples`): MD Thm. 2.3.8
  on realizations of fibrewise-closed trusses (`NMesh.compactFramedConicalAt_realStrat_iff`); the
  realized closed cube is compact framed conical everywhere
  (`Torus.compactFramedConicalAt_real_closedCube`, from
  `LSTower.isCompactCombMDiag_ccs_closedCube`),
  while the closed normal forms of the Boolean cap, cup, birth and torus movie are not
  (`Torus.exists_not_compactFramedConicalAt_real_closed_planar_cap`, `…_cup`, `…_birth`,
  `…_movie`, from `LSTower.not_isCompactCombMDiag_closedNF`).
* **Completion and the bottom level** (`CompletionCons`): the completion of `p ⊳ T` is
  `p̄ ⊳ r^* T̄` (`LSTower.exists_isIso_completion_cons`), so the completion of `𝕋 × A` is `𝕋̄ × Ā`
  (`exists_isIso_completion_cons_unit`); coarsenings extend to completions
  (`Coarsening.exists_completion`); completed cube cones are compact combinatorially conical when
  their completed cones are (`IsCubeCone.isCompactCombConicalAt_completion`); closed normal forms
  of such completions are compact combinatorial manifold diagrams
  (`LSTower.isCompactCombMDiag_closedNF`).
* **Local braces of completions** (`CompletionBrace`): the retraction of the completion restricts
  to a labelled coarsening of local braces `Ā^{≤ z} → A^{≤ retr z}`
  (`LSTower.completionBraceRetr`), fibrewise injective at old levels and collapsing a half-open
  level at each new end (`Bundle.isHalfOpen_stage_restrict_lft`, `_rgt`).
* **Lifting brace coarsenings to completions** (`CompletionLift`), the local step of MD
  Obs. 2.2.24 (2): a coarsening of `A^{≤ retr z}` lifts to an end-preserving coarsening ladder of
  completed braces (`STower.exists_isEPCOver_completion_localBraceOver`), and compact conicality
  transfers back along it (`LSTower.exists_isCompactCombConicalAt_completion_of_lift`).
* **MD Obs. 2.2.24 (2): completions of open combinatorial manifold diagrams are compact**
  (`CompletionConical`): over any base, the completion is compact combinatorially conical at every
  cell whose retraction is combinatorially conical
  (`LSTower.IsCombConicalAt.isCompactCombConicalAt_completion`), so the closed normal form of an
  open combinatorial manifold diagram is a compact one
  (**`LSTower.IsCombMDiag.isCompactCombMDiag_closedNF`**, `isCompactCombMDiag_closedNF_iff`), and
  its realization is compact framed conical everywhere.  Examples: the closed cap and cup with the
  apex as its own stratum and the closed torus movie refined by its transversal strata
  (`Torus.isCompactCombMDiag_closedNF_planar_cap_split`, `…_cup_split`, `…_movie_tstr`,
  `Torus.compactFramedConicalAt_real_closed_movie_tstr`).  Completed open cubes over a non-point
  base are compact combinatorially conical everywhere iff no base point shares its label with a
  point below it (`LSTower.isCompactCombConicalAt_completion_unitL_iff`).
* **MD Thm. 3.1.32, `IsTangleTruss.isCombMDiag_tstr`** (`TangleTruss`): over a point
  (`[Subsingleton B]`), the transversal stratification of an `m`-tangle `n`-truss (MD Defn. 3.1.22,
  `IsTangleTruss`) is a combinatorial manifold diagram (MD Defn. 2.2.10, `IsCombMDiag`).  This is
  the combinatorial statement; the comparison with tame tangles (MD Thm. 3.1.25) is not formalised.
  Positive examples with a nonempty link sphere: `Torus.isTangleTruss_planar_cap`,
  `Torus.isTangleTruss_planar_cup` (`CapTangle`).
* **Wei tangles are MD tangle trusses** (`TangleSphere`): the marked part of a standard sphere
  pair is a poset sphere (`FCT.Geometry.StandardSpherePair.isPosetSphere`), so Wei's normalised
  link test gives MD's transversality, and a normal fibrewise-open Wei tangle over a finite point
  is an MD tangle truss (`LSTower.IsTangle.isTangleTruss`, `IsTangle.isTangleTruss_nf`).  The
  torus movie is normal and a `2`-tangle `3`-truss (`Torus.isNormal_movie`,
  **`Torus.isTangleTruss_movie`**, `TorusTangleTruss`), as are the four critical cones.
* **MD tangle trusses with standard link pairs are Wei tangles** (`TangleFlat`): the sphere
  condition of MD transversality, read back to the completion (`IsCombTransvAt.isPosetSphere_nf`),
  plus the explicit standard PL pair hypothesis `LSTower.HasStandardLinkPairs` (a `Prop`, not
  proved: "poset sphere ⇒ standard sphere pair", `FCT.Geometry.SpherePairStandard`) gives Wei's
  flatness (**`LSTower.IsTangleTruss.isTangle`**, **`isTangle_iff_isTangleTruss`**); the
  hypothesis can be checked on the model cones (`standardLinkPairAt_iff_cone`,
  `isTangle_of_standardCones`).
* **The standard PL pair hypothesis in link codimension at most one** (`TangleFlatLow`): lower
  links of old cells of completions are standard PL spheres
  (`STower.standardSpherePair_Iio_completion_incl`), and two points of a PL sphere form a standard
  `(r, 1)` pair (`FCT.Geometry.StandardSpherePair.pair`), so `StandardLinkPairAt` holds whenever
  `m - k ≤ 1` (`LSTower.standardLinkPairAt_of_le_one`).  Unconditionally, for `m ≤ 1`, Wei tangles
  are exactly MD tangle trusses (**`LSTower.isTangle_iff_isTangleTruss_of_le_one`**); for surfaces
  the hypothesis is needed only at the critical cells (`IsTangleTruss.isTangle_of_critical`).
* **A PL circle in a PL `2`-sphere is standard** (`TangleFlatCircle`): planar PL Schoenflies on
  the cube boundary via pseudo-radial projection to a pyramid
  (**`FCT.Geometry.StandardSpherePair.circle`**), so `StandardLinkPairAt` holds when `n - k = 3`,
  `m - k = 2` once the marked link is a PL circle (`LSTower.standardLinkPairAt_of_circle`), and an
  MD `2`-tangle `3`-truss is a Wei tangle modulo PL-ness of its critical poset circles
  (`LSTower.IsTangleTruss.isTangle_of_plCircle`).
* **Poset circles are standard PL circles** (`TangleFlatPosetCircle`): a finite poset `1`-sphere
  spans a standard PL circle (**`FCT.Truss.IsPosetSphere.standardSpherePair_two`**, by
  invariance of domain on the square boundary and the cycle-graph structure of its order
  complex), so for `n = m + 1`, `m ≤ 2`, Wei tangles are exactly MD tangle trusses
  (**`LSTower.isTangle_iff_isTangleTruss_of_codim_one`**), and the torus movie is a Wei tangle via
  its truss structure (`Torus.isTangle_movie_of_isTangleTruss`).
* Combinatorial conicality: `isCombConicalAt_iff` (cone criterion) and `isCubeCone_iff` (splitting
  off the maximal cube factor) in `Basic`.
* **MD §2.4 (cell diagrams)** in `CellDiagram`: duals of stratified trusses, duality of
  coarsenings and degeneracies, closed facets as duals of open cones, and a counterexample to
  MD's `NF((T, g)†) = NF(T, g)†` (`LSTower.not_nf_dual_rsrConst`).  `DegeneracyNormal` builds
  the dual **degeneracy normal form** `LSTower.dnf` (terminal outgoing labelled degeneracy:
  `exists_isTopD`, `existsUnique_isoD_of_isTopD`; `isDNormal_iff_isNormal_dual`) and proves the
  corrected statement `NF(A†) ≅ DNF(A)†` and `DNF(A†) ≅ NF(A)†` (`LSTower.nf_dual_iso_dnf`,
  `LSTower.dnf_dual_iso_nf`).
* **Combinatorial cell diagrams (MD Defn. 2.4.9, 2.4.10) and MD Obs. 2.4.12** in `PosetDual` and
  `CombCell`: the poset-labelled dual `LSTower.dualP` (`isDNormal_iff_isNormal_dualP`,
  `isStrat_dualP_iff`, component splitting `ccs_dualP`), the stratified truss closure
  `LSTower.stratClosure` (MD Term. 2.4.6, its tower is `STower.faceBlock`), closed truss points and
  closed shifts (`cunitL`, `cshift`), cube facets `IsCubeFacet`
  (`isCubeFacet_iff_isCubeCone_dualP`), `IsCombFacetalAt`, `IsCombCellDiag`, and
  **`LSTower.isCombCellDiag_iff_isCombMDiag_dualP`**: `A` is a combinatorial cell diagram iff `A†`
  is a combinatorial manifold diagram, with "normalized" and `NF` on the cell side read with
  degeneracies (`IsDNormal`, `dnf`), as the counterexample `not_nf_dual_rsrConst` requires.
  The converse form `LSTower.isCombMDiag_iff_isCombCellDiag_dualP` and concrete cell diagrams (the
  duals of the cap and the cup, `Torus.isCombCellDiag_dualP_splitAt_planar_cap`) are in
  `CombCellDual`.
-/
