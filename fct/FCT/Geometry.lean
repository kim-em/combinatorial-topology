module

public import FCT.Geometry.IntervalCompletion
public import FCT.Geometry.Completion
public import FCT.Geometry.OrderCells
public import FCT.Geometry.OrderMap
public import FCT.Geometry.CommonSubdivision
public import FCT.Geometry.LinearHomeo
public import FCT.Geometry.ClosedBundle
public import FCT.Geometry.ClosedLayer
public import FCT.Geometry.ClosedEmbedding
public import FCT.Geometry.ClosedLift
public import FCT.Geometry.ClosedRealisation
public import FCT.Geometry.Realisation
public import FCT.Geometry.CompletionCoarsening
public import FCT.Geometry.Invariance
public import FCT.Geometry.MarkedPair
public import FCT.Geometry.EuclideanPair
public import FCT.Geometry.MorseHeight
public import FCT.Geometry.CollarModel
public import FCT.Geometry.CompletionFaces
public import FCT.Geometry.LocalBrace
public import FCT.Geometry.CMD
public import FCT.Geometry.FlatMarking
public import FCT.Geometry.Tangle
public import FCT.Geometry.UnitTower
public import FCT.Geometry.RegularBottom
public import FCT.Geometry.ReducedBrace
public import FCT.Geometry.ReducedCMD
public import FCT.Geometry.LinkSphere
public import FCT.Geometry.ClosedCells
public import FCT.Geometry.StarChart
public import FCT.Geometry.LocalFlatness
public import FCT.Geometry.StarTransport
public import FCT.Geometry.TangleLinks
public import FCT.Geometry.FlatLink
public import FCT.Geometry.SphereLink
public import FCT.Geometry.Desuspension
public import FCT.Geometry.DualCellFlat
public import FCT.Geometry.Singularity
public import FCT.Geometry.ClosedCone
public import FCT.Geometry.AmbientDisk
public import FCT.Geometry.ProperTangle
public import FCT.Geometry.HalfChart
public import FCT.Geometry.ProductReal
public import FCT.Geometry.CornerChart
public import FCT.Geometry.BoundaryInterval
public import FCT.Geometry.MarkedManifold
public import FCT.Geometry.BoundaryCharts
public import FCT.Geometry.ThinShellable
public import FCT.Geometry.RayCertificate
public import FCT.Geometry.ApexCertificate
public import FCT.Geometry.IntCertificate
public import FCT.Geometry.CubeHomogeneity
public import FCT.Geometry.Blocks
public import FCT.Geometry.KnottedCone
public import FCT.Geometry.Rigidity
public import FCT.Geometry.EpiMono
public import FCT.Geometry.BlockDepth
public import FCT.Geometry.ShellingList
public import FCT.Geometry.FlagScaffold
public import FCT.Geometry.BlockShelling
public import FCT.Geometry.BlockCells
public import FCT.Geometry.BlockThin
public import FCT.Geometry.Proframe
public import FCT.Geometry.FrameRestrict
public import FCT.Geometry.FramedComplex
public import FCT.Geometry.FramedCollapse
public import FCT.Geometry.Proframing
public import FCT.Geometry.TrussGradient
public import FCT.Geometry.FramedCells
public import FCT.Geometry.LinearStep
public import FCT.Geometry.CollapsibleProframing
public import FCT.Geometry.TrussCollapsible
public import FCT.Geometry.TrussCells
public import FCT.Geometry.ProframedCategory
public import FCT.Geometry.FramedCellMaps
public import FCT.Geometry.CollapseFibres
public import FCT.Geometry.CollapseLinear
public import FCT.Geometry.GradientEquivalence
public import FCT.Geometry.SphereThin
public import FCT.Geometry.CellThin
public import FCT.Geometry.SectionSpacer
public import FCT.Geometry.CentralBounds
public import FCT.Geometry.FibreConvex
public import FCT.Geometry.CellTransport
public import FCT.Geometry.ProjectedCells
public import FCT.Geometry.BaseCell
public import FCT.Geometry.CellTower
public import FCT.Geometry.IntegralTruss
public import FCT.Geometry.CellBlocks
public import FCT.Geometry.IntegralFraming
public import FCT.Geometry.IntegralMaps
public import FCT.Geometry.FaceMaps
public import FCT.Geometry.BlockComplexes
public import FCT.Geometry.BlockGluing

/-!
# Geometric FCT

The geometry column of PLAN §5.2 W2.3 and §6.  Cubical completion of 1-trusses, bordisms and
towers, with the inclusion and retraction, label extension and the combinatorial marked stage of
Wei's Prop 3.7 (`FCT.Geometry.IntervalCompletion`, `FCT.Geometry.Completion`); dual cells of the
Tau Ceti order complex of a partial order (`FCT.Geometry.OrderCells`) and the realisation of
monotone maps with the vocabulary of PL comparisons (`FCT.Geometry.OrderMap`) and a common
subdivision linearising a PL comparison (`FCT.Geometry.CommonSubdivision`) and bi-PL homeomorphisms
from linear embeddings with one image (`FCT.Geometry.LinearHomeo`), all importing only
Tau Ceti; and the realisation of a completed tower with its strata, old part and marked images, and
the geometric half of Prop 3.7 (`FCT.Geometry.Realisation`); and Wei's Lemma 3.10: completed coarsenings (`FCT.Geometry.CompletionCoarsening`), the transport
half and the combinatorial input, with the geometric input isolated as a statement
(`FCT.Geometry.Invariance`); the geometric input, proved by lifting coarsenings through closed
layers (`FCT.Geometry.ClosedBundle`, `ClosedLayer`, `ClosedEmbedding`, `ClosedLift`) and tower
induction (`FCT.Geometry.ClosedRealisation`), which makes Lemma 3.10 unconditional; and the PL
vocabulary of marked pairs of Wei's Definition 3.11 (standard pairs, flat charts, proper flat
charts) with its invariance under PL homeomorphisms (`FCT.Geometry.MarkedPair`, importing only
Tau Ceti), and the same vocabulary in real vector spaces (`FCT.Geometry.EuclideanPair`) with PL height
functions, Morse indices and height reversal (`FCT.Geometry.MorseHeight`, Thm 6.26, partial); and the invariance of flat realised marked sets under coarsening, the geometric half
of Prop 3.29 (`FCT.Geometry.FlatMarking`); local braces of towers (`FCT.Geometry.LocalBrace`) and Wei's
transverse signatures and combinatorial manifold diagrams, invariant under labelled coarsenings
(`FCT.Geometry.CMD`); and Wei's tangles with their invariance under coarsening, Prop 3.29
(`FCT.Geometry.Tangle`); and the unit tower and the normal form at unmarked cells
(`FCT.Geometry.UnitTower`); the regular bottom levels below a top cell
(`FCT.Geometry.RegularBottom`); rebasing, shifts and the reduced brace of Prop 3.33
(`FCT.Geometry.ReducedBrace`); and iterated local braces with the reduced CMD
(`FCT.Geometry.ReducedCMD`); and the sphere clause of Prop 3.7: links of interior vertices are PL
spheres (`FCT.Geometry.LinkSphere`, importing only Tau Ceti), and cells of fibrewise closed towers
have linear frames (`FCT.Geometry.ClosedCells`); and the sufficiency half of Prop 3.12: open stars
with standard links have flat join charts (`FCT.Geometry.StarChart`, importing only Tau Ceti), so
standard lower links make realised marked sets flat (`FCT.Geometry.LocalFlatness`); and the
sufficiency half of Prop 3.28: open stars with the same lower link and spherical upper links are
equally flat, and standard pairs on spans of embeddings of one poset depend only on the poset
(`FCT.Geometry.StarTransport`, importing only Tau Ceti), so standard normalised or reduced links
make a CMD a tangle (`FCT.Geometry.TangleLinks`); and the necessity half of Prop 3.12 at a vertex:
the link of a vertex at which a pair is locally flat is a standard sphere pair, read from the
conical germ of the chart (`FCT.Geometry.FlatLink`, importing only Tau Ceti); standard sphere pairs
are locally flat at their marked points, so links of marked vertices of standard pairs are
standard (`FCT.Geometry.SphereLink`, importing only Tau Ceti); and a standard pair on a join with a
PL sphere desuspends to a standard pair (`FCT.Geometry.Desuspension`, importing only Tau Ceti); and
flatness at one point of a dual cell with a spherical upper link is flatness at its vertex, by a PL
push map of the open star (`FCT.Geometry.DualCellFlat`, importing only Tau Ceti), which gives the
necessity half of Prop 3.28 (`FCT.Geometry.TangleLinks`); and the singularity clause of Prop 3.33:
the reduced brace of a tangle is a singularity (`FCT.Geometry.Singularity`); and the first step of
Prop 3.34: a closed cell with a spherical upper link is a closed PL cube
(`FCT.Geometry.ClosedCone`, importing only Tau Ceti), so the realisation of the completion of a
fibrewise open tower over a point is a closed PL cube with interior its old part
(`FCT.Geometry.AmbientDisk`), whose new part is the complement of the old part and meets the
realised marked set in its boundary (`FCT.Geometry.ProperTangle`); and the half-cube charts at
boundary points: half-cube charts from ambient PL homeomorphisms and their transport along dual
cells (`FCT.Geometry.HalfChart`), the realisation of a product poset as the product of the
realisations with product charts (`FCT.Geometry.ProductReal`), and half-cube charts at the
corner of a product, transported to the dual cell of any point whose closed lower interval is
such a product (`FCT.Geometry.CornerChart`), all importing only Tau Ceti; the closed lower interval
of a cell of the completion of a fibrewise open tower is that of its retraction times a Boolean
cube (`FCT.Geometry.BoundaryInterval`); so a compactified tangle has half-cube charts at the
boundary of its realised marked set and proper flat charts in the closed cube; a marked set with
proper flat charts is a Mathlib topological manifold with boundary, with the expected interior and
boundary (`FCT.Geometry.MarkedManifold`, importing only Mathlib), so a compactified tangle is one
(`FCT.Geometry.BoundaryCharts`); and shellings and Björner's thinness, with the two-element chain
refuting thinness without the adjoined bottom and top (`FCT.Geometry.ThinShellable`, importing only
Tau Ceti); and ray certificates, vertex vectors whose facets are separated pairwise or in convex
position, making a linear cone injective on rays (`FCT.Geometry.RayCertificate`, importing only
Mathlib), which at a cell of total dimension `0` make the lower link a standard sphere pair, by
invariance of domain on the open cube (`FCT.Geometry.ApexCertificate`), with integer forms of the certificates (`FCT.Geometry.IntCertificate`); and, for the relative
framings of Conj 6.4, collar models of cut boundaries with the standard handle
(`FCT.Geometry.CollarModel`) and the end faces and lateral wall of a completed tower
(`FCT.Geometry.CompletionFaces`); and, for the `m = 0` case of Conj 5.36, PL homogeneity of finite
subsets of the open cube (`FCT.Geometry.CubeHomogeneity`); and truss blocks and braces, with
embedding braces and face blocks, DD Def 2.3.74, 2.3.101 and Constr 2.3.82, 2.3.105
(`FCT.Geometry.Blocks`); and the obstruction at the apex of a knotted cone, Wei's Rmk 3.27
(`FCT.Geometry.KnottedCone`); and rigidity of natural transformations between 1-truss maps, DD
Lemma 2.3.72 (`FCT.Geometry.Rigidity`); and the epi–mono factorisation of 1-truss maps, DD
Lemma 2.3.69 (`FCT.Geometry.EpiMono`); and the depth of an element of a closed tower as a sum of
dimensions, DD Obs 2.3.78 (`FCT.Geometry.BlockDepth`); and shelling lists of chains
(`FCT.Geometry.ShellingList`, importing only Tau Ceti), sections and spacers over a flag of the
base read as chains of the total poset (`FCT.Geometry.FlagScaffold`), the shelling of the
boundary of a closed truss block by lower sections, side spacers and upper sections, DD
Lemmas 3.3.24 and 3.3.25 (`FCT.Geometry.BlockShelling`), and closed truss blocks as regular
cells, DD Lemma 3.3.23, with checks on the point, the interval and the square
(`FCT.Geometry.BlockCells`), and the thinness of closed truss blocks in Björner's augmented form,
DD Lemma 3.3.26 with both end ranks (`FCT.Geometry.BlockThin`), and embedded frames and
proframes of simplices with the gradient and integral, DD Obs 3.2.23 (`FCT.Geometry.Proframe`),
and their restriction to faces, DD Obs 3.2.20 (`FCT.Geometry.FrameRestrict`), and framed ordered
simplicial complexes and framed maps, DD §1.2 (`FCT.Geometry.FramedComplex`), and framed elementary
collapses and framed collapsibility, DD Lemma 1.2.29 and Def 1.2.31
(`FCT.Geometry.FramedCollapse`), and proframings of complexes with their gradient framings, DD
Def 3.2.25 and 3.2.30 (`FCT.Geometry.Proframing`), and the gradient framing of a closed truss on
its lexicographically ordered nerve, DD Constr 3.3.17 on objects (`FCT.Geometry.TrussGradient`), and
framed regular cell complexes over PL cellular posets, DD Def 1.3.34
(`FCT.Geometry.FramedCells`), and linear steps of proframings with their fibre collapses
(`FCT.Geometry.LinearStep`), and the framed collapsibility of the gradient of a collapsible
proframing, DD Def 3.2.43 and Def 1.2.31 (`FCT.Geometry.CollapsibleProframing`), and the
collapsibility of the gradient framing of a closed truss, DD Constr 3.3.17
(`FCT.Geometry.TrussCollapsible`), and fibrewise closed trusses over a point as collapsible framed
regular cell complexes, collapsible on every closed cell (`FCT.Geometry.TrussCells`), and the
category of proframed complexes with the gradient framing functor, DD Notn 3.2.28 and Term 3.2.32
(`FCT.Geometry.ProframedCategory`), and framed cellular maps, singular maps of towers and the
cell gradient functor from closed trusses, DD Def 1.3.57 and Constr 3.3.18
(`FCT.Geometry.FramedCellMaps`), and the linearity of the fibres of a framed collapse on
vertices, DD Obs 3.2.45 (`FCT.Geometry.CollapseFibres`), and framed collapses of collapsible
framings as linear steps with the integral proframing, DD Obs 3.2.45 and Prop 3.2.46
(`FCT.Geometry.CollapseLinear`), and the gradient–integral equivalence of collapsible proframings
and collapsible framings, DD Prop 3.2.50 (`FCT.Geometry.GradientEquivalence`), and PL spheres as
pseudomanifolds, pure with every ridge in two facets (`FCT.Geometry.SphereThin`, importing only
Tau Ceti), and the thinness of PL cellular posets (`FCT.Geometry.CellThin`), and the dichotomy of framed
cells into section cells and spacer cells, DD Lemma 3.3.4 (`FCT.Geometry.SectionSpacer`), and
the central bounds of a framed cell as facets, DD Lemma 3.3.6 (`FCT.Geometry.CentralBounds`), and
the top step of a closed cell as the restriction of the top step, DD Obs 3.3.9
(`FCT.Geometry.FibreConvex`), and the transport of PL cellularity to closed cells and along order isomorphisms
(`FCT.Geometry.CellTransport`), and the cellular structure on the projected complex, DD
Lemma 3.3.10 (`FCT.Geometry.ProjectedCells`), and the base of a framed cell as a framed regular
cell, DD Constr 3.3.12 one step (`FCT.Geometry.BaseCell`), and the integral proframed cell, DD
Constr 3.3.12 (`FCT.Geometry.CellTower`), and the integral truss block of a framed regular
cell, DD Constr 3.3.27 (`FCT.Geometry.IntegralTruss`), with the posets of framed regular cells
and truss blocks, DD Thm 3.1.1 on objects, and the shellable cell boundaries of DD Cor 3.3.31
(`FCT.Geometry.CellBlocks`), and the framing of the integral block with essential surjectivity
of the cell gradient functor on blocks, DD Thm 3.1.1 (`FCT.Geometry.IntegralFraming`), and the
integral singular maps of axel maps, DD Constr 3.3.28, with fullness of the cell gradient functor
and the equivalences of truss blocks with framed regular cells and of closed trusses with
collapsible framed regular cell complexes, DD Thm 3.1.1–3.1.2 (`FCT.Geometry.IntegralMaps`), and
the face maps of blocks and framed regular cells as framed embeddings, with rigidity
(`FCT.Geometry.FaceMaps`), and regular block complexes, the equivalence of truss blocks and
framed regular cells with face maps, and the fully faithful nerve of framed regular cell
complexes (`FCT.Geometry.BlockComplexes`), and the gluing of a complex from a regular
presheaf, with the equivalence of framed regular cell complexes and regular block complexes,
DD Thm 3.1.3 (`FCT.Geometry.BlockGluing`).
-/
