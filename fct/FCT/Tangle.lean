module

public import FCT.Tangle.Sides
public import FCT.Tangle.Globular
public import FCT.Tangle.RawGlobular
public import FCT.Tangle.PullMaps
public import FCT.Tangle.Identities
public import FCT.Tangle.Automatic
public import FCT.Tangle.Penultimate
public import FCT.Tangle.Glue
public import FCT.Tangle.Splice
public import FCT.Tangle.GlueTower
public import FCT.Tangle.Reflection
public import FCT.Tangle.FixedBoundary
public import FCT.Tangle.Gaunt
public import FCT.Tangle.RawClassifier
public import FCT.Tangle.Recognition
public import FCT.Tangle.Reconstruction
public import FCT.Tangle.LowerCover
public import FCT.Tangle.GlueCover
public import FCT.Tangle.ZigCut
public import FCT.Tangle.Slabs
public import FCT.Tangle.Assembly
public import FCT.Tangle.Generation
public import FCT.Tangle.Rebase
public import FCT.Tangle.ReducedGeneration
public import FCT.Tangle.FaceCMD
public import FCT.Tangle.Hereditary
public import FCT.Tangle.GlobularCoarsening
public import FCT.Tangle.GlobularLocal
public import FCT.Tangle.GlobularPrincipal
public import FCT.Tangle.GlobularShift
public import FCT.Tangle.GlobularFace
public import FCT.Tangle.GlobularGeneration
public import FCT.Tangle.TorusPieces
public import FCT.Tangle.ConeNormal
public import FCT.Tangle.TorusCover
public import FCT.Tangle.TorusBirthCMD
public import FCT.Tangle.TorusSaddleCMD
public import FCT.Tangle.TorusGeneration
public import FCT.Tangle.TotalModel
public import FCT.Tangle.TorusModel
public import FCT.Tangle.TorusSlabModel
public import FCT.Tangle.TorusLinks
public import FCT.Tangle.TorusCriticalLinks
public import FCT.Tangle.TorusTangle
public import FCT.Tangle.TorusSaddleTangle
public import FCT.Tangle.TorusMovieTangle
public import FCT.Tangle.LowDimSingularities
public import FCT.Tangle.SaddleDistance
public import FCT.Tangle.FramingExistence
public import FCT.Tangle.SaddleMoves
public import FCT.Tangle.RelativeFraming
public import FCT.Tangle.Replacement
public import FCT.Tangle.MorseTangle
public import FCT.Tangle.MorseReplacement
public import FCT.Tangle.CurveBoundary
public import FCT.Tangle.CurveMorse
public import FCT.Tangle.PointTangle
public import FCT.Tangle.PointTower
public import FCT.Tangle.PointFraming

/-!
# Globular tangles (Wei Chapter 4)

The tangle column of PLAN §5.2 W2.4: sides of towers and refinements (`FCT.Tangle.Sides`,
Wei Def 4.1–4.3), globularity (`FCT.Tangle.Globular`, Def 4.13–4.14) and raw globularity
(`FCT.Tangle.RawGlobular`, Lemma 4.15, with its converse and the functoriality of pullbacks in
`FCT.Tangle.PullMaps`) and the globular identities (`FCT.Tangle.Identities`, Thm 4.16), and automatic globularity of CMDs
(`FCT.Tangle.Automatic` and `FCT.Tangle.Penultimate`, Thm 4.17, Cor 4.18), and gluing (Def 4.5–4.6): the concatenation of zigzags (`FCT.Tangle.Glue`), the splice of their maps (`FCT.Tangle.Splice`), and the gluing of classifiers and of towers above a common lower tower (`FCT.Tangle.GlueTower`), and frame reflection (`FCT.Tangle.Reflection`, Def 4.8), and the fixed-boundary categories with their terminal double cones (`FCT.Tangle.FixedBoundary`, Def 4.20, Constr 4.21), gaunt label categories (`FCT.Tangle.Gaunt`), boundary raw globularity one layer at a time through the snoc classifier (`FCT.Tangle.RawClassifier`), and the recognition of fixed-boundary towers with the double-cone tower and its terminality (`FCT.Tangle.Recognition`, Def 4.20, Constr 4.21, Prop 4.22), and the reconstruction of normal globular singularities as double cones (`FCT.Tangle.Reconstruction`, Prop 4.23), and the locality of the tangle condition for covers by lower embeddings (`FCT.Tangle.LowerCover`) with the cover of a glued tower by its two pieces (`FCT.Tangle.GlueCover`), and the cut of families of zigzags into slabs (`FCT.Tangle.ZigCut`, Def 4.5) with binary reassembly (`FCT.Tangle.Slabs`, Def 4.11, Prop 4.9), and the assembly of tangles from shifted normal singularities and empty pieces (`FCT.Tangle.Assembly`, Thm 4.12), and the first reductions of the generation theorem (`FCT.Tangle.Generation`, Thm 4.31), the invariance of its hypotheses under rebasing between one-point bases (`FCT.Tangle.Rebase`), and its reductions for CMDs over `pointPoset` (`FCT.Tangle.ReducedGeneration`), the faces of CMDs over a point (`FCT.Tangle.FaceCMD`), and generation under a hereditary boundary hypothesis with Cor 4.32 (`FCT.Tangle.Hereditary`), and the invariance of globularity under coarsenings (`FCT.Tangle.GlobularCoarsening`) with the raw globularity of normal globular towers (`FCT.Tangle.GlobularLocal`) and the globularity of local braces (`FCT.Tangle.GlobularPrincipal`), of rebased towers and of unshifted towers (`FCT.Tangle.GlobularShift`), and of faces (`FCT.Tangle.GlobularFace`), and the generation theorem for globular CMDs and tangles (`FCT.Tangle.GlobularGeneration`, Thm 4.31, Remark 4.34), and the pieces of the torus movie (`FCT.Tangle.TorusPieces`, Ex 4.33) with the cut-change criterion for normality and the singularity clauses of its critical pieces (`FCT.Tangle.ConeNormal`, Ex 4.33), and the cover of the movie by its slabs (`FCT.Tangle.TorusCover`, Ex 4.33) with the CMD condition for its planar pictures and its birth and death (`FCT.Tangle.TorusBirthCMD`, Ex 4.33) and its padded saddles (`FCT.Tangle.TorusSaddleCMD`, Ex 4.33), and the CMD condition and generation of the movie (`FCT.Tangle.TorusGeneration`, Ex 4.33), and decidable models of totalised towers (`FCT.Tangle.TotalModel`) with the models of the time towers, marked intervals, cup and cap (`FCT.Tangle.TorusModel`, Ex 4.33) and of the four critical slabs (`FCT.Tangle.TorusSlabModel`, Ex 4.33), and the standard links at the marked point of a marked interval and at the apex of the cup from integer certificates (`FCT.Tangle.TorusLinks`, Prop 3.28, Ex 4.33) and at the apices of the four critical pieces (`FCT.Tangle.TorusCriticalLinks`, Prop 3.28, Ex 4.33), and the transport of link pairs along isomorphisms of models with the birth and the death as tangles and singularities (`FCT.Tangle.TorusTangle`, Prop 3.12, Ex 4.33) and the two saddles (`FCT.Tangle.TorusSaddleTangle`, Ex 4.33), and the movie as a tangle (`FCT.Tangle.TorusMovieTangle`, Ex 4.33), and the classification of
normal `1`-singularities of height two as the cup and the cap (`FCT.Tangle.LowDimSingularities`, Ex 3.31), and the greedy band moves and the saddle distance on
non-crossing matchings (`FCT.Tangle.SaddleDistance`, Lemma 6.17) with the comparison of its moves
with planar saddles of face-adjacent chord pairs (`FCT.Tangle.SaddleMoves`), and the framing-existence
conjecture (`FCT.Tangle.FramingExistence`, Conj 5.36), and relative framings with prescribed
boundary charts (`FCT.Tangle.RelativeFraming`, Def 6.1, Conj 6.4) and their replacements
(`FCT.Tangle.Replacement`, Def 6.1), equatorial and Morse singularities and Morse tangles
(`FCT.Tangle.MorseTangle`, Def 5.15–5.18), and the Morse replacement conjecture
(`FCT.Tangle.MorseReplacement`, Conj 6.4), and the compact marked boundary of a curve
singularity and the curve case of the conjecture (`FCT.Tangle.CurveBoundary`,
`FCT.Tangle.CurveMorse`), and zero-dimensional tangles over a point (`FCT.Tangle.PointTangle`,
Conj 5.36) with the normal point towers (`FCT.Tangle.PointTower`) and the `m = 0` case of the
framing-existence conjecture (`FCT.Tangle.PointFraming`).  Rows GE8, GE12–GE21 of
`docs/ReferenceResults.md`.
-/
