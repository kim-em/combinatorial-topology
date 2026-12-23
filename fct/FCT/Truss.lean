module

public import FCT.Truss.Interval
public import FCT.Truss.IntervalClassification
public import FCT.Truss.Bordism
public import FCT.Truss.OpenBordism
public import FCT.Truss.Determination
public import FCT.Truss.Composition
public import FCT.Truss.SingMap
public import FCT.Truss.IsoBordism
public import FCT.Truss.LabelledComposition
public import FCT.Truss.Tower
public import FCT.Truss.SnocTower
public import FCT.Truss.BundleFunctor
public import FCT.Truss.Concordance
public import FCT.Truss.ConcordanceComp
public import FCT.Truss.TrsConc
public import FCT.Truss.LabelledBundleFunctor
public import FCT.Truss.Relabel
public import FCT.Truss.Zigzag
public import FCT.Truss.ZigzagHRV
public import FCT.Truss.Coarsening
public import FCT.Truss.LabelledCoarsening
public import FCT.Truss.BundleCoarsening
public import FCT.Truss.LabelledBundleCoarsening
public import FCT.Truss.BaseChange
public import FCT.Truss.TowerCoarsening
public import FCT.Truss.TopNormalisation
public import FCT.Truss.TopReflection
public import FCT.Truss.TowerNormalForm
public import FCT.Truss.NormalTower
public import FCT.Truss.DenseComparison
public import FCT.Truss.DenseTowerComparisonProcI
public import FCT.Truss.ZIter
public import FCT.Truss.ClassifierBaseChange
public import FCT.Truss.ZIterFaces
public import FCT.Truss.BundleMapMismatch
public import FCT.Truss.CofunctorialBordism
public import FCT.Truss.StratifiedTruss
public import FCT.Truss.StratifiedNormalForm
public import FCT.Truss.StratifiedClosed
public import FCT.Truss.CoarseningTermination
public import FCT.Truss.StratifiedEndPres
public import FCT.Truss.CoarseningPushout
public import FCT.Truss.SnocClassifier
public import FCT.Truss.TowerRelabel
public import FCT.Truss.LowerEmbedding
public import FCT.Truss.Endpoints
public import FCT.Truss.BundleOps
public import FCT.Truss.Scaffold
public import FCT.Truss.LabelledDuality
public import FCT.Truss.GlobularZig
public import FCT.Truss.NoAutomorphism
public import FCT.Truss.ScaffoldTransition
public import FCT.Truss.BundleDuality
public import FCT.Truss.FullMatch
public import FCT.Truss.AugmentedSimplex

/-!
# Fresh truss theory

1-trusses (`FCT.Truss.Interval`, `FCT.Truss.IntervalClassification`); bordisms and labelled
bordisms (`FCT.Truss.Bordism`, `FCT.Truss.OpenBordism`); singular determination, DD Lemma 2.51
(`FCT.Truss.Determination`) and its existence half, packaged as
`Bordism X Y ≃ SingMap X Y` (`FCT.Truss.SingMap`); invertible bordisms are unique isomorphisms
of 1-trusses, DD Rmk 2.47 (`FCT.Truss.IsoBordism`); composition, duality and the bordism category
`TBord` (`FCT.Truss.Composition`); composition of labelled bordisms and the category `LTBord C` of
labelled 1-trusses (`FCT.Truss.LabelledComposition`), with change of labels along `C ⥤ D`
(`FCT.Truss.Relabel`); the zigzag category `Zig C`, its equivalence with open labelled
1-trusses and the HRV data of its morphisms (`FCT.Truss.Zigzag`), and the equivalence of its hom
sets with HRV zigzag maps (`FCT.Truss.ZigzagHRV`); 1-truss bundles and towers
(`FCT.Truss.Tower`) and in snoc form, a top bundle over a lower tower (`FCT.Truss.SnocTower`);
bundles as functors into `TBord` (`FCT.Truss.BundleFunctor`), concordances as natural
transformations (`FCT.Truss.Concordance`) and their composition over the prism
`B × [2]` (`FCT.Truss.ConcordanceComp`); the categories of (labelled) concordances and the
classification equivalences `TrsConc_1(B) ≌ Fun(B, TBord)` and
`TrsConc_1(B, C) ≌ Fun(B, TBord_{/C})` (`FCT.Truss.TrsConc`); and labelled bundles as functors
into `LTBord C` (`FCT.Truss.LabelledBundleFunctor`); iterated zigzags `ZIter n C` and the
classification of open labelled towers `OLTowers n B C ≌ (B ⥤ ZIter n C)` (`FCT.Truss.ZIter`),
with its point specialisation, faces, slices and explosion (`FCT.Truss.ZIterFaces`);
coarsenings, their retained-set classification and the one-level labelled normal form
(`FCT.Truss.Coarsening`, `FCT.Truss.LabelledCoarsening`); bundle coarsenings over a fixed base,
their retained-family classification and the fixed-base labelled normal form
(`FCT.Truss.BundleCoarsening`, `FCT.Truss.LabelledBundleCoarsening`), with base change of normal
forms along arbitrary base maps (`FCT.Truss.BaseChange`); and coarsenings of towers,
with the top-then-lower factorisation as a theorem (`FCT.Truss.TowerCoarsening`); the top
normaliser of a labelled tower, Wei's Construction 2.41 and Lemmas 2.42–2.43
(`FCT.Truss.TopNormalisation`); Prop. 2.44 and Thm. 2.45 as an instance of
`Diagram.Theory.Reflection` (`FCT.Truss.TopReflection`); and normal forms of labelled towers,
Construction 2.48 (`FCT.Truss.TowerNormalForm`), with normality and idempotence of the normal
form (`FCT.Truss.NormalTower`); concordances against DD's bundle maps: their mismatch on all
maps (`FCT.Truss.BundleMapMismatch`) and their correspondence with regular, singular-bijective
maps through cofunctorial bordisms, over a point and over a base
(`FCT.Truss.CofunctorialBordism`); and the agreement of the fixed-base normal form with diagram's
dense stage 1 `normalizeB` through presentations of labelled bundles
(`FCT.Truss.DenseComparison`), and of the whole order of outgoing coarsenings with diagram's tower
coarsenings at height one (`FCT.Truss.DenseTowerComparison`), with the total graph of a bundle shape presenting its total poset
(`FCT.Truss.DenseTowerComparisonTotal`) and the targets of coarsenings at height one densely presented
(`FCT.Truss.DenseTowerComparisonTarget`), and presentations of towers at every height that determine the dense tower
(`FCT.Truss.DenseTowerComparisonPres`) and carry identities over strictly trivial arrows
(`FCT.Truss.DenseTowerComparisonTriv`), splits of outgoing coarsenings in cons form
(`FCT.Truss.DenseTowerComparisonSplit`), descent of presentations along pullbacks
(`FCT.Truss.DenseTowerComparisonDescend`), and at every height a diagram tower coarsening for each outgoing
coarsening whose target presents its target (`FCT.Truss.DenseTowerComparisonRec`), which preserves and reflects the order
(`FCT.Truss.DenseTowerComparisonOrder`, `FCT.Truss.DenseTowerComparisonReflect`), so that, once diagram's
normaliser corresponds to some outgoing coarsening, the terminal ones are those corresponding to it
(`FCT.Truss.DenseTowerComparisonTop`), with the descent of fibrewise-open towers along bundle coarsenings
through their snoc classifiers (`FCT.Truss.DenseTowerComparisonClass`) and every diagram tower coarsening
corresponding to an outgoing coarsening, so that the normaliser is realised (`FCT.Truss.DenseTowerComparisonSurj`), and hence, at every height, the order
of outgoing coarsenings is diagram's order of tower coarsenings, FCT's terminal coarsening is diagram's normaliser
and its target is presented by diagram's normal form `NF` (`FCT.Truss.DenseTowerComparisonMain`), every fibrewise-open tower being presented by a valid dense tower over any graph presenting its base (`FCT.Truss.DenseTowerComparisonExist`), so that these hold for every fibrewise-open tower over a finite poset with its unique dense tower over the canonical graph (`FCT.Truss.DenseTowerComparisonCanon`), a coarsening having normal target iff it corresponds to diagram's normaliser (`FCT.Truss.DenseTowerComparisonNormal`), and the dense tower classifying such towers up to isomorphism, a tower being normal iff its dense tower is a fixed point of `NF` (`FCT.Truss.DenseTowerComparisonRev`), and Procedure I's Boolean certificate, restated natively, being normality for the original labels (`FCT.Truss.DenseTowerComparisonProcI`); stratified towers, whose labels are connected-quotient maps, and
descent of stratifications along coarsenings, DD 5.69 part 1 (`FCT.Truss.StratifiedTruss`), and their normal forms, rigidity and
confluence without termination, the open case of DD 5.69 (`FCT.Truss.StratifiedNormalForm`), with the endpoint-preserving
normal form of a labelled 1-truss of any endpoint type (`FCT.Truss.StratifiedClosed`), termination of coarsening
chains over finite bases (`FCT.Truss.CoarseningTermination`), and the terminal endpoint-preserving
coarsening at every height, DD 5.69 for mixed and closed towers (`FCT.Truss.StratifiedEndPres`), with
pushouts of endpoint-preserving coarsenings over finite bases, DD 5.71 combinatorially (`FCT.Truss.CoarseningPushout`); and
the snoc-form classifier of fibrewise-open labelled towers, which determines them up to labelled
isomorphism, strictly (`FCT.Truss.SnocClassifier`), with relabelling of labelled snoc towers
along functors (`FCT.Truss.TowerRelabel`), and lower embeddings of snoc towers, along which
reconstruction from the snoc classifier is natural (`FCT.Truss.LowerEmbedding`); bordisms relate
endpoints, and the regular and singular points are initial and terminal in `TBord`
(`FCT.Truss.Endpoints`); and lifts of arrows, duals and suspensions of 1-truss bundles
(`FCT.Truss.BundleOps`); and the scaffold order of sections of a 1-truss bundle over a simplex
(`FCT.Truss.Scaffold`); labelled duality `TBord_{/C} → (TBord_{/Cᵒᵖ})ᵒᵖ`
(`FCT.Truss.LabelledDuality`); globular zigzag maps (`FCT.Truss.GlobularZig`); and the
propagation of automorphism-freeness up the iterated zigzag tower (`FCT.Truss.NoAutomorphism`);
transitions of sections to faces of the base simplex (`FCT.Truss.ScaffoldTransition`); and
duals of bundle maps and of concordance categories (`FCT.Truss.BundleDuality`); the
full-matching criterion for bordisms (`FCT.Truss.FullMatch`); and the equivalence of open
1-trusses and bordisms with the augmented simplex category (`FCT.Truss.AugmentedSimplex`).
Design
decisions (universes, variance, label strictness, boundary data, stored singular maps) are
recorded in the module docstrings and in `docs/ReferenceResults.md` §4.  This is an
independent development: it imports only Mathlib and Mathlib-only `diagram` modules
(`Diagram.Theory.Reflection`, `Diagram.Theory.Normalize.Relative.RegDual`,
`Diagram.Theory.Normalize.Bundle`), and cites Wei's Lean development and Dorn–Douglas as references.
-/
