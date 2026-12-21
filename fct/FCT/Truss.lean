module

public import FCT.Truss.Interval
public import FCT.Truss.IntervalClassification
public import FCT.Truss.Bordism
public import FCT.Truss.OpenBordism
public import FCT.Truss.Determination
public import FCT.Truss.Composition
public import FCT.Truss.Tower
public import FCT.Truss.BundleFunctor
public import FCT.Truss.Coarsening
public import FCT.Truss.LabelledCoarsening
public import FCT.Truss.BundleCoarsening
public import FCT.Truss.LabelledBundleCoarsening

/-!
# Fresh truss theory

1-trusses (`FCT.Truss.Interval`, `FCT.Truss.IntervalClassification`); bordisms and labelled
bordisms (`FCT.Truss.Bordism`, `FCT.Truss.OpenBordism`); singular determination, DD Lemma 2.51
(`FCT.Truss.Determination`); composition, duality and the bordism category `TBord`
(`FCT.Truss.Composition`); 1-truss bundles and towers (`FCT.Truss.Tower`); bundles as functors
into `TBord` (`FCT.Truss.BundleFunctor`); and coarsenings, their retained-set classification and
the one-level labelled normal form (`FCT.Truss.Coarsening`, `FCT.Truss.LabelledCoarsening`);
bundle coarsenings over a fixed base, their retained-family classification and the fixed-base
labelled normal form (`FCT.Truss.BundleCoarsening`, `FCT.Truss.LabelledBundleCoarsening`).  Design decisions (universes, variance, label
strictness, boundary data, stored singular maps) are recorded in the module docstrings and in
`docs/ReferenceResults.md` §4.  This is an independent development: it imports only Mathlib and
cites Wei's Lean development and Dorn–Douglas as references.
-/
